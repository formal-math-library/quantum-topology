/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Neutral
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Without anomaly the weight of a filling is not seen

The vectors of an extended filling and of the same filling with a heavier weight differ by the
scalar of the empty filling of that weight.  If the Gauss sums of the neutral component are the
rank, the sphere shows that this scalar is one.

## Main definitions

* `ShortProofs.SurgeryHQFT.PlainVectors`: vectors of extended fillings with the surgery values
  without anomaly.

## Main results

* `ShortProofs.SurgeryHQFT.rank_ne_zero`: a rank is not zero.
* `ShortProofs.SurgeryHQFT.exists_plainVectors`: a surgery theory without anomaly has plain
  vectors.
* `ShortProofs.SurgeryHQFT.PlainVectors.eq_of_weight`: the weight is not seen.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open AlgebraicTopology FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- Vectors of extended fillings that span, follow cobordisms and unions and have the surgery
values, without anomaly factor, on closed connected fillings. -/
structure PlainVectors (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (E : ExtendedHQFT X x k) where
  /-- The vector of an extended filling. -/
  vec : ∀ P : ExtendedFilling S φ, E.space P.surface
  span : ∀ M : ExtendedXSurface X x, Submodule.span k
    {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (vec P)} = ⊤
  glue : ∀ (P : ExtendedFilling S φ) (W : WeightedXCobordism X x) (Q : ExtendedFilling S φ)
    (f : P.surface.Iso W.base₀)
    (g : XCobordism.Gluing P.bare.toXCobordism W.forgetTarget.toXCobordism Q.bare.toXCobordism
      (P.attachIso W f).toXHomeomorph)
    (e : W.base₁.Iso Q.surface) (F : P.toFilling.GraphImage Q.toFilling g.j₀),
    (∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m) →
    Function.Bijective F.index →
    (∀ w h, Q.toFilling.map ⟨g.j₁ w, h⟩ = W.toXCobordism.charMap w) →
    WeightedXCobordism.IsGluing P.bare W.forgetTarget Q.bare (P.attachIso W f) g →
    vec Q = E.act e (E.τ W (E.act f (vec P)))
  union : ∀ (P P' Q : ExtendedFilling S φ)
    (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
    (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
    (F : P.toFilling.GraphImage Q.toFilling D₀.i) (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
    (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
    (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
    IsCompl (range F.index) (range F'.index) →
    Q.weight = P.weight + P'.weight → E.tensorIso D₁ (vec Q) = vec P ⊗ₜ vec P'
  closed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
    ConnectedSpace P.toFilling.bare.W →
    ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
      (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
      E.unitIso P.surface h (vec P) = Q.value D N R fun a => (hR a).mem

variable {S : BraidedGCrossed k G C} {D : k} {φ : FundamentalGroup.Concat X x ≃* G}
  {E : ExtendedHQFT X x k}

/-- A rank of the neutral component is not zero. -/
theorem rank_ne_zero [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hS : S.IsGModular) (hD : IsNeutralRank S D) : D ≠ 0 := by
  let _ := DefectTQFT.GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hθ := DefectTQFT.GModular.isModular_neutral hS
  have := hθ.1.1
  have h := ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _ hθ.1
    fun Y _ => IsLocallyFinite.bijective_algebraMap_end k Y).1 hθ).1
  rw [← DefectTQFT.SurgeryHQFT.premodularDim_neutral hS hD] at h
  exact fun h0 => h (by rw [h0, zero_pow two_ne_zero])

/-- **A surgery theory without anomaly has plain vectors.** -/
theorem exists_plainVectors [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    (hE : IsSurgeryExtendedHQFT S D φ E)
    (hgauss : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) :
    Nonempty (PlainVectors S D φ E) := by
  obtain ⟨-, hS, hD, v, hspan, hglue, hunion, hclosed⟩ := hE
  refine ⟨⟨v, hspan, hglue, hunion, fun P h hc Q N R hR => ?_⟩⟩
  rw [hclosed P h hc Q N R hR, ExtendedFilling.presentedValue, (hgauss _ _ (hR 1)).2,
    div_self (rank_ne_zero hS hD), one_zpow, one_mul]

/-- A filling is glued to itself along the empty filling. -/
def selfImage (P : Filling S φ) : P.GraphImage P id where
  index := id
  index_injective := Function.injective_id
  size_eq _ := rfl
  perm_eq _ := rfl
  coupon_eq _ _ _ := rfl
  arc_eq _ _ _ := rfl
  map_eq _ _ _ := rfl
  arcTrack_eq _ _ := rfl
  couponTrack_eq _ _ := rfl
  colour_eq _ := rfl
  hom_eq _ := ⟨rfl, rfl, by simp⟩

variable (S φ) in
/-- The empty filling with the weight `n`. -/
def unitExtended (n : ℤ) : ExtendedFilling S φ where
  toFilling := unitFilling S φ
  lagrangian := ⊥
  isLagrangian :=
    have : IsEmpty (toClosedSurface (unitFilling S φ).surface).carrier :=
      inferInstanceAs (IsEmpty (unitFilling S φ).surface.M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  weight := n

instance (n : ℤ) : IsEmpty (unitExtended S φ n).surface.toXManifold.M :=
  inferInstanceAs (IsEmpty (unitFilling S φ).surface.M)

namespace PlainVectors

variable (V : PlainVectors S D φ E)

/-- The scalar of the empty filling of weight `n`. -/
def unitValue (n : ℤ) : k :=
  E.unitIso (unitExtended S φ n).surface inferInstance (V.vec (unitExtended S φ n))

/-- A heavier weight multiplies the vector by the scalar of the empty filling of that weight. -/
theorem vec_add (P : ExtendedFilling S φ) (n : ℤ) :
    V.vec ⟨P.toFilling, P.lagrangian, P.isLagrangian, P.weight + n⟩ =
      V.unitValue n • V.vec P := by
  let U := unitExtended S φ n
  let Q : ExtendedFilling S φ := ⟨P.toFilling, P.lagrangian, P.isLagrangian, P.weight + n⟩
  have hU : IsEmpty U.surface.toXManifold.M := inferInstance
  have hW : IsEmpty U.toFilling.bare.W := inferInstanceAs (IsEmpty (unitFilling S φ).bare.W)
  have hc : IsEmpty (Fin U.toFilling.graph.coupons) :=
    ⟨fun c => hW.elim (U.toFilling.graph.coupon c 0)⟩
  let D₁ : P.surface.DisjointUnion U.surface Q.surface :=
    { toDisjointUnion := unionEmptyRight P.toFilling.surface U.toFilling.surface hU
      lagrangian_eq := by
        have : Subsingleton (singularCohomologyB ℝ U.surface.toXManifold.M ℝ 1) :=
          subsingleton_singularCohomology_of_subsingleton ℝ U.surface.toXManifold.M ℝ one_ne_zero
        refine le_antisymm (le_inf ?_ ?_) ?_
        · intro c hc
          show singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _) c ∈ P.lagrangian
          rw [singularCohomologyB.map_id]
          exact hc
        · intro c _
          exact (congrArg (· ∈ U.surface.lagrangian) (Subsingleton.elim _ 0)).mpr (zero_mem _)
        · intro c hc
          have h : singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _) c ∈ P.lagrangian := hc.1
          rwa [singularCohomologyB.map_id] at h }
  let D₀ := cobordismUnionEmptyRight P.toFilling.bare U.toFilling.bare hW
  let F' : U.toFilling.GraphImage Q.toFilling D₀.j :=
    { index := fun c => hc.elim c
      index_injective := fun c => hc.elim c
      size_eq := fun c => hc.elim c
      perm_eq := fun a => (hc.false a.1).elim
      coupon_eq := fun c => hc.elim c
      arc_eq := fun a => (hc.false a.1).elim
      map_eq := fun w => hW.elim w
      arcTrack_eq := fun a => (hc.false a.1).elim
      couponTrack_eq := fun c => hc.elim c
      colour_eq := fun a => (hc.false a.1).elim
      hom_eq := fun c => hc.elim c }
  have hD := V.union P U Q D₀ D₁ (selfImage P.toFilling) F' (fun _ => rfl) (fun m => hU.elim m) (by
    show IsCompl (range id) (range F'.index)
    rw [range_id, range_eq_empty]
    exact isCompl_top_bot) rfl
  let e : P.surface.Iso Q.surface := isoRefl P.surface
  have hu := LinearMap.congr_fun (E.tensorIso_unit_right D₁ hU e fun _ => rfl) (V.vec Q)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hD,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul] at hu
  have he : (E.act e).symm (V.vec Q) = V.vec Q :=
    (act_symm_apply E (isoRefl P.surface) (V.vec Q)).symm.trans
      (act_eq_refl E _ (fun _ => rfl) (V.vec Q))
  exact (hu.trans he).symm

/-- The sphere shows that all scalars of empty fillings are one. -/
theorem unitValue_eq_one [MonoidalPreadditive C] [MonoidalLinear k C] (hD : D ≠ 0)
    (hS : S.grading.IsGFusion k) (n : ℤ) : V.unitValue n = 1 := by
  obtain ⟨N₀, R₀, hR₀⟩ := hS.exists_representativeSet
  have hR := fun a => hR₀.isRepresentativeSimples a
  have : IsEmpty (toClosedSurface (emptyFilling S φ).surface).carrier :=
    inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  let P : ExtendedFilling S φ :=
    ⟨emptyFilling S φ, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, 0⟩
  have hc : ConnectedSpace P.toFilling.bare.W := connectedSpace_sphereCobordism x
  have hP : IsEmpty P.surface.toXManifold.M :=
    inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  have hval : (emptyPresentation S φ).value D N₀ R₀ (fun a => (hR a).mem) = D⁻¹ := by
    unfold SurgeryPresentation.value couponBraidTrace
    simp only [emptyPresentation]
    rw [show (-((0 : ℕ) : ℤ) - 1) = -1 by norm_num, zpow_neg_one]
    refine (congrArg (D⁻¹ * ·) ?_).trans (mul_one _)
    refine (@Fintype.sum_subsingleton _ _ _ _
      ⟨fun _ _ => funext fun c => c.elim0⟩ _ (fun c => c.elim0)).trans ?_
    refine (congrArg₂ (· * ·) Finset.prod_empty rfl).trans ((one_mul _).trans ?_)
    change PivotalCategoryB.scalarTrace k (𝟙 (𝟙_ C) ≫ eqToHom rfl ≫ 𝟙 (𝟙_ C)) = 1
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
    exact PivotalCategoryB.scalarDim_unit k hS.unit_end
  have h₁ := V.closed P hP hc (emptyPresentation S φ) N₀ R₀ hR
  have h₂ := V.closed ⟨P.toFilling, P.lagrangian, P.isLagrangian, P.weight + n⟩ hP hc
    (emptyPresentation S φ) N₀ R₀ hR
  have h := h₂.symm.trans ((congrArg (E.unitIso P.surface hP) (V.vec_add P n)).trans
    ((map_smul _ _ _).trans (congrArg (V.unitValue n • ·) h₁)))
  rw [hval, smul_eq_mul] at h
  exact mul_right_cancel₀ (inv_ne_zero hD) (h.symm.trans (one_mul D⁻¹).symm)

/-- **Without anomaly the weight is not seen.** -/
theorem eq_of_weight [MonoidalPreadditive C] [MonoidalLinear k C] (hD : D ≠ 0)
    (hS : S.grading.IsGFusion k) (P : Filling S φ)
    (L : Submodule ℝ (singularCohomologyB ℝ P.surface.M ℝ 1))
    (hL : (toClosedSurface P.surface).IsLagrangianB L) (m n : ℤ) :
    V.vec ⟨P, L, hL, m⟩ = V.vec ⟨P, L, hL, n⟩ := by
  have h := V.vec_add ⟨P, L, hL, n⟩ (m - n)
  rw [V.unitValue_eq_one hD hS, one_smul] at h
  have hj : ∀ j, j = m →
      (V.vec ⟨P, L, hL, j⟩ : E.space ⟨P.surface, L, hL⟩) = V.vec ⟨P, L, hL, m⟩ := by
    rintro _ rfl
    rfl
  exact (hj _ (add_sub_cancel n m)).symm.trans h

end PlainVectors

end ShortProofs.SurgeryHQFT

end
