/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.ClosedValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.SystemValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Absorption
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Neutral

/-!
# Values of fillings from the traces of a surgery formula

When the graph of a glued system of a closed cobordism has as invariant the surgery formula of a
labelled closed braid, with traces that are coloured traces at fixed objects of the degrees of the
components next to the colours, and the classes of edges count the dimensions of these objects,
the filling has the value of the presentation: absorption cancels the objects.

## Main results

* `DefectTQFT.SurgeryHQFT.colouredBraidTrace_congr`: isomorphic colours have equal traces.
* `DefectTQFT.SurgeryHQFT.markUnit_eq_xSurgeryValue`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **Isomorphic colours have equal coloured traces.** -/
theorem colouredBraidTrace_congr [MonoidalPreadditive C] [MonoidalLinear k C]
    (S : BraidedGCrossed k G C) {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
    (ht : wordRow d w (slotRow w t) = slotRow w t) {V V' : ReshetikhinTuraev.Component w → C}
    (hV : ∀ c, S.grading.component (d c) (V c)) (hV' : ∀ c, S.grading.component (d c) (V' c))
    (e : ∀ c, V c ≅ V' c) :
    colouredBraidTrace S w t d V hV ht = colouredBraidTrace S w t d V' hV' ht := by
  let f := rowMap S (slotRow w t) (slots fun (_ : Fin n) c => (e c).hom)
  let g := rowMap S (slotRow w t) (slots fun (_ : Fin n) c => (e c).inv)
  have hfg : f ≫ g = 𝟙 _ := by
    rw [rowMap_comp, ← rowMap_id]
    exact rowMap_slotRow_congr S fun a => by simp [slots, a.isLt]
  have hgf : g ≫ f = 𝟙 _ := by
    rw [rowMap_comp, ← rowMap_id]
    exact rowMap_slotRow_congr S fun a => by simp [slots, a.isLt]
  show PivotalCategoryB.scalarTrace k (closingHom S ht hV) =
    PivotalCategoryB.scalarTrace k (closingHom S ht hV')
  have h : closingHom S ht hV ≫ f = f ≫ closingHom S ht hV' :=
    closingHom_rowMap S ht hV hV' fun _ c => (e c).hom
  calc PivotalCategoryB.scalarTrace k (closingHom S ht hV)
      = PivotalCategoryB.scalarTrace k (f ≫ closingHom S ht hV' ≫ g) := by
        rw [← Category.assoc, ← h, Category.assoc, hfg, Category.comp_id]
    _ = _ := by
        rw [PivotalCategoryB.scalarTrace_comp_comm, Category.assoc, hgf, Category.comp_id]

/-- The product over the classes of edges of nonzero values is not zero. -/
theorem PathDegree.classProduct_ne_zero {W : Type} [TopologicalSpace W] {B : Set W}
    (ρ : PathDegree W G) (T : TetraSystem W B) {f : G → k} (hf : ∀ a, f a ≠ 0) :
    ρ.classProduct T f ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun p _ => by
    unfold PathDegree.centreValue
    split
    · exact hf _
    · exact one_ne_zero

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)

/-- **The value of a filling from the surgery formula of a system.** -/
theorem markUnit_eq_xSurgeryValue (S : BraidedGCrossed k G C) (hS : S.IsGModular) (D : k)
    (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (Z : RTTheory k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality) D)
      [Fintype (TensorCat.SimpleClass (S.grading.component 1).FullSubcategory)]
      (c : ∀ g, (S.grading.component g).FullSubcategory) (_ : ∀ g, colourDim (k := k) c g ≠ 0)
      (_ : ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasPillowBall k c
        (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ g hg)
      (_ : ∀ P ∈ [({0, 1} : Finset (Fin 5)), {1, 4}, {3, 4}],
        ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg, HasMoveBall k c
          (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS) σ P g hg)
      (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
      (h₁ : IsEmpty W.toXCobordism.xBase₁.M) [ConnectedSpace W.toXCobordism.W]
      (a : Mark x W.base₀.toXManifold) (b : Mark x W.base₁.toXManifold)
      (F : Filling W.toXCobordism a b)
      (v : Z.obj (markSurface φ c W.base₀ a) →ₗ[k] Z.obj (markSurface φ c W.base₁ b)),
      IsFillingValue φ c (NeutralBraiding.ofCrossed S) (fun h => h) Z.map F v →
    ∀ (δ : ∀ z, Path x z) (l : W.toXCobordism.W → G) (g : C(W.toXCobordism.W, X)),
      W.toXCobordism.charMap.Homotopic g →
    ∀ (T : TetraSystem (cobordismBordism W.toXCobordism).carrier
        ((𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier)),
      T.IsOriented (cobordismBordism W.toXCobordism).orientation → T.IsGlued →
      IsValueData (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b)
        (cobordismBordism W.toXCobordism)
        ((((mapDegree φ δ g).gauge l).labelling T).data c (NeutralBraiding.ofCrossed S) fun h => h) →
    ∀ (Γ : CobordismGraph (S := markSurface φ c W.base₀ a) (S' := markSurface φ c W.base₁ b)
        (cobordismBordism W.toXCobordism)),
      TetraSystem.DualData.IsGraphMap Z.map
        ((((mapDegree φ δ g).gauge l).labelling T).data c (NeutralBraiding.ofCrossed S) fun h => h)
        W.weight (Z.map (⟨cobordismBordism W.toXCobordism, Γ, W.weight⟩ :
          DecoratedCobordism (markSurface φ c W.base₀ a) (markSurface φ c W.base₁ b))) →
    ∀ (T' : RibbonGraphB.InManifold (S.grading.component 1).FullSubcategory
        W.toXCobordism.orientation.toOrientation), T'.figure = Γ.figure →
    ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
      (d : ReshetikhinTuraev.Component w → G) (ht : wordRow d w (slotRow w t) = slotRow w t)
      (m : ℕ) (ec : Fin m ≃ ReshetikhinTuraev.Component w)
      (tr : (Fin m → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory) → k),
      ReshetikhinTuraev.IsGraphInvariant k (pivotalTwist (S.grading.component 1).FullSubcategory
          pivotalIso pivotalIso_naturality) D T' 0
        (ReshetikhinTuraev.surgeryFactor k (pivotalTwist (S.grading.component 1).FullSubcategory
            pivotalIso pivotalIso_naturality) D
            (ReshetikhinTuraev.braidClosureValue.signature w) m *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k (pivotalTwist
            (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)
              (col j).out) * tr col) →
    ∀ (y : ReshetikhinTuraev.Component w → C) (hy : ∀ i, S.grading.component (d i) (y i)) (K : k),
      ((mapDegree φ δ g).gauge l).classProduct T (colourDim (k := k) c) =
        K * ∏ i, PivotalCategoryB.scalarDim k (y i) →
      (∀ col, tr col = K * colouredBraidTrace S w t d
        (fun i => (col (ec.symm i)).out.obj ⊗ y i)
        (fun i => by simpa using S.grading.tensor_mem (col (ec.symm i)).out.property (hy i)) ht) →
    ∀ (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
      (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)),
      markUnit φ c Z.isGraphTQFT.1 (M := W.base₁) h₁ b
          (v ((markUnit φ c Z.isGraphTQFT.1 (M := W.base₀) h₀ a).symm 1)) =
        (D / neutralGaussSum S (R 1) (hR 1).mem false) ^ W.weight *
          xSurgeryValue k S D N R (fun a => (hR a).mem) w t d ht := by
  classical
  let P := S.grading.component 1
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := P.pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro Z _ c hdim hpillow hball W h₀ h₁ _ a b F v hv δ l g hg T hor hgl hvd Γ hmap T' hT' n w t d
    ht m ec tr hinv y hy K hK htr N R hR
  have : Nonempty W.toXCobordism.W := inferInstance
  have hv' := IsFillingValue.eq_of_isSystemValue φ Z (premodularDim_neutral hS hD) hdim hpillow
    (hball {0, 1} (by simp)) (hball {1, 4} (by simp)) (hball {3, 4} (by simp)) W h₀ h₁ hv δ l hg
    (T := T) ⟨hor, hgl, hvd, _, hmap, rfl⟩
  have hne := PathDegree.classProduct_ne_zero ((mapDegree φ δ g).gauge l) T hdim
  rw [hK] at hne
  obtain ⟨hK0, hy0⟩ := mul_ne_zero_iff.1 hne
  rw [hv', ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    markUnit_map_of_isGraphInvariant φ c Z W h₀ h₁ a b Γ W.weight T' hT' hinv]
  erw [hK]
  -- the sum of the traces
  obtain ⟨-, e, he⟩ := exists_equiv_simpleClass_neutral S (hR 1)
  have := hS.2.1
  have : IsSpherical P.FullSubcategory :=
    P.isSpherical_fullSubcategory fun _ h => S.grading.rightDual_mem h
  have hdimI : ∀ i, TensorCat.ribbonScalarDim k (pivotalTwist P.FullSubcategory pivotalIso
      pivotalIso_naturality) (e i).out = PivotalCategoryB.scalarDim k (R 1 i) := fun i => by
    rw [← ribbonScalarDim_eq_of_iso k _ (he i).some, ribbonScalarDim_pivotalTwist]
    exact endScalar_hom hS.1.unit_end _
  have hsum : ∑ col, (∏ j, TensorCat.ribbonScalarDim k (pivotalTwist P.FullSubcategory pivotalIso
      pivotalIso_naturality) (col j).out) * tr col =
      K * ((∏ i, PivotalCategoryB.scalarDim k (y i)) *
        ∑ l : ∀ i, Fin (N (d i)), (∏ i, PivotalCategoryB.scalarDim k (R (d i) (l i))) *
          colouredBraidTrace S w t d (fun i => R (d i) (l i)) (fun i => (hR _).mem (l i)) ht) := by
    rw [← sum_colouredBraidTrace_tensor S ht hS (hR 1) hR hy, Finset.mul_sum]
    let E : (ReshetikhinTuraev.Component w → Fin (N 1)) ≃
        (Fin m → TensorCat.SimpleClass P.FullSubcategory) :=
      (Equiv.arrowCongr ec.symm e)
    refine (Fintype.sum_equiv E _ _ fun col => ?_).symm
    rw [htr, ← mul_assoc, mul_comm K, mul_assoc]
    congr 1
    · rw [← ec.prod_comp]
      refine Finset.prod_congr rfl fun j _ => ?_
      show _ = TensorCat.ribbonScalarDim k _ (e (col (ec.symm.symm j))).out
      rw [hdimI]
      rfl
    · refine congrArg (K * ·) (colouredBraidTrace_congr S ht _ _ fun i => ?_)
      refine whiskerRightIso ((P.ι.mapIso ((he (col i)).some)).trans (eqToIso ?_)) (y i)
      simp [E]
  rw [hsum, ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.surgeryFactor,
    gaussSum_neutral hS (hR 1), xSurgeryValue, Fintype.card_congr ec.symm, Fintype.card_fin]
  field_simp

end DefectTQFT.SurgeryHQFT

end
