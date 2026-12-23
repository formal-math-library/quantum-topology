/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# The closed values of a surgery HQFT with gluing anomaly

The vector of the empty filling of weight zero is one.  Hence the value of a surgery theory with
gluing anomaly on a closed connected weighted manifold is the surgery formula of any presentation
of the manifold with the empty graph.

## Main results

* `ShortProofs.SurgeryHQFT.unitIso_vector_eq_one`: the vector of the empty filling.
* `ShortProofs.SurgeryHQFT.value_eq_presentation`: closed values from presentations.
-/

open Set Topology CategoryTheory TensorCat DefectTQFT HQFT AlgebraicTopology
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {E : ExtendedHQFT X x k}

/-- An empty filling of weight zero has the value `1` under vectors that span and respect disjoint
unions. -/
theorem unitIso_vector_eq_one {v : ∀ P : ExtendedFilling S φ, E.space P.surface}
    (hspan : ∀ M : ExtendedXSurface X x, Submodule.span k
      {y | ∃ (P : ExtendedFilling S φ) (e : P.surface.Iso M), y = E.act e (v P)} = ⊤)
    (hunion : ∀ (P P' Q : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P.toFilling.bare P'.toFilling.bare Q.toFilling.bare)
      (D₁ : P.surface.DisjointUnion P'.surface Q.surface)
      (F : P.toFilling.GraphImage Q.toFilling D₀.i)
      (F' : P'.toFilling.GraphImage Q.toFilling D₀.j),
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) →
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      Q.weight = P.weight + P'.weight → E.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M)
    (hW : IsEmpty P.toFilling.bare.W) (hn : P.weight = 0) :
    E.unitIso P.surface h (v P) = 1 := by
  have hc : IsEmpty (Fin P.toFilling.graph.coupons) :=
    ⟨fun c => hW.elim (P.toFilling.graph.coupon c 0)⟩
  have key : ∀ Q : ExtendedFilling S φ, E.unitIso P.surface h (v P) • v Q = v Q := by
    intro Q
    have : Subsingleton (singularCohomologyB ℝ P.surface.toXManifold.M ℝ 1) :=
      have : IsEmpty P.surface.toXManifold.M := h
      subsingleton_singularCohomology_of_subsingleton ℝ P.surface.toXManifold.M ℝ one_ne_zero
    let D₁ : Q.surface.DisjointUnion P.surface Q.surface :=
      { toDisjointUnion := unionEmptyRight Q.toFilling.surface P.toFilling.surface h
        lagrangian_eq := by
          rw [Subsingleton.elim P.surface.lagrangian ⊤, Submodule.comap_top, inf_top_eq]
          exact ((congrArg (Submodule.comap · _)
            (singularCohomologyB.map_id ℝ ℝ 1 (X := Q.surface.toXManifold.M))).trans
              (Submodule.comap_id _)).symm }
    let F : Q.toFilling.GraphImage Q.toFilling id :=
      { index := id
        index_injective := Function.injective_id
        size_eq := fun _ => rfl
        perm_eq := fun _ => rfl
        coupon_eq := fun _ _ _ => rfl
        arc_eq := fun _ _ _ => rfl
        map_eq := fun _ _ _ => rfl
        arcTrack_eq := fun _ _ => rfl
        couponTrack_eq := fun _ _ => rfl
        colour_eq := fun _ => rfl
        hom_eq := fun _ => ⟨rfl, rfl, by simp⟩ }
    let F' : P.toFilling.GraphImage Q.toFilling
        (cobordismUnionEmptyRight Q.toFilling.bare P.toFilling.bare hW).j :=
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
    have hD := hunion Q P Q (cobordismUnionEmptyRight Q.toFilling.bare P.toFilling.bare hW) D₁ F F'
      (fun _ => rfl) (fun m => h.elim m) (by
        show IsCompl (range id) (range F'.index)
        rw [range_id, range_eq_empty]
        exact isCompl_top_bot) (by rw [hn, add_zero])
    have hu := LinearMap.congr_fun (E.tensorIso_unit_right D₁ h (isoRefl Q.surface) fun _ => rfl)
      (v Q)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hD,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul] at hu
    rw [hu, ← act_symm_apply, act_eq_refl E _ fun _ => rfl]
  have hle : (⊤ : Submodule k (E.space P.surface)) ≤ LinearMap.eqLocus
      (E.unitIso P.surface h (v P) • LinearMap.id) LinearMap.id := by
    rw [← hspan P.surface, Submodule.span_le]
    rintro _ ⟨Q, e, rfl⟩
    show E.unitIso P.surface h (v P) • E.act e (v Q) = E.act e (v Q)
    rw [← map_smul, key]
  have h' : E.unitIso P.surface h (v P) • (E.unitIso P.surface h).symm 1 =
      (E.unitIso P.surface h).symm 1 := hle Submodule.mem_top
  simpa using congrArg (E.unitIso P.surface h) h'

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k}

/-- **Closed values.**  On a closed connected weighted manifold with a map a surgery theory with
gluing anomaly has the value that the surgery formula gives for any presentation of the manifold
with the empty graph. -/
theorem value_eq_presentation (hE : IsSurgeryExtendedHQFT S D φ E) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (hc : ConnectedSpace W.toXCobordism.W)
    (Q : SurgeryPresentation (ofCobordism S φ W.toXCobordism h₀)) (N : G → ℕ)
    (R : ∀ a, Fin (N a) → C) (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a)) :
    E.value W h₀ h₁ = (D / neutralGaussSum S (R 1) (fun i => (hR 1).mem i) false) ^
        (W.weight - linkSignature Q) * Q.value D N R fun a => (hR a).mem := by
  obtain ⟨-, -, -, v, hspan, hglue, hunion, hclosed⟩ := hE
  have hU : IsEmpty (toClosedSurface (unitFilling S φ).surface).carrier :=
    inferInstanceAs (IsEmpty (unitFilling S φ).surface.M)
  let P₀ : ExtendedFilling S φ := ⟨unitFilling S φ, ⊥,
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, 0⟩
  have hP₀ : IsEmpty P₀.surface.toXManifold.M := hU
  let P : ExtendedFilling S φ :=
    ⟨ofCobordism S φ W.toXCobordism h₀, W.lagrangian₁, W.isLagrangian₁, W.weight⟩
  have hPW : IsEmpty P₀.bare.toXCobordism.W := inferInstanceAs (IsEmpty (unitFilling S φ).bare.W)
  have : IsEmpty W.toXCobordism.xBase₀.M := h₀
  have : IsEmpty W.forgetTarget.toXCobordism.xBase₀.M := h₀
  have hb₀ : IsEmpty P₀.bare.toXCobordism.xBase₀.M := P₀.toFilling.isEmpty₀
  have hb₁ : IsEmpty P₀.bare.toXCobordism.xBase₁.M := hP₀
  have : IsEmpty P₀.bare.toXCobordism.base₀.M := hb₀
  have : IsEmpty P₀.bare.toXCobordism.base₁.M := hb₁
  have hs₀ : Subsingleton (singularCohomologyB ℝ P₀.surface.toXManifold.M ℝ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℝ P₀.surface.toXManifold.M ℝ one_ne_zero
  let f : P₀.surface.Iso W.base₀ :=
    ⟨emptyHomeo _ _ hP₀ h₀, Subsingleton.elim _ _⟩
  let g : XCobordism.Gluing P₀.bare.toXCobordism W.forgetTarget.toXCobordism P.bare.toXCobordism
      (P₀.attachIso W f).toXHomeomorph :=
    { j₀ := fun e => isEmptyElim e
      j₁ := id
      isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
          rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
          exact isClosed_empty
      isClosedEmbedding₁ := Topology.IsClosedEmbedding.id
      contMDiff₀ := fun e => isEmptyElim e
      contMDiff₁ := contMDiff_id
      isPreserving₀ := fun e => isEmptyElim e
      isPreserving₁ := ManifoldOrientation.isPreserving_id _
      glue := fun m => isEmptyElim m
      range_inter := by rw [Set.range_eq_empty, Set.empty_inter, Set.range_eq_empty]
      range_union := Set.eq_univ_of_forall fun y => Or.inr ⟨y, rfl⟩
      base₀ := emptyHomeo _ _ hb₀ h₀
      base₁ := XManifold.XHomeomorph.refl _
      incl₀_comp := fun m => isEmptyElim m
      incl₁_comp := fun _ => rfl
      charMap₀ := fun e => isEmptyElim e
      charMap₁ := fun _ => rfl }
  let e : W.base₁.Iso P.surface := isoRefl W.base₁
  let F : P₀.toFilling.GraphImage P.toFilling g.j₀ :=
    { index := fun c => c.elim0
      index_injective := fun c => c.elim0
      size_eq := fun c => c.elim0
      perm_eq := fun a => a.1.elim0
      coupon_eq := fun c => c.elim0
      arc_eq := fun a => a.1.elim0
      map_eq := fun w => isEmptyElim w
      arcTrack_eq := fun a => a.1.elim0
      couponTrack_eq := fun c => c.elim0
      colour_eq := fun a => a.1.elim0
      hom_eq := fun c => c.elim0 }
  have hgl : WeightedXCobordism.IsGluing P₀.bare W.forgetTarget P.bare (P₀.attachIso W f) g := by
    have hs : Subsingleton (singularCohomologyB ℝ
        (toClosedSurface P₀.bare.toXCobordism.xBase₁).carrier ℝ 1) := hs₀
    obtain ⟨β, hβ, -⟩ := P₀.bare.isLagrangian₁
    refine ⟨Submodule.map_bot _, ?_, β, hβ, ?_⟩
    · exact (congrArg (Submodule.map · _)
        (singularCohomologyB.map_id ℝ ℝ 1 (X := W.toXCobordism.xBase₁.M))).trans
          (Submodule.map_id _)
    · show W.weight = 0 + W.weight - _
      rw [zero_add, eq_comm, sub_eq_self]
      exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β
        (fun a _ b _ => by rw [Subsingleton.elim a 0, map_zero]; rfl)
        (fun a _ _ _ _ => by rw [Subsingleton.elim a 0]; exact Submodule.zero_mem _)
  have hv := hglue P₀ W P f g e F (fun _ => rfl)
    ⟨fun c => c.elim0, fun c => c.elim0⟩ (fun _ _ => rfl) hgl
  have hP : IsEmpty P.surface.toXManifold.M := h₁
  have hone := unitIso_vector_eq_one hspan hunion P₀ hP₀ hPW rfl
  have h0' : E.act f (v P₀) = (E.unitIso W.base₀ h₀).symm 1 := by
    rw [← hone, LinearEquiv.eq_symm_apply]
    exact unitIso_act E f hP₀ h₀ _
  have hval := hclosed P hP hc Q N R hR
  rw [hv, h0', unitIso_act E e h₁ hP] at hval
  exact hval

end ShortProofs.SurgeryHQFT

end
