/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement.Glued
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings

/-!
# Refinements of closed fillings split

An open and closed part of a closed filling with a refinement has the part of the refinement as a
refinement, and so has its complement.

## Main results

* `ShortProofs.SurgeryHQFT.mem_range_index_of_mem`: a graph point in a part lies on a coupon or
  arc of that part.
* `ShortProofs.SurgeryHQFT.exists_refinement_restrict`: the restricted refinement.
* `ShortProofs.SurgeryHQFT.exists_refinement_split`: the decomposition.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.HQFTUnique AlgebraicTopology
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A point of the graph in an open and closed part is carried from a point of the graph of any
filling whose coupons are those with middle in the part. -/
theorem mem_range_index_of_mem {Q R : Filling S φ} {j : Q.bare.W → R.bare.W}
    (F : Q.GraphImage R j) {V : Set R.bare.W} (hV : IsClopen V)
    (hrange : range F.index = {c | couponPoint R c ∈ V}) {y : R.bare.W}
    (hy : y ∈ R.graph.support) (hyV : y ∈ V) : y ∈ j '' Q.graph.support := by
  have hbox : _root_.IsPreconnected box :=
    isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)
  have hside : ∀ e : ℝ × ℝ × ℝ → R.bare.W, IsBoxEmbedding R.bare.toCobordism e →
      ∀ p ∈ box, ∀ q ∈ box, e p ∈ V → e q ∈ V := by
    rintro e ⟨U, -, hU, hsm, -⟩ p hp q hq h
    exact (hbox.image e (hsm.continuousOn.mono hU)).subset_isClopen hV
      ⟨e p, mem_image_of_mem e hp, h⟩ (mem_image_of_mem e hq)
  have hmid : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  rcases hy with hy | hy <;> simp only [mem_iUnion, mem_image] at hy <;>
    obtain ⟨c, ⟨s, t, z⟩, hp, rfl⟩ := hy
  · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
    have hq : (s, t, (0 : ℝ)) ∈ box := ⟨hs, ht, by norm_num⟩
    obtain ⟨d, rfl⟩ := hrange.ge (hside _ (R.graph.isBoxEmbedding_coupon c) _ hq _ hmid hyV)
    exact ⟨Q.graph.coupon d (s, t, 0), Or.inl (mem_iUnion.2 ⟨d, _, ⟨hs, ht, rfl⟩, rfl⟩),
      (F.coupon_eq d _ hq).symm⟩
  · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    obtain ⟨δ, hδ, H⟩ := R.graph.arc_start c
    have e := H (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
    rw [add_zero, mul_zero] at e
    have hstart : R.graph.arc c (1 / 2, 1, 0) ∈ V :=
      hside _ (R.graph.isBoxEmbedding_arc c) _ hq _
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ hyV
    have hport : ((portPlace (R.graph.size c.1) c.2 (1 / 2) : ℝ), (0 : ℝ), (0 : ℝ)) ∈ box :=
      ⟨R.graph.portPlace_mem c, by norm_num, by norm_num⟩
    obtain ⟨d, hd⟩ := hrange.ge
      (hside _ (R.graph.isBoxEmbedding_coupon c.1) _ hport _ hmid (e ▸ hstart))
    obtain ⟨b, rfl⟩ := FurtherProofs.HQFTComparison.exists_arcImage F c ⟨d, hd⟩
    exact ⟨Q.graph.arc b (1 / 2, t, 0),
      Or.inr (mem_iUnion.2 ⟨b, _, ⟨mem_singleton _, ht, mem_singleton _⟩, rfl⟩),
      (F.arc_eq b _ hq).symm⟩

/-- **The part of a refinement of a closed filling in an open and closed part refines the part of
the filling**: the two parts are fillings by the same manifold. -/
theorem exists_refinement_restrict (Z : Filling S φ) (h₁ : IsEmpty Z.bare.base₁.M)
    (V : TopologicalSpace.Opens Z.bare.W)
    (hV : IsClosed (V : Set Z.bare.W)) :
    ∃ (Γ₀ : RibbonGraph (restrictClosed Z.bare Z.isEmpty₀ h₁ V hV).toCobordism)
      (map₀ : C(↥Γ₀.supportᶜ, X))
      (hmap₀ : ∀ p ∈ (restrictClosed Z.bare Z.isEmpty₀ h₁ V hV).base₁.basepoints,
        ∀ h : (restrictClosed Z.bare Z.isEmpty₀ h₁ V hV).incl₁ p ∈ Γ₀.supportᶜ,
          map₀ ⟨(restrictClosed Z.bare Z.isEmpty₀ h₁ V hV).incl₁ p, h⟩ = x)
      (u₀ : Colouring S φ Γ₀ map₀)
      (F : Filling.GraphImage
        ⟨restrictClosed Z.bare Z.isEmpty₀ h₁ V hV, Z.isEmpty₀, Γ₀, map₀, hmap₀, u₀⟩ Z
        (Subtype.val : ↥V → Z.bare.W)),
      range F.index = {c | couponPoint Z c ∈ V} ∧ ∀ ρ : Refinement Z, ∃ (σ : Refinement
        ⟨restrictClosed Z.bare Z.isEmpty₀ h₁ V hV, Z.isEmpty₀, Γ₀, map₀, hmap₀, u₀⟩)
      (K : σ.toFilling.GraphImage ρ.toFilling (Subtype.val : ↥V → Z.bare.W)),
      range K.index = {c | couponPoint ρ.toFilling c ∈ V} := by
  obtain ⟨Γ₀, map₀, hmap₀, u₀, F₀, hF₀⟩ := exists_filling_restrict Z h₁ V hV
  refine ⟨Γ₀, map₀, hmap₀, u₀, F₀, hF₀, fun ρ => ?_⟩
  obtain ⟨Γ, map, hmap, u, K, hK⟩ := exists_filling_restrict ρ.toFilling h₁ V hV
  obtain ⟨L, hL⟩ := exists_graphImage_comp F₀ ρ.image
    (J := (Subtype.val : ↥V → Z.bare.W)) fun _ => rfl
  have hmid : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hpoint : ∀ c, couponPoint ρ.toFilling (ρ.image.index c) = couponPoint Z c := fun c =>
    ρ.image.coupon_eq c _ hmid
  obtain ⟨H, hH⟩ := exists_graphImage_lift
    (P := ⟨restrictClosed Z.bare Z.isEmpty₀ h₁ V hV, Z.isEmpty₀, Γ₀, map₀, hmap₀, u₀⟩)
    (Q := ⟨restrictClosed Z.bare Z.isEmpty₀ h₁ V hV, Z.isEmpty₀, Γ, map, hmap, u⟩)
    (i := id) L K
    (by
      rw [hL, hK]
      rintro _ ⟨c, rfl⟩
      exact (congrArg (· ∈ V) (hpoint (F₀.index c))).mpr (hF₀.le ⟨c, rfl⟩))
    (fun w hw h => hw (by
      obtain ⟨q, hq, he⟩ := mem_range_index_of_mem K (V := (V : Set Z.bare.W)) ⟨hV, V.2⟩ hK h w.2
      exact Subtype.ext he ▸ hq))
    Subtype.val_injective fun _ => rfl
  let P : Filling S φ :=
    ⟨restrictClosed Z.bare Z.isEmpty₀ h₁ V hV, Z.isEmpty₀, Γ₀, map₀, hmap₀, u₀⟩
  have hout : ∀ c ∉ range H.index, K.index c ∉ range ρ.image.index := by
    rintro c hc ⟨c', hc'⟩
    obtain ⟨d, rfl⟩ := hF₀.ge (show couponPoint Z c' ∈ V by
      rw [← hpoint c', hc']
      exact hK.le ⟨c, rfl⟩)
    exact hc ⟨d, K.index_injective ((hH d).trans ((congrFun hL d).trans hc'))⟩
  let σ : Refinement P :=
    { graph := Γ
      map := map
      map_basepoint := hmap
      colouring := u
      image := H
      degree_eq_one := fun a ha => (FurtherProofs.HQFTComparison.degree_image K a).symm.trans
        (ρ.degree_eq_one _ (hout a.1 ha))
      hom_eq_unit := fun c hc =>
        (isUnitCoupon_image_iff K c).1 (ρ.hom_eq_unit _ (hout c hc)) }
  exact ⟨σ, K, hK⟩

/-- **A refinement of a closed filling splits along an open and closed part.** -/
theorem exists_refinement_split (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M)
    (V : TopologicalSpace.Opens P.toFilling.bare.W)
    (hV : IsClosed (V : Set P.toFilling.bare.W)) (n : ℤ) :
    ∃ (P₁ P₂ : ExtendedFilling S φ)
      (D₀ : XCobordism.DisjointUnion P₁.toFilling.bare P₂.toFilling.bare P.toFilling.bare)
      (D₁ : P₁.surface.DisjointUnion P₂.surface P.surface)
      (F : P₁.toFilling.GraphImage P.toFilling D₀.i)
      (F' : P₂.toFilling.GraphImage P.toFilling D₀.j),
      IsEmpty P₁.surface.toXManifold.M ∧ IsEmpty P₂.surface.toXManifold.M ∧
      (∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m) ∧
      (∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m) ∧
      IsCompl (range F.index) (range F'.index) ∧
      range D₀.i = V ∧ P₁.weight = n ∧ P.weight = P₁.weight + P₂.weight ∧
      ∀ ρ : Refinement P.toFilling, ∃ (σ₁ : Refinement P₁.toFilling) (σ₂ : Refinement P₂.toFilling)
      (D₁' : σ₁.toExtended.surface.DisjointUnion σ₂.toExtended.surface ρ.toExtended.surface)
      (K : σ₁.toFilling.GraphImage ρ.toFilling D₀.i)
      (K' : σ₂.toFilling.GraphImage ρ.toFilling D₀.j),
      (∀ m, D₁'.toDisjointUnion.i m = D₀.base₁.i m) ∧
      (∀ m, D₁'.toDisjointUnion.j m = D₀.base₁.j m) ∧
      IsCompl (range K.index) (range K'.index) := by
  have h₁ : IsEmpty P.toFilling.bare.base₁.M := h
  let V' : TopologicalSpace.Opens P.toFilling.bare.W :=
    ⟨(V : Set P.toFilling.bare.W)ᶜ, hV.isOpen_compl⟩
  have hV' : IsClosed (V' : Set P.toFilling.bare.W) := isClosed_compl_iff.2 V.2
  obtain ⟨Γ₁, map₁, hmap₁, u₁, F₁, hF₁, hσ₁⟩ :=
    exists_refinement_restrict P.toFilling h₁ V hV
  obtain ⟨Γ₂, map₂, hmap₂, u₂, F₂, hF₂, hσ₂⟩ :=
    exists_refinement_restrict P.toFilling h₁ V' hV'
  let Z₁ := restrictClosed P.toFilling.bare P.toFilling.isEmpty₀ h₁ V hV
  let Z₂ := restrictClosed P.toFilling.bare P.toFilling.isEmpty₀ h₁ V' hV'
  let D₀ : XCobordism.DisjointUnion Z₁ Z₂ P.toFilling.bare :=
    { i := Subtype.val
      j := Subtype.val
      isLocalDiffeomorph_i := Manifold.isLocalDiffeomorph_subtype_val V
      isLocalDiffeomorph_j := Manifold.isLocalDiffeomorph_subtype_val V'
      injective_i := Subtype.val_injective
      injective_j := Subtype.val_injective
      isPreserving_i := isPreserving_val P.toFilling.bare P.toFilling.isEmpty₀ h₁ V hV
      isPreserving_j := isPreserving_val P.toFilling.bare P.toFilling.isEmpty₀ h₁ V' hV'
      isCompl_range :=
        (congrArg₂ IsCompl (Subtype.range_coe (s := (V : Set P.toFilling.bare.W)))
          (Subtype.range_coe (s := (V : Set P.toFilling.bare.W)ᶜ))).mpr isCompl_compl
      charMap_i := fun _ => Subsingleton.elim _ _
      charMap_j := fun _ => Subsingleton.elim _ _
      base₀ := emptyUnion P.toFilling.isEmpty₀ P.toFilling.isEmpty₀ P.toFilling.isEmpty₀
      base₁ := emptyUnion h₁ h₁ h₁
      incl₀_i := fun m => P.toFilling.isEmpty₀.elim m
      incl₀_j := fun m => P.toFilling.isEmpty₀.elim m
      incl₁_i := fun m => h₁.elim m
      incl₁_j := fun m => h₁.elim m }
  let Q₁ : Filling S φ := ⟨Z₁, P.toFilling.isEmpty₀, Γ₁, map₁, hmap₁, u₁⟩
  let Q₂ : Filling S φ := ⟨Z₂, P.toFilling.isEmpty₀, Γ₂, map₂, hmap₂, u₂⟩
  have : IsEmpty (toClosedSurface Q₁.surface).carrier := h₁
  have : IsEmpty (toClosedSurface Q₂.surface).carrier := h₁
  have : Subsingleton (singularCohomologyB ℝ P.toFilling.surface.M ℝ 1) := by
    have : IsEmpty P.toFilling.surface.M := h
    have := AlgebraicTopology.isEmpty_singularSimplex (X := P.toFilling.surface.M) 1
    unfold singularCohomologyB
    infer_instance
  have hL : ∀ (L L' : Submodule ℝ (singularCohomologyB ℝ P.toFilling.surface.M ℝ 1)), L = L' :=
    fun L L' => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Submodule ℝ
      (singularCohomologyB ℝ P.toFilling.surface.M ℝ 1)))) L L'
  let P₁ : ExtendedFilling S φ :=
    ⟨Q₁, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, n⟩
  let P₂ : ExtendedFilling S φ :=
    ⟨Q₂, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, P.weight - n⟩
  refine ⟨P₁, P₂, D₀, ⟨emptyUnion h₁ h₁ h₁, hL _ _⟩, F₁, F₂, h₁, h₁, fun m => h₁.elim m,
    fun m => h₁.elim m, hF₁.symm ▸ hF₂.symm ▸ isCompl_compl, Subtype.range_coe, rfl,
    (add_sub_cancel n P.weight).symm, fun ρ => ?_⟩
  obtain ⟨σ₁, K₁, hK₁⟩ := hσ₁ ρ
  obtain ⟨σ₂, K₂, hK₂⟩ := hσ₂ ρ
  exact ⟨σ₁, σ₂, ⟨emptyUnion h₁ h₁ h₁, hL _ _⟩, K₁, K₂, fun m => h₁.elim m, fun m => h₁.elim m,
    hK₁.symm ▸ hK₂.symm ▸ isCompl_compl⟩

end ShortProofs.SurgeryHQFT

end
