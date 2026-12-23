/-
The signatures of parts of disjoint unions of bounding 4-manifolds.
-/
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.BordismPresentation.Signature.Additivity

/-!
# Signatures in disjoint unions of bounding manifolds

A part of one summand has the same signature as its image in a disjoint union of bounding
4-manifolds, and the signature of a part of the disjoint union is the sum of those of its
traces in the two summands.

## Main results

* `BordismB.Bounding.isSignature_image`: parts carried by an oriented open embedding.
* `BordismB.Bounding.isSignature_sum_iff`: parts of a disjoint union.
-/

open Set Function Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.Bounding

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {W : Bounding I P o}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'} {W' : Bounding I P' o'}

/-- An injective orientation-preserving local diffeomorphism of bounding manifolds carries the
signature of a part to the signature of its image. -/
theorem isSignature_image (i : W.carrier → W'.carrier) (hinj : Injective i)
    (hi : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ i)
    (ho : W.orientation.Preserves W'.orientation i) {U : Opens W.carrier}
    (hU : IsClosed (U : Set W.carrier)) {U' : Opens W'.carrier}
    (hU' : (U' : Set W'.carrier) = i '' U) {s : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s) :
    Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s := by
  have hUc' : IsClosed (U' : Set W'.carrier) :=
    hU' ▸ (hU.isCompact.image hi.contMDiff.continuous).isClosed
  have := (W'.restrict U' hUc').compactSpace
  have : CompactSpace U := (W.restrict U hU).compactSpace
  have : LocallyConnectedSpace U' := U'.2.locallyConnectedSpace
  have hmem : ∀ x : U, i x.1 ∈ U' := fun x => hU'.ge ⟨x.1, x.2, rfl⟩
  let g : U → U' := fun x => ⟨i x.1, hmem x⟩
  have hg : Continuous g := (hi.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  have hbij : Bijective g := by
    refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := hU'.le y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let f : U ≃ₜ U' := hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij)
  have hd : ∀ x : U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ f x := fun x => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U' _) ?_ f.continuous.continuousAt
    exact (Manifold.isLocalDiffeomorph_subtype_val U x).comp _ _ (hi x.1)
  refine isSignature_of_homeomorph hs rfl f (fun x => ?_) dense_univ fun x _ _ =>
    ⟨(hd x).mdifferentiableAt (by simp), ?_⟩
  · rw [ModelWithCorners.boundary_open, ModelWithCorners.boundary_open]
    exact Set.ext_iff.1 (IsLocalDiffeomorph.preimage_boundary (by simp) hi) x.1
  · have h1 : (W.orientation.restrictOpens U).PreservesAt W'.orientation (i ∘ Subtype.val) x :=
      Manifold.Orientation.PreservesAt.comp (ho x.1) (W.orientation.restrictOpens_preserves U x)
        ((hi x.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x)
    refine Manifold.Orientation.PreservesAt.of_comp_left
      (W'.orientation.restrictOpens_preserves U' _) ?_
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hd x).mdifferentiableAt (by simp))
    exact h1

/-- **The signature of a part of a disjoint union is the sum of the signatures of its traces in
the two summands.** -/
theorem isSignature_sum_iff (hE : finrank ℝ E = 3) {U : Opens (W.sum W').carrier}
    (hU : IsClosed (U : Set (W.sum W').carrier)) {U₁ : Opens W.carrier} {U₂ : Opens W'.carrier}
    (h₁ : ∀ w, w ∈ U₁ ↔ (Sum.inl w : (W.sum W').carrier) ∈ U)
    (h₂ : ∀ w, w ∈ U₂ ↔ (Sum.inr w : (W.sum W').carrier) ∈ U) (s : ℤ) :
    Manifold.IsSignature 1 ((W.sum W').orientation.restrictOpens U) s ↔
      ∃ s₁ s₂, s = s₁ + s₂ ∧ Manifold.IsSignature 1 (W.orientation.restrictOpens U₁) s₁ ∧
        Manifold.IsSignature 1 (W'.orientation.restrictOpens U₂) s₂ := by
  have hc₁ : IsClosed (U₁ : Set W.carrier) := by
    rw [show (U₁ : Set W.carrier) = Sum.inl ⁻¹' (U : Set (W.sum W').carrier) from Set.ext h₁]
    exact hU.preimage continuous_inl
  have hc₂ : IsClosed (U₂ : Set W'.carrier) := by
    rw [show (U₂ : Set W'.carrier) = Sum.inr ⁻¹' (U : Set (W.sum W').carrier) from Set.ext h₂]
    exact hU.preimage continuous_inr
  have key : ∀ s₁ s₂, Manifold.IsSignature 1 (W.orientation.restrictOpens U₁) s₁ →
      Manifold.IsSignature 1 (W'.orientation.restrictOpens U₂) s₂ →
      Manifold.IsSignature 1 ((W.sum W').orientation.restrictOpens U) (s₁ + s₂) := by
    intro s₁ s₂ hs₁ hs₂
    refine (W.sum W').isSignature_add (U := ⟨Sum.inl '' (U₁ : Set W.carrier), ?_⟩)
      (V := ⟨Sum.inr '' (U₂ : Set W'.carrier), ?_⟩) (isClosedMap_inl _ hc₁) (isClosedMap_inr _ hc₂)
      (disjoint_left.2 fun x hx hx' => ?_) (Set.ext fun x => ?_)
      (isSignature_image (W' := W.sum W') Sum.inl Sum.inl_injective
        (fun w => isLocalDiffeomorphAt_inl w)
        (Manifold.Orientation.preserves_inl _ _) hc₁ rfl hs₁)
      (isSignature_image (W' := W.sum W') Sum.inr Sum.inr_injective
        (fun w => isLocalDiffeomorphAt_inr w)
        (Manifold.Orientation.preserves_inr _ _) hc₂ rfl hs₂)
    · exact isOpenMap_inl _ U₁.2
    · exact isOpenMap_inr _ U₂.2
    · obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, hb⟩ := hx'
      exact Sum.inr_ne_inl hb
    · rcases x with x | x
      · refine ⟨fun h => Or.inl ⟨x, (h₁ x).2 h, rfl⟩, ?_⟩
        rintro (⟨a, ha, hax⟩ | ⟨b, -, hb⟩)
        · exact hax ▸ (h₁ a).1 ha
        · exact absurd hb Sum.inr_ne_inl
      · refine ⟨fun h => Or.inr ⟨x, (h₂ x).2 h, rfl⟩, ?_⟩
        rintro (⟨a, -, ha⟩ | ⟨b, hb, hbx⟩)
        · exact absurd ha Sum.inl_ne_inr
        · exact hbx ▸ (h₂ b).1 hb
  refine ⟨fun h => ?_, fun ⟨s₁, s₂, hs, hs₁, hs₂⟩ => hs ▸ key s₁ s₂ hs₁ hs₂⟩
  obtain ⟨s₁, hs₁⟩ := W.exists_isSignature_restrictOpens hE U₁ hc₁
  obtain ⟨s₂, hs₂⟩ := W'.exists_isSignature_restrictOpens hE U₂ hc₂
  exact ⟨s₁, s₂, (W.sum W').isSignature_restrictOpens_unique U hU h (key s₁ s₂ hs₁ hs₂), hs₁, hs₂⟩

/-- The traces in the two summands of an open and closed part of a disjoint union. -/
theorem exists_sum_parts {U : Opens (W.sum W').carrier}
    (hU : IsClosed (U : Set (W.sum W').carrier)) :
    ∃ (U₁ : Opens W.carrier) (U₂ : Opens W'.carrier),
      (IsClosed (U₁ : Set W.carrier) ∧ IsClosed (U₂ : Set W'.carrier)) ∧
      (∀ w, w ∈ U₁ ↔ (Sum.inl w : (W.sum W').carrier) ∈ U) ∧
      ∀ w, w ∈ U₂ ↔ (Sum.inr w : (W.sum W').carrier) ∈ U := by
  refine ⟨⟨(Sum.inl : W.carrier → W.carrier ⊕ W'.carrier) ⁻¹' (U : Set (W.sum W').carrier),
      U.2.preimage continuous_inl⟩,
    ⟨(Sum.inr : W'.carrier → W.carrier ⊕ W'.carrier) ⁻¹' (U : Set (W.sum W').carrier),
      U.2.preimage continuous_inr⟩,
    ⟨hU.preimage continuous_inl, hU.preimage continuous_inr⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end BordismB.Bounding

end
