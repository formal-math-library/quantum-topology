/-
A tensor product of 2-cells of signature weight zero has signature weight zero.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumSignature

/-!
# Weight zero and the tensor product

A part of a disjoint union of bounding 4-manifolds is the union of its traces in the two
summands, so the signature of each part is zero when this holds in the summands.

## Main results

* `BordismB.Bounding.hasZeroSignature_of_isDisjointUnion`.
* `BordismPresentation.Signature.hasZeroSignature_tensor`.
-/

open scoped Manifold ContDiff CategoryTheory.Prod
open Set Function Module TopologicalSpace CategoryTheory Bicategory BordismB

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P P' Q : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {o : Manifold.Orientation I P} {o' : Manifold.Orientation I P'} {q : Manifold.Orientation I Q}
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q}
  {i : W.carrier → Z.carrier} {i' : Y.carrier → Z.carrier}

/-- A disjoint union of bounding manifolds all whose parts have signature zero is one too. -/
theorem hasZeroSignature_of_isDisjointUnion
    (h : IsDisjointUnion ((𝓡∂ 1).prod I) W.orientation Y.orientation Z.orientation i i')
    (hW : W.HasZeroSignature) (hY : Y.HasZeroSignature) : Z.HasZeroSignature := by
  intro U hU
  obtain ⟨⟨hi, hi'⟩, hc, ⟨hd, ho⟩, hd', ho'⟩ := h
  let U₁ : Opens W.carrier := ⟨i ⁻¹' U, U.2.preimage hd.contMDiff.continuous⟩
  let U₂ : Opens Y.carrier := ⟨i' ⁻¹' U, U.2.preimage hd'.contMDiff.continuous⟩
  have hU₁ : IsClosed (U₁ : Set W.carrier) := hU.preimage hd.contMDiff.continuous
  have hU₂ : IsClosed (U₂ : Set Y.carrier) := hU.preimage hd'.contMDiff.continuous
  simpa using Z.isSignature_add (U := ⟨i '' U₁, hd.isOpenMap _ U₁.2⟩)
    (V := ⟨i' '' U₂, hd'.isOpenMap _ U₂.2⟩) (hU₁.isCompact.image hd.contMDiff.continuous).isClosed
    (hU₂.isCompact.image hd'.contMDiff.continuous).isClosed
    (hc.disjoint.mono (image_subset_range _ _) (image_subset_range _ _))
    (T := U) (Set.ext fun z => ⟨fun hz => by
      rcases hc.sup_eq_top.ge (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      exacts [Or.inl ⟨w, hz, rfl⟩, Or.inr ⟨w, hz, rfl⟩], by
      rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact hw⟩)
    (isSignature_image i hi hd ho hU₁ rfl (hW U₁ hU₁))
    (isSignature_image i' hi' hd' ho' hU₂ rfl (hY U₂ hU₂))

end BordismB.Bounding

namespace BordismPresentation.Signature

open BordismB.CSig Bordism

/-- A tensor product of 2-cells of weight zero has weight zero. -/
theorem hasZeroSignature_tensor {B : ComponentwiseSignatureBordismBicategory}
    {a a' b b' : B.toSymMonBicat.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'} {η : f ⟶ f'}
    {θ : g ⟶ g'} (hη : (B.hom₂ η).HasZeroSignature) (hθ : (B.hom₂ θ).HasZeroSignature) :
    (B.hom₂ (B.toSymMonBicat.monoidal.tensor.map₂
      (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g')))).HasZeroSignature := by
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hu⟩ := B.isTensorUnion.2 η θ
  have hxz := (TwoClass.hasZeroSignature_mk_iff x).1 (hx.symm ▸ hη)
  have hyz := (TwoClass.hasZeroSignature_mk_iff y).1 (hy.symm ▸ hθ)
  exact ⟨z, hz, Bounding.hasZeroSignature_of_isDisjointUnion hu.2.2.2.2.2.2.2.1 hxz hyz⟩

end BordismPresentation.Signature
