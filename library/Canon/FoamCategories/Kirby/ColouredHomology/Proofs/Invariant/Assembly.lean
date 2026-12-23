/-
Regradings at classes, periodicity, and the summands of classes.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Invariant.Weights
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.ParityClasses

/-!
# Regradings at classes and periodicity

The part of the proof of invariance that speaks of one framed link alone, so that the comparison
with the skein module can use it without the handle slides.

## Main definitions and results

* `FoamCat.KirbyColour.formDegree`, `parityDegree`: the regradings of classes and of parities.
* `FoamCat.KirbyColour.HasPeriodicity`: periodicity of the cabled homology modulo `2`.
* `FoamCat.KirbyColour.nonempty_equiv_gradedPiece`: the summands of a class, by coordinates.
-/

open CategoryTheory
open scoped Manifold ContDiff DirectSum Matrix
open Metric AlgebraicTopology

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The regrading at a class of the orientation-free homology of a framed link. -/
abbrev formDegree (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (v : Fin n → ℤ) : ℤ × ℤ :=
  let s := v ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ v) / 2
  (s, -s)

/-- The regrading of the parities of the orientation-free homology. -/
abbrev parityDegree (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (a : Fin n → ZMod 2) : ℤ × ℤ :=
  formDegree L fun i => ((a i).val : ℤ)

/-- The regrading of the parity of a class with entries `0` and `1` is that of the class. -/
theorem parityDegree_natCast
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (a : Fin n → Fin 2) :
    parityDegree L (fun i => ((a i).val : ZMod 2)) = formDegree L (parityClass a) := by
  have h : ∀ i, (((a i).val : ℕ) : ZMod 2).val = (a i).val := fun i =>
    ZMod.val_natCast_of_lt (a i).isLt
  simp only [parityDegree, h]

/-- What periodicity modulo `2` says of an algebra and a framed link: for each tube that frames
the link the cabled homologies at congruent classes agree, each regraded by its linking form. -/
abbrev HasPeriodicity (A : Theory.{0} k 2)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∀ T : Knot.Tube L.toLink, L.IsFramedBy T → ∀ α β : Fin n → ℤ, (∀ i, (2 : ℤ) ∣ α i - β i) →
    ∀ p : ℤ × ℤ, Nonempty (↥(CabledHomology.gradedPiece A T α (p - formDegree L α)) ≃ₗ[k]
      ↥(CabledHomology.gradedPiece A T β (p - formDegree L β)))

omit [CharZero k] in
/-- The summands of a class in all bidegrees are isomorphic to those of the cabled homology at
its coordinates. -/
theorem nonempty_equiv_gradedPiece {A : Theory.{0} k 2}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin n → ℂ × ℂ → W}
    (h : HasTwoHandleEquiv A T o g η)
    {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ)}
    (hκ : IsHandleCoordinates o g η T κ) (α : Fin n → ℤ) (p : ℤ × ℤ) :
    Nonempty (↥(CabledHomology.gradedPiece A T α p) ≃ₗ[k]
      ↥(SkeinModule.classPiece o A (κ.symm α) ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p)) := by
  obtain ⟨κ', hκ', Ψ, -, hg⟩ := h
  obtain rfl := hκ.unique hκ'
  exact ⟨(Submodule.equivMapOfInjective (Ψ.toLinearMap.comp
      (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α))
    (Ψ.injective.comp (DirectSum.of_injective _)) _).trans (LinearEquiv.ofEq _ _ (hg _ _))⟩

end FoamCat.KirbyColour

end
