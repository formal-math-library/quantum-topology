/-
The two-handle formula for `gl₂` Khovanov–Rozansky homology.
-/
import Canon.Lasagna.CabledHomology.Proofs.Summands
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.ModelCut
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Invariant

/-!
# The two-handle formula for `gl₂`

`gl₂` Khovanov–Rozansky homology over a field of characteristic zero cuts necks, so turned
products act as the identity and the two-handle formula holds for it.

## Main results

* `Lasagna.IsHandleMaps.exists_isHandleCoordinates_equiv_of_isKhRTwo`.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {R : Type} [Field R] [CharZero R]

/-- **Coordinates and isomorphism for `gl₂`**: the cabled homologies make up the skein lasagna
module of a 2-handlebody. -/
theorem IsHandleMaps.exists_isHandleCoordinates_equiv_of_isKhRTwo (h : IsHandleMaps o T g η)
    {A : Theory.{0} R 2} (hA : A.IsKhRTwo) :
    ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
      IsHandleCoordinates o g η T κ ∧
      ∃ Ψ : (⨁ α : Fin m → ℤ, CabledHomology A T α) ≃ₗ[R]
          SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
        (∀ α, LinearMap.range (Ψ.toLinearMap.comp
            (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
          SkeinModule.classPiece o A (κ.symm α)) ∧
        (∀ α p, (CabledHomology.gradedPiece A T α p).map (Ψ.toLinearMap.comp
            (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α)) =
          SkeinModule.classPiece o A (κ.symm α) ⊓
            SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p) ∧
        ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (α : Fin m → ℤ)
          (hk : ∀ i, (k.1 i : ℤ) - k.2 i = α i) (d : ℤ × ℤ) (v : A.space (cable T k) d)
          (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k)),
          IsCoreFilling g η T F →
            Ψ (DirectSum.lof R (Fin m → ℤ) (fun β => CabledHomology A T β) α
                (CabledHomology.mk k hk d v)) =
              SkeinModule.mk ⟨1, fun _ => cable T k, F, fun _ => d, fun _ => v⟩ :=
  h.exists_isHandleCoordinates_equiv (Theory.isNeckCutting_of_isKhRTwo hA)
    (TwistModel.twistInvariant_of_modelCut (Theory.isNeckCutting_of_isKhRTwo hA)
      (TwistModel.modelCut A (Theory.isNeckCutting_of_isKhRTwo hA)))

end Lasagna

end
