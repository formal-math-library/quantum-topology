/-
The determinant of a smoothly slice knot read off any of its diagrams.
-/
import Canon.FoxMilnor.Proofs
import Canon.Knot.SliceKnot
import Canon.LinkPoly.Determinant
import Canon.Lemmas.Knot.SliceDiscParam
import Canon.Lemmas.LinkPoly.JonesNegOne
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# The determinant of a slice knot

A smooth slice disc is a locally flat one, so by the theorem of Fox and Milnor the absolute value
of the Alexander polynomial at `-1` is an odd square; this number is `|V(-1)|` for the Jones
polynomial `V` of every diagram of the knot.

## Main results

* `Knot.IsSlice.exists_determinant_eq_sq`
-/

open scoped Manifold
open Metric LaurentPolynomial

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The determinant of every diagram of a smoothly slice knot is an odd square. -/
theorem IsSlice.exists_determinant_eq_sq (hK : IsSlice K) {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) :
    ∃ m : ℤ, Odd m ∧ LinkPoly.determinant P o = ((m ^ 2 : ℤ) : ℝ) := by
  obtain ⟨S, hS⟩ := hK.exists_isSurface
  have hsl := IsSliceSurface.isTopologicallySlice (K := K) (S := S) hS
  obtain ⟨f, hf, hrange⟩ := TopManifold.isKnotImage_iff_exists_isLocallyFlatKnot.1 hsl.isKnotImage_sphere
  obtain ⟨Δ, ⟨hΔ, hΔn⟩, -⟩ :=
    Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  have hΔ' : Alexander.IsAlexanderPolynomial ↥(Set.range f)ᶜ Δ := by
    rw [hrange]; exact hΔ
  have hset : {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ t, (f t : EuclideanSpace ℝ (Fin 4)) = p} = {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
    rw [← hrange]
    simp only [Set.exists_range_iff]
  obtain ⟨m, hm, h⟩ := FoxMilnor.determinant_eq_odd_sq_of_isTopologicallySlice_proved f hf
    (hset ▸ hsl) Δ hΔ'
  refine ⟨m, hm, ?_⟩
  have h2 : IsLeftRegular (2 : ℂ) := (IsRegular.of_ne_zero two_ne_zero).left
  have hx : ((Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero) : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, neg_sq, Complex.I_sq]
  unfold LinkPoly.determinant
  rw [LinkPoly.eval₂_jones_eq_eval₂_neg_one_of_knot K hP hΔ hΔn _ hx h2, Complex.norm_intCast,
    ← Int.cast_abs, h]

end Knot
