/-
Greene's theorem on lens spaces as integral surgeries on doubly primitive knots: proof.
-/
import Canon.Knot.DoublyPrimitive.Proofs.Assembly
import Canon.Knot.DoublyPrimitive.Proofs.RealisedList
import Canon.Knot.DoublyPrimitive.Statements

/-!
# Lens space surgeries and doubly primitive knots: proof

* `Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_proved`: the lens spaces that are
  integral surgeries on knots are those that are integral surgeries on doubly primitive knots.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The proof of `Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive`.

Route: Greene's proof, from what it cites and with these departures. The slope is `± p`
(`Knot.natAbs_eq_of_surgery_homeomorph_lensSpace`) and a negative one is that of the mirror image
(`Knot.exists_mirror_surgery`). Ozsváth and Szabó's shape of the Alexander polynomial is
`FloerLinks.Greene.exists_shape_of_surgery`. Departure: their correction terms of surgeries and
lens spaces are not used; the greatest shifts of the linear lattice are the torsion coefficients by
the torsion of the lens space (`FloerLinks.Greene.exists_torsion_identity`) and Walker's formula
(`FloerLinks.Greene.gamma_eq_of_lensSpace_surgery`), as
`FloerLinks.Greene.eq_latticeTorsion_of_torsion` shows, and the same lemmas give the genus bound
(`FloerLinks.Greene.exists_isBergeParameter_and_degree_le`). Departure: no four-manifold and no
theorem of Donaldson; the glued lattice is `ℤ ^ (n + 1)` by Elkies' theorem
(`QuadraticForm.Elkies.exists_orthonormal_basis` in `FloerLinks.Greene.exists_perp_embedding`).
The changemaker is `Greene.exists_isChangemaker_of_correctionTerms`, the structure theorems, with
the vertex bases and continued fractions that he draws from them, are
`Greene.LinearModel.hasBergeBasis`; the class of the dual knot is read off the embedding, as in his
Section 2, by the congruences of `FloerLinks.Greene.exists_perp_embedding`, and Gerstein's
theorem enters through `FloerLinks.Greene.homologyClass_congr_of_chains`, which puts the class of
the dual knot on the list. Berge's construction is
`FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter`, by the knots on the surface of a
splitting of genus two of `FloerLinks.Greene.IsSurfaceKnot.exists_isLensRealised`; the
orientation of the lens space follows from the class
(`FloerLinks.Greene.exists_homeomorphPreserves_of_exponent`). -/
theorem exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_proved
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : IsCoprime (p : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace p q oL) :
    (∃ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K) (n : ℤ)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₜ L),
        T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
          oM.HomeomorphPreserves oL h) ↔
      ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube B) (m : ℤ)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (h : M ≃ₜ L),
        IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM ∧
          oM.HomeomorphPreserves oL h :=
  FloerLinks.Greene.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive_of_list
    (fun _ _ => FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter) p q hp oL hL

end Knot
