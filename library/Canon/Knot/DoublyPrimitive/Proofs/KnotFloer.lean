/-
Greene's theorem on the knot Floer homology of lens space surgery knots: proof.
-/
import Canon.Knot.DoublyPrimitive.Proofs.Assembly
import Canon.Knot.DoublyPrimitive.Proofs.RealisedList
import Canon.Knot.DoublyPrimitive.Statements

/-!
# Knot Floer homology of lens space surgery knots: proof

* `Knot.exists_isDoublyPrimitive_surgery_gridHomology_proved`: a knot with a lens space surgery
  shares the slope, the lens space and the knot Floer homology with a doubly primitive knot.
-/

open scoped Manifold ContDiff

namespace Knot

-- The statement reads the semiring of `ZMod 2` off its ring structure, not its field structure.
attribute [local instance 10000] ZMod.commRing CommRing.toCommSemiring CommSemiring.toSemiring
attribute [local instance 10001] Int.instCommSemiring

/-- The proof of `Knot.exists_isDoublyPrimitive_surgery_gridHomology`.

Route: Greene's proof, from what it cites.  The slope is `± p`
(`Knot.natAbs_eq_of_surgery_homeomorph_lensSpace`) and a negative one is that of the mirror image
(`Knot.exists_mirror_surgery`, `Knot.nonempty_gridHomology_equiv_of_sphereMirror`).  His theorem
that the dual knot lies in the class of a Berge knot is
`FloerLinks.Greene.exists_isBergeParameter_of_surgery`, with the doubly primitive knots of
`FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter`; both knots then have the same
surgery, orientations included, by `FloerLinks.Greene.exists_homeomorphPreserves_of_exponent`.
In it Ozsváth and Szabó's shape of the Alexander polynomial is
`FloerLinks.Greene.exists_shape_of_surgery`, the changemaker is
`Greene.exists_isChangemaker_of_correctionTerms`, the structure theorems are
`Greene.LinearModel.hasBergeBasis`, and Gerstein's theorem enters through
`FloerLinks.Greene.homologyClass_congr_of_chains`.  Departures there: correction terms are
replaced by the torsion of the lens space (`FloerLinks.Greene.exists_torsion_identity`,
`FloerLinks.Greene.eq_latticeTorsion_of_torsion`), and Donaldson's theorem by Elkies' theorem on
the glued lattice (`QuadraticForm.Elkies.exists_orthonormal_basis`).  Departure: where the source
uses Rasmussen's results on homologous knots in lens spaces, the torsion and Walker's formula
(`FloerLinks.Greene.gamma_eq_of_lensSpace_surgery`) give the knot of the list the same Alexander
polynomial (`FloerLinks.Greene.eq_of_torsion`).  The theorem of Ozsváth and Szabó that this
polynomial determines the knot Floer homology of a knot with a lens space surgery is
`FloerLinks.Staircase.nonempty_gridHomology_equiv_of_lensSurgery`, for hat grid homology. -/
theorem exists_isDoublyPrimitive_surgery_gridHomology_proved
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : IsCoprime (p : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace p q oL)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (n : ℤ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![n] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K) ∧
        (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B) ∧
        ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
          ∀ (i : Fin a) (j : Fin b) (d s : ℤ),
            Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
              G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) :=
  FloerLinks.Greene.exists_isDoublyPrimitive_surgery_gridHomology_of_list
    (fun _ _ => FloerLinks.Greene.exists_isLensRealised_of_isBergeParameter) p q hp hpq oL hL
    K T hT n oM hM h hh

end Knot
