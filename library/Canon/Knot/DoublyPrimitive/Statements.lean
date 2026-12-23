/-
The Berge conjecture and Greene's solution of the lens space realisation problem: statements.
-/
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.Knot.DoublyPrimitive
import Canon.Knot.Framing
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.LensSpace
import Canon.Manifold3.OrientedLensSpace
import Canon.Manifold3.OrientedSurgery

/-!
# Lens space surgeries and doubly primitive knots

The `n`-surgery of a knot of the 3-sphere is the oriented Dehn surgery with coefficient `n / 1`
along a zero-framed tube, whose meridian and parallel are then `μ` and the preferred longitude.

## Main statements

* `Knot.isDoublyPrimitive_of_lensSpace_surgery`: the Berge conjecture.
* `Knot.exists_lensSpace_surgery_iff_exists_isDoublyPrimitive`: the lens spaces obtained by
  integral surgery on knots are those obtained from doubly primitive knots.
* `Knot.exists_isDoublyPrimitive_surgery_gridHomology`: a knot with a lens space surgery shares
  the slope, the lens space and the knot Floer homology with a doubly primitive knot.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The Berge conjecture.** Let `K` be a knot in the 3-sphere and `n` an integer.  If the
`n`-surgery on `K` is homeomorphic to a lens space `L(p, q)` with `p ≥ 2` and `1 ≤ q < p` coprime
to `p`, then `K` is doubly primitive.

Catalogue: qt-thm-w-berge-conjecture-doubly-primitive-knots-and-lens
Convention: `n`-surgery is taken along any zero-framed tube of `K` that preserves the orientation of the sphere, with any oriented smooth manifold in that relation to it.
First proved or stated (we believe): Berge (c. 1990), Some knots with surgeries yielding lens spaces; Gordon (1997), Problem 1.78, in Kirby (ed.), Problems in low-dimensional topology. -/
theorem isDoublyPrimitive_of_lensSpace_surgery
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (n : ℤ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM)
    (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q < p) (hpq : Nat.Coprime p q)
    (hL : Nonempty (M ≃ₜ Manifold3.LensSpace p q)) :
    IsDoublyPrimitive K :=
  sorry

/-- **Greene's lens space realisation theorem.** For `p ≥ 2` and `q` coprime to `p`, some knot in
the 3-sphere has an integral surgery orientation-preservingly homeomorphic to the lens space
`L(p, q)` if and only if some doubly primitive knot has one.

Catalogue: qt-thm-w-greene-s-lens-space-realisation-theorem
First proved or stated (we believe): Greene (2010), The lens space realization problem. -/
theorem exists_lensSpace_surgery_iff_exists_isDoublyPrimitive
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
  sorry

/-- **Greene's theorem on lens space surgery knots.** Let `K` be a knot in the 3-sphere and `n`
an integer such that the `n`-surgery on `K` is orientation-preservingly homeomorphic to an
oriented lens space `L = L(p, q)`, with `p ≥ 2` coprime to `q`.  Then there is a doubly primitive
knot `B` whose `n`-surgery is orientation-preservingly homeomorphic to `L` and which has, in every
Maslov grading `d` and Alexander grading `s`, the same hat knot Floer homology over the field of
two elements as `K`, both read from grid diagrams, which both knots have.

Catalogue: qt-thm-w-greene-lens-space-surgery-knots-share-knot-floer
Convention: knot Floer homology is taken in its combinatorial form, the grid homology over `ZMod 2` with the variable of one column set to zero; the isomorphism is asserted for all grid diagrams presenting the two knots and all columns, and signs play no role over `ZMod 2`.
First proved or stated (we believe): Greene (2010), The lens space realization problem. -/
theorem exists_isDoublyPrimitive_surgery_gridHomology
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
  sorry

end Knot
