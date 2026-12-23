/-
Greene's solution of the lens space realisation problem: statements.
-/
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.Grid.SignAssignment
import Canon.Knot.DoublyPrimitive
import Canon.Knot.Framing
import Canon.Manifold.OrientedHomeomorphic
import Canon.Manifold3.LensSpace
import Canon.Manifold3.OrientedLensSpace
import Canon.Manifold3.OrientedSurgery

/-!
# Lens space surgeries and Berge knots

A Berge knot is a doubly primitive knot of the 3-sphere.  The surgery `S³_p(K)` is the oriented
Dehn surgery with coefficient `p / 1` along a zero-framed tube of `K`, so that its slope is
`p μ + λ` for the meridian `μ` and the Seifert longitude `λ`.

## Main statements

* `Knot.exists_isDoublyPrimitive_surgery_of_lensSpace_surgery`: a lens space surgery is realised
  by a Berge knot with the same slope.
* `Knot.exists_isDoublyPrimitive_surgery_integralHFK`: such a Berge knot can be found with the
  same knot Floer homology.
* `Knot.exists_lensSpace_surgery_iff_berge_diffeomorph`: the lens spaces that are integral
  surgeries on knots are those that are integral surgeries on Berge knots.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **Greene's realisation of lens space surgeries by Berge knots.** Let `K` be a knot in the
3-sphere and `p` an integer.  If `S³_p(K)` is orientation-preservingly homeomorphic to an oriented
lens space `L(n, q)`, with `n ≥ 1` and `q` coprime to `n`, then there is a doubly primitive knot
`B` such that `S³_p(B)` is orientation-preservingly homeomorphic to `S³_p(K)`.

Catalogue: qt-thm-w-greene-s-realisation-of-lens-space-surgeries-by
Convention: `S³_p(K)` is any oriented smooth manifold in the relation of surgery to some zero-framed tube of `K` that preserves the orientation of the sphere.
First proved or stated (we believe): Greene (2010), The lens space realization problem. -/
theorem exists_isDoublyPrimitive_surgery_of_lensSpace_surgery
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (p : ℤ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    (n : ℕ) (q : ℤ) (hn : 1 ≤ n) (hnq : IsCoprime (n : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace n q oL)
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ M),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![1] oM' ∧
        oM'.HomeomorphPreserves oM h' :=
  sorry

/-- **Lens space surgeries have the knot Floer homology of a Berge knot.** Let `K` be a knot in
the 3-sphere, `p` a non-zero integer and `L` an oriented lens space, the 3-sphere included, such
that `S³_p(K)` is orientation-preservingly homeomorphic to `L`.  Then there is a doubly primitive
knot `B` for which `S³_p(B)` is orientation-preservingly homeomorphic to `L` and which has, in
every Maslov grading `d` and Alexander grading `a`, hat knot Floer homology with integer
coefficients isomorphic to that of `K`; both knots have grid diagrams with sign assignments.

Catalogue: qt-thm-w-lens-space-surgeries-have-the-knot-floer-homolog
Convention: a lens space is either orientation of a manifold homeomorphic to `L(n, q)`, `n ≥ 1`, `q` coprime to `n`: all quotients of the sphere by free linear finite cyclic actions; knot Floer homology is hat grid homology over `ℤ`, for all grid diagrams of the two knots, sign assignments and columns.
First proved or stated (we believe): Greene (2010), The lens space realization problem. -/
theorem exists_isDoublyPrimitive_surgery_integralHFK
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K)
    (hT : T.IsZeroFramed) (p : ℤ) (hp : p ≠ 0)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : ∃ (n : ℕ) (q : ℤ), 1 ≤ n ∧ IsCoprime (n : ℤ) q ∧
      Nonempty (L ≃ₜ Manifold3.LensSpace n q))
    (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Tube B)
      (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
      (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K ∧ Nonempty (Grid.SignAssignment a)) ∧
        (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B ∧ Nonempty (Grid.SignAssignment b)) ∧
        ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
          ∀ (S : Grid.SignAssignment a) (S' : Grid.SignAssignment b) (i : Fin a) (j : Fin b)
            (d s : ℤ),
            Nonempty (G.gridHomology ℤ S.sign {i} d (fun _ => (s : ℚ)) ≃+
              G'.gridHomology ℤ S'.sign {j} d (fun _ => (s : ℚ))) :=
  sorry

/-- **Greene's classification of lens spaces obtained by integer surgery.** For `p ≥ 2` and `q`
coprime to `p`, the oriented lens space `L(p, q)` is orientation-preservingly diffeomorphic to an
integral surgery on some knot in the 3-sphere if and only if it is orientation-preservingly
diffeomorphic to an integral surgery on some doubly primitive knot.

Catalogue: qt-thm-w-greene-s-classification-of-lens-spaces-obtained
First proved or stated (we believe): Greene (2010), The lens space realization problem. -/
theorem exists_lensSpace_surgery_iff_berge_diffeomorph
    (p : ℕ) (q : ℤ) (hp : 2 ≤ p) (hpq : IsCoprime (p : ℤ) q)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L)
    (hL : Manifold3.IsOrientedLensSpace p q oL) :
    (∃ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K) (n : ℤ)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M)
        (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L),
        T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![n] ![1] oM ∧
          oM.Preserves oL h) ↔
      ∃ (B : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube B) (m : ℤ)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M)
        (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ L),
        IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![m] ![1] oM ∧
          oM.Preserves oL h :=
  sorry

end Knot
