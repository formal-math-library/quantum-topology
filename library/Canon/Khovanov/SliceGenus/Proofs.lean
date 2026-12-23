import Canon.Khovanov.SliceGenus.Statements
import Canon.Lemmas.Diagram.PlaneMovieReverse
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SliceMovie
import Canon.Lemmas.Lee.ConnectSumKnot
import Canon.Lemmas.Lee.PlaneMovieInvariance

/-!
# Rasmussen's bound on the slice genus

Rasmussen's bound on the slice genus: proof.
-/

open scoped Manifold

namespace KhovanovB

open Diagram Diagram.PD

/-- **Rasmussen's slice genus bound.**  Rasmussen's invariant of a knot of the 3-sphere, read
off any of its oriented diagrams, is at most twice the slice genus in absolute value.

Route: the source (Section 4.4) takes a surface of genus `g` bounded by the knot in the ball,
removes a disc to get a connected cobordism of Euler characteristic `-2 g` between the knot and
the unknot in `ℝ³ × [0, 1]`, and applies its map of Lee homology, which is filtered of degree
`-2 g` (Section 4.2) and non-zero on a class of the largest grading (Corollary 4.2), to get
`s(K) ≤ 2 g`; the other inequality comes from the mirror image (Proposition 3.9).  Here a slice
surface of the least genus exists (`Knot.exists_isSliceSurface`).  It is put in general
position with respect to the height and read as a movie of plane diagrams: chains of
Reidemeister moves, births, deaths and saddles, from a closed curve without crossings, the
level just above the lowest point of the surface, to a diagram of the knot; the surface of the
movie is connected and has Euler characteristic `-2 g` (`Knot.IsSliceSurface.exists_planeMovie`).
Along a connected movie between two knot diagrams the invariant of the last diagram is at least
the invariant of the first plus the Euler characteristic
(`KhovanovB.rasmussenS_add_euler_le_of_planeMovie`, which rests on
`KhovanovB.sMin_add_le_of_exactPatterns` in place of Corollary 4.2).  The curve without crossings
has invariant zero (`KhovanovB.rasmussenS_of_numCrossings_eq_zero`), so `-2 g ≤ s(K)`.
Departure: Proposition 3.9 and the mirror image are not used; the movie read backwards
(`Diagram.PlaneMovie.exists_reverse`) is a connected movie with the same Euler characteristic
from the diagram of the knot to the curve without crossings, which gives `s(K) - 2 g ≤ 0`.  The
invariant does not depend on the diagram (`KhovanovB.rasmussenS_eq_of_isDiagramOfSphere`). -/
theorem abs_rasmussenS_le_two_mul_sliceGenus_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) :
    |rasmussenS D o| ≤ 2 * (Knot.sliceGenus K : ℤ) := by
  -- a slice surface of the least genus
  obtain ⟨S, hS⟩ : ∃ S, Knot.IsSliceSurface K S (Knot.sliceGenus K) :=
    Nat.sInf_mem (s := {g | ∃ S, Knot.IsSliceSurface K S g})
      (by obtain ⟨S, g, h⟩ := Knot.exists_isSliceSurface K; exact ⟨g, S, h⟩)
  -- its movie, from a curve without crossings to a diagram of the knot, and the movie backwards
  obtain ⟨k, M, D₀, D₁, hK, hD₁, hD₀, h0, hN, he, hc⟩ := hS.exists_planeMovie
  obtain ⟨M', h0', hN', he', hc'⟩ := M.exists_reverse
  have hM : M.IsConnected :=
    M.isConnected_of_forall_eq hc (Fin.cast (congrArg Sigma.fst h0).symm 0)
  have hM' : M'.IsConnected :=
    M'.isConnected_of_forall_eq (hc' hc) (Fin.cast (congrArg Sigma.fst (h0'.trans hN)).symm 0)
  -- codes of the levels, followed along the two movies
  obtain ⟨X₀, hX₀⟩ := D₀.exists_isCodeOf (ℓ := fun _ => (0 : ℕ))
    (Function.injective_of_subsingleton _)
  obtain ⟨ℓ, X, hX, hle⟩ := rasmussenS_add_euler_le_of_planeMovie M hM h0 hN hX₀
  obtain ⟨ℓ', X₀', hX₀', hle'⟩ :=
    rasmussenS_add_euler_le_of_planeMovie M' hM' (h0'.trans hN) (hN'.trans h0) hX
  -- the curve without crossings has invariant zero
  have e₀ : rasmussenS X₀.code X₀.orient = 0 :=
    rasmussenS_of_numCrossings_eq_zero _ hX₀.isPlanar
      (hX₀.presents.numCrossings_eq.trans (D₀.crossingNumber_eq_zero_iff.2 hD₀))
      hX₀.numComponents_eq
  have e₀' : rasmussenS X₀'.code X₀'.orient = 0 :=
    rasmussenS_of_numCrossings_eq_zero _ hX₀'.isPlanar
      (hX₀'.presents.numCrossings_eq.trans (D₀.crossingNumber_eq_zero_iff.2 hD₀))
      hX₀'.numComponents_eq
  -- the last level is a diagram of the knot
  rw [rasmussenS_eq_of_isDiagramOfSphere hD ⟨k, hK, hX.isDiagramOf hD₁⟩, abs_le]
  rw [e₀, he] at hle
  rw [e₀', he', he] at hle'
  constructor <;> linarith

end KhovanovB
