/-
Tests for graph knots.
-/
import Canon.FurtherTheorems.GraphKnot
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Tube.Sanity
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Complement
import Canon.Lemmas.FurtherTheorems.GraphKnot.CableKnot
import Canon.Lemmas.FurtherTheorems.GraphKnot.FibredExterior
import Canon.Lemmas.FurtherTheorems.GraphKnot.HyperbolicExterior
import Canon.Manifold3.GraphManifold.Sanity

/-!
# Tests for `FurtherTheorems.IsGraphKnot`

The notion depends neither on the tube nor on the knot within its isotopy class, and every knot
with a Seifert fibred exterior has it.  Torus knots and the unknot are examples, and so is a cable
of the trefoil, whose exterior has to be cut along a torus.  Hyperbolic knots, such as the
figure-eight knot, are not.

## Main results

* `FurtherTheorems.GraphKnotSanity.isGraphManifold_exterior`
* `FurtherTheorems.GraphKnotSanity.isGraphKnot_of_isotopic`
* `FurtherTheorems.GraphKnotSanity.isGraphKnot_torusKnot`
* `FurtherTheorems.GraphKnotSanity.exists_isCable_isGraphKnot`
* `FurtherTheorems.GraphKnotSanity.not_isGraphKnot_of_isHyperbolicKnot`
* `FurtherTheorems.GraphKnotSanity.not_isGraphKnot_figureEight`
-/

namespace FurtherTheorems

namespace GraphKnotSanity

open Manifold3
open scoped Manifold

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The tubular neighbourhood does not matter: if `K` is a graph knot then the exterior of every
tube of `K` is a graph manifold. -/
theorem isGraphManifold_exterior (h : IsGraphKnot K) (T : Knot.Tube K) :
    IsGraphManifold ↥T.exterior := by
  obtain ⟨T', hT'⟩ := h
  obtain ⟨e⟩ := T'.nonempty_homeomorph_exterior T
  exact GraphManifoldSanity.isGraphManifold_of_homeomorph hT' e

/-- A knot isotopic to a graph knot is a graph knot. -/
theorem isGraphKnot_of_isotopic (h : IsGraphKnot K) (hK : K.IsotopicB K') : IsGraphKnot K' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T'⟩ := Knot.Tube.nonempty_sphere K'
  obtain ⟨e⟩ := Knot.TubeSanity.nonempty_homeomorph_exterior_of_isotopic_sphere hK T T'
  exact ⟨T', GraphManifoldSanity.isGraphManifold_of_homeomorph hT e⟩

/-- A knot with a Seifert fibred exterior is a graph knot, with no torus. -/
theorem isGraphKnot_of_seifertFibration (T : Knot.Tube K)
    (h : Nonempty (SeifertFibration ↥T.exterior)) : IsGraphKnot K := by
  have : PathConnectedSpace ↥K.complement := K.pathConnectedSpace_complement_knot
  have := T.pathConnectedSpace_exterior
  have := T.locallyPathConnectedSpace_exterior
  exact ⟨T, GraphManifoldSanity.isGraphManifold_of_seifertFibration (isIrreducible_knot_exterior T) h⟩

/-- **Torus knots are graph knots.** -/
theorem isGraphKnot_torusKnot {p q : ℤ} (hpq : Int.gcd p q = 1) (hp : p ≠ 0) (hq : q ≠ 0) :
    IsGraphKnot (Knot.torusKnot p q hpq) :=
  isGraphKnot_of_seifertFibration _ (GraphKnot.nonempty_seifertFibration_exterior_torusKnot hpq hp hq)

/-- The unknot is a graph knot. -/
theorem isGraphKnot_unknot : IsGraphKnot Knot.unknot.toSphere :=
  isGraphKnot_of_isotopic (isGraphKnot_torusKnot (p := 1) (q := 1) rfl one_ne_zero one_ne_zero)
    (Knot.torusKnot_one_right_isotopic_unknot 1 rfl)

/-- **Some graph knots need a torus.**  The exterior of the `(15, 2)`-cable of the trefoil falls into
two Seifert fibred pieces, but has no Seifert fibration itself. -/
theorem exists_isCable_isGraphKnot : ∃ C, Knot.IsCable 15 2 (Knot.torusKnot 2 3 rfl) C ∧
    IsGraphKnot C ∧ ∀ T : Knot.Tube C, IsEmpty (SeifertFibration ↥T.exterior) := by
  obtain ⟨C, hC, T, S, hS, hpieces, hT⟩ := GraphKnot.exists_isCable_isJSJDecomposition rfl
  have := C.pathConnectedSpace_complement_knot
  have := T.pathConnectedSpace_exterior
  refine ⟨C, hC, ⟨T, T.isTopologicalManifold_exterior, ⟨inferInstance, fun c hc _ =>
    isIrreducible_knot_exterior T c hc⟩, {S}, hS, ?_⟩, fun T' => ⟨fun S' => ?_⟩⟩
  · rwa [Set.sUnion_singleton]
  · obtain ⟨e⟩ := T'.nonempty_homeomorph_exterior T
    exact hT.false (S'.map e)

/-- **A hyperbolic knot is not a graph knot.**  No torus is needed to cut its exterior, and the
exterior is not Seifert fibred. -/
theorem not_isGraphKnot_of_isHyperbolicKnot (hK : K.IsHyperbolicKnot) : ¬ IsGraphKnot K := by
  rintro ⟨T, -, ⟨hconn, -⟩, 𝒯, h𝒯, hpieces⟩
  obtain rfl := (isJSJDecomposition_iff_eq_empty
    (GraphKnot.isGeometricDecomposition_empty_exterior hK T) 𝒯).1 h𝒯
  obtain ⟨x⟩ := hconn.toNonempty
  have h := hpieces x (by simp)
  rw [connectedComponentIn_compl_sUnion_empty, PreconnectedSpace.connectedComponent_eq_univ,
    nonempty_seifertFibration_univ_iff] at h
  exact (GraphKnot.isEmpty_seifertFibration_exterior hK T).false h.some

/-- **The figure-eight knot is not a graph knot.** -/
theorem not_isGraphKnot_figureEight : ¬ IsGraphKnot Knot.figureEight.toSphere :=
  not_isGraphKnot_of_isHyperbolicKnot (FigureEight.isHyperbolicKnot (.refl _))

end GraphKnotSanity

end FurtherTheorems
