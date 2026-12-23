/-
The total rank of the Khovanov homology of the figure-eight knot over two elements.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams
import Canon.Lemmas.Khovanov.ReducedRank
import Canon.Knot.FigureEight
import Canon.Lemmas.Knot.TwistKnotPlats
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The rank for the figure-eight knot

The reduced complex of the two-bridge diagram `[2, 2]` has thirty-three states and its differential
a triangular minor of size fourteen with odd diagonal, so the reduced homology over two elements
has dimension at most five.

## Main results

* `KhovanovB.finrank_directSum_reducedHomology_le_five`: a diagram with the homology
  dimensions of the figure-eight knot has reduced rank at most five.
-/

open scoped Manifold DirectSum

namespace KhovanovB

open Diagram

/-- The diagram `[2, 2]` with its arcs in a table. -/
private def fourDiagram : PD where
  numCrossings := 4
  edge d :=
    let e := [9, 12, 5, 4, 3, 2, 15, 10, 13, 0, 7, 14, 1, 8, 11, 6].getD (4 * d.1.val + d.2.val) 0
    ((⟨e / 4 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4), (⟨e % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isOver d := d.2.val % 2 == 1
  isOver_rot := by decide +kernel
  loops := 0
  planar := ⟨by decide +kernel⟩

/-- Diagrams with equal tables of arcs and crossings are equal. -/
private theorem mk_congr {n l : ℕ} {e e' : Fin n × ZMod 4 → Fin n × ZMod 4}
    {v v' : Fin n × ZMod 4 → Bool} {h₁ h₂ h₃ h₁' h₂' h₃' hp hp'} (he : e = e') (hv : v = v') :
    @PD.mk n e h₁ h₂ v h₃ l hp = @PD.mk n e' h₁' h₂' v' h₃' l hp' := by
  subst he hv
  rfl

/-- A dart of `[2, 2]` as a dart of the table. -/
private def fourDart (x : Fin (twoBridge [2, 2]).numCrossings × ZMod 4) : Fin 4 × ZMod 4 :=
  (Fin.cast rfl x.1, x.2)

/-- The table gives the two-bridge diagram `[2, 2]`. -/
private theorem twoBridge_two_two_eq : twoBridge [2, 2] = fourDiagram := by
  have he : ∀ x : Fin (twoBridge [2, 2]).numCrossings × ZMod 4,
      ((twoBridge [2, 2]).edge x).1.val = (fourDiagram.edge (fourDart x)).1.val ∧
        ((twoBridge [2, 2]).edge x).2 = (fourDiagram.edge (fourDart x)).2 := by
    decide +kernel
  have hv : ∀ x : Fin (twoBridge [2, 2]).numCrossings × ZMod 4,
      (twoBridge [2, 2]).isOver x = fourDiagram.isOver (fourDart x) := by
    decide +kernel
  exact mk_congr (funext fun x => Prod.ext (Fin.ext (he x).1) (he x).2) (funext hv)

/-- An enhanced state of the two-bridge diagram `[2, 2]`: the smoothing with the binary digits of
`m`, and darts on the circles labelled `x`. -/
private def fourEnhanced (m : ℕ) (xs : List (Fin 4 × ZMod 4)) :
    EnhancedState fourDiagram :=
  ⟨fun c => m.testBit c.val,
    fun C => xs.any fun d => C == fourDiagram.dartCircle _ (d.1, d.2)⟩

/-- The marked arc. -/
private def fourArc : fourDiagram.Edge :=
  fourDiagram.edgeOf ((0 : Fin 4), (0 : ZMod 4))

/-- The sources of the minor. -/
private def minorSource : Fin 14 → EnhancedState fourDiagram :=
  ![fourEnhanced 14 [],
    fourEnhanced 11 [(0, 1)],
    fourEnhanced 7 [],
    fourEnhanced 4 [(0, 2)],
    fourEnhanced 9 [],
    fourEnhanced 3 [],
    fourEnhanced 12 [(2, 0)],
    fourEnhanced 0 [(1, 2)],
    fourEnhanced 0 [(0, 2)],
    fourEnhanced 12 [],
    fourEnhanced 8 [],
    fourEnhanced 4 [],
    fourEnhanced 1 [],
    fourEnhanced 0 []]

/-- The targets of the minor. -/
private def minorTarget : Fin 14 → EnhancedState fourDiagram :=
  ![fourEnhanced 15 [(0, 1)],
    fourEnhanced 15 [(0, 1), (2, 0)],
    fourEnhanced 15 [(2, 0)],
    fourEnhanced 12 [(0, 2), (2, 0)],
    fourEnhanced 13 [(2, 0)],
    fourEnhanced 7 [(0, 1)],
    fourEnhanced 14 [(2, 0)],
    fourEnhanced 1 [(1, 2)],
    fourEnhanced 8 [(0, 2)],
    fourEnhanced 13 [],
    fourEnhanced 9 [],
    fourEnhanced 5 [],
    fourEnhanced 3 [],
    fourEnhanced 8 []]

/-- The chosen states are reduced states. -/
private theorem minor_reduced : ∀ r : Fin 14,
    (minorSource r).label (fourDiagram.circleOf (minorSource r).state fourArc) = false ∧
      (minorTarget r).label (fourDiagram.circleOf (minorTarget r).state fourArc) =
        false := by
  decide +kernel

/-- The minor is triangular with odd diagonal. -/
private theorem minor_triangular : ∀ r s : Fin 14,
    (r < s → incidence fourDiagram (minorSource r) (minorTarget s) % 2 = 0) ∧
      (r = s → incidence fourDiagram (minorSource r) (minorTarget s) % 2 = 1) := by
  decide +kernel

/-- The reduced states of the two-bridge diagram `[2, 2]`. -/
private theorem card_reducedState :
    Fintype.card (ReducedState fourDiagram fourArc) = 33 := by
  decide +kernel

/-- The reduced homology of the two-bridge diagram `[2, 2]` over two elements has dimension at most
five. -/
theorem finrank_directSum_reducedHomology_twoBridge_two_two_le
    (o : (twoBridge [2, 2]).Orientation) :
    ∃ p : (twoBridge [2, 2]).Edge, Module.finrank (ZMod 2)
      (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) (twoBridge [2, 2]) o p b.1 b.2) ≤ 5 := by
  revert o
  rw [twoBridge_two_two_eq]
  intro o
  refine ⟨fourArc, ?_⟩
  have h := finrank_directSum_reducedHomology_add fourArc (ZMod 2) o
  set M := (Matrix.of (reducedIncidence fourDiagram fourArc)).map fun z => (z : ZMod 2)
  let A : Matrix (Fin 14) (Fin 14) (ZMod 2) := M.submatrix
    (fun r => ⟨minorSource r, (minor_reduced r).1⟩) fun r => ⟨minorTarget r, (minor_reduced r).2⟩
  have hA : A.det = 1 := by
    have he : ∀ r s, A r s = (incidence fourDiagram (minorSource r) (minorTarget s) :
        ZMod 2) := fun _ _ => rfl
    rw [Matrix.det_of_isLowerTriangular A fun r s hrs => ?_, Finset.prod_eq_one fun r _ => ?_]
    · rw [he, ← ZMod.intCast_mod, Nat.cast_two, (minor_triangular r r).2 rfl, Int.cast_one]
    · rw [he, ← ZMod.intCast_mod, Nat.cast_two, (minor_triangular r s).1 hrs, Int.cast_zero]
  have h14 : 14 ≤ M.rank := by
    refine le_trans (le_of_eq ?_) (M.rank_submatrix_le
      (fun r => ⟨minorSource r, (minor_reduced r).1⟩)
      fun r => ⟨minorTarget r, (minor_reduced r).2⟩)
    exact ((Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).2 (hA ▸ isUnit_one))).trans
      (Fintype.card_fin 14)).symm
  rw [card_reducedState] at h
  omega

/-- A diagram with the Khovanov homology dimensions of the figure-eight knot over two elements has
reduced Khovanov homology of dimension at most five, at any marked arc. -/
theorem finrank_directSum_reducedHomology_le_five {D D' : PD} {o : D.Orientation}
    {o' : D'.Orientation} (p : D.Edge)
    (hT : D'.IsDiagramOfSphere o' Knot.figureEight.toSphere)
    (h : ∀ i j : ℤ, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
      Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) :
    Module.finrank (ZMod 2) (⨁ b : ℤ × ℤ, reducedHomology (ZMod 2) D o p b.1 b.2) ≤ 5 := by
  have hP := Knot.isDiagramOfSphere_twoBridge_figureEightCurve Knot.figureEight
    fun t => by simp [Knot.figureEight]
  have hchain := hT.planarChain_of_isotopic (Knot.Link.IsotopicB.refl _) hP
  obtain ⟨q, hq⟩ := finrank_directSum_reducedHomology_twoBridge_two_two_le
    Knot.figureEightPlatOrientation
  have e : ∀ b : ℤ × ℤ, Nonempty (homology (ZMod 2) D o b.1 b.2 ≃ₗ[ZMod 2]
      homology (ZMod 2) (twoBridge [2, 2]) Knot.figureEightPlatOrientation b.1 b.2) := fun b => by
    obtain ⟨e⟩ := nonempty_homologyEquiv_of_planarChain (ZMod 2) hchain b.1 b.2
    have := finiteDimensional_homology (ZMod 2) o b.1 b.2
    have := finiteDimensional_homology (ZMod 2) o' b.1 b.2
    exact ⟨(LinearEquiv.ofFinrankEq _ _ (h b.1 b.2)).trans e⟩
  have h1 := finrank_directSum_homology_eq_two_mul p o
  rw [(DirectSum.congrLinearEquiv fun b => (e b).some).finrank_eq,
    finrank_directSum_homology_eq_two_mul q] at h1
  omega

end KhovanovB
