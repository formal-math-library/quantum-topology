import Canon.Jacobi.FullWheeling
import Canon.Lemmas.Jacobi.FullWheeling
import Canon.Lemmas.Jacobi.FullWheelingLink
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the Wheeling map

The Wheeling map sends the empty diagram to the empty chord diagram, and the strut to the chord on
the circle plus `1/24` times the theta graph beside the circle: the wheel with two spokes, with
the coefficient `b₂ = 1/48`, closes the strut to the theta graph in two ways. So it is not the
symmetrization map. It places the theta graph, which has no leg, beside the circle, and it keeps
the degree, acting on each term of a series separately. On the series of open diagrams with a
leg on every component it agrees, up to the diagrams with a component beside the circle, with
the Wheeling map of these diagrams.
-/

namespace Jacobi

namespace FullWheelingTest

open FullOpenSpace OpenGraph

/-- The Wheeling map sends the strut to the chord on the circle plus `1/24` times the theta graph
beside the circle: `Υ(⌢) = χ(⌢ + 2 b₂ θ)` with `b₂ = 1/48`. -/
theorem wheeling_strut :
    (FullOpenSpace.wheeling ℚ (Completed.diagram ℚ strut 1 (by simp)) :
        ℕ → SupportSpace ℚ (fun _ : Unit => true)) 1 =
      SupportSpace.of ℚ _ (ListedDiagram.manyChords 1) +
        (1 / 24 : ℚ) • SupportSpace.of ℚ _ (ListedDiagram.ofClosed Unit Diagram.theta) := by
  rw [FullOpenSpace.wheeling_strut, if_pos rfl]

/-- The value of the Wheeling map on the strut has no terms of other degrees than one. -/
theorem wheeling_strut_of_ne (d : ℕ) (hd : d ≠ 1) :
    (FullOpenSpace.wheeling ℚ (Completed.diagram ℚ strut 1 (by simp)) :
        ℕ → SupportSpace ℚ (fun _ : Unit => true)) d = 0 := by
  rw [FullOpenSpace.wheeling_strut, if_neg hd]

/-- The value of the Wheeling map on the strut is not the chord alone: the term with the theta
graph does not vanish. -/
theorem wheeling_strut_ne_chord :
    (FullOpenSpace.wheeling ℚ (Completed.diagram ℚ strut 1 (by simp)) :
        ℕ → SupportSpace ℚ (fun _ : Unit => true)) 1 ≠
      SupportSpace.of ℚ _ (ListedDiagram.manyChords 1) := by
  rw [FullOpenSpace.wheeling_strut, if_pos rfl]
  intro h
  have h2 := chord_add_smul_theta_inj (k := ℚ) (a := 1 / 24) (b := 0)
    (by rw [zero_smul, add_zero]; exact h)
  norm_num at h2

/-- The Wheeling map is not the symmetrization map. -/
theorem wheeling_ne_completedSymmetrization :
    FullOpenSpace.wheeling ℚ ≠ FullOpenSpace.completedSymmetrization ℚ (fun _ : Unit => true) :=
  FullOpenSpace.wheeling_ne_completedSymmetrization ℚ

/-- The Wheeling map sends the empty diagram, the unit of the algebra of open diagrams, to the
empty chord diagram on the circle. -/
theorem wheeling_one (d : ℕ) :
    (FullOpenSpace.wheeling ℚ 1 : ℕ → SupportSpace ℚ (fun _ : Unit => true)) d =
      if d = 0 then SupportSpace.of ℚ _ (ListedDiagram.empty Unit) else 0 :=
  FullOpenSpace.wheeling_one ℚ d

/-- The Wheeling map places the theta graph, which has no leg, beside the circle. -/
theorem wheeling_theta :
    (FullOpenSpace.wheeling ℚ (Completed.diagram ℚ theta 1 (by simp)) :
        ℕ → SupportSpace ℚ (fun _ : Unit => true)) 1 =
      SupportSpace.of ℚ _ (ListedDiagram.ofClosed Unit Diagram.theta) :=
  FullOpenSpace.wheeling_theta ℚ

/-- The Wheeling map keeps the degree: a series without term of degree `n` goes to a series
without term of degree `n`. -/
theorem wheeling_apply_eq_zero (x : Completed ℚ) (n : ℕ)
    (h : GradedCompletion.component (degreePart ℚ) n x = 0) :
    (FullOpenSpace.wheeling ℚ x : ℕ → SupportSpace ℚ (fun _ : Unit => true)) n = 0 :=
  FullOpenSpace.wheeling_apply_eq_zero ℚ h

/-- Link with the Wheeling map of the open diagrams that have a leg on every component
(`Jacobi.completedWheeling`): for a series `x` of such diagrams, seen as a series of open
diagrams, every term of the Wheeling map of `x` is, once the diagrams with a component beside the
circle are removed, the term of the same degree of the Wheeling map of these diagrams. -/
theorem dropVacuum_wheeling_map_ofOpenAlgHom
    (x : GradedCompletion (TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.asterisk)))
    (d : ℕ) :
    SupportSpace.dropVacuum ℚ (fun _ : Unit => true)
        ((FullOpenSpace.wheeling ℚ
          (GradedCompletion.map (ofOpenAlgHom ℚ) (ofOpenAlgHom_mem_degreePart ℚ) x) :
          ℕ → SupportSpace ℚ (fun _ : Unit => true)) d) =
      SupportSpace.ofTangle (closed := fun _ : Unit => true)
        (GradedCompletion.component (TangleSpace.degreePart ℚ (fun _ : Unit => SiteKind.circle))
          d (completedWheeling ℚ x)) :=
  FullOpenSpace.dropVacuum_wheeling_map_ofOpenAlgHom x d

end FullWheelingTest

end Jacobi
