import Canon.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.Analysis.SpecialFunctions.Complex.Circle


noncomputable section

open Real

namespace HT.Witnesses.AlgebraicTopology.SingularHomology.Reduced

abbrev circle : TopCat.{0} := TopCat.of Circle

def loop : TopCat.SingularSimplex circle 1 :=
  ⟨fun s ↦ Circle.exp (2 * π * s 0),
    Circle.exp.continuous.comp (continuous_const.mul
      ((continuous_apply 0).comp continuous_subtype_val))⟩

theorem loop_vertex (k : Fin 2) : loop (stdSimplex.vertex k) = 1 := by
  fin_cases k <;> simp [loop]

theorem loop_face (j : Fin 2) (t : stdSimplex ℝ (Fin 1)) :
    loop (stdSimplex.map j.succAbove t) = 1 := by
  rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex, loop_vertex]

def circleLoopGluing : TopCat.SingularChainGluing circle 1 where
  m := 1
  sign _ := 1
  simplex _ := loop
  Paired a b := a.2 ≠ b.2
  paired_symm h := Ne.symm h
  paired_unique {a b c} hab hac := by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    revert hab hac
    generalize a.2 = x; generalize b.2 = y; generalize c.2 = z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  face_eq _ t := by simp only [loop_face]
  sign_opp {a b} h := by
    revert h
    generalize a.2 = x; generalize b.2 = y
    fin_cases x <;> fin_cases y <;> simp
  maximal a _ _ ha _ _ _ := by
    refine absurd ?_ (ha (a.1, a.2.rev))
    change a.2 ≠ a.2.rev
    generalize a.2 = x
    fin_cases x <;> decide

theorem circleLoopGluing_m : circleLoopGluing.m = 1 := rfl

theorem circleLoopGluing_paired :
    circleLoopGluing.Paired (⟨0, Nat.one_pos⟩, 0) (⟨0, Nat.one_pos⟩, 1) :=
  show (0 : Fin 2) ≠ 1 by decide

end HT.Witnesses.AlgebraicTopology.SingularHomology.Reduced
