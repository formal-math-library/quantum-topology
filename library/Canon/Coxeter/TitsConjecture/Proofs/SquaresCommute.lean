import Canon.Coxeter.TitsConjecture.Statements
import Canon.Lemmas.Coxeter.ArtinTits

/-!
# Squares of commuting generators commute

Two standard generators of an Artin group whose entry is `2` commute, hence so do their squares.
-/

namespace CoxeterMatrix

/-- The squares of two standard generators with entry `2` commute.

Route: the relation of the entry `2` (`CoxeterMatrix.braidGenerator_commute`), raised to powers;
this is the obvious relation that the paper starts from. -/
theorem braidGenerator_sq_commute_proved {n : ℕ} (_hn : 1 ≤ n) (M : CoxeterMatrix (Fin n))
    (i j : Fin n) (_hij : i ≠ j) (h : M i j = 2) :
    M.braidGenerator i ^ 2 * M.braidGenerator j ^ 2 =
      M.braidGenerator j ^ 2 * M.braidGenerator i ^ 2 :=
  ((M.braidGenerator_commute h).pow_pow 2 2).eq

end CoxeterMatrix
