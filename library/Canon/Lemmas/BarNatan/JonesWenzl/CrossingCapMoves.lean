/-
The local moves at caps hold for both crossing families.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingFamilies
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation

/-!
# The cap moves of the two crossing families

Far commutation, the passage of a crossing past a cap, the pair move and the kink make both
crossing families instances of `BarNatan.CrossingFamily.CapMoves`, so slides hold for them.

## Main results

* `BarNatan.upFamily_capMoves`, `BarNatan.downFamily_capMoves`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R] {n : ℕ}

/-- **The cap moves of the family of the twist complexes.** -/
theorem upFamily_capMoves :
    CrossingFamily.CapMoves (Or.inl rfl) (upFamily R n) (upFamily R (n - 2)) where
  far j l h := (nonempty_stackComplex_far (R := R) (Or.inl rfl) (Nat.add_lt_of_lt_sub l.isLt)
      (Nat.add_lt_of_lt_sub j.isLt) h true true (-1) (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) ((upFamily R n).bdd j)
      ((upFamily R n).bdd l)).map HomotopyEquiv.ofIso
  farCap i hi j j' h r t := (nonempty_stackComplex_farCap (R := R) (Or.inl rfl) hi
      (Nat.add_lt_of_lt_sub j.isLt) (Nat.add_lt_of_lt_sub j'.isLt) h true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) r t ((upFamily R n).bdd j)
      ((upFamily R (n - 2)).bdd j')).map HomotopyEquiv.ofIso
  pair i hi j i' hi' h := by
    subst hi'
    exact nonempty_pairMove_oneSummand (Or.inl rfl) true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) hi (Nat.add_lt_of_lt_sub j.isLt) h
      ((upFamily R n).bdd i') ((upFamily R n).bdd j) (by norm_num) (by norm_num)
  kink i hi i' hi' := by
    subst hi'
    exact nonempty_kink_oneSummand (Or.inl rfl) true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) hi ((upFamily R n).bdd i') rfl (by norm_num)

/-- **The cap moves of the family lowering the degree.** -/
theorem downFamily_capMoves :
    CrossingFamily.CapMoves (Or.inr rfl) (downFamily R n) (downFamily R (n - 2)) where
  far j l h := (nonempty_stackComplex_far (R := R) (Or.inr rfl) (Nat.add_lt_of_lt_sub l.isLt)
      (Nat.add_lt_of_lt_sub j.isLt) h false false 0 0
      (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)
      (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) ((downFamily R n).bdd j)
      ((downFamily R n).bdd l)).map HomotopyEquiv.ofIso
  farCap i hi j j' h r t := (nonempty_stackComplex_farCap (R := R) (Or.inr rfl) hi
      (Nat.add_lt_of_lt_sub j.isLt) (Nat.add_lt_of_lt_sub j'.isLt) h false 0
      (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) r t ((downFamily R n).bdd j)
      ((downFamily R (n - 2)).bdd j')).map HomotopyEquiv.ofIso
  pair i hi j i' hi' h := by
    subst hi'
    exact nonempty_pairMove_oneSummand (Or.inr rfl) false 0
      (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) hi (Nat.add_lt_of_lt_sub j.isLt) h
      ((downFamily R n).bdd i') ((downFamily R n).bdd j) (by norm_num) (by norm_num)
  kink i hi i' hi' := by
    subst hi'
    exact nonempty_kink_oneSummand (Or.inr rfl) false 0
      (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) hi ((downFamily R n).bdd i') rfl (by norm_num)

end BarNatan

end
