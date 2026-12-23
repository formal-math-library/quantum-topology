/-
Commutations with trivial hexagon weight, in matrix form.
-/
import Canon.Lemmas.Dowlin.CommuteRow
import Canon.Lemmas.Dowlin.WeightedMatrix

/-!
# Commutations of lines with disjoint spans

The hexagon weight of a commutation is one as soon as the weights of the two lines other than one
lie in complementary arcs, so that the commutation is a homotopy equivalence.

## Main declarations

* `Grid.hexWeight_eq_one`.
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The hexagon weight is one when the column `i` has weight one in the rows from `ra` to `rb` and
the column `j` in the rows from `rb` to `ra`. -/
theorem hexWeight_eq_one {w : Fin n × Fin n → A} {i j ra rb : Fin n} (hij : (i : ℕ) + 1 = j)
    (hab : ra ≠ rb) (hi : ∀ ρ, InArc ra rb ρ → w (i, ρ) = 1)
    (hj : ∀ ρ, InArc rb ra ρ → w (j, ρ) = 1) : hexWeight w i j ra rb = 1 := by
  refine prod_eq_one fun p _ => ?_
  obtain ⟨c, h⟩ := p
  have hv : vAnnulus i j (c, h) = if c = i then 1 else 0 := by
    unfold vAnnulus
    simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    split_ifs <;> omega
  have hcomp := arcInd_compl hab h
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  by_cases hci : c = i
  · by_cases ha : InArc ra rb h
    · subst hci
      rw [hi h ha, one_pow]
    · rw [if_pos hci, hci] at hv
      have : (vAnnulus i j + colShift i j rb ra) (c, h) = 0 := by
        simp only [Pi.add_apply, hci, hv, colShift, if_true, if_neg hne]
        rw [arcInd_of_not_inArc ha] at hcomp
        linarith
      rw [this]
      simp
  · by_cases hcj : c = j
    · by_cases ha : InArc rb ra h
      · subst hcj
        rw [hj h ha, one_pow]
      · rw [if_neg hci, hcj] at hv
        have : (vAnnulus i j + colShift i j rb ra) (c, h) = 0 := by
          simp only [Pi.add_apply, hcj, hv, colShift, if_true, if_neg hne.symm,
            arcInd_of_not_inArc ha]
          ring
        rw [this]
        simp
    · have : (vAnnulus i j + colShift i j rb ra) (c, h) = 0 := by
        simp [hv, colShift, hci, hcj]
      rw [this]
      simp

end Grid
