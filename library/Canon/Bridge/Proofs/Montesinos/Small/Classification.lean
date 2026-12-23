/-
The classification of the rows without positive excess.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Clusters
import Canon.Bridge.Proofs.Montesinos.Small.DeletionCases
import Canon.Bridge.Proofs.Montesinos.Small.DihedralApart
import Canon.Bridge.Proofs.Montesinos.Small.NormalForm
import Canon.Bridge.Proofs.Montesinos.Small.Palindromic235
import Canon.Bridge.Proofs.Montesinos.Small.TwoHalves

/-!
# Rows without positive excess

Two rows of at least three fractions without positive excess whose standard diagrams are
Reidemeister equivalent have the same invariants.  The type `(2, 2, n)` is apart from the others;
within it colourings, the determinant and the phase leave a mirror pair with four dividing `n`.
The values in finite rings leave mirror pairs of the types `(2, 3, 4)` and `(2, 3, 5)` and one
pair of the type `(2, 4, 4)`.  Deleting a component, the sizes of the brackets and dihedral shadow
sums settle these.

## Main results

* `Montesinos.haveEqualInvariants_of_no_positive_excess`
-/

noncomputable section

namespace Montesinos

open Canon.RowBracket
open Diagram (montesinosOfRat)

/-- Rows of the type `(2, 2, n)` with equivalent codes have equal invariants. -/
theorem haveEqualInvariants_dihedral {e e' : ℤ} {n n' b b' : ℕ} (hn : 2 ≤ n) (hn' : 2 ≤ n')
    (hb : b.Coprime n) (hb' : b'.Coprime n')
    (h : (montesinosOfRat e [1 / 2, 1 / 2, (b : ℚ) / n]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' [1 / 2, 1 / 2, (b' : ℚ) / n']).toUnoriented) :
    HaveEqualInvariants e [1 / 2, 1 / 2, (b : ℚ) / n] e' [1 / 2, 1 / 2, (b' : ℚ) / n'] := by
  obtain ⟨y, hy, hyi⟩ := exists_twoHalves e hn hb
  obtain ⟨y', hy', hyi'⟩ := exists_twoHalves e' hn' hb'
  have hd := two_le_den_dihedral hn hb
  have hd' := two_le_den_dihedral hn' hb'
  have hy2 : 2 ≤ y.den := hy ▸ hn
  have hy2' : 2 ≤ y'.den := hy' ▸ hn'
  have hh : (montesinosOfRat 0 [y, 1 / 2, -1 / 2]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat 0 [y', 1 / 2, -1 / 2]).toUnoriented :=
    .trans _ _ _ (code_of_haveEqualInvariants (two_le_den_twoHalves hy2) hd hyi.symm)
      (.trans _ _ _ h (code_of_haveEqualInvariants hd' (two_le_den_twoHalves hy2') hyi'))
  rcases eq_or_eq_neg_of_twoHalves hy2 hy2' hh with rfl | ⟨rfl, h4⟩
  · exact hyi.trans hyi'.symm
  · exfalso
    refine not_reidemeisterEquiv_mirror_of_four_dvd h4 (.trans _ _ _ hh
      (code_of_haveEqualInvariants (two_le_den_twoHalves hy2') ?_ ⟨rfl, ?_, Or.inr ⟨2, ?_⟩⟩))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      exacts [hy2', den_half.2.ge, den_half.1.ge]
    · simp only [List.sum_cons, List.sum_nil]
      ring
    · simp [List.rotate]

/-- Of the families only the four halves start with two halves. -/
theorem ne_dihedral_of_mem_finiteForms {r : List ℚ} (h : r ∈ finiteForms) (x : ℚ) :
    r ≠ [1 / 2, 1 / 2, x] := by
  rintro rfl
  have h' : (List.take 2 [1 / 2, 1 / 2, x] = [1 / 2, 1 / 2] → [1 / 2, 1 / 2, x].length = 4) :=
    (by decide +kernel :
      ∀ r ∈ finiteForms, r.take 2 = [1 / 2, 1 / 2] → r.length = 4) _ h
  simpa using h' rfl

theorem sum_three (a b c : ℚ) : [a, b, c].sum = a + b + c := by
  simp only [List.sum_cons, List.sum_nil, add_zero, add_assoc]

/-- The pairs that the values leave are not equivalent. -/
theorem not_reidemeisterEquiv_exception {e e' : ℤ} {r r' : List ℚ}
    (hx : (e' = -e - 3 ∧ (r, r') ∈ mirrorPairs) ∨ ((r, r'), e' - e) ∈ eulerPairs)
    (hd : ∀ x ∈ r, 2 ≤ x.den) (hd' : ∀ x ∈ r', 2 ≤ x.den) :
    ¬(montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' r').toUnoriented := by
  intro h
  have hrel := related_of_code hd hd' h
  rcases hx with ⟨rfl, hx⟩ | hx
  · simp only [mirrorPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    have h5 := not_related_two_three_five e
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at h5
    obtain ⟨-, h12, h13, h14, h21, h22, h23, -⟩ := h5
    norm_num [palindromicRows] at h12 h13 h14 h21 h22 h23
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine not_reidemeisterEquiv_mirror_thirds (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl)
        e ?_
      exact .trans _ _ _ (code_of_haveEqualInvariants (by decide +kernel) hd
        ⟨rfl, by rw [sum_three, sum_three]; ring, Or.inr ⟨1, by decide +kernel⟩⟩)
        (.trans _ _ _ h
          (code_of_haveEqualInvariants hd' (by decide +kernel)
            ⟨rfl, by rw [sum_three, sum_three]; push_cast; ring, Or.inr ⟨1, by decide +kernel⟩⟩))
    · refine not_reidemeisterEquiv_mirror_thirds (a := 2) (b := 3) (Or.inr rfl) (Or.inr rfl)
        e ?_
      exact .trans _ _ _ (code_of_haveEqualInvariants (by decide +kernel) hd
        ⟨rfl, by rw [sum_three, sum_three]; ring, Or.inr ⟨1, by decide +kernel⟩⟩)
        (.trans _ _ _ h
          (code_of_haveEqualInvariants hd' (by decide +kernel)
            ⟨rfl, by rw [sum_three, sum_three]; push_cast; ring, Or.inr ⟨1, by decide +kernel⟩⟩))
    · by_cases he : e = -1
      · subst he; exact Dihedral.not_reidemeisterEquiv_mirror_seven h
      · exact h12 he hrel
    · by_cases he : e = -2
      · subst he; exact Dihedral.not_reidemeisterEquiv_mirror_seven (h.symm)
      · exact h23 he hrel
    · by_cases he : e = -4
      · subst he; exact Dihedral.not_reidemeisterEquiv_mirror_seventySeven h
      · exact h13 he hrel
    · by_cases he : e = 1
      · subst he; exact Dihedral.not_reidemeisterEquiv_mirror_seventySeven (h.symm)
      · exact h22 he hrel
    · by_cases he : e = -2 ∨ e = 0
      · rcases he with rfl | rfl
        exacts [Dihedral.not_reidemeisterEquiv_mirror_eleven h,
          Dihedral.not_reidemeisterEquiv_mirror_fortyNine h]
      · push Not at he
        exact h14 he.1 he.2 hrel
    · by_cases he : e = -1 ∨ e = -3
      · rcases he with rfl | rfl
        exacts [Dihedral.not_reidemeisterEquiv_mirror_eleven (h.symm),
          Dihedral.not_reidemeisterEquiv_mirror_fortyNine (h.symm)]
      · push Not at he
        exact h21 he.2 he.1 hrel
  · simp only [eulerPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨rfl, rfl⟩, he⟩ | ⟨⟨rfl, rfl⟩, he⟩
    · refine not_reidemeisterEquiv_quarters e (e' + 3) ?_
      exact .trans _ _ _ (code_of_haveEqualInvariants (by decide +kernel) hd
        ⟨rfl, by rw [sum_three, sum_three]; ring, Or.inl ⟨1, by decide +kernel⟩⟩)
        (.trans _ _ _ h
          (code_of_haveEqualInvariants hd' (by decide +kernel)
            ⟨rfl, by rw [sum_three, sum_three]; push_cast; ring, Or.inl ⟨2, by decide +kernel⟩⟩))
    · refine not_reidemeisterEquiv_quarters e' (e + 3) ?_
      exact .trans _ _ _ (code_of_haveEqualInvariants (by decide +kernel) hd'
        ⟨rfl, by rw [sum_three, sum_three]; ring, Or.inl ⟨1, by decide +kernel⟩⟩)
        (.trans _ _ _ h.symm
          (code_of_haveEqualInvariants hd (by decide +kernel)
            ⟨rfl, by rw [sum_three, sum_three]; push_cast; ring, Or.inl ⟨2, by decide +kernel⟩⟩))

/-- **The rows without positive excess.**  Equivalent standard diagrams have equal invariants. -/
theorem haveEqualInvariants_of_no_positive_excess {e e' : ℤ} {r r' : List ℚ} (hr : 3 ≤ r.length)
    (hr' : 3 ≤ r'.length) (hden : ∀ x ∈ r, 2 ≤ x.den) (hden' : ∀ x ∈ r', 2 ≤ x.den)
    (hA : hyperbolicExcess r ≤ 0) (hA' : hyperbolicExcess r' ≤ 0)
    (h : (montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' r').toUnoriented) :
    HaveEqualInvariants e r e' r' := by
  refine haveEqualInvariants_of_smallType (fun e e' r r' hs hs' hrow => ?_) hr hr' hden hden' hA
    hA' h
  have hd := hs.two_le_den
  have hd' := hs'.two_le_den
  have hcode : (montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' r').toUnoriented :=
    .trans _ _ _ (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e hd).symm))
      (.trans _ _ _ hrow (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e' hd'))))
  rcases mem_finiteForms_or_dihedral hs with hm | ⟨n, b, hn, hb, rfl⟩
  · rcases mem_finiteForms_or_dihedral hs' with hm' | ⟨n, b, hn, hb, rfl⟩
    · rcases eq_or_exception_of_related hm hm' (related_of_reidemeisterEquiv hrow) with
        ⟨rfl, rfl⟩ | hx
      · exact ⟨rfl, rfl, Or.inl (List.IsRotated.refl _)⟩
      · exact absurd hcode (not_reidemeisterEquiv_exception hx hd hd')
    · obtain ⟨n', b', -, -, -, -, rfl⟩ :=
        exists_eq_dihedral_of_reidemeisterEquiv hn hb hs hrow.symm
      exact absurd rfl (ne_dihedral_of_mem_finiteForms hm _)
  · obtain ⟨n', b', hn', -, -, hb', rfl⟩ :=
      exists_eq_dihedral_of_reidemeisterEquiv hn hb hs' hrow
    exact haveEqualInvariants_dihedral hn hn' hb hb' hcode

end Montesinos
