/-
Three pairs of rows told apart by deleting the marked strand.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Reduction
import Canon.Bridge.Proofs.Montesinos.Small.RowErasure
import Canon.Bridge.Proofs.Montesinos.Small.States

/-!
# The rows that deletion tells from their mirror images

When a row of three tangles has a generating colouring by reflections and a mark and the mark can
only lie beside two clasps, deleting the marked strand leaves the closure of the third tangle with
`∞`, and a circle.  A link that is equivalent to it leaves an equivalent rest.  For a denominator
divisible by four and for the trefoil that rest is not related to its mirror image.

## Main results

* `Montesinos.not_reidemeisterEquiv_mirror_of_four_dvd`: `y, 1/2, -1/2` with `4 ∣ den y`.
* `Montesinos.not_reidemeisterEquiv_mirror_thirds`: the type `(2, 3, 4)`.
* `Montesinos.not_reidemeisterEquiv_quarters`: the type `(2, 4, 4)`.
-/

noncomputable section

namespace Montesinos

open Canon Canon.RowBracket
open Diagram (montesinosOfRat continuedFraction)

/-- Rows with equivalent codes whose marks can only lie beside two clasps have related tangles
between the reflections. -/
theorem related_of_erased {n : ℕ} (hn : 3 ≤ n) {e e' : ℤ} {a b c a' b' c' : ℚ}
    (hden : ∀ x ∈ [a, b, c], 2 ≤ x.den) (hden' : ∀ x ∈ [a', b', c'], 2 ≤ x.den) {l l' : List ℤ}
    (hgap : ∀ j < 3, (∀ hj : (j + 1) % 3 < [a, b, c].length,
        n ∣ ([a, b, c][(j + 1) % 3]'hj).den) →
      j = 1 ∧ l = continuedFraction c ∧ IsClasp (continuedFraction a) ∧
          IsClasp (continuedFraction b) ∨
        j = 2 ∧ l = continuedFraction a ∧ IsClasp (continuedFraction b) ∧
          IsClasp (continuedFraction c))
    (hgap' : ∀ j < 3, (∀ hj : (j + 1) % 3 < [a', b', c'].length,
        n ∣ ([a', b', c'][(j + 1) % 3]'hj).den) →
      j = 1 ∧ l' = continuedFraction c' ∧ IsClasp (continuedFraction a') ∧
          IsClasp (continuedFraction b') ∨
        j = 2 ∧ l' = continuedFraction a' ∧ IsClasp (continuedFraction b') ∧
          IsClasp (continuedFraction c'))
    (C : (montesinosOfRat e [a, b, c]).toUnoriented.Colouring (markedClass n))
    (hC : Subgroup.closure C.colours = ⊤)
    (h : (montesinosOfRat e [a, b, c]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' [a', b', c']).toUnoriented) : Related [l, []] [l', []] := by
  obtain ⟨C', hC', hE⟩ := h.exists_erasure_bracket isMarked_conj C
  obtain ⟨E, i, hi⟩ := UnorientedDiagram.exists_isErasure
    (montesinosOfRat e [a, b, c]).toUnoriented (C.erased IsMarked)
  obtain ⟨E', i', hi'⟩ := UnorientedDiagram.exists_isErasure
    (montesinosOfRat e' [a', b', c']).toUnoriented (C'.erased IsMarked)
  obtain ⟨k, hk⟩ := hE E E' i i' hi hi'
  rw [kauffmanBracket_erased hn hden hgap C hC hi,
    kauffmanBracket_erased hn hden' hgap' C' (hC'.trans hC) hi',
    mul_left_comm ((UnorientedDiagram.kinkUnit ^ k : _ˣ) : LaurentPolynomial ℤ) circleValue,
    mul_left_comm ((UnorientedDiagram.kinkUnit ^ k : _ˣ) : LaurentPolynomial ℤ) circleValue] at hk
  have hv := mul_left_cancel₀ circleValue_ne_zero (mul_left_cancel₀ circleValue_ne_zero hk)
  refine ⟨-e' + (k + e), fun A => value_eq_of_variableUnit ?_ A⟩
  rw [zpow_add, zpow_add, zpow_neg, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, ← hv,
    ← mul_assoc, Units.inv_mul, one_mul]

theorem isClasp_half : IsClasp (continuedFraction (1 / 2)) ∧ IsClasp (continuedFraction (-1 / 2)) ∧
    IsClasp (continuedFraction (1 / 4)) ∧ IsClasp (continuedFraction (-1 / 4)) :=
  ⟨⟨2, by simp, by decide +kernel⟩, ⟨-2, by simp, by decide +kernel⟩,
    ⟨4, by simp, by decide +kernel⟩, ⟨-4, by simp, by decide +kernel⟩⟩

/-- The row of a tangle of denominator divisible by four, a half and a negative half is not
equivalent to its mirror image. -/
theorem not_reidemeisterEquiv_mirror_of_four_dvd {y : ℚ} (hy : 4 ∣ y.den) :
    ¬(montesinosOfRat 0 [y, 1 / 2, -1 / 2]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat 0 [-y, -1 / 2, 1 / 2]).toUnoriented := by
  intro h
  have h4 : 4 ≤ y.den := Nat.le_of_dvd y.den_pos hy
  have h2 : (1 / 2 : ℚ).den = 2 ∧ (-1 / 2 : ℚ).den = 2 := by decide +kernel
  have hgap : ∀ {x u v : ℚ}, x.den = y.den → u.den = 2 → v.den = 2 →
      IsClasp (continuedFraction u) → IsClasp (continuedFraction v) →
      ∀ j < 3, (∀ hj : (j + 1) % 3 < [x, u, v].length, y.den ∣ ([x, u, v][(j + 1) % 3]'hj).den) →
      j = 1 ∧ continuedFraction x = continuedFraction v ∧ IsClasp (continuedFraction x) ∧
          IsClasp (continuedFraction u) ∨
        j = 2 ∧ continuedFraction x = continuedFraction x ∧ IsClasp (continuedFraction u) ∧
          IsClasp (continuedFraction v) := by
    intro x u v hx hu hv cu cv j hj hd
    refine Or.inr ⟨?_, rfl, cu, cv⟩
    by_contra hj2
    have := hd (by simp; omega)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact absurd (Nat.le_of_dvd (by norm_num) (hu ▸ this :)) (by omega)
    · exact absurd (Nat.le_of_dvd (by norm_num) (hv ▸ this :)) (by omega)
  obtain ⟨C, hC⟩ := exists_generating_colouring (e := 0) (y := y) (z := 1 / 2) (w := -1 / 2)
    (by omega) (by rw [h2.1]) (by rw [h2.2])
  have key := related_of_erased (by omega) ?_ ?_
    (hgap rfl h2.1 h2.2 isClasp_half.1 isClasp_half.2.1)
    (hgap (Rat.den_neg_eq_den y) h2.2 h2.1 isClasp_half.2.1 isClasp_half.1) C hC h
  · rw [Canon.RowBracket.continuedFraction_neg] at key
    obtain ⟨ε, hε, hf⟩ := Diagram.fraction_continuedFraction_eq y
    refine not_related_mirror_of_four_dvd ?_ ?_ key <;> rw [hf] <;> rcases hε with rfl | rfl <;>
      simp
    all_goals exact_mod_cast hy
  all_goals simp [h2]; omega

/-- The closures of the tangles `1/3` and `2/3` with `∞` are trefoils, not related to their mirror
images. -/
theorem not_related_mirror_thirds {l : List ℤ} (hl : l = [0, 3] ∨ l = [0, 1, 2]) :
    ¬Related [l, []] (negRow [l, []]) := by
  rintro ⟨k, hk⟩
  have h := hk (R := ZMod 19) ⟨2, 10, by decide, by decide⟩
  rw [← Int.mul_ediv_add_emod k 3, zpow_add, zpow_mul,
    show (-((⟨2, 10, by decide, by decide⟩ : (ZMod 19)ˣ) ^ 3)) ^ (3 : ℤ) = 1 by decide +kernel,
    one_zpow, one_mul] at h
  obtain h3 | h3 | h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  all_goals
    rw [h3] at h
    rcases hl with rfl | rfl <;> revert h <;> decide +kernel

/-- The row of a third, a half and a quarter is not equivalent to its mirror image. -/
theorem not_reidemeisterEquiv_mirror_of_quarter (e : ℤ) {x s : ℚ} (hx : x = 1 / 3 ∨ x = 2 / 3)
    (hs : s = 1 / 4 ∨ s = -1 / 4) :
    ¬(montesinosOfRat e [x, 1 / 2, s]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat (-e) [-x, -1 / 2, -s]).toUnoriented := by
  intro h
  obtain ⟨l, hl, hcf, hden, hden'⟩ : ∃ l, (l = [0, 3] ∨ l = [0, 1, 2]) ∧
      continuedFraction x = l ∧ x.den = 3 ∧ (-x).den = 3 := by
    rcases hx with rfl | rfl
    exacts [⟨_, Or.inl rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨_, Or.inr rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩]
  obtain ⟨cs, cs', hs4, hs4'⟩ : IsClasp (continuedFraction s) ∧ IsClasp (continuedFraction (-s)) ∧
      s.den = 4 ∧ (-s).den = 4 := by
    rcases hs with rfl | rfl
    · exact ⟨isClasp_half.2.2.1, by rw [← neg_div]; exact isClasp_half.2.2.2, by decide +kernel,
        by decide +kernel⟩
    · exact ⟨isClasp_half.2.2.2, by rw [neg_div, neg_neg]; exact isClasp_half.2.2.1,
        by decide +kernel, by decide +kernel⟩
  have h2 : (1 / 2 : ℚ).den = 2 ∧ (-1 / 2 : ℚ).den = 2 := by decide +kernel
  have hgap : ∀ {y u v : ℚ}, u.den = 2 → v.den = 4 → IsClasp (continuedFraction u) →
      IsClasp (continuedFraction v) →
      ∀ j < 3, (∀ hj : (j + 1) % 3 < [y, u, v].length, 3 ∣ ([y, u, v][(j + 1) % 3]'hj).den) →
      j = 1 ∧ continuedFraction y = continuedFraction v ∧ IsClasp (continuedFraction y) ∧
          IsClasp (continuedFraction u) ∨
        j = 2 ∧ continuedFraction y = continuedFraction y ∧ IsClasp (continuedFraction u) ∧
          IsClasp (continuedFraction v) := by
    intro y u v hu hv cu cv j hj hd
    refine Or.inr ⟨?_, rfl, cu, cv⟩
    by_contra hj2
    have := hd (by simp; omega)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · have := (hu ▸ this : 3 ∣ 2); omega
    · have := (hv ▸ this : 3 ∣ 4); omega
  obtain ⟨C, hC⟩ : ∃ C : (montesinosOfRat e [x, 1 / 2, s]).toUnoriented.Colouring (markedClass 3),
      Subgroup.closure C.colours = ⊤ :=
    hden ▸ exists_generating_colouring (by omega) (by rw [h2.1]) (by rw [hs4]; decide)
  have key := related_of_erased le_rfl ?_ ?_ (hgap h2.1 hs4 isClasp_half.1 cs)
    (hgap h2.2 hs4' isClasp_half.2.1 cs') C hC h
  · rw [hcf, Canon.RowBracket.continuedFraction_neg, hcf] at key
    exact not_related_mirror_thirds hl key
  all_goals simp [h2, hden, hden', hs4, hs4']

/-- The rows of the type `(2, 3, 4)` are not equivalent to their mirror images. -/
theorem not_reidemeisterEquiv_mirror_thirds {a b : ℚ} (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 3)
    (e : ℤ) :
    ¬(montesinosOfRat e [a / 3, 1 / 2, b / 4]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat (-e) [-a / 3, -1 / 2, -b / 4]).toUnoriented := by
  have hx : a / 3 = 1 / 3 ∨ a / 3 = 2 / 3 := ha.imp (congrArg (· / 3)) (congrArg (· / 3))
  rw [show -a / 3 = -(a / 3) from neg_div _ _, show -b / 4 = -(b / 4) from neg_div _ _]
  rcases hb with rfl | rfl
  · exact not_reidemeisterEquiv_mirror_of_quarter e hx (Or.inl rfl)
  intro h
  have hc : ∀ {e e' : ℤ} {r r' : List ℚ}, (∀ x ∈ r, 2 ≤ x.den) → (∀ x ∈ r', 2 ≤ x.den) →
      (e : ℚ) + r.sum = (e' : ℚ) + r'.sum → r.map Int.fract = r'.map Int.fract →
      (montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
        (montesinosOfRat e' r').toUnoriented :=
    fun hr hr' hsum hfr => code_of_haveEqualInvariants hr hr'
      ⟨by simpa using congrArg List.length hfr, hsum, Or.inl (hfr ▸ List.IsRotated.refl _)⟩
  refine not_reidemeisterEquiv_mirror_of_quarter (e + 1) hx (Or.inr rfl)
    ((hc ?_ ?_ ?_ ?_).trans _ _ _ (h.trans _ _ _ (hc ?_ ?_ ?_ ?_)))
  all_goals
    rcases ha with rfl | rfl <;> first
      | (norm_num; done)
      | (simp only [List.sum_cons, List.sum_nil]; push_cast; ring)

/-- The rows of the type `(2, 4, 4)` are not equivalent to their mirror images, whatever the
bands. -/
theorem not_reidemeisterEquiv_quarters (e e' : ℤ) :
    ¬(montesinosOfRat e [1 / 4, 1 / 2, 1 / 4]).toUnoriented.ReidemeisterEquiv
      (montesinosOfRat e' [-1 / 4, -1 / 2, -1 / 4]).toUnoriented := by
  intro h
  have hd : (1 / 4 : ℚ).den = 4 ∧ (-1 / 4 : ℚ).den = 4 ∧ (1 / 2 : ℚ).den = 2 ∧
      (-1 / 2 : ℚ).den = 2 := by decide +kernel
  have hgap : ∀ {x u : ℚ}, u.den = 2 → IsClasp (continuedFraction u) →
      IsClasp (continuedFraction x) →
      ∀ j < 3, (∀ hj : (j + 1) % 3 < [x, u, x].length, 4 ∣ ([x, u, x][(j + 1) % 3]'hj).den) →
      j = 1 ∧ continuedFraction x = continuedFraction x ∧ IsClasp (continuedFraction x) ∧
          IsClasp (continuedFraction u) ∨
        j = 2 ∧ continuedFraction x = continuedFraction x ∧ IsClasp (continuedFraction u) ∧
          IsClasp (continuedFraction x) := by
    intro x u hu cu cx j hj hd
    have := hd (by simp; omega)
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · have := (hu ▸ this : 4 ∣ 2); omega
    · exact Or.inl ⟨rfl, rfl, cx, cu⟩
    · exact Or.inr ⟨rfl, rfl, cu, cx⟩
  obtain ⟨C, hC⟩ : ∃ C : (montesinosOfRat e [1 / 4, 1 / 2, 1 / 4]).toUnoriented.Colouring
      (markedClass 4), Subgroup.closure C.colours = ⊤ :=
    hd.1 ▸ exists_generating_colouring (by rw [hd.1]; norm_num) (by rw [hd.2.2.1])
      (by rw [hd.1]; decide)
  have key := related_of_erased (by norm_num) (by decide +kernel) (by decide +kernel)
    (hgap hd.2.2.1 isClasp_half.1 isClasp_half.2.2.1)
    (hgap hd.2.2.2 isClasp_half.2.1 isClasp_half.2.2.2) C hC h
  rw [show continuedFraction (-1 / 4 : ℚ) = [0, -4] by decide +kernel,
    show continuedFraction (1 / 4 : ℚ) = [0, 4] by decide +kernel] at key
  exact not_related_mirror_of_four_dvd (l := [0, 4]) (by decide) (by decide) key

end Montesinos
