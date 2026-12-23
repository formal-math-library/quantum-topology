/-
How the leaves that replace a box are linked.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.LeafLinking
import Canon.Topology.Knot.Clasper.Basic

/-!
# The linking numbers of the leaves of a box

Each input leaf that replaces a box is linked once with the output leaf, and their linking number is
`1` if both run anticlockwise seen from above.

## Main results

* `ComplementaryLemmas.BoxLinking.isLinkingNumber_boxLeaf`: curves in the two leaves have linking number
  `1`.
* `ComplementaryLemmas.BoxLinking.exists_boxLeaf`: there are such curves.
-/

noncomputable section

open Clasper

namespace ComplementaryLemmas.BoxLinking

/-- A point of space with three real coordinates as a point of `ℂ × ℝ`. -/
def point (v : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ := (⟨v 0, v 1⟩, v 2)

/-- The curve runs once round the output leaf, anticlockwise seen from above. -/
def InOutput (r : ℝ) (A : ParametrizedKnot) : Prop :=
  ∀ z : Circle, point (A z) ∈ boxLeaf 2 ∧ A z 0 = 2 * r * (z : ℂ).re ∧ A z 1 = r * (z : ℂ).im

/-- The curve runs once round the input leaf `i`, anticlockwise seen from above. -/
def InInput (i : Fin 2) (r : ℝ) (B : ParametrizedKnot) : Prop :=
  ∀ z : Circle, point (B z) ∈ boxLeaf i.castSucc ∧ B z 0 = ![-1, 1] i + r * (z : ℂ).re ∧
    B z 1 = 1 + r * (z : ℂ).im

/-- **The linking number of the leaves of a box.** -/
theorem isLinkingNumber_boxLeaf (i : Fin 2) {r r' : ℝ} {A B : ParametrizedKnot} (hr : 0 < r)
    (hr' : 0 < r') (hA : InOutput r A) (hB : InInput i r' B) : A.IsLinkingNumber B 1 := by
  have e1 : A = LeafLinking.flat r hr.ne' :=
    LeafLinking.eq_flat _ fun z => ⟨(hA z).2.1, (hA z).2.2, (hA z).1.1⟩
  have hi : (![-1, 1] i : ℝ) ^ 2 = 1 := by fin_cases i <;> simp
  have h1 : ∀ z, B z 2 = 1 * (B z 0 - ![-1, 1] i) ∧
      81 / 400 ≤ (B z 0 - ![-1, 1] i) ^ 2 + (B z 1 - 1) ^ 2 ∧
      (B z 0 - ![-1, 1] i) ^ 2 + (B z 1 - 1) ^ 2 ≤ 1 / 4 := fun z => by
    have h2 := (hB z).1
    rw [one_mul]
    fin_cases i
    · show B z 2 = B z 0 - -1 ∧ 81 / 400 ≤ (B z 0 - -1) ^ 2 + (B z 1 - 1) ^ 2 ∧
        (B z 0 - -1) ^ 2 + (B z 1 - 1) ^ 2 ≤ 1 / 4
      rw [sub_neg_eq_add]
      exact h2
    · exact h2
  have e2 : B = LeafLinking.tilted (![-1, 1] i) 1 r' hr'.ne' :=
    LeafLinking.eq_tilted _ fun z => ⟨(hB z).2.1, (hB z).2.2, (h1 z).1⟩
  obtain ⟨h2, h3⟩ : 81 / 100 ≤ A 1 0 ^ 2 / 4 + A 1 1 ^ 2 ∧ A 1 0 ^ 2 / 4 + A 1 1 ^ 2 ≤ 1 :=
    (hA 1).1.2
  obtain ⟨-, h4, h5⟩ := h1 1
  rw [(hA 1).2.1, (hA 1).2.2] at h2 h3
  rw [(hB 1).2.1, (hB 1).2.2] at h4 h5
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, mul_one, mul_zero, add_zero,
    add_sub_cancel_left, sub_self] at h2 h3 h4 h5
  rw [e1, e2]
  refine LeafLinking.isLinkingNumber_flat_tilted hr hr' (by nlinarith) ?_ (.inl rfl) (by norm_num)
  rw [div_pow, div_pow, mul_pow, hi, div_add_div _ _ (by positivity) (by positivity),
    div_lt_one (by positivity)]
  have h6 : 9 / 20 ≤ r' := by nlinarith
  have h7 : r' ≤ 1 / 2 := by nlinarith
  have h8 : (1 - r') ^ 2 ≤ (11 / 20) ^ 2 := by nlinarith
  have h9 : 0 < r ^ 2 := by positivity
  nlinarith

/-- There are such curves in the two leaves. -/
theorem exists_boxLeaf (i : Fin 2) : ∃ A B, InOutput 1 A ∧ InInput i (1 / 2) B := by
  have hz (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  refine ⟨LeafLinking.flat 1 one_ne_zero, LeafLinking.tilted (![-1, 1] i) 1 (1 / 2) (by norm_num),
    fun z => ⟨?_, ?_, ?_⟩, fun z => ⟨?_, ?_, ?_⟩⟩
  · rw [LeafLinking.flat_apply]
    have := hz z
    refine ⟨rfl, ?_, ?_⟩
    · show _ ≤ (2 * 1 * (z : ℂ).re) ^ 2 / 4 + (1 * (z : ℂ).im) ^ 2
      nlinarith
    · show (2 * 1 * (z : ℂ).re) ^ 2 / 4 + (1 * (z : ℂ).im) ^ 2 ≤ _
      nlinarith
  · rw [LeafLinking.flat_apply]
    rfl
  · rw [LeafLinking.flat_apply]
    rfl
  · rw [LeafLinking.tilted_apply]
    have := hz z
    fin_cases i
    · refine ⟨?_, ?_, ?_⟩
      · show 1 * (1 / 2 * (z : ℂ).re) = -1 + 1 / 2 * (z : ℂ).re + 1
        ring
      · show _ ≤ (-1 + 1 / 2 * (z : ℂ).re + 1) ^ 2 + (1 + 1 / 2 * (z : ℂ).im - 1) ^ 2
        nlinarith
      · show (-1 + 1 / 2 * (z : ℂ).re + 1) ^ 2 + (1 + 1 / 2 * (z : ℂ).im - 1) ^ 2 ≤ _
        nlinarith
    · refine ⟨?_, ?_, ?_⟩
      · show 1 * (1 / 2 * (z : ℂ).re) = 1 + 1 / 2 * (z : ℂ).re - 1
        ring
      · show _ ≤ (1 + 1 / 2 * (z : ℂ).re - 1) ^ 2 + (1 + 1 / 2 * (z : ℂ).im - 1) ^ 2
        nlinarith
      · show (1 + 1 / 2 * (z : ℂ).re - 1) ^ 2 + (1 + 1 / 2 * (z : ℂ).im - 1) ^ 2 ≤ _
        nlinarith
  · rw [LeafLinking.tilted_apply]
    rfl
  · rw [LeafLinking.tilted_apply]
    rfl

end ComplementaryLemmas.BoxLinking
