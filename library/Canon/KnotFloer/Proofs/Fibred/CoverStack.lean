/-
The stack of slabs and tubes of a sheet in a cyclic cover.
-/
import Canon.KnotFloer.Proofs.Fibred.CoverSheet

/-!
# Stacks in a cyclic cover

Let `ψ` have the angle `c + ε t` in the cover of the open side given by `φ`, let an open germ
make the slab and tube inclusions of the sheet equivalences, and let `β` be bounded below,
integral off the tube and, in the tube, integral or with the angle less `β` off the width `a` of
all integers.  Then the band of `c + ε t - β` about an integer with the germ is an equivalence
into this with everything above it.

## Main results

* `FarFloer.FibredDetection.isGroupoidEquiv_coverStack`
-/

noncomputable section

open Set Topology Real unitInterval
open scoped Manifold

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {φ ψ : N → ℂ} {c : N → ℝ} {ε : ℝ}

/-- A continuous function on a path that misses a value stays on the side of its start. -/
private theorem lt_of_path_ne {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {r : ℝ} {x y : X} (p : Path x y) (hne : ∀ t, f (p t) ≠ r) (hx : r < f x) (t : I) :
    r < f (p t) := by
  by_contra! hle
  obtain ⟨u, hu⟩ := intermediate_value_univ t 0 (hf.comp p.continuous)
    (show r ∈ Icc ((f ∘ p) t) ((f ∘ p) 0) from ⟨hle, by simpa using hx.le⟩)
  exact hne u hu

variable (hε : ε = 1 ∨ ε = -1) (hc : ContinuousOn c {x | 0 < h x})
  (hψ : ∀ q ∈ sideCover h φ,
    ψ q.1 = Complex.exp (((2 * π * (c q.1 + ε * q.2) : ℝ) : ℂ) * Complex.I))

include hε hc hψ

omit hε hc in
omit [TopologicalSpace N] in
/-- Where the moved angle is within `a` of an integer, so is the angle of the sheet, and the moved
function is integral. -/
theorem exists_int_of_movedAngle {β : N → ℝ} {a : ℝ}
    (hout : ∀ x, 0 < h x → 2 * π * a ≤ |(ψ x).arg| → ∃ i : ℤ, β x = i)
    (hin : ∀ x, 0 < h x → |(ψ x).arg| < 2 * π * a → (∃ i : ℤ, β x = i) ∨
      ∃ i : ℤ, (i : ℝ) + a < (ψ x).arg / (2 * π) - β x ∧
        (ψ x).arg / (2 * π) - β x < i + 1 - a)
    (q : sideCover h φ) (j : ℤ) (hq : |c q.1.1 + ε * q.1.2 - β q.1.1 - j| ≤ a) :
    ∃ i : ℤ, β q.1.1 = i := by
  rcases le_or_gt (2 * π * a) |(ψ q.1.1).arg| with hlt | hlt
  · exact hout _ q.2.1 hlt
  refine (hin _ q.2.1 hlt).resolve_right ?_
  rintro ⟨i, h1, h2⟩
  have hn : ‖ψ q.1.1‖ = 1 := norm_eq_one_of_sideCover hψ q
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((exp_turns_arg hn).trans (hψ _ q.2))
  have h3 := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h3
  simp at h3
  have h4 : (ψ q.1.1).arg / (2 * π) = c q.1.1 + ε * q.1.2 + k :=
    mul_left_cancel₀ two_pi_pos.ne' (by field_simp at h3 ⊢; linarith)
  obtain ⟨h5, h6⟩ := abs_le.1 hq
  have h7 : ((i - k : ℤ) : ℝ) < j := by push_cast; linarith
  have h8 : (j : ℝ) < ((i - k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h9 : i - k < j := by exact_mod_cast h7
  have h10 : j < i - k + 1 := by exact_mod_cast h8
  omega

/-- **The stack in the cover.** -/
theorem isGroupoidEquiv_coverStack [Nonempty (sideCover h φ)] (hn : ∀ x, 0 < h x → ‖φ x‖ = 1)
    (hψc : ContinuousOn ψ {x | 0 < h x}) {U : Set N} (hU : IsOpen U) {a : ℝ} (ha : 0 < a)
    (ha' : a < 1 / 4)
    (hslab : IsGroupoidEquiv ({x | 0 < h x ∧ ψ x ≠ 1} ∩
      ({x | 0 < (ψ x).arg ∧ (ψ x).arg < 2 * π * a} ∪ U)) {x | 0 < h x ∧ ψ x ≠ 1})
    (htube : IsGroupoidEquiv ({x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a} ∩
      ({x | (ψ x).arg < 0} ∪ U)) {x | 0 < h x ∧ |(ψ x).arg| < 2 * π * a})
    {β : N → ℝ} (hβ : ContinuousOn β {x | 0 < h x}) {C : ℝ} (hC : ∀ x, 0 < h x → C ≤ β x)
    (hout : ∀ x, 0 < h x → 2 * π * a ≤ |(ψ x).arg| → ∃ i : ℤ, β x = i)
    (hin : ∀ x, 0 < h x → |(ψ x).arg| < 2 * π * a → (∃ i : ℤ, β x = i) ∨
      ∃ i : ℤ, (i : ℝ) + a < (ψ x).arg / (2 * π) - β x ∧
        (ψ x).arg / (2 * π) - β x < i + 1 - a) (m : ℤ) :
    IsGroupoidEquiv ({q : sideCover h φ | |c q.1.1 + ε * q.1.2 - β q.1.1 - m| < a} ∪
        {q | q.1.1 ∈ U})
      ({q | (m : ℝ) < c q.1.1 + ε * q.1.2 - β q.1.1} ∪
        ({q | |c q.1.1 + ε * q.1.2 - β q.1.1 - m| < a} ∪ {q | q.1.1 ∈ U})) := by
  set T : sideCover h φ → ℝ := fun q => c q.1.1 + ε * q.1.2
  set T' : sideCover h φ → ℝ := fun q => T q - β q.1.1
  have hTc : Continuous T := continuous_coverAngle hc
  have hT'c : Continuous T' := hTc.sub (hβ.comp_continuous
    (continuous_fst.comp continuous_subtype_val) fun q => q.2.1)
  have hkey := exists_int_of_movedAngle hψ hout hin
  -- the moved angle is no integer, and not at the distance `a` from one, in a slab
  have hslabne : ∀ (k : ℤ) (q : sideCover h φ), (k : ℝ) < T q → T q < k + 1 → T' q ≠ m := by
    intro k q h1 h2 he
    obtain ⟨i, hi⟩ := hkey q m (by
      show |T' q - m| ≤ a
      rw [he, sub_self, abs_zero]
      exact ha.le)
    have h3 : T q = ((m + i : ℤ) : ℝ) := by push_cast; simp only [T'] at he; linarith
    rw [h3] at h1 h2
    have h4 : k < m + i := by exact_mod_cast h1
    have h5 : m + i < k + 1 := by exact_mod_cast h2
    omega
  have hbandne : ∀ (k : ℤ) (q : sideCover h φ), |T q - k| < a → T' q ≠ m + a := by
    intro k q hq he
    obtain ⟨i, hi⟩ := hkey q m (by
      show |T' q - m| ≤ a
      rw [he, add_sub_cancel_left, abs_of_pos ha])
    obtain ⟨h1, h2⟩ := abs_lt.1 hq
    simp only [T'] at he
    rcases le_or_gt k (m + i) with h3 | h3
    · have h4 : (k : ℝ) ≤ (m : ℝ) + i := by exact_mod_cast h3
      linarith
    · have h4 : (m : ℝ) + i + 1 ≤ k := by exact_mod_cast h3
      linarith
  refine isGroupoidEquiv_stack (t := T) (U := {q : sideCover h φ | q.1.1 ∈ U})
    (T := {q | |T' q - m| < a}) (A := {q | (m : ℝ) < T' q})
    (V := fun k => {q | |T q - k| < a ∧ (m : ℝ) + a < T' q}) (n := ⌊(m : ℝ) + C⌋ - 1) hTc ha
    (hU.preimage (continuous_fst.comp continuous_subtype_val))
    (isOpen_lt (hT'c.sub continuous_const).abs continuous_const)
    (isOpen_lt continuous_const hT'c) (by linarith) (fun k => ?_) (fun k q hq => ?_) (fun k => ?_)
    (fun k q hq => ?_) (fun k => ?_) (fun k q hq => ?_) (fun k q hq => ?_) fun q hq => ?_
  · exact (isOpen_lt (hTc.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const hT'c)
  · exact ⟨show (m : ℝ) < T' q by linarith [hq.2], show T q < k + a by
      linarith [(abs_lt.1 hq.1).2]⟩
  · have h0 := (IsGroupoidEquiv.cover_slab hε hc hψ hn hψc ha (by linarith) hslab k).inter_saturated
      (W := {q | (m : ℝ) < T' q}) fun p hp hx t =>
        lt_of_path_ne hT'c p (fun u => hslabne k _ (hp u).1 (hp u).2) hx t
    rw [inter_comm {q : sideCover h φ | (m : ℝ) < T' q}, inter_right_comm]
    exact h0
  · obtain ⟨⟨hT0, hA⟩, -, hk⟩ := hq
    obtain ⟨i, hi⟩ := hkey q m (le_of_lt hT0)
    obtain ⟨-, h2⟩ := abs_lt.1 (show |T' q - m| < a from hT0)
    have hA' : (m : ℝ) < T q - β q.1.1 := hA
    simp only [T'] at h2
    show T q < k + a
    rcases le_or_gt (m + i) k with h3 | h3
    · have h4 : (m : ℝ) + i ≤ k := by exact_mod_cast h3
      linarith
    · have h4 : (k : ℝ) + 1 ≤ (m : ℝ) + i := by exact_mod_cast h3
      linarith [show T q < k + 1 from hk]
  · have h0 := (IsGroupoidEquiv.cover_band hε hc hψ hn hψc (by linarith) htube subset_rfl k
      ).inter_saturated (W := {q | (m : ℝ) + a < T' q}) fun p hp hx t =>
        lt_of_path_ne hT'c p (fun u => hbandne k _ (hp u).1) hx t
    convert h0 using 1
    · ext q
      simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hb, hA⟩, hor⟩
        have harg := coverAngle_eq_of_band hψ (by linarith : a ≤ 1 / 2) q hb
        refine ⟨⟨hb, ⟨q.2.1, ?_⟩, hor.imp (fun h' => ?_) id⟩, hA⟩
        · rw [harg, abs_mul, abs_of_pos two_pi_pos]
          exact mul_lt_mul_of_pos_left hb two_pi_pos
        · rw [harg]
          exact mul_neg_of_pos_of_neg two_pi_pos (sub_neg.2 h')
      · rintro ⟨⟨hb, -, hor⟩, hA⟩
        refine ⟨⟨hb, hA⟩, hor.imp (fun h' => ?_) id⟩
        rw [coverAngle_eq_of_band hψ (by linarith : a ≤ 1 / 2) q hb] at h'
        exact sub_neg.1 (neg_of_mul_neg_right h' two_pi_pos.le)
    · ext q
      simp only [mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨hb, hA⟩ => ⟨⟨hb, q.2.1, ?_⟩, hA⟩, fun h' => ⟨h'.1.1, h'.2⟩⟩
      rw [coverAngle_eq_of_band hψ (by linarith : a ≤ 1 / 2) q hb, abs_mul,
        abs_of_pos two_pi_pos]
      exact mul_lt_mul_of_pos_left hb two_pi_pos
  · exfalso
    linarith [(abs_lt.1 (show |T' q - m| < a from hq.1)).2,
      (show (m : ℝ) + a < T' q from hq.2.2)]
  · obtain ⟨hA, h1, h2⟩ := hq
    rcases lt_or_ge ((m : ℝ) + a) (T' q) with h3 | h3
    · exact .inl ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h3⟩
    · refine .inr (show |T' q - m| < a from abs_lt.2 ⟨?_, ?_⟩)
      · linarith [show (m : ℝ) < T' q from hA]
      · have h4 : T' q - m ≠ a := fun h' =>
          hbandne k q (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
        exact lt_of_le_of_ne (by linarith) h4
  · exfalso
    obtain ⟨hA, hlt⟩ := hq
    have h1 := Int.floor_le ((m : ℝ) + C)
    have h2 : T q < ((⌊(m : ℝ) + C⌋ - 1 : ℤ) : ℝ) + a := hlt
    push_cast at h2
    linarith [show (m : ℝ) < T q - β q.1.1 from hA, hC _ q.2.1]

end FarFloer.FibredDetection
