import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Bands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The turn along a socket

Along a socket the crossing takes up a short interval, read in a reparametrisation of the line.
A homeomorphism of the line commuting with whole turns takes this interval to the turns at which
the rim of a hole passes over the crossing square.

## Main definitions

* `DiscEmbedding.StageEmbedding.squareTurn`: the turn of the rim over a place of the square.

## Main results

* `DiscEmbedding.StageEmbedding.exists_socketTurn`: the turn along a socket.
-/

open Set Real Function

noncomputable section

namespace DiscEmbedding.StageEmbedding

/-- The turn of the point of the rim over the place `x` of the crossing square. -/
def squareTurn (x : ℝ) : ℝ := 1 / 4 - arctan (4 * x) / (2 * π)

theorem circlePoint_squareTurn (x : ℝ) :
    circlePoint (squareTurn x) = StageHandle.squareDir x := by
  have h : (2 * π * squareTurn x : ℝ) = π / 2 - arctan (4 * x) := by
    unfold squareTurn
    field_simp
    ring
  have hn : ‖(⟨x, 1 / 4⟩ : ℂ)‖ = √(1 + (4 * x) ^ 2) / 4 := by
    rw [Complex.norm_def, Complex.normSq_apply, show (1 + (4 * x) ^ 2 : ℝ) =
      4 ^ 2 * (x * x + 1 / 4 * (1 / 4)) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    ring
  have h0 : (0 : ℝ) < √(1 + (4 * x) ^ 2) := by positivity
  rw [circlePoint, StageHandle.squareDir, hn]
  refine Complex.ext ?_ ?_
  · rw [Complex.exp_ofReal_mul_I_re, h, cos_pi_div_two_sub, sin_arctan]
    simp
    field_simp
  · rw [Complex.exp_ofReal_mul_I_im, h, sin_pi_div_two_sub, cos_arctan]
    simp
    field_simp

theorem squareTurn_lt {a b : ℝ} (h : a < b) : squareTurn b < squareTurn a := by
  have := div_lt_div_of_pos_right (arctan_strictMono (show 4 * a < 4 * b by linarith))
    two_pi_pos
  unfold squareTurn
  linarith

theorem squareTurn_mem (x : ℝ) : squareTurn x ∈ Ioo (0 : ℝ) (1 / 2) := by
  have h1 : arctan (4 * x) / (2 * π) < 1 / 4 := by
    rw [div_lt_iff₀ two_pi_pos]; linarith [arctan_lt_pi_div_two (4 * x)]
  have h2 : -(1 / 4) < arctan (4 * x) / (2 * π) := by
    rw [lt_div_iff₀ two_pi_pos]; linarith [neg_pi_div_two_lt_arctan (4 * x)]
  unfold squareTurn
  constructor <;> linarith

/-- **The turn along a socket.** If the crossing takes up less than a whole turn, a homeomorphism
of the line commuting with whole turns reads it as the crossing square. -/
theorem exists_socketTurn (c : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hm : StrictMono φ) {η : ℝ}
    (hη : 0 < η) (hsmall : φ η - φ (-η) < 1) :
    ∃ L : ℝ → ℝ, Continuous L ∧ StrictMono L ∧ Surjective L ∧ (∀ t, L (t + 1) = L t + 1) ∧
      ∀ x, |x| ≤ 1 → L (c - φ (η * x)) = squareTurn x := by
  set α := squareTurn 1
  set β := squareTurn (-1)
  have hαβ : α < β := squareTurn_lt (by norm_num)
  have hβ1 : β < α + 1 := by linarith [(squareTurn_mem 1).1, (squareTurn_mem (-1)).2]
  set m := (1 - (φ η - φ (-η))) / (α + 1 - β) with hm_def
  have hmpos : 0 < m := div_pos (by linarith) (by linarith)
  let place : ℝ → ℝ := fun s => -tan (2 * π * (s - 1 / 4)) / 4
  have hplace : ∀ x, place (squareTurn x) = x := fun x => by
    have h : 2 * π * (squareTurn x - 1 / 4) = -arctan (4 * x) := by
      unfold squareTurn
      field_simp
      ring
    simp only [place, h, tan_neg, tan_arctan]
    ring
  have hIoo : ∀ s ∈ Icc α β, 2 * π * (s - 1 / 4) ∈ Ioo (-(π / 2)) (π / 2) := fun s hs => by
    have h1 := (squareTurn_mem 1).1
    have h2 := (squareTurn_mem (-1)).2
    constructor <;> nlinarith [pi_pos, hs.1, hs.2]
  have hplacec : ContinuousOn place (Icc α β) :=
    ((continuousOn_tan_Ioo.comp (by fun_prop) hIoo).neg).div_const 4
  have hplacem : StrictAntiOn place (Icc α β) := fun a ha b hb hab => by
    have := strictMonoOn_tan (hIoo a ha) (hIoo b hb)
      (mul_lt_mul_of_pos_left (by linarith : a - 1 / 4 < b - 1 / 4) two_pi_pos)
    simp only [place]
    linarith
  -- one turn
  let cl : ℝ → ℝ := fun s => max α (min s β)
  have hcl : ∀ s, cl s ∈ Icc α β := fun s =>
    ⟨le_max_left _ _, max_le hαβ.le (min_le_right _ _)⟩
  let k : ℝ → ℝ := fun s => c - φ (η * place (cl s)) + m * (s - cl s)
  have hkc : Continuous k := by
    refine (continuous_const.sub (hφ.comp (continuous_const.mul
      (hplacec.comp_continuous (by fun_prop) hcl)))).add (by fun_prop)
  have hkm : StrictMono k := fun a b hab => by
    have hle : cl a ≤ cl b := max_le_max le_rfl (min_le_min hab.le le_rfl)
    have hrest : a - cl a ≤ b - cl b := by
      simp only [cl, max_def, min_def]
      split_ifs <;> linarith
    simp only [k]
    rcases hle.eq_or_lt with he | hlt
    · rw [he] at hrest ⊢
      nlinarith
    · have := hm (mul_lt_mul_of_pos_left (hplacem (hcl a) (hcl b) hlt) hη)
      nlinarith
  have hkα : k α = c - φ η := by
    simp only [k, cl, min_eq_left hαβ.le, max_self, α, hplace, mul_one, sub_self, mul_zero,
      add_zero]
  have hk1 : k (α + 1) = k α + 1 := by
    rw [hkα]
    simp only [k, cl, min_eq_right hβ1.le, max_eq_right hαβ.le, β, hplace, hm_def, mul_neg,
      mul_one]
    rw [div_mul_cancel₀ _ (by linarith : α + 1 - squareTurn (-1) ≠ 0)]
    ring
  -- all turns
  let K : ℝ → ℝ := fun s => (⌊s - α⌋ : ℤ) + k (s - (⌊s - α⌋ : ℤ))
  have hfrac : ∀ s, s - (⌊s - α⌋ : ℤ) ∈ Ico α (α + 1) := fun s => by
    constructor <;> linarith [Int.floor_le (s - α), Int.lt_floor_add_one (s - α)]
  have hKm : StrictMono K := fun a b hab => by
    have hn : ⌊a - α⌋ ≤ ⌊b - α⌋ := Int.floor_mono (by linarith)
    simp only [K]
    rcases hn.eq_or_lt with he | hlt
    · rw [he]
      linarith [hkm (show a - (⌊b - α⌋ : ℤ) < b - (⌊b - α⌋ : ℤ) by linarith)]
    · have h1 : ((⌊a - α⌋ : ℤ) : ℝ) + 1 ≤ (⌊b - α⌋ : ℤ) := by exact_mod_cast hlt
      linarith [hkm (hfrac a).2, hkm.monotone (hfrac b).1]
  have hKs : Surjective K := fun a => by
    set n : ℤ := ⌊a - k α⌋
    have h1 : a - n ∈ Ico (k α) (k (α + 1)) := by
      rw [hk1]
      constructor <;> linarith [Int.floor_le (a - k α), Int.lt_floor_add_one (a - k α)]
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (by linarith : α ≤ α + 1) hkc.continuousOn
      (Ico_subset_Icc_self h1)
    have hu1 : u < α + 1 := lt_of_le_of_ne hu.2 fun h => h1.2.ne (by rw [← he, h])
    have hf : ⌊u + n - α⌋ = n := Int.floor_eq_iff.2 ⟨by linarith [hu.1], by linarith⟩
    exact ⟨u + n, by simp only [K, hf, add_sub_cancel_right, he]; ring⟩
  have hK1 : ∀ s, K (s + 1) = K s + 1 := fun s => by
    simp only [K, show s + 1 - α = s - α + 1 by ring, Int.floor_add_one]
    push_cast
    rw [show s + 1 - ((⌊s - α⌋ : ℤ) + 1 : ℝ) = s - (⌊s - α⌋ : ℤ) by ring]
    ring
  set e := StrictMono.orderIsoOfSurjective K hKm hKs
  have heK : ∀ s, e s = K s := fun s => rfl
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, e.symm.surjective, fun t => ?_,
    fun x hx => ?_⟩
  · rw [e.symm_apply_eq, heK, hK1, ← heK, e.apply_symm_apply]
  · obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have hI : squareTurn x ∈ Icc α β := ⟨(StrictAnti.antitone (fun _ _ => squareTurn_lt)) hx2,
      (StrictAnti.antitone (fun _ _ => squareTurn_lt)) hx1⟩
    have hf : ⌊squareTurn x - α⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by simp; exact hI.1, by simp; linarith [hI.2]⟩
    rw [e.symm_apply_eq, heK]
    simp only [K, hf, Int.cast_zero, sub_zero, zero_add, k, cl, min_eq_left hI.2,
      max_eq_right hI.1, hplace]
    ring

end DiscEmbedding.StageEmbedding
