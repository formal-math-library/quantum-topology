/-
A criterion for the least weights of classes not to be linear near zero.
-/
import Canon.KnotFloer.Upsilon.Proofs.Lattice
import Canon.Lemmas.Grid.Concordance.LevelHat

/-!
# Bends of the least weights

The least weight of a class is at most a multiple of `t`, and for small `t` is at least
`t / 2` times every lower bound for the levels of hat cycles.  So if it is less than that at some
`t₀`, it is not linear on `(0, t₀]`.

## Main results

* `Grid.Diagram.not_affine_hasLevelClass`: the criterion.
-/

open Finset

namespace Grid.Diagram

variable {m : ℕ} {G : Diagram (m + 2)} {μ : Fin (m + 2)}

/-- **There is a class of weight at most a multiple of `t`.** -/
theorem exists_hasLevelClass_mul (G : Diagram (m + 2)) (μ : Fin (m + 2)) :
    ∃ B : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 2, G.HasLevelClass μ t (t / 2 * B) := by
  obtain ⟨z, hM, hd, ht⟩ := G.exists_cycle_topCoeff_eq_one
  refine ⟨univ.sup fun x => (G.totalAlexander x).natAbs, fun t hT => ⟨0, z, 0, hd, hM, ht,
    zero_mem _, fun x a _ => ?_⟩⟩
  have hA : (G.totalAlexander x - ∑ i, (a i : ℤ) + (0 : ℕ) : ℤ) ≤
      ((univ.sup fun x => (G.totalAlexander x).natAbs : ℕ) : ℤ) := by
    have h1 := Finset.le_sup (f := fun x => (G.totalAlexander x).natAbs) (Finset.mem_univ x)
    have h2 : (0 : ℤ) ≤ ∑ i, (a i : ℤ) := Finset.sum_nonneg fun i _ => by positivity
    omega
  have h1 := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hA)
    (by linarith [hT.1] : (0 : ℝ) ≤ t / 2)
  have h2 := mul_nonneg (by linarith [hT.2] : (0 : ℝ) ≤ 1 - t / 2)
    (Nat.cast_nonneg (α := ℝ) (a μ))
  push_cast at h1 ⊢
  linarith

/-- **The criterion for a bend.**  If the levels of hat cycles are at least `τ` and some class has
weight less than `t₀ / 2` times `τ` at `t₀`, the least weights are not linear up to `t₀`. -/
theorem not_affine_hasLevelClass (hG : ∀ i j, G.comp i = G.comp j) {τ : ℤ}
    (hτ : ∀ a, G.HasHatCycle μ a → τ ≤ a) {t₀ ε c : ℝ} (h0 : 0 < t₀) (hε : t₀ ≤ ε) (h2 : t₀ ≤ 2)
    (hc : G.HasLevelClass μ t₀ c) (hlt : c < t₀ / 2 * τ) :
    ¬ ∃ a b : ℝ, ∀ t s : ℝ, 0 < t → t ≤ ε → t ≤ 2 →
      IsLeast {r | G.HasLevelClass μ t r} s → -2 * s = a * t + b := by
  classical
  rintro ⟨a, b, hab⟩
  obtain ⟨B, hB⟩ := G.exists_hasLevelClass_mul μ
  obtain ⟨ν, -, hν⟩ := G.exists_continuous_isLeast_hasLevelClass hG μ
    ⟨t₀, ⟨h0.le, h2⟩, c, hc⟩
  set C : ℕ := univ.sup fun x => (2 * G.totalAlexander x - G.maslov x).natAbs
  have hC : ∀ x, |2 * G.totalAlexander x - G.maslov x| ≤ 2 * (C : ℤ) := fun x => by
    have h1 := Finset.le_sup (f := fun x => (2 * G.totalAlexander x - G.maslov x).natAbs)
      (Finset.mem_univ x)
    rw [Int.abs_eq_natAbs]
    omega
  set δ : ℝ := min t₀ (1 / ((B : ℝ) + C + 1)) with hδdef
  have hδ : 0 < δ := lt_min h0 (by positivity)
  -- the bounds near zero
  have hnear : ∀ t, 0 < t → t ≤ δ → -(B : ℝ) * t ≤ a * t + b ∧ a * t + b ≤ -(τ : ℝ) * t := by
    intro t ht htδ
    have ht₀ : t ≤ t₀ := htδ.trans (min_le_left _ _)
    obtain ⟨s, hs⟩ : ∃ s, IsLeast {r | G.HasLevelClass μ t r} s :=
      ⟨ν t, hν t ⟨ht.le, ht₀.trans h2⟩⟩
    have he := hab t s ht (ht₀.trans hε) (ht₀.trans h2) hs
    have hsB : s ≤ t / 2 * B := hs.2 (hB t ⟨ht.le, ht₀.trans h2⟩)
    have hsmall : t * ((B : ℝ) + C + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (htδ.trans (min_le_right _ _))
    have h3 := hτ _ (hs.1.hasHatCycle hG ht (ht₀.trans h2) hC (by linarith))
    rw [Int.le_floor, le_div_iff₀ ht] at h3
    constructor <;> linarith
  -- the constant term vanishes
  have hb : b = 0 := by
    by_contra hne
    set K : ℝ := |a + B| + |a + τ| + 1 with hKdef
    have hK : 0 < K := by positivity
    set t : ℝ := min δ (|b| / (2 * K)) with htdef
    have ht : 0 < t := lt_min hδ (div_pos (abs_pos.2 hne) (by positivity))
    have hsm : t * (2 * K) ≤ |b| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    obtain ⟨h1, h3⟩ := hnear t ht (min_le_left _ _)
    have e1 := mul_le_mul_of_nonneg_left (le_abs_self (a + (B : ℝ))) ht.le
    have e2 := mul_le_mul_of_nonneg_left (neg_abs_le (a + (τ : ℝ))) ht.le
    have e3 : 0 ≤ t * |a + (B : ℝ)| := by positivity
    have e4 : 0 ≤ t * |a + (τ : ℝ)| := by positivity
    rw [hKdef] at hsm
    rcases abs_cases b with ⟨hb, -⟩ | ⟨hb, -⟩ <;> nlinarith
  obtain ⟨-, h3⟩ := hnear δ hδ le_rfl
  rw [hb, add_zero] at h3
  have ha : a ≤ -(τ : ℝ) := le_of_mul_le_mul_right h3 hδ
  obtain ⟨s, hs⟩ : ∃ s, IsLeast {r | G.HasLevelClass μ t₀ r} s :=
    ⟨ν t₀, hν t₀ ⟨h0.le, h2⟩⟩
  have he := hab t₀ s h0 hε h2 hs
  have h4 : s ≤ c := hs.2 hc
  have h5 := mul_le_mul_of_nonneg_right ha h0.le
  linarith

end Grid.Diagram
