import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Fields
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Cutting a displacement of the square into small moves

A small displacement is reached from the identity through finitely many displacements, each of
which differs from the one before on one small box only: the displacement is clamped between
growing maxima of low cones.

## Main results

* `BordismPresentation.StringNets.exists_fragments`: the intermediate displacements.
-/

namespace BordismPresentation.StringNets

open Set
open _root_.BordismPresentation.StringNet
open scoped NNReal

/-- The maximum of zero and the first `j` cones of slope a quarter over the centres `a i` with
heights `l i`. -/
noncomputable def coneMax (a : ℕ → ℂ) (l : ℕ → ℝ) : ℕ → ℂ → ℝ
  | 0, _ => 0
  | j + 1, x => max (coneMax a l j x) (l j - boxDist (a j) x / 4)

theorem coneMax_nonneg (a : ℕ → ℂ) (l : ℕ → ℝ) (j : ℕ) (x : ℂ) : 0 ≤ coneMax a l j x := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_max_left _ _)

theorem le_coneMax (a : ℕ → ℂ) (l : ℕ → ℝ) {i j : ℕ} (hij : i < j) (x : ℂ) :
    l i - boxDist (a i) x / 4 ≤ coneMax a l j x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    exacts [(ih h).trans (le_max_left _ _), le_max_right _ _]

theorem isTameFun_coneMax (a : ℕ → ℂ) (l : ℕ → ℝ) (j : ℕ) :
    IsTameFun (1 / 4) (coneMax a l j) := by
  induction j with
  | zero => exact IsTameFun.const 0
  | succ j ih =>
    refine ih.max ?_
    simpa [div_eq_inv_mul, sub_eq_add_neg] using
      ((isTameFun_boxDist (a j)).const_mul (c := -1 / 4) (K' := 1 / 4) (by norm_num)).const_add
          (l j)

/-- Centres of a grid of mesh `2ε` on the square, taken in rounds. -/
noncomputable def boxGrid (ε : ℝ) (N j : ℕ) : ℂ :=
  ⟨2 * ε * (j % (N * N) % N : ℕ), 2 * ε * (j % (N * N) / N : ℕ)⟩

theorem exists_gridPoint {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 / (2 * ε) < N) {x : ℂ}
    (hx : x ∈ unitSquare) (m : ℕ) :
    ∃ j, m * (N * N) ≤ j ∧ j < (m + 1) * (N * N) ∧ boxDist (boxGrid ε N j) x ≤ 2 * ε := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h
    exact lt_irrefl _ ((div_pos one_pos (by positivity : (0 : ℝ) < 2 * ε)).trans
        (by simpa using hN))
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p < N, |t - 2 * ε * (p : ℕ)| ≤ 2 * ε := by
    intro t ht
    refine ⟨⌊t / (2 * ε)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (div_nonneg ht.1 (by positivity))]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right ht.2 (by positivity)) hN
    · have h1 := Nat.floor_le (div_nonneg ht.1 (by positivity : (0 : ℝ) ≤ 2 * ε))
      have h2 := Nat.lt_floor_add_one (t / (2 * ε))
      rw [le_div_iff₀ (by positivity)] at h1
      rw [div_lt_iff₀ (by positivity)] at h2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨p, hp, hpt⟩ := key x.re hx.1
  obtain ⟨q, hq, hqt⟩ := key x.im hx.2
  have hlt : q * N + p < N * N := by nlinarith
  refine ⟨m * (N * N) + (q * N + p), Nat.le_add_right _ _, by linarith, ?_⟩
  have e : (m * (N * N) + (q * N + p)) % (N * N) = q * N + p := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp only [boxGrid, e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
  rw [show (q * N + p) / N = q by
    rw [mul_comm, Nat.mul_add_div hN0, Nat.div_eq_of_lt hp, add_zero]]
  exact max_le hpt hqt

/-- **Fragments of a displacement.** -/
theorem exists_fragments {f g : ℂ → ℝ} (hf : IsTameFun (1 / 4) f) (hg : IsTameFun (1 / 4) g)
    (hf0 : ∀ x, x ∉ openUnitSquare → f x = 0) (hg0 : ∀ x, x ∉ openUnitSquare → g x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (F : ℕ → ℂ ≃ₜ ℂ) (c : ℕ → ℂ), (∀ j, IsPlaneAut (F j)) ∧ (∀ x, F 0 x = x) ∧
      (∀ x, F n x = disp f g x) ∧
      (∀ j x, boxDist x (F j x) ≤ max |f x| |g x|) ∧
      (∀ j x y, dist x y ≤ 2 * dist (F j x) (F j y)) ∧
      ∀ j y, 32 * ε ≤ boxDist (c j) y → F (j + 1) ((F j).symm y) = y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε))
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D ∧ |g x| ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_unitSquare.image
      (hf.continuous.abs.max hg.continuous.abs)).bddAbove
    refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ unitSquare
    · have h := hD (mem_image_of_mem _ hx)
      exact ⟨(le_max_left |f x| |g x|).trans (h.trans (le_max_left _ _)),
        (le_max_right |f x| |g x|).trans (h.trans (le_max_left _ _))⟩
    · simp [hf0 x fun h => hx (openUnitSquare_subset h),
        hg0 x fun h => hx (openUnitSquare_subset h)]
  obtain ⟨M, hM⟩ := exists_nat_ge (D / ε + 1)
  let a : ℕ → ℂ := boxGrid ε N
  let l : ℕ → ℝ := fun j => ((j / (N * N) : ℕ) + 1) * ε
  let T : ℕ → ℂ → ℝ := coneMax a l
  have hT0 : ∀ j x, 0 ≤ T j x := coneMax_nonneg a l
  have hfloor : ∀ m j, (m + 1) * (N * N) ≤ j → ∀ x ∈ unitSquare, (m + 1 / 2) * ε ≤ T j x := by
    intro m j hj x hx
    obtain ⟨i, hi, hi', hd⟩ := exists_gridPoint hε hN hx m
    refine le_trans ?_ (le_coneMax a l (hi'.trans_le hj) x)
    have hdiv : i / (N * N) = m := Nat.div_eq_of_lt_le hi hi'
    simp only [l, a, hdiv]
    linarith
  have hz : ∀ (p : ℂ → ℝ), (∀ x, x ∉ openUnitSquare → p x = 0) → ∀ j x, x ∉ openUnitSquare →
      clampTo (T j x) (p x) = 0 := fun p hp j x hx => by
    rw [hp x hx]; exact clampTo_of_abs_le (by simpa using hT0 j x)
  choose F hF hFd hFb using fun j => exists_isPlaneAut_disp (hf.clamp (isTameFun_coneMax a l j))
    (hg.clamp (isTameFun_coneMax a l j)) (hz f hf0 j) (hz g hg0 j)
  have hsame : ∀ j x, 8 * ε ≤ boxDist (a j) x → F (j + 1) x = F j x := by
    intro j x hx
    rw [hFd, hFd]
    by_cases hxs : x ∈ unitSquare
    swap
    · have hxo : x ∉ openUnitSquare := fun h => hxs (openUnitSquare_subset h)
      simp only [T] at hz
      simp only [disp, hz f hf0 _ x hxo, hz g hg0 _ x hxo]
    suffices h : T (j + 1) x = T j x by simp only [T] at h; simp only [disp, h]
    refine max_eq_left ?_
    rcases Nat.eq_zero_or_pos (j / (N * N)) with h0 | h0
    · refine le_trans ?_ (hT0 j x)
      simp only [l, h0, Nat.cast_zero]
      linarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h0
      have := hfloor m j ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero fun e => by
        simp [e] at h0)).1 (by omega)) x hxs
      refine le_trans ?_ this
      simp only [l, hm]
      push_cast
      linarith
  refine ⟨(M + 1) * (N * N), F, fun j => F j (a j), hF, fun x => ?_, fun x => ?_, fun j x => ?_,
    fun j x y => (hFb j x y).1, fun j y hy => ?_⟩
  · simp [hFd, disp, coneMax, clampTo_zero_left]
  · rw [hFd]
    by_cases hxs : x ∈ unitSquare
    · have hb : D ≤ T ((M + 1) * (N * N)) x := by
        refine le_trans ?_ (hfloor M _ le_rfl x hxs)
        have h := (le_sub_iff_add_le.2 hM)
        rw [div_le_iff₀ hε] at h
        nlinarith
      simp only [T] at hb
      simp [disp, clampTo_of_abs_le ((hD x).1.trans hb), clampTo_of_abs_le ((hD x).2.trans hb)]
    · have hxo : x ∉ openUnitSquare := fun h => hxs (openUnitSquare_subset h)
      have hc : ∀ t, 0 ≤ t → clampTo t 0 = 0 := fun t ht => clampTo_of_abs_le (by simpa using ht)
      simp only [disp, hf0 x hxo, hg0 x hxo, hc _ (coneMax_nonneg _ _ _ _)]
  · rw [hFd, dist_disp_self]
    exact max_le_max (abs_clampTo_le_abs (hT0 j x) _) (abs_clampTo_le_abs (hT0 j x) _)
  · by_contra hne
    have hlt : boxDist (a j) ((F j).symm y) < 8 * ε := by
      by_contra h
      exact hne ((hsame j _ (not_lt.1 h)).trans ((F j).apply_symm_apply y))
    have h1 := (hFb j ((F j).symm y) (a j)).2
    rw [(F j).apply_symm_apply] at h1
    linarith [boxDist_le_dist (F j (a j)) y, dist_le_two_mul_boxDist (a j) ((F j).symm y)]

end BordismPresentation.StringNets
