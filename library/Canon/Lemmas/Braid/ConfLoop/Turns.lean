/-
The holonomy of a loop of configurations that is turned rigidly is changed by full twists.
-/
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.ConfLoop.TorusHolonomy
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.Torus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Loops of configurations of the plane turned by whole turns

The points of the plane are read as radius and height by `a ↦ (re a, - im a)`.  A configuration
turned `k` times rigidly has the holonomy `dualGarside (N + 1) ^ ((N + 1) * k)`, the `k`-th power
of the full twist, and a loop turned `k` times in addition has the holonomy of the loop times this
power.

## Main results

* `Braid.holonomy_turns`: the holonomy of a rigidly turned configuration.
* `Braid.exists_holonomy_turns`: the holonomy of a turned loop.
-/

open Real Set

noncomputable section

namespace Braid

open ClosedBraid

variable {N : ℕ}

/-- A rotation number as a factor of the complex plane. -/
private def turn (k : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (k * θ * Complex.I)

/-- Whole turns do nothing. -/
private theorem turn_two_pi (k : ℤ) : turn k (2 * π) = 1 :=
  Complex.exp_eq_one_iff.2 ⟨k, by push_cast; ring⟩

/-- Turning by the angle zero does nothing. -/
private theorem turn_zero (k : ℤ) : turn k 0 = 1 := by
  simp [turn]

/-- Turning is continuous. -/
private theorem continuous_turn (k : ℤ) {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous fun x => turn k (f x) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp hf)).mul continuous_const)

/-- A point of the plane is determined by its real part and minus its imaginary part. -/
private theorem re_or_im_ne {a b : ℂ} (h : a ≠ b) : a.re ≠ b.re ∨ -a.im ≠ -b.im := by
  by_contra hc
  rw [not_or, not_ne_iff, not_ne_iff, neg_inj] at hc
  exact h (Complex.ext hc.1 hc.2)

/-- A slice of a continuous function of two variables is continuous. -/
private theorem continuous_slice {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (u : ℝ) : Continuous (f u) :=
  hf.comp (Continuous.prodMk_right u)

/-- The power `δ ^ n` of the dual Garside element on `n` strands is the full twist. -/
theorem dualGarside_pow_card (n : ℕ) : dualGarside n ^ n = garside n ^ 2 := by
  have h := garside_mul_torusBraid n (n : ℤ)
  rw [torusBraid_self, zpow_natCast, ← pow_succ', pow_succ] at h
  exact (mul_right_cancel h).symm

/-- The powers of the full twist are central. -/
theorem dualGarside_zpow_mul_mem_center (n : ℕ) (k : ℤ) :
    dualGarside n ^ ((n : ℤ) * k) ∈ Subgroup.center (BraidGroup n) := by
  rw [zpow_mul, zpow_natCast, dualGarside_pow_card]
  exact Subgroup.zpow_mem _ (garside_sq_mem_center n) k

/-- A braid conjugate to a power of the full twist is that power. -/
private theorem eq_of_isConj_dualGarside_pow {g : BraidGroup (N + 1)} {k : ℤ}
    (h : IsConj g (dualGarside (N + 1) ^ ((N + 1 : ℤ) * k))) :
    g = dualGarside (N + 1) ^ ((N + 1 : ℤ) * k) := by
  have hc : dualGarside (N + 1) ^ ((N + 1 : ℤ) * k) ∈ Subgroup.center (BraidGroup (N + 1)) := by
    exact_mod_cast dualGarside_zpow_mul_mem_center (N + 1) k
  obtain ⟨d, hd⟩ := isConj_iff.1 h.symm
  rw [Subgroup.mem_center_iff.1 hc d, mul_inv_cancel_right] at hd
  exact hd.symm

/-- The angle of a point of the evenly spaced configuration turned `k` times. -/
private def evenAngle (k : ℤ) (a : Fin (N + 1)) (θ : ℝ) : ℝ :=
  ((((N + 1 : ℤ) * k : ℤ) : ℝ) * θ + π + 2 * π * (a : ℕ)) / (N + 1 : ℕ)

/-- After a full turn the angles return up to full turns. -/
private theorem evenAngle_two_pi (k : ℤ) (a : Fin (N + 1)) :
    evenAngle k a (2 * π) = evenAngle k a 0 + k * (2 * π) := by
  simp only [evenAngle]
  push_cast
  field_simp
  ring

/-- The points of the configuration are at different angles. -/
private theorem eq_of_evenAngle {k : ℤ} {a b : Fin (N + 1)} {θ : ℝ} {j : ℤ}
    (h : evenAngle k a θ - evenAngle k b θ = j * (2 * π)) : a = b := by
  simp only [evenAngle] at h
  push_cast at h
  field_simp at h
  have hab : ((a : ℕ) : ℝ) - (b : ℕ) = j * (N + 1) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
    linear_combination h
  have hz : ((a : ℕ) : ℤ) - (b : ℕ) = j * (N + 1) := by exact_mod_cast hab
  have ha : (a : ℕ) < N + 1 := a.isLt
  have hb : (b : ℕ) < N + 1 := b.isLt
  have hj : j = 0 := by
    have hN : (0 : ℤ) < N + 1 := by positivity
    have h1 : j * (N + 1 : ℤ) < 1 * (N + 1) := by omega
    have h2 : (-1) * (N + 1 : ℤ) < j * (N + 1) := by omega
    have := lt_of_mul_lt_mul_right h1 hN.le
    have := lt_of_mul_lt_mul_right h2 hN.le
    omega
  rw [hj] at hz
  exact Fin.ext (by omega)

/-- An evenly spaced configuration on the unit circle that turns `k` times has the holonomy of
the `k`-th power of the full twist. -/
private theorem holonomy_even_turns (k : ℤ) :
    Holonomy (fun (a : Fin (N + 1)) θ => Real.sin (evenAngle k a θ))
      (fun (a : Fin (N + 1)) θ => Real.cos (evenAngle k a θ)) 0 (2 * π)
      (dualGarside (N + 1) ^ ((N + 1 : ℤ) * k)) := by
  set a₀ := trackParam (torusWidth (N + 1)) with ha₀
  have hδ0 := torusWidth_pos (Nat.succ_pos N)
  have hδ2 := torusWidth_le (Nat.succ_pos N)
  have h0 : 0 ≤ a₀ := trackParam_nonneg hδ0.le hδ2
  have h1 : a₀ < 1 := trackParam_lt_one hδ0 hδ2
  have hψc : ∀ a : Fin (N + 1), Continuous fun p : ℝ × ℝ => evenAngle k a p.2 := fun a => by
    unfold evenAngle; fun_prop
  have htrack := holonomy_torus N ((N + 1 : ℤ) * k)
  -- the stereographic circle, reached by undoing the spreading
  set U : ℝ → ℝ := fun u => max 0 (min u 1) * a₀ with hU
  have hU0 : ∀ u, 0 ≤ U u := fun u => mul_nonneg (le_max_left _ _) h0
  have hU1 : ∀ u, U u < 1 := fun u => by
    have : max 0 (min u 1) ≤ (1 : ℝ) := max_le zero_le_one (min_le_right _ _)
    calc U u ≤ 1 * a₀ := mul_le_mul_of_nonneg_right this h0
      _ < 1 := by rwa [one_mul]
  have hUc : Continuous fun p : ℝ × ℝ => U p.1 := by simp only [hU]; fun_prop
  have hRc : ∀ a : Fin (N + 1), Continuous fun p : ℝ × ℝ =>
      trackRadius (U p.1) (evenAngle k a p.2) := fun a => by
    unfold trackRadius trackU trackDen
    refine continuous_const.div ?_ fun p => (sqrt_two_sub_trackU_pos (hU0 _) (hU1 _) _).ne'
    refine continuous_const.sub (Continuous.div ?_ ?_ fun p => (trackDen_pos (hU0 _) (hU1 _) _).ne')
    all_goals (have := hψc a; fun_prop)
  have hZc : ∀ a : Fin (N + 1), Continuous fun p : ℝ × ℝ =>
      trackHeight (U p.1) (evenAngle k a p.2) := fun a => by
    have := hψc a
    unfold trackHeight trackV trackU trackDen
    refine Continuous.div ?_ ?_ fun p => (sqrt_two_sub_trackU_pos (hU0 _) (hU1 _) _).ne'
    · exact Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (trackDen_pos (hU0 _) (hU1 _) _).ne'
    · exact continuous_const.sub (Continuous.div (by fun_prop) (by fun_prop) fun p =>
        (trackDen_pos (hU0 _) (hU1 _) _).ne')
  obtain ⟨g, hg⟩ := exists_holonomy
    (r := fun (a : Fin (N + 1)) θ => trackRadius (U 0) (evenAngle k a θ))
    (z := fun (a : Fin (N + 1)) θ => trackHeight (U 0) (evenAngle k a θ))
    (fun a => continuous_slice (f := fun u θ => trackRadius (U u) (evenAngle k a θ)) (hRc a) 0)
    (fun a => continuous_slice (f := fun u θ => trackHeight (U u) (evenAngle k a θ)) (hZc a) 0)
    fun θ _ a b hab => by
      by_contra hc
      rw [not_or, not_ne_iff, not_ne_iff] at hc
      obtain ⟨j, hj⟩ := exists_int_of_track_eq (hU0 0) (hU1 0) hc.1 hc.2
      exact hab (eq_of_evenAngle hj)
  have hgeq : g = dualGarside (N + 1) ^ ((N + 1 : ℤ) * k) := by
    refine eq_of_isConj_dualGarside_pow ((@Holonomy.isConj_of_family _
      (fun u a θ => trackRadius (U u) (evenAngle k a θ))
      (fun u a θ => trackHeight (U u) (evenAngle k a θ)) 1) hRc hZc ?_ ?_ ?_ hg ?_)
    · intro u _ θ _ a b hab
      by_contra hc
      rw [not_or, not_ne_iff, not_ne_iff] at hc
      obtain ⟨j, hj⟩ := exists_int_of_track_eq (hU0 u) (hU1 u) hc.1 hc.2
      exact hab (eq_of_evenAngle hj)
    · exact fun u _ a => by simp [evenAngle_two_pi, trackRadius_add_int_mul_two_pi]
    · exact fun u _ a => by simp [evenAngle_two_pi, trackHeight_add_int_mul_two_pi]
    · have hU1' : U 1 = a₀ := by simp [hU]
      simp only [hU1']
      exact htrack
  -- the stereographic circle is straightened
  set lam : ℝ → ℝ := fun u => max 0 (min u 1) with hlam
  have hl0 : ∀ u, 0 ≤ lam u := fun u => le_max_left _ _
  have hl1 : ∀ u, lam u ≤ 1 := fun u => max_le zero_le_one (min_le_right _ _)
  set kap : ℝ → ℝ := fun u => lam u + (1 - lam u) * √2 with hkap
  have hkap0 : ∀ u, 0 < kap u := fun u => by
    have := one_lt_sqrt_two
    nlinarith [hl0 u, hl1 u]
  have hden : ∀ u ψ, 0 < √2 - lam u * Real.sin ψ := fun u ψ => by
    have := one_lt_sqrt_two
    nlinarith [hl0 u, hl1 u, Real.sin_le_one ψ]
  have hlc : Continuous fun p : ℝ × ℝ => lam p.1 := by simp only [hlam]; fun_prop
  set R : ℝ → Fin (N + 1) → ℝ → ℝ := fun u a θ =>
    kap u * (lam u + (1 - lam u) * Real.sin (evenAngle k a θ)) /
      (√2 - lam u * Real.sin (evenAngle k a θ)) with hR
  set Z : ℝ → Fin (N + 1) → ℝ → ℝ := fun u a θ =>
    kap u * Real.cos (evenAngle k a θ) / (√2 - lam u * Real.sin (evenAngle k a θ)) with hZ
  have hR' : ∀ a, Continuous fun p : ℝ × ℝ => R p.1 a p.2 := fun a => by
    have := hψc a
    simp only [hR, hkap]
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => (hden _ _).ne'
  have hZ' : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2 := fun a => by
    have := hψc a
    simp only [hZ, hkap]
    exact Continuous.div (by fun_prop) (by fun_prop) fun p => (hden _ _).ne'
  have hinj : ∀ u, ∀ θ, ∀ a b, a ≠ b → R u a θ ≠ R u b θ ∨ Z u a θ ≠ Z u b θ := by
    intro u θ a b hab
    by_contra hc
    rw [not_or, not_ne_iff, not_ne_iff] at hc
    obtain ⟨hr, hz⟩ := hc
    simp only [hR, hZ] at hr hz
    rw [div_eq_div_iff (hden u _).ne' (hden u _).ne'] at hr hz
    set s := Real.sin (evenAngle k a θ)
    set s' := Real.sin (evenAngle k b θ)
    have hs : kap u * (lam u ^ 2 + (1 - lam u) * √2) * (s - s') = 0 := by linear_combination hr
    have hd : kap u * (lam u ^ 2 + (1 - lam u) * √2) ≠ 0 := mul_ne_zero (hkap0 u).ne' <| by
      have := one_lt_sqrt_two
      nlinarith [hl0 u, hl1 u]
    have hs' : s = s' := sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_left hd)
    rw [hs'] at hz
    have hc' : Real.cos (evenAngle k a θ) = Real.cos (evenAngle k b θ) :=
      mul_left_cancel₀ (hkap0 u).ne' (mul_right_cancel₀ (hden u _).ne' hz)
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc' hs')
    exact hab (eq_of_evenAngle (j := j) (by rw [hj]; ring))
  obtain ⟨g', hg'⟩ := exists_holonomy (r := R 0) (z := Z 0)
    (fun a => continuous_slice (f := fun u => R u a) (hR' a) 0)
    (fun a => continuous_slice (f := fun u => Z u a) (hZ' a) 0) fun θ _ a b hab => hinj 0 θ a b hab
  have hsin : ∀ j : ℤ, ∀ x, Real.sin (x + j * (2 * π)) = Real.sin x := fun j x =>
    Real.sin_add_int_mul_two_pi x j
  have hgeq' : g' = g := by
    have h := (@Holonomy.isConj_of_family _ R Z 1) hR' hZ' (fun u _ θ _ => hinj u θ)
      (fun u _ a => by simp [hR, evenAngle_two_pi, hsin])
      (fun u _ a => by simp [hZ, evenAngle_two_pi, hsin, Real.cos_add_int_mul_two_pi]) hg'
      (hg.congr (fun a θ _ => by simp [hR, hlam, hkap, hU, trackRadius, trackU_zero])
        fun a θ _ => by simp [hZ, hlam, hkap, hU, trackHeight, trackU_zero, trackV_zero])
    rw [hgeq] at h ⊢
    exact eq_of_isConj_dualGarside_pow h
  rw [← hgeq, ← hgeq']
  refine hg'.congr (fun a θ _ => ?_) fun a θ _ => ?_ <;>
    simp [hR, hZ, hlam, hkap]

/-- **A configuration turned rigidly `k` times has the holonomy of the `k`-th power of the full
twist.** -/
theorem holonomy_turns (P : Fin (N + 1) → ℂ) (hP : Function.Injective P) (k : ℤ) :
    Holonomy (fun a θ => (Complex.exp (k * θ * Complex.I) * P a).re)
      (fun a θ => -(Complex.exp (k * θ * Complex.I) * P a).im) 0 (2 * π)
      (dualGarside (N + 1) ^ ((N + 1 : ℤ) * k)) := by
  set c : Fin (N + 1) → ℂ := fun a =>
    -Complex.I * Complex.exp (evenAngle k a 0 * Complex.I) with hc
  have hcinj : Function.Injective c := fun a b h => by
    simp only [hc] at h
    rw [mul_right_inj' (neg_ne_zero.2 Complex.I_ne_zero), Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨j, hj⟩ := h
    refine eq_of_evenAngle (k := k) (θ := 0) (j := j) ?_
    have := congrArg Complex.im hj
    simp at this
    linarith
  -- a path of configurations in a complex line
  set bad : Set ℂ := ⋃ (p : Fin (N + 1) × Fin (N + 1)),
    {l : ℂ | p.1 ≠ p.2 ∧ c p.1 + l * (P p.1 - c p.1) = c p.2 + l * (P p.2 - c p.2)} with hbad
  have hcount : bad.Countable := Set.countable_iUnion fun p => by
    refine Set.Subsingleton.countable fun l hl l' hl' => ?_
    obtain ⟨hne, h⟩ := hl
    obtain ⟨-, h'⟩ := hl'
    have h2 : (l - l') * ((P p.1 - c p.1) - (P p.2 - c p.2)) = 0 := by linear_combination h - h'
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · exfalso
      refine hne (hcinj ?_)
      linear_combination h - l * h3
  have h0 : (0 : ℂ) ∉ bad := by
    simp only [hbad, mem_iUnion, mem_ofPred_eq, zero_mul, add_zero]
    rintro ⟨p, hne, h⟩
    exact hne (hcinj h)
  have h1 : (1 : ℂ) ∉ bad := by
    simp only [hbad, mem_iUnion, mem_ofPred_eq, one_mul, add_sub_cancel]
    rintro ⟨p, hne, h⟩
    exact hne (hP h)
  obtain ⟨γ, hγ⟩ := (hcount.isPathConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).joinedIn 0 h0 1 h1
  set F : ℝ → Fin (N + 1) → ℝ → ℂ := fun u a θ =>
    turn k θ * (c a + γ.extend u * (P a - c a)) with hF
  have hFc : ∀ a, Continuous fun p : ℝ × ℝ => F p.1 a p.2 := fun a =>
    (continuous_turn k continuous_snd).mul (continuous_const.add
      ((γ.continuous_extend.comp continuous_fst).mul continuous_const))
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ a b, a ≠ b → F u a θ ≠ F u b θ := by
    intro u hu θ a b hab h
    have hb := hγ ⟨u, hu⟩
    rw [← γ.extend_apply hu] at hb
    refine hb (mem_iUnion.2 ⟨(a, b), hab, ?_⟩)
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) h
  have hre : ∀ a, Continuous fun p : ℝ × ℝ => (F p.1 a p.2).re := fun a =>
    Complex.continuous_re.comp (hFc a)
  have him : ∀ a, Continuous fun p : ℝ × ℝ => -(F p.1 a p.2).im := fun a =>
    (Complex.continuous_im.comp (hFc a)).neg
  obtain ⟨g, hg⟩ := exists_holonomy (r := fun a θ => (F 1 a θ).re)
    (z := fun a θ => -(F 1 a θ).im)
    (fun a => continuous_slice (f := fun u θ => (F u a θ).re) (hre a) 1)
    (fun a => continuous_slice (f := fun u θ => -(F u a θ).im) (him a) 1)
    fun θ _ a b hab => re_or_im_ne (hne 1 ⟨zero_le_one, le_rfl⟩ θ a b hab)
  have hg0 : Holonomy (fun a θ => (F 0 a θ).re) (fun a θ => -(F 0 a θ).im) 0 (2 * π)
      (dualGarside (N + 1) ^ ((N + 1 : ℤ) * k)) := by
    have e : ∀ a θ, F 0 a θ =
        -Complex.I * Complex.exp (evenAngle k a θ * Complex.I) := fun a θ => by
      simp only [hF, hc, γ.extend_zero, zero_mul, add_zero, turn]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      simp only [evenAngle]
      push_cast
      field_simp
      ring
    refine (holonomy_even_turns k).congr (fun a θ _ => ?_) fun a θ _ => ?_ <;>
      simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hg' : g = dualGarside (N + 1) ^ ((N + 1 : ℤ) * k) :=
    eq_of_isConj_dualGarside_pow ((@Holonomy.isConj_of_family _
      (fun u a θ => (F u a θ).re) (fun u a θ => -(F u a θ).im) 1) hre him
      (fun u hu θ _ a b hab => re_or_im_ne (hne u hu θ a b hab))
      (fun u _ a => by simp [hF, turn_two_pi, turn_zero])
      (fun u _ a => by simp [hF, turn_two_pi, turn_zero]) hg0 hg).symm
  rw [← hg']
  exact hg.congr (fun a θ _ => by simp [hF, turn, γ.extend_one])
    fun a θ _ => by simp [hF, turn, γ.extend_one]

/-- **The holonomy of a turned loop.**  If a loop of configurations of the plane with holonomy `g`
is turned `k` times in addition, its holonomy is conjugate to `g` times the `k`-th power of the
full twist. -/
theorem exists_holonomy_turns {σ : Equiv.Perm (Fin (N + 1))} {z : Fin (N + 1) → ℝ → ℂ}
    (hz : ∀ a, Continuous (z a)) (hinj : ∀ θ, Function.Injective fun a => z a θ)
    (hshift : ∀ a, z a (2 * π) = z (σ a) 0) {g : BraidGroup (N + 1)}
    (hg : Holonomy (fun a θ => (z a θ).re) (fun a θ => -(z a θ).im) 0 (2 * π) g) (k : ℤ) :
    ∃ g', Holonomy (fun a θ => (Complex.exp (k * θ * Complex.I) * z a θ).re)
        (fun a θ => -(Complex.exp (k * θ * Complex.I) * z a θ).im) 0 (2 * π) g' ∧
      IsConj (g * dualGarside (N + 1) ^ ((N + 1 : ℤ) * k)) g' := by
  set A : ℝ → ℝ → ℝ := fun u θ => (1 - u) * θ + u * max 0 (2 * θ - 2 * π) with hA
  set B : ℝ → ℝ → ℝ := fun u θ => (1 - u) * θ + u * min (2 * θ) (2 * π) with hB
  set F : ℝ → Fin (N + 1) → ℝ → ℂ := fun u a θ => turn k (A u θ) * z a (B u θ) with hF
  have hAc : Continuous fun p : ℝ × ℝ => A p.1 p.2 := by simp only [hA]; fun_prop
  have hBc : Continuous fun p : ℝ × ℝ => B p.1 p.2 := by simp only [hB]; fun_prop
  have hFc : ∀ a, Continuous fun p : ℝ × ℝ => F p.1 a p.2 := fun a =>
    (continuous_turn k hAc).mul ((hz a).comp hBc)
  have hre : ∀ a, Continuous fun p : ℝ × ℝ => (F p.1 a p.2).re := fun a =>
    Complex.continuous_re.comp (hFc a)
  have him : ∀ a, Continuous fun p : ℝ × ℝ => -(F p.1 a p.2).im := fun a =>
    (Complex.continuous_im.comp (hFc a)).neg
  have hne : ∀ u θ a b, a ≠ b → F u a θ ≠ F u b θ := fun u θ a b hab h =>
    hab (hinj _ (mul_left_cancel₀ (Complex.exp_ne_zero _) h))
  have hπ := pi_pos
  have hend : ∀ u a, F u a (2 * π) = F u (σ a) 0 := fun u a => by
    have e1 : A u (2 * π) = 2 * π := by
      simp only [hA]
      rw [max_eq_right (by linarith)]
      ring
    have e2 : B u (2 * π) = 2 * π := by
      simp only [hB]
      rw [min_eq_right (by linarith)]
      ring
    have e3 : A u 0 = 0 := by simp [hA, hπ.le]
    have e4 : B u 0 = 0 := by simp [hB, hπ.le]
    simp only [hF, e1, e2, e3, e4, turn_two_pi, turn_zero, hshift]
  obtain ⟨g', hg'⟩ := exists_holonomy (r := fun a θ => (F 0 a θ).re)
    (z := fun a θ => -(F 0 a θ).im)
    (fun a => continuous_slice (f := fun u θ => (F u a θ).re) (hre a) 0)
    (fun a => continuous_slice (f := fun u θ => -(F u a θ).im) (him a) 0)
    fun θ _ a b hab => re_or_im_ne (hne 0 θ a b hab)
  -- run the loop first, then turn
  have hfst : Holonomy (fun a θ => (F 1 a θ).re) (fun a θ => -(F 1 a θ).im) 0 π g := by
    refine (hg.comp_monotone (φ := fun θ => 2 * θ) (by fun_prop)
      (fun x y h => by simp only; linarith) (α' := 0) (β' := π) hπ.le (mul_zero 2) rfl).congr
      (fun a θ hθ => ?_) fun a θ hθ => ?_ <;>
    · have e1 : A 1 θ = 0 := by
        simp only [hA]
        rw [max_eq_left (by linarith [hθ.2])]
        ring
      have e2 : B 1 θ = 2 * θ := by
        simp only [hB]
        rw [min_eq_left (by linarith [hθ.2])]
        ring
      simp [hF, e1, e2, turn_zero]
  have hsnd : Holonomy (fun a θ => (F 1 a θ).re) (fun a θ => -(F 1 a θ).im) π (2 * π)
      (dualGarside (N + 1) ^ ((N + 1 : ℤ) * k)) := by
    refine ((holonomy_turns (fun a => z a (2 * π)) (hinj _) k).comp_monotone
      (φ := fun θ => 2 * θ - 2 * π) (by fun_prop) (fun x y h => by simp only; linarith)
      (α' := π) (β' := 2 * π) (by linarith) (sub_self _) (by ring)).congr
      (fun a θ hθ => ?_) fun a θ hθ => ?_ <;>
    · have e1 : A 1 θ = 2 * θ - 2 * π := by
        simp only [hA]
        rw [max_eq_right (by linarith [hθ.1])]
        ring
      have e2 : B 1 θ = 2 * π := by
        simp only [hB]
        rw [min_eq_right (by linarith [hθ.1])]
        ring
      simp [hF, e1, e2, turn]
  refine ⟨g', hg'.congr (fun a θ _ => by simp [hF, hA, hB, turn])
    (fun a θ _ => by simp [hF, hA, hB, turn]), ?_⟩
  exact ((@Holonomy.isConj_of_family _
    (fun u a θ => (F u a θ).re) (fun u a θ => -(F u a θ).im) σ) hre him
    (fun u _ θ _ a b hab => re_or_im_ne (hne u θ a b hab))
    (fun u _ a => by rw [hend]) (fun u _ a => by rw [hend]) hg' (hfst.trans hsnd)).symm

end Braid

end
