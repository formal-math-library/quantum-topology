/-
A rectangle in sheared coordinates at the apex of rays.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Ray
import Canon.Lemmas.DefectTQFT.FRS.Net.Star
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sheared rectangles at apices

In coordinates with a parabola straightened, a small rectangle around the apex of finitely many
rays is left by all of them across one side, once and transversally.

## Main definitions

* `DefectTQFT.Net.shear c φ κ`, `DefectTQFT.Net.unshear c φ κ`: sheared coordinates.
* `DefectTQFT.Net.IsBand`: rectangles left by all rays across their upper side.

## Main results

* `DefectTQFT.Net.exists_band`: such rectangles exist at every scale.
-/

open Set Metric Topology Filter Real
open scoped ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

/-- The point with the sheared coordinates `z` about `c` in the direction `φ`. -/
def shear (c : Plane) (φ κ : ℝ) (z : Plane) : Plane :=
  c + z 0 • dir φ + (z 1 - κ * z 0 ^ 2) • dir (φ + π / 2)

/-- The sheared coordinates of a point. -/
def unshear (c : Plane) (φ κ : ℝ) (p : Plane) : Plane :=
  !₂[⟪p - c, dir φ⟫, ⟪p - c, dir (φ + π / 2)⟫ + κ * ⟪p - c, dir φ⟫ ^ 2]

theorem contDiff_shear (c : Plane) (φ κ : ℝ) : ContDiff ℝ ∞ (shear c φ κ) := by
  unfold shear
  fun_prop

theorem contDiff_unshear (c : Plane) (φ κ : ℝ) : ContDiff ℝ ∞ (unshear c φ κ) := by
  have h : ∀ v : Plane, ContDiff ℝ ∞ fun p : Plane => ⟪p - c, v⟫ := fun v =>
    (contDiff_id.sub contDiff_const).inner ℝ contDiff_const
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact h _
  · exact (h _).add (contDiff_const.mul ((h _).pow 2))

theorem inner_combination (φ u v : ℝ) :
    ⟪u • dir φ + v • dir (φ + π / 2), dir φ⟫ = u ∧
      ⟪u • dir φ + v • dir (φ + π / 2), dir (φ + π / 2)⟫ = v := by
  have h := sin_sq_add_cos_sq φ
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, dir_zero_apply,
    dir_one_apply, cos_add_pi_div_two, sin_add_pi_div_two, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  constructor
  · linear_combination u * h
  · linear_combination v * h

theorem eq_combination (φ : ℝ) (z : Plane) :
    z = ⟪z, dir φ⟫ • dir φ + ⟪z, dir (φ + π / 2)⟫ • dir (φ + π / 2) := by
  have h := sin_sq_add_cos_sq φ
  ext i
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, cos_add_pi_div_two,
    sin_add_pi_div_two]
  · linear_combination -(z 0) * h
  · linear_combination -(z 1) * h

theorem unshear_shear (c : Plane) (φ κ : ℝ) (z : Plane) : unshear c φ κ (shear c φ κ z) = z := by
  obtain ⟨h0, h1⟩ := inner_combination φ (z 0) (z 1 - κ * z 0 ^ 2)
  have he : shear c φ κ z - c = z 0 • dir φ + (z 1 - κ * z 0 ^ 2) • dir (φ + π / 2) := by
    rw [shear, add_assoc, add_sub_cancel_left]
  rw [unshear, he, h0, h1]
  ext i
  fin_cases i <;> simp

theorem shear_unshear (c : Plane) (φ κ : ℝ) (p : Plane) : shear c φ κ (unshear c φ κ p) = p := by
  simp only [shear, unshear, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right,
    add_assoc, ← eq_combination, add_sub_cancel]

/-- The box of half width `L` and half height `h`. -/
def box (L h : ℝ) : Set Plane :=
  {z | |z 0| ≤ L ∧ |z 1| ≤ h}

/-- The box `(L, h)` in the coordinates `(φ, κ)` lies in the ball of radius `r` and is left by
each ray `θ j` of length `R` at the radius `a j`, across the upper side at the place `x j`. -/
structure IsBand {n : ℕ} (c : Plane) (θ : Fin n → ℝ → ℝ) (R r φ κ L h : ℝ)
    (a x : Fin n → ℝ) : Prop where
  width_pos : 0 < L
  height_pos : 0 < h
  subset_ball : ∀ z ∈ box (2 * L) (2 * h), shear c φ κ z ∈ ball c r
  radius_mem : ∀ j, a j ∈ Ioo 0 R
  place_mem : ∀ j, |x j| < L
  place_injective : Function.Injective x
  crossing : ∀ j, unshear c φ κ (polar c (a j) (θ j (a j))) = !₂[x j, h]
  inside : ∀ j, ∀ ρ ∈ Ico 0 (a j), |unshear c φ κ (polar c ρ (θ j ρ)) 0| < L ∧
    |unshear c φ κ (polar c ρ (θ j ρ)) 1| < h
  outside : ∀ j, ∀ ρ ∈ Ioc (a j) R, unshear c φ κ (polar c ρ (θ j ρ)) ∉ box L h
  transversal : ∀ j,
    0 < derivWithin (fun ρ => unshear c φ κ (polar c ρ (θ j ρ))) (Icc 0 R) (a j) 1

/-- A function which increases wherever it takes the value `v` takes it once. -/
theorem exists_single_crossing {f f' : ℝ → ℝ} {T v : ℝ} (hT : 0 ≤ T)
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s) (h0 : f 0 < v) (hT' : v < f T)
    (hup : ∀ s ∈ Icc 0 T, f s = v → 0 < f' s) :
    ∃ a ∈ Ioo 0 T, f a = v ∧ (∀ s ∈ Ico 0 a, f s < v) ∧ ∀ s ∈ Ioc a T, v < f s := by
  have hc : ContinuousOn f (Icc 0 T) := fun s hs => (hd s hs).continuousWithinAt
  -- above the value `f` stays above
  have hstay : ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, v ≤ f s → s < u → v < f u := by
    intro s hs u hu hsv hsu
    by_contra! hle
    set K := Icc s u ∩ f ⁻¹' Iic v
    have hsub : Icc s u ⊆ Icc 0 T := Icc_subset_Icc hs.1 hu.2
    -- some point right of `s` above the value
    obtain ⟨w, hw, hwv⟩ : ∃ w ∈ Ioo s u, v < f w := by
      rcases hsv.eq_or_lt with he | hlt
      · have hs' : HasDerivWithinAt f (f' s) (Icc s u) s := (hd s hs).mono hsub
        by_contra! hno
        have hmax : ∀ᶠ w in 𝓝[Ioi s] s, slope f s w ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsGT hsu] with w hw
          rw [slope_def_field]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [hno w hw, he]) (by linarith [hw.1])
        have hlim : Tendsto (slope f s) (𝓝[Ioi s] s) (𝓝 (f' s)) := by
          refine (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 ?_
          exact hs'.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hsu) fun _ hw =>
            Ioo_subset_Icc_self hw)
        exact (le_of_tendsto hlim hmax).not_gt (hup s hs he.symm)
      · have : (𝓝[Ioo s u] s).NeBot := left_nhdsWithin_Ioo_neBot hsu
        obtain ⟨w, h1, h2⟩ := (((hc.mono hsub) s (left_mem_Icc.2 hsu.le)).eventually
          (eventually_gt_nhds hlt)).filter_mono (nhdsWithin_mono s Ioo_subset_Icc_self) |>.and
            self_mem_nhdsWithin |>.exists (f := 𝓝[Ioo s u] s)
        exact ⟨w, h2, h1⟩
    -- the first return to the value
    have hwu : Icc w u ⊆ Icc 0 T := Icc_subset_Icc (hs.1.trans hw.1.le) hu.2
    set S := Icc w u ∩ f ⁻¹' Iic v
    have hS : IsCompact S := ((hc.mono hwu).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic |> isCompact_Icc.of_isClosed_subset) inter_subset_left
    obtain ⟨m, ⟨hmI, hmv⟩, hmin⟩ := hS.exists_isLeast ⟨u, ⟨right_mem_Icc.2 hw.2.le, hle⟩⟩
    have hwm : w < m := hmI.1.lt_of_ne fun e => (e ▸ (hmv : f m ≤ v)).not_gt hwv
    have hleft : ∀ q ∈ Ico w m, v < f q := fun q hq => not_le.1 fun h' =>
      (hmin ⟨⟨hq.1, hq.2.le.trans hmI.2⟩, h'⟩).not_gt hq.2
    have hmT : m ∈ Icc 0 T := hwu hmI
    have hmeq : f m = v := by
      have : (𝓝[Ico w m] m).NeBot := right_nhdsWithin_Ico_neBot hwm
      refine le_antisymm hmv (ge_of_tendsto
        (((hc m hmT).mono (Ico_subset_Icc_self.trans ((Icc_subset_Icc le_rfl hmI.2).trans hwu))) :
          Tendsto f (𝓝[Ico w m] m) (𝓝 (f m))) ?_)
      exact eventually_nhdsWithin_of_forall fun q hq => (hleft q hq).le
    have hlim : Tendsto (slope f m) (𝓝[Iio m] m) (𝓝 (f' m)) := by
      refine (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 ?_
      exact (hd m hmT).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hwm) fun q hq =>
        hwu ⟨hq.1.le, hq.2.le.trans hmI.2⟩)
    refine (le_of_tendsto hlim ?_).not_gt (hup m hmT hmeq)
    filter_upwards [Ioo_mem_nhdsLT hwm] with q hq
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith [hleft q ⟨hq.1.le, hq.2⟩])
      (by linarith [hq.2])
  obtain ⟨a, ha, hav⟩ := intermediate_value_Ioo hT hc ⟨h0, hT'⟩
  exact ⟨a, ha, hav, fun s hs => not_le.1 fun h' =>
    (hstay s ⟨hs.1, hs.2.le.trans ha.2.le⟩ a (Ioo_subset_Icc_self ha) h' hs.2).ne' hav,
    fun s hs => hstay a (Ioo_subset_Icc_self ha) s ⟨ha.1.le.trans hs.1.le, hs.2⟩ hav.ge hs.1⟩

/-- The band at the scale `ε` about one ray: the crossing lies below the radius `T ε`. -/
theorem exists_crossing_band {θ : ℝ → ℝ} {c : Plane} {R φ δ M T K ε : ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (Icc 0 R)) (hR : 0 < R) (hδ : 0 < δ) (hT : 2 ≤ T) (hTδ : 1 < T * δ)
    (hK : 1 ≤ K * δ) (hM : ∀ ρ ∈ Icc 0 R, |derivWithin θ (Icc 0 R) ρ| ≤ M)
    (hdir : ∀ ρ ∈ Icc 0 R, δ ≤ cos (θ ρ - φ) ^ 2 ∨ δ ≤ sin (θ ρ - φ))
    (hε : 0 < ε) (hεR : ε * (T + 1) < R) (hεM : T * (ε * ((M + 1) * (T + 2 * K * T ^ 2))) < 1) :
    ∃ a ∈ Ioo 0 (ε * (T + 1)),
      unshear c φ (K / ε) (polar c a (θ a)) 1 = ε ∧
      |unshear c φ (K / ε) (polar c a (θ a)) 0| < ε * (T + 1) ∧
      (∀ ρ ∈ Ico 0 a, |unshear c φ (K / ε) (polar c ρ (θ ρ)) 0| < ε * (T + 1) ∧
        |unshear c φ (K / ε) (polar c ρ (θ ρ)) 1| < ε) ∧
      (∀ ρ ∈ Ioc a R, ε < unshear c φ (K / ε) (polar c ρ (θ ρ)) 1) ∧
      0 < derivWithin (fun ρ => unshear c φ (K / ε) (polar c ρ (θ ρ))) (Icc 0 R) a 1 := by
  have hK0 : 0 < K := pos_of_mul_pos_left (lt_of_lt_of_le one_pos hK) hδ.le
  set C := fun ρ => cos (θ ρ - φ) with hC
  set S := fun ρ => sin (θ ρ - φ) with hS
  have hu : ∀ ρ, unshear c φ (K / ε) (polar c ρ (θ ρ)) 0 = ρ * C ρ ∧
      unshear c φ (K / ε) (polar c ρ (θ ρ)) 1 = ρ * S ρ + K / ε * (ρ * C ρ) ^ 2 := fun ρ => by
    simp [unshear, polar, PiLp.inner_apply, Fin.sum_univ_two,
      cos_add_pi_div_two, sin_add_pi_div_two, hC, hS, cos_sub, sin_sub]
    constructor <;> ring
  set g := fun ρ => unshear c φ (K / ε) (polar c ρ (θ ρ)) 1 with hg
  have hC1 : ∀ ρ, |C ρ| ≤ 1 := fun ρ => abs_cos_le_one _
  have hS1 : ∀ ρ, |S ρ| ≤ 1 := fun ρ => abs_sin_le_one _
  -- the value above the threshold
  have hlarge : ∀ ρ ∈ Icc 0 R, ε * T ≤ ρ → ε < g ρ := by
    intro ρ hρ hlo
    rw [hg]
    simp only [(hu ρ).2]
    have hsq : 0 ≤ K / ε * (ρ * C ρ) ^ 2 := by positivity
    have hρε : 2 * ε ≤ ρ := (mul_comm (2 : ℝ) ε).le.trans ((mul_le_mul_of_nonneg_left hT hε.le).trans hlo)
    have hρ0 : 0 < ρ := by linarith
    rcases hdir ρ hρ with h | h
    · have h1 : 2 * ρ ≤ K / ε * (ρ * C ρ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_pow]
        calc 2 * ρ * ε = ρ * (2 * ε) * 1 := by ring
          _ ≤ ρ * ρ * (K * δ) := by gcongr
          _ = K * (ρ ^ 2 * δ) := by ring
          _ ≤ K * (ρ ^ 2 * C ρ ^ 2) := by gcongr
      have h2 : -ρ ≤ ρ * S ρ := by nlinarith [(abs_le.1 (hS1 ρ)).1]
      linarith
    · have h1 : ε * T * δ ≤ ρ * S ρ := mul_le_mul hlo h hδ.le hρ.1
      nlinarith
  -- never below the band
  have hlow : ∀ ρ ∈ Icc 0 R, -ε < g ρ := by
    intro ρ hρ
    rw [hg]
    simp only [(hu ρ).2]
    rcases hdir ρ hρ with h | h
    · have h1 : ρ ^ 2 ≤ ρ ^ 2 * (K * C ρ ^ 2) := by
        have : 1 ≤ K * C ρ ^ 2 := hK.trans (mul_le_mul_of_nonneg_left h hK0.le)
        nlinarith [sq_nonneg ρ]
      have h2 : -ρ ≤ ρ * S ρ := by nlinarith [(abs_le.1 (hS1 ρ)).1, hρ.1]
      have h3 : ρ ^ 2 ≤ ε * (K / ε * (ρ * C ρ) ^ 2) := by
        rw [← mul_assoc, mul_div_cancel₀ K hε.ne', mul_pow]
        linarith
      by_contra! hle
      nlinarith [sq_nonneg (2 * ρ - ε)]
    · have h1 : 0 ≤ ρ * S ρ := mul_nonneg hρ.1 (hδ.le.trans h)
      have : 0 ≤ K / ε * (ρ * C ρ) ^ 2 := by positivity
      linarith
  set T' := ε * T with hT'
  have hT'0 : 0 < T' := mul_pos hε (by linarith)
  have hT'R : T' ≤ R := by nlinarith
  have hd : ∀ ρ ∈ Icc 0 R, HasDerivWithinAt g
      (S ρ + ρ * (C ρ * derivWithin θ (Icc 0 R) ρ) +
        K / ε * (2 * (ρ * C ρ) * (C ρ + ρ * (-S ρ * derivWithin θ (Icc 0 R) ρ))))
      (Icc 0 R) ρ := by
    intro ρ hρ
    have hθd := ((hθ.differentiableOn (by simp) ρ hρ).hasDerivWithinAt).sub_const φ
    have h := ((hasDerivWithinAt_id ρ (Icc 0 R)).mul hθd.sin).add
      ((((hasDerivWithinAt_id ρ (Icc 0 R)).mul hθd.cos).pow 2).const_mul (K / ε))
    refine (h.congr (fun q _ => (hu q).2) (hu ρ).2).congr_deriv ?_
    simp only [hC, hS, id_eq, pow_one, Nat.cast_ofNat, Nat.add_one_sub_one, Pi.mul_apply]
    ring
  have hupg : ∀ ρ ∈ Icc 0 T', g ρ = ε → 0 < S ρ + ρ * (C ρ * derivWithin θ (Icc 0 R) ρ) +
      K / ε * (2 * (ρ * C ρ) * (C ρ + ρ * (-S ρ * derivWithin θ (Icc 0 R) ρ))) := by
    intro ρ hρ he
    have hρR : ρ ∈ Icc 0 R := ⟨hρ.1, hρ.2.trans hT'R⟩
    rw [hg] at he
    simp only [(hu ρ).2] at he
    have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun e0 => by
      subst e0
      simp at he
      linarith
    set D := derivWithin θ (Icc 0 R) ρ
    have hD : |D| ≤ M := hM ρ hρR
    have hM0 : 0 ≤ M := (abs_nonneg D).trans hD
    have hb : ∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 → |z * w * D| ≤ M := fun z w hz hw => by
      rw [abs_mul, abs_mul]
      calc |z| * |w| * |D| ≤ 1 * 1 * M := by gcongr
        _ = M := by ring
    have e1 : -(ρ * M) ≤ ρ * (C ρ * D) := by
      have := (abs_le.1 (hb (C ρ) 1 (hC1 ρ) (by simp))).1
      rw [mul_one] at this
      nlinarith
    have e2 : -(ρ ^ 2 * M) ≤ ρ * C ρ * (ρ * (-S ρ * D)) := by
      have := (abs_le.1 (hb (C ρ) (-S ρ) (hC1 ρ) (by rw [abs_neg]; exact hS1 ρ))).1
      nlinarith [sq_nonneg ρ]
    have hKε : 0 ≤ K / ε := div_nonneg hK0.le hε.le
    have e3 : K / ε * ρ ^ 2 ≤ ε * (K * T ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε]
      calc K * ρ ^ 2 ≤ K * (ε * T) ^ 2 := by gcongr; exact hρ.2
        _ = ε * (K * T ^ 2) * ε := by ring
    -- multiply by the radius
    refine pos_of_mul_pos_right (a := ρ) ?_ hρ0.le
    have e4 : ρ * (S ρ + ρ * (C ρ * D) + K / ε * (2 * (ρ * C ρ) * (C ρ + ρ * (-S ρ * D)))) =
        ε + K / ε * (ρ * C ρ) ^ 2 + ρ * (ρ * (C ρ * D)) +
          2 * (K / ε) * ρ * (ρ * C ρ * (ρ * (-S ρ * D))) := by
      linear_combination he
    rw [e4]
    have p0 : 0 ≤ K / ε * (ρ * C ρ) ^ 2 := by positivity
    have p1 : -(ε * T * (ε * T) * M) ≤ ρ * (ρ * (C ρ * D)) := by
      have h1 := mul_le_mul_of_nonneg_left e1 hρ0.le
      have h2 : ρ * ρ * M ≤ ε * T * (ε * T) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul hρ.2 hρ.2 hρ0.le hT'0.le) hM0
      linarith
    have p2 : -(2 * (ε * T) * (ε * (K * T ^ 2)) * M) ≤
        2 * (K / ε) * ρ * (ρ * C ρ * (ρ * (-S ρ * D))) := by
      have h1 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * (K / ε) * ρ)
      have h2 : 2 * ρ * (K / ε * ρ ^ 2) * M ≤ 2 * (ε * T) * (ε * (K * T ^ 2)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [hρ.2]) e3 (by positivity)
          (by positivity)) hM0
      linarith
    have h1 := mul_lt_mul_of_pos_left hεM hε
    have h2 : ε * T * (ε * T) * M + 2 * (ε * T) * (ε * (K * T ^ 2)) * M ≤
        ε * (T * (ε * ((M + 1) * (T + 2 * K * T ^ 2)))) := by
      have : 0 ≤ ε * ε * T * (T + 2 * K * T ^ 2) := by positivity
      nlinarith
    linarith
  obtain ⟨a, ha, hga, hbefore, hafter⟩ := exists_single_crossing hT'0.le
    (fun ρ hρ => (hd ρ ⟨hρ.1, hρ.2.trans hT'R⟩).mono (Icc_subset_Icc_right hT'R))
    (show g 0 < ε by rw [hg]; simp only [(hu 0).2]; simpa using hε)
    (hlarge T' ⟨hT'0.le, hT'R⟩ le_rfl) hupg
  have haR : a ∈ Icc 0 R := ⟨ha.1.le, ha.2.le.trans hT'R⟩
  have hsmall : ∀ ρ ∈ Icc 0 T', |unshear c φ (K / ε) (polar c ρ (θ ρ)) 0| < ε * (T + 1) :=
    fun ρ hρ => by
      rw [(hu ρ).1, abs_mul, abs_of_nonneg hρ.1]
      calc ρ * |C ρ| ≤ T' * 1 := mul_le_mul hρ.2 (hC1 ρ) (abs_nonneg _) hT'0.le
        _ < ε * (T + 1) := by rw [hT']; linarith
  refine ⟨a, ⟨ha.1, ha.2.trans (by rw [hT']; linarith)⟩, hga,
    hsmall a (Ioo_subset_Icc_self ha),
    fun ρ hρ => ⟨hsmall ρ ⟨hρ.1, hρ.2.le.trans ha.2.le⟩,
      abs_lt.2 ⟨hlow ρ ⟨hρ.1, hρ.2.le.trans haR.2⟩, hbefore ρ hρ⟩⟩,
    fun ρ hρ => ?_, ?_⟩
  · by_cases h : ρ ≤ T'
    · exact hafter ρ ⟨hρ.1, h⟩
    · exact hlarge ρ ⟨ha.1.le.trans hρ.1.le, hρ.2⟩ (not_le.1 h).le
  · have hγ : DifferentiableWithinAt ℝ (fun ρ => unshear c φ (K / ε) (polar c ρ (θ ρ)))
        (Icc 0 R) a :=
      (((contDiff_unshear c φ (K / ε)).comp_contDiffOn (contDiffOn_polar hθ c)) a
        haR).differentiableWithinAt (by simp)
    have h1 := ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      a hγ.hasDerivWithinAt)
    have h2 := ((uniqueDiffOn_Icc hR) a haR).eq_deriv _ h1 (hd a haR)
    rw [show (derivWithin (fun ρ => unshear c φ (K / ε) (polar c ρ (θ ρ))) (Icc 0 R) a) 1 = _
      from h2]
    exact hupg a (Ioo_subset_Icc_self ha) hga

/-- A direction misses finitely many. -/
theorem exists_dir_avoiding {n : ℕ} (θ : Fin n → ℝ) :
    ∃ φ : ℝ, ∀ j, cos (θ j - φ) ≠ 0 ∨ 0 < sin (θ j - φ) := by
  obtain ⟨ψ, hψ, hne⟩ := ((Ico_infinite Real.two_pi_pos).sdiff
    (finite_range fun j => toIcoMod Real.two_pi_pos 0 (θ j + π / 2))).nonempty
  refine ⟨ψ, fun j => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 h.1
  refine hne ⟨j, ?_⟩
  have hs : sin (θ j - ψ) = -1 := by
    have := sin_sq_add_cos_sq (θ j - ψ)
    rw [h.1] at this
    nlinarith [h.2]
  have hd : dir (θ j + π / 2) = dir ψ := by
    have e1 : θ j = ψ + (θ j - ψ) := by ring
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, dir_zero_apply, cos_add_pi_div_two]
      rw [e1, sin_add, h.1, hs]
      ring
    · simp only [Fin.mk_one, dir_one_apply, sin_add_pi_div_two]
      rw [e1, cos_add, h.1, hs]
      ring
  obtain ⟨l, hl⟩ := dir_eq_dir_iff.1 hd
  have h0 := toIcoMod_eq_iff Real.two_pi_pos (a := 0) (b := θ j + π / 2) (c := ψ)
  refine (h0.2 ⟨by simpa using hψ, -l, ?_⟩)
  rw [zsmul_eq_mul, hl]
  push_cast
  ring

/-- **Bands exist at every scale.** -/
theorem exists_band {n : ℕ} {θ : Fin n → ℝ → ℝ} {c : Plane} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hθ : ∀ j, ContDiffOn ℝ ∞ (θ j) (Icc 0 R)) (hc : ∀ j, Continuous (θ j))
    (hsep : Separated θ R) :
    ∃ φ κ L h, ∃ a x, IsBand c θ R r φ κ L h a x := by
  obtain ⟨φ, hφ⟩ := exists_dir_avoiding fun j => θ j 0
  -- the bound on the sector below
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ j, p.1 < cos (θ j p.2 - φ) ^ 2 ∨ p.1 < sin (θ j p.2 - φ) := by
    refine eventually_all.2 fun j => ?_
    have hcont : Continuous fun p : ℝ × ℝ => θ j p.2 - φ :=
      ((hc j).comp continuous_snd).sub continuous_const
    rcases hφ j with h | h
    · filter_upwards [(continuous_fst.sub ((continuous_cos.comp hcont).pow 2)).tendsto 0
        |>.eventually_lt_const (u := 0) (by
          show (0 : ℝ × ℝ).1 - cos (θ j (0 : ℝ × ℝ).2 - φ) ^ 2 < 0
          rw [Prod.fst_zero, Prod.snd_zero, zero_sub, neg_lt_zero]
          positivity)] with p hp
      exact Or.inl (by simpa using hp)
    · filter_upwards [(continuous_fst.sub (continuous_sin.comp hcont)).tendsto 0
        |>.eventually_lt_const (u := 0) (by simpa using h)] with p hp
      exact Or.inr (by simpa using hp)
  obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1 hev
  set R₁ := min R (e / 2)
  have hR₁ : 0 < R₁ := lt_min hR (half_pos he)
  have hdir : ∀ j, ∀ ρ ∈ Icc 0 R₁, e / 2 ≤ cos (θ j ρ - φ) ^ 2 ∨ e / 2 ≤ sin (θ j ρ - φ) := by
    intro j ρ hρ
    refine (hesub (y := (e / 2, ρ)) ?_ j).imp le_of_lt le_of_lt
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (half_pos he), abs_of_nonneg hρ.1]
    exact ⟨half_lt_self he, (hρ.2.trans (min_le_right _ _)).trans_lt (half_lt_self he)⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ j, ∀ ρ ∈ Icc 0 R₁, |derivWithin (θ j) (Icc 0 R₁) ρ| ≤ M := by
    have := fun j => isCompact_Icc.exists_bound_of_continuousOn
      (((hθ j).mono (Icc_subset_Icc_right (min_le_left R (e / 2)))).continuousOn_derivWithin
        (uniqueDiffOn_Icc hR₁) (by simp))
    choose Mj hMj using this
    exact ⟨∑ j, |Mj j|, fun j ρ hρ => ((hMj j ρ hρ).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |Mj i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))⟩
  set T := 2 / (e / 2) + 2 with hT
  have hT2 : 2 ≤ T := le_add_of_nonneg_left (by positivity)
  have hTδ : 1 < T * (e / 2) := by
    rw [hT, add_mul, div_mul_cancel₀ _ (half_pos he).ne']
    linarith [half_pos he]
  set K := 1 / (e / 2) with hK
  have hKδ : 1 ≤ K * (e / 2) := (div_mul_cancel₀ 1 (half_pos he).ne').ge
  have hK0 : 0 < K := by positivity
  obtain ⟨ε, ⟨hεR, hεM, hεr⟩, hε⟩ : ∃ ε : ℝ, (ε * (T + 1) < R₁ ∧
      T * (ε * ((M + 1) * (T + 2 * K * T ^ 2))) < 1 ∧
      ε * (2 * (T + 1) + (2 + 4 * K * (T + 1) ^ 2)) < min r R₁) ∧ 0 < ε := by
    have hlim : ∀ {f : ℝ → ℝ} {b : ℝ}, Continuous f → f 0 < b →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < b := fun hf hb =>
      ((hf.tendsto 0).eventually_lt_const hb).filter_mono nhdsWithin_le_nhds
    exact (((hlim (by fun_prop) (by simpa using hR₁)).and ((hlim (by fun_prop) (by simp)).and
      (hlim (by fun_prop) (by simpa using lt_min hr hR₁)))).and self_mem_nhdsWithin).exists
  have hsub : ∀ z ∈ box (2 * (ε * (T + 1))) (2 * ε), shear c φ (K / ε) z ∈ ball c (min r R₁) := by
    intro z hz
    rw [mem_ball, dist_eq_norm, shear, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_smul, norm_dir, mul_one, Real.norm_eq_abs]
    have h1 : z 0 ^ 2 ≤ (2 * (ε * (T + 1))) ^ 2 := sq_le_sq' (abs_le.1 hz.1).1 (abs_le.1 hz.1).2
    have h2 : |z 1 - K / ε * z 0 ^ 2| ≤ 2 * ε + ε * (4 * K * (T + 1) ^ 2) := by
      refine (abs_sub _ _).trans (add_le_add hz.2 ?_)
      rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hε]
      calc K * z 0 ^ 2 ≤ K * (2 * (ε * (T + 1))) ^ 2 := by gcongr
        _ = ε * (4 * K * (T + 1) ^ 2) * ε := by ring
    linarith [hz.1]
  choose a ha hay hax hin hout htr using fun j => exists_crossing_band (c := c) (φ := φ) (K := K)
    ((hθ j).mono (Icc_subset_Icc_right (min_le_left R (e / 2)))) hR₁ (half_pos he) hT2 hTδ hKδ
    (hM j) (hdir j) hε hεR hεM
  have haR : ∀ j, a j ∈ Ioo 0 R := fun j =>
    ⟨(ha j).1, (ha j).2.trans_le (hεR.le.trans (min_le_left _ _))⟩
  have heq : ∀ j, unshear c φ (K / ε) (polar c (a j) (θ j (a j))) =
      !₂[unshear c φ (K / ε) (polar c (a j) (θ j (a j))) 0, ε] := fun j => by
    ext i
    fin_cases i
    · rfl
    · exact hay j
  refine ⟨φ, K / ε, ε * (T + 1), ε, a, _, ⟨by positivity, hε,
    fun z hz => ball_subset_ball (min_le_left _ _) (hsub z hz), haR, hax, ?_, heq, hin,
    fun j ρ hρ hbox => ?_, fun j => ?_⟩⟩
  · intro i j hij
    have hp : polar c (a i) (θ i (a i)) = polar c (a j) (θ j (a j)) := by
      rw [← shear_unshear c φ (K / ε) (polar c (a i) _), heq i,
        ← shear_unshear c φ (K / ε) (polar c (a j) _), heq j]
      simp only at hij
      rw [hij]
    have hr' : a i = a j := by
      simpa [dist_polar, abs_of_pos (haR i).1, abs_of_pos (haR j).1] using
        congrArg (fun q => dist q c) hp
    rw [← hr'] at hp
    exact hsep _ (Ioo_subset_Icc_self (haR i))
      (smul_right_injective _ (haR i).1.ne' (add_left_cancel hp))
  · by_cases hρ1 : ρ ≤ R₁
    · exact (hout j ρ ⟨hρ.1, hρ1⟩).not_ge ((le_abs_self _).trans hbox.2)
    · have hball := hsub _ (show unshear c φ (K / ε) (polar c ρ (θ j ρ)) ∈
          box (2 * (ε * (T + 1))) (2 * ε) from
        ⟨hbox.1.trans (by linarith [mul_pos hε (by linarith : (0 : ℝ) < T + 1)]),
          hbox.2.trans (by linarith)⟩)
      rw [shear_unshear, mem_ball, dist_polar, abs_of_pos (by linarith)] at hball
      exact absurd (hball.le.trans (min_le_right _ _)) hρ1
  · have h1 : derivWithin (fun ρ => unshear c φ (K / ε) (polar c ρ (θ j ρ))) (Icc 0 R) (a j) =
        derivWithin (fun ρ => unshear c φ (K / ε) (polar c ρ (θ j ρ))) (Icc 0 R₁) (a j) := by
      have hn : ∀ b, a j < b → Icc 0 b ∈ 𝓝 (a j) := fun b hb => Icc_mem_nhds (haR j).1 hb
      rw [derivWithin_of_mem_nhds (hn R (haR j).2),
        derivWithin_of_mem_nhds (hn R₁ ((ha j).2.trans hεR))]
    rw [h1]
    exact htr j

end

end DefectTQFT.Net
