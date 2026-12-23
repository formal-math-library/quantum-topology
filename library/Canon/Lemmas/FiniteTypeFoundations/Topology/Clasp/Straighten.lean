/-
Straightening a hook of a clasp to a square hook with square sections.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Gauge
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Radial

/-!
# Straightening a hook

In units of `1/240`, with the hook in the plane `X = 0`, a tube around a top hook is the set where
the distance of `(G, X)` from `(60, 0)` is below the radius, for the gauge `G` of the hooks.  Two
pinches along rays, supported near it, carry it to the set where `|N - 60|` and `|X|` are below
`5`, for the square gauge `N = max |y| (-5/3 z)`.

## Main definitions

* `FiniteTypeFoundations.Clasp.squareGauge`, `squareTop`, `roundTop`.
* `FiniteTypeFoundations.Clasp.turnHalf`: the exchange of the two hooks.

## Main results

* `FiniteTypeFoundations.Clasp.exists_hookLift`: homeomorphisms of the sections give homeomorphisms
  of space.
* `FiniteTypeFoundations.Clasp.exists_straighten`: both hooks are straightened.
-/

open Set Topology Real

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The square gauge of the plane of a hook, `|y|` above the height `0`. -/
def squareGauge (v : ℝ × ℝ) : ℝ :=
  max |v.1| (-(5 / 3) * v.2)

theorem squareGauge_nonneg (v : ℝ × ℝ) : 0 ≤ squareGauge v :=
  le_max_of_le_left (abs_nonneg _)

theorem continuous_squareGauge : Continuous squareGauge := by
  unfold squareGauge; fun_prop

theorem squareGauge_of_nonneg {v : ℝ × ℝ} (hv : 0 ≤ v.2) : squareGauge v = |v.1| :=
  max_eq_left (le_trans (by linarith) (abs_nonneg _))

theorem squareGauge_smul {k : ℝ} (hk : 0 ≤ k) (v : ℝ × ℝ) :
    squareGauge (k • v) = k * squareGauge v := by
  simp only [squareGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hk,
    mul_max_of_nonneg _ _ hk]
  congr 1
  ring

/-- The square gauge is between half the gauge of the hooks and the gauge. -/
theorem squareGauge_le_hookGauge (v : ℝ × ℝ) :
    squareGauge v ≤ hookGauge v ∧ hookGauge v ≤ 2 * squareGauge v := by
  rcases le_or_gt 0 v.2 with h | h
  · rw [hookGauge_of_nonneg h, squareGauge_of_nonneg h]
    exact ⟨le_rfl, by linarith [abs_nonneg v.1]⟩
  have hpos : 0 < hookGauge v := by
    have h2 := (hookGauge_bounds v).1
    rw [max_eq_right (by linarith)] at h2
    linarith [abs_nonneg v.1]
  obtain ⟨T, -, hy, hz⟩ := exists_hook (y := v.1) (z := v.2) (by linarith) hpos
  rw [Prod.mk.eta] at hy hz
  have hT : |T| < 1 := (hookHeight_neg_iff hpos).1 (hz ▸ h)
  have hR : hookRise T ≤ 0 := (not_le.1 (mt hookRise_nonneg_iff.1 (not_le.2 hT))).le
  rw [hookHeight_of_nonpos hR, hookRise] at hz
  have h0 := mul_hookSide_nonneg T
  have hC := abs_hookSide_le T
  have hTC : T * hookSide T ≤ |hookSide T| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hT.le
  have hy' : |v.1| = hookGauge v * |hookSide T| := by
    conv_lhs => rw [hy]
    rw [abs_mul, abs_of_pos hpos]
  have hz' : -(5 / 3) * v.2 = hookGauge v * (1 - T * hookSide T) := by
    rw [hz]; ring
  rw [squareGauge, hy', hz', ← mul_max_of_nonneg _ _ hpos.le]
  constructor
  · exact mul_le_of_le_one_right hpos.le (max_le hC (by linarith))
  · have : 1 / 2 ≤ max |hookSide T| (1 - T * hookSide T) := by
      rcases le_total (1 / 2) |hookSide T| with h | h
      · exact le_max_of_le_left h
      · exact le_max_of_le_right (by linarith)
    nlinarith

/-- The radius of a tube over its standard one at the height `z`. -/
def radiusScale (z : ℝ) : ℝ :=
  1 / 4 + 3 / 4 * smoothTransition (z / 48 - 2)

theorem radiusScale_mem (z : ℝ) : radiusScale z ∈ Icc (1 / 4 : ℝ) 1 := by
  have h0 := smoothTransition.nonneg (z / 48 - 2)
  have h1 := smoothTransition.le_one (z / 48 - 2)
  simp only [radiusScale, mem_Icc]
  constructor <;> linarith

theorem radiusScale_of_le {z : ℝ} (hz : z ≤ 96) : radiusScale z = 1 / 4 := by
  rw [radiusScale, smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem continuous_radiusScale : Continuous radiusScale := by
  unfold radiusScale
  exact continuous_const.add (continuous_const.mul (smoothTransition.continuous.comp' (by fun_prop)))

/-- The open round tube around a top hook. -/
def roundTop : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.2 ≤ 240 ∧ (hookGauge p.2 - 60) ^ 2 + p.1 ^ 2 < (20 * radiusScale p.2.2) ^ 2}

/-- The open square tube of half width `r` around a top hook. -/
def squareTop (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < r ∧ |squareGauge p.2 - 60| < r}

theorem roundTop_bounds {p : ℝ × ℝ × ℝ} (hp : p ∈ roundTop) :
    |p.1| < 20 ∧ |hookGauge p.2 - 60| < 20 ∧ (p.2.2 ≤ 96 → |p.1| < 5) := by
  obtain ⟨-, h⟩ := hp
  obtain ⟨hd, hd'⟩ := radiusScale_mem p.2.2
  refine ⟨abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (hookGauge p.2 - 60)]) (by norm_num),
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.1]) (by norm_num), fun hz => ?_⟩
  rw [radiusScale_of_le hz] at h
  exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (hookGauge p.2 - 60)]) (by norm_num)

/-- The exchange of the two hooks of a clasp. -/
def turnHalf : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (p.2.1, p.1, -p.2.2)
  invFun p := (p.2.1, p.1, -p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem turnHalf_apply (p : ℝ × ℝ × ℝ) : turnHalf p = (p.2.1, p.1, -p.2.2) := rfl

theorem turnHalf_turnHalf (p : ℝ × ℝ × ℝ) : turnHalf (turnHalf p) = p :=
  turnHalf.left_inv p

/-! ### Maps of the sections -/

/-- The map of space given by a map of the sections `(u, X)` of a hook, `u = N - 60`, at the
heights of the legs: the point slides along its ray of the square gauge to the new value of `N`. -/
def hookMap (f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let q := f ((squareGauge p.2 - 60, p.1), max 0 p.2.2)
  let m := 1 + (q.1.1 - (squareGauge p.2 - 60)) / max (squareGauge p.2) 30
  (q.1.2, p.2.1 * m, max 0 p.2.2 + min 0 p.2.2 * m)

theorem continuous_hookMap {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hf : Continuous f) :
    Continuous (hookMap f) := by
  have hN : Continuous fun p : ℝ × ℝ × ℝ => squareGauge p.2 :=
    continuous_squareGauge.comp continuous_snd
  have hq : Continuous fun p : ℝ × ℝ × ℝ =>
      f ((squareGauge p.2 - 60, p.1), max 0 p.2.2) := hf.comp (by fun_prop)
  have hm : Continuous fun p : ℝ × ℝ × ℝ =>
      1 + ((f ((squareGauge p.2 - 60, p.1), max 0 p.2.2)).1.1 - (squareGauge p.2 - 60)) /
        max (squareGauge p.2) 30 :=
    continuous_const.add (((continuous_fst.comp (continuous_fst.comp hq)).sub
      (hN.sub continuous_const)).div (hN.max continuous_const) fun p =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
  exact (continuous_snd.comp (continuous_fst.comp hq)).prodMk
    (((continuous_fst.comp continuous_snd).mul hm).prodMk
      (((continuous_const.max (continuous_snd.comp continuous_snd))).add
        ((continuous_const.min (continuous_snd.comp continuous_snd)).mul hm)))

theorem hookMap_spec {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hfix : ∀ q, 30 ≤ |q.1.1| → f q = q)
    (hsmall : ∀ q, |q.1.1| < 30 → |(f q).1.1| < 30) (p : ℝ × ℝ × ℝ) :
    squareGauge (hookMap f p).2 = 60 + (f ((squareGauge p.2 - 60, p.1), max 0 p.2.2)).1.1 ∧
      max 0 (hookMap f p).2.2 = max 0 p.2.2 ∧
      ∃ m > 0, (hookMap f p).2.1 = p.2.1 * m ∧
        (hookMap f p).2.2 = max 0 p.2.2 + min 0 p.2.2 * m ∧
        m * squareGauge p.2 = squareGauge (hookMap f p).2 := by
  set q := f ((squareGauge p.2 - 60, p.1), max 0 p.2.2) with hq
  set N := squareGauge p.2 with hN
  set m := 1 + (q.1.1 - (N - 60)) / max N 30 with hm
  have hm' : 0 < m ∧ m * N = 60 + q.1.1 := by
    rcases le_or_gt 30 |N - 60| with h | h
    · have : q = ((N - 60, p.1), max 0 p.2.2) := hfix _ h
      rw [hm, this]
      simp
    · have h' : |q.1.1| < 30 := hsmall _ h
      rw [abs_lt] at h h'
      rw [hm, max_eq_left (by linarith)]
      refine ⟨?_, by rw [add_mul, one_mul, div_mul_cancel₀ _ (by linarith : N ≠ 0)]; ring⟩
      rw [one_add_div (by linarith : N ≠ 0)]
      exact div_pos (by linarith) (by linarith)
  have hz : max 0 p.2.2 + min 0 p.2.2 * m =
      if 0 ≤ p.2.2 then p.2.2 else p.2.2 * m := by
    split_ifs with h
    · rw [max_eq_right h, min_eq_left h, zero_mul, add_zero]
    · rw [max_eq_left (le_of_not_ge h), min_eq_right (le_of_not_ge h), zero_add]
  have e : hookMap f p = (q.1.2, p.2.1 * m, if 0 ≤ p.2.2 then p.2.2 else p.2.2 * m) := by
    rw [← hz]; rfl
  have hN' : squareGauge (hookMap f p).2 = m * N := by
    rw [e]
    dsimp only
    split_ifs with h
    · rw [squareGauge_of_nonneg (v := (p.2.1 * m, p.2.2)) h, hN, squareGauge_of_nonneg h]
      rw [abs_mul, abs_of_pos hm'.1, mul_comm]
    · rw [hN, ← squareGauge_smul hm'.1.le, Prod.smul_def, smul_eq_mul, smul_eq_mul, mul_comm m,
        mul_comm m]
  refine ⟨hN'.trans hm'.2, ?_, m, hm'.1, rfl, rfl, hN'.symm⟩
  rw [e]
  dsimp only
  split_ifs with h
  · rfl
  · rw [max_eq_left (le_of_not_ge h),
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hm'.1.le)]

theorem hookMap_hookMap {f f' : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hff' : ∀ q, f' (f q) = q)
    (hY : ∀ q, (f q).2 = q.2) (hfix : ∀ q, 30 ≤ |q.1.1| → f q = q)
    (hfix' : ∀ q, 30 ≤ |q.1.1| → f' q = q) (hsmall : ∀ q, |q.1.1| < 30 → |(f q).1.1| < 30)
    (hsmall' : ∀ q, |q.1.1| < 30 → |(f' q).1.1| < 30) (p : ℝ × ℝ × ℝ) :
    hookMap f' (hookMap f p) = p := by
  obtain ⟨hN, hz0, m, hm, hy, hz, hmN⟩ := hookMap_spec hfix hsmall p
  obtain ⟨hN₂, -, m', -, hy', hz', hmN'⟩ := hookMap_spec hfix' hsmall' (hookMap f p)
  set q := f ((squareGauge p.2 - 60, p.1), max 0 p.2.2) with hq
  have hX : (hookMap f p).1 = q.1.2 := rfl
  have harg : f' ((squareGauge (hookMap f p).2 - 60, (hookMap f p).1), max 0 (hookMap f p).2.2) =
      ((squareGauge p.2 - 60, p.1), max 0 p.2.2) := by
    rw [hN, hz0, hX, add_sub_cancel_left]
    have : ((q.1.1, q.1.2), max 0 p.2.2) = q :=
      Prod.ext rfl (hY ((squareGauge p.2 - 60, p.1), max 0 p.2.2)).symm
    rw [this, hq, hff']
  have hX' : (hookMap f' (hookMap f p)).1 = p.1 := by
    show (f' _).1.2 = _
    rw [harg]
  rw [harg] at hN₂
  have hmm : (p.2.2 < 0 ∨ p.2.1 ≠ 0) → m * m' = 1 := fun h => by
    have hpos : 0 < squareGauge p.2 := by
      rcases h with h | h
      · exact lt_max_of_lt_right (by linarith)
      · exact lt_max_of_lt_left (abs_pos.2 h)
    refine mul_right_cancel₀ hpos.ne' ?_
    calc m * m' * squareGauge p.2 = m' * (m * squareGauge p.2) := by ring
      _ = _ := by rw [hmN, hmN', hN₂]; ring
  refine Prod.ext hX' (Prod.ext ?_ ?_)
  · rw [hy', hy, mul_assoc]
    rcases eq_or_ne p.2.1 0 with h | h
    · simp [h]
    · rw [hmm (Or.inr h), mul_one]
  · rw [hz', hz]
    rcases le_or_gt 0 p.2.2 with h | h
    · simp [h]
    · rw [max_eq_left h.le, min_eq_right h.le, zero_add,
        max_eq_left (mul_nonpos_of_nonpos_of_nonneg h.le hm.le),
        min_eq_right (mul_nonpos_of_nonpos_of_nonneg h.le hm.le), zero_add, mul_assoc,
        hmm (Or.inl h), mul_one]

/-- **A homeomorphism of the sections gives one of space**, when it keeps the height and is fixed
where `|u| ≥ 30`. -/
theorem exists_hookLift (f : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)) (hY : ∀ q, (f q).2 = q.2)
    (hfix : ∀ q, 30 ≤ |q.1.1| → f q = q) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), ∀ p,
      φ p = hookMap f p ∧
      squareGauge (φ p).2 - 60 = (f ((squareGauge p.2 - 60, p.1), max 0 p.2.2)).1.1 ∧
      (φ p).1 = (f ((squareGauge p.2 - 60, p.1), max 0 p.2.2)).1.2 ∧
      max 0 (φ p).2.2 = max 0 p.2.2 ∧ (0 ≤ p.2.2 → (φ p).2.2 = p.2.2) := by
  have hsmall : ∀ (g : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)), (∀ q, 30 ≤ |q.1.1| → g q = q) →
      ∀ q, |q.1.1| < 30 → |(g q).1.1| < 30 := fun g hg q hq => by
    by_contra h
    rw [not_lt] at h
    rw [g.injective (hg (g q) h)] at h
    linarith
  have hfix' : ∀ q, 30 ≤ |q.1.1| → f.symm q = q := fun q hq =>
    (Homeomorph.symm_apply_eq f).2 (hfix q hq).symm
  have hY' : ∀ q, (f.symm q).2 = q.2 := fun q => by
    conv_rhs => rw [← f.apply_symm_apply q, hY]
  refine ⟨{ toFun := hookMap f
            invFun := hookMap f.symm
            left_inv := hookMap_hookMap f.symm_apply_apply hY hfix hfix' (hsmall f hfix)
              (hsmall f.symm hfix')
            right_inv := hookMap_hookMap f.apply_symm_apply hY' hfix' hfix (hsmall f.symm hfix')
              (hsmall f hfix)
            continuous_toFun := continuous_hookMap f.continuous
            continuous_invFun := continuous_hookMap f.symm.continuous }, fun p => ?_⟩
  obtain ⟨hN, hz0, m, -, -, hz, -⟩ := hookMap_spec hfix (hsmall f hfix) p
  refine ⟨rfl, ?_, rfl, hz0, fun h => ?_⟩
  · show squareGauge (hookMap f p).2 - 60 = _
    rw [hN]; ring
  · show (hookMap f p).2.2 = _
    rw [hz, max_eq_right h, min_eq_left h]; ring

theorem hookMap_of_eq {f : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {p : ℝ × ℝ × ℝ}
    (h : f ((squareGauge p.2 - 60, p.1), max 0 p.2.2) =
      ((squareGauge p.2 - 60, p.1), max 0 p.2.2)) : hookMap f p = p := by
  simp only [hookMap, h, sub_self, zero_div, add_zero, mul_one]
  exact Prod.ext rfl (Prod.ext rfl (by rw [add_comm]; exact min_add_max 0 p.2.2 |>.trans (zero_add _)))

/-! ### The two straightenings of a top hook -/

/-- The ratio of the gauge of the hooks to the square gauge, `1` above the height `0`. -/
def gaugeRatio (v : ℝ × ℝ) : ℝ :=
  (hookGauge (v.1, min v.2 0) + max v.2 0) / (squareGauge (v.1, min v.2 0) + max v.2 0)

theorem gaugeRatio_den_pos {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < squareGauge (v.1, min v.2 0) + max v.2 0 := by
  rcases lt_trichotomy v.2 0 with h | h | h
  · rw [max_eq_right h.le, min_eq_left h.le, add_zero]
    exact lt_max_of_lt_right (show 0 < -(5 / 3) * v.2 by linarith)
  · have : v.1 ≠ 0 := fun h' => hv (Prod.ext h' h)
    rw [h, max_self, add_zero, min_self]
    exact lt_max_of_lt_left (abs_pos.2 this)
  · rw [max_eq_left h.le]
    linarith [squareGauge_nonneg (v.1, min v.2 0)]

theorem gaugeRatio_mem (v : ℝ × ℝ) : v = 0 ∨ gaugeRatio v ∈ Icc (1 : ℝ) 2 := by
  by_cases hv : v = 0
  · exact Or.inl hv
  right
  have hd := gaugeRatio_den_pos hv
  obtain ⟨h1, h2⟩ := squareGauge_le_hookGauge (v.1, min v.2 0)
  rw [gaugeRatio, mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> linarith [le_max_right v.2 (0 : ℝ)]

theorem gaugeRatio_of_nonpos {v : ℝ × ℝ} (hv : v.2 ≤ 0) :
    gaugeRatio v = hookGauge v / squareGauge v := by
  rw [gaugeRatio, min_eq_left hv, max_eq_right hv, add_zero, add_zero]

theorem gaugeRatio_of_nonneg {v : ℝ × ℝ} (hv : 0 ≤ v.2) (h0 : v ≠ 0) : gaugeRatio v = 1 := by
  have hd := gaugeRatio_den_pos h0
  rw [min_eq_right hv] at hd
  rw [gaugeRatio, min_eq_right hv, hookGauge_of_nonneg (v := (v.1, 0)) le_rfl,
    ← squareGauge_of_nonneg (v := (v.1, 0)) le_rfl, div_self hd.ne']

/-- The cutoff of the change of gauge away from the plane of the hook. -/
def hookTaper (X : ℝ) : ℝ :=
  max 0 (min 1 ((25 - |X|) / 10))

theorem hookTaper_mem (X : ℝ) : hookTaper X ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The factor of the change of gauge. -/
def gaugeStretch (v : ℝ × ℝ) (X : ℝ) : ℝ :=
  1 + hookTaper X * (max 1 (min 2 (gaugeRatio v)) - 1)

theorem gaugeStretch_mem (v : ℝ × ℝ) (X : ℝ) : gaugeStretch v X ∈ Icc (1 : ℝ) 2 := by
  obtain ⟨h0, h1⟩ := hookTaper_mem X
  have h2 : (1 : ℝ) ≤ max 1 (min 2 (gaugeRatio v)) := le_max_left _ _
  have h3 : max (1 : ℝ) (min 2 (gaugeRatio v)) ≤ 2 := max_le one_le_two (min_le_left _ _)
  simp only [gaugeStretch, mem_Icc]
  constructor <;> nlinarith

/-- The change of the gauge of the hooks to the square gauge below the height `0`: along each ray
the value of the square gauge is stretched to the value of the gauge of the hooks. -/
def gaugePinch : RadialPinch (ℝ × ℝ) ℝ where
  gauge v := squareGauge (v.1, -|v.2|)
  knot v X := 65 / gaugeStretch v X
  image _ _ := 65
  start := 0
  stop := 100
  room := 25
  continuous_gauge := continuous_squareGauge.comp (by fun_prop)
  gauge_nonneg _ := squareGauge_nonneg _
  eq_zero_of_gauge v h := by
    have h1 := (le_max_left |v.1| (-(5 / 3) * -|v.2|)).trans h.le
    have h2 := (le_max_right |v.1| (-(5 / 3) * -|v.2|)).trans h.le
    exact Prod.ext (abs_nonpos_iff.1 h1) (abs_nonpos_iff.1 (by linarith))
  gauge_smul k v hk := by
    rw [← squareGauge_smul hk.le]
    simp [abs_mul, abs_of_pos hk]
  continuousOn_knot := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have hr : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => gaugeRatio q.1) q :=
      ((continuous_hookGauge.comp' (by fun_prop)).continuousAt.add (by fun_prop)).div
        ((continuous_squareGauge.comp' (by fun_prop)).continuousAt.add (by fun_prop))
        (gaugeRatio_den_pos hq).ne'
    have ht : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => hookTaper q.2) q := by
      unfold hookTaper; fun_prop
    exact continuousAt_const.div (continuousAt_const.add
      (ht.mul ((continuousAt_const.max (continuousAt_const.min hr)).sub continuousAt_const)))
      (zero_lt_one.trans_le (gaugeStretch_mem q.1 q.2).1).ne'
  continuousOn_image := continuousOn_const
  knot_smul k v y hk := by
    simp only [gaugeStretch]
    congr 5
    simp only [gaugeRatio, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show min (k * v.2) 0 = k * min v.2 0 by rw [mul_min_of_nonneg _ _ hk.le, mul_zero],
      show max (k * v.2) 0 = k * max v.2 0 by rw [mul_max_of_nonneg _ _ hk.le, mul_zero],
      show (k * v.1, k * min v.2 0) = k • (v.1, min v.2 0) from rfl,
      hookGauge_smul hk, squareGauge_smul hk.le, ← mul_add, ← mul_add, mul_div_mul_left _ _ hk.ne']
  image_smul _ _ _ _ := rfl
  start_nonneg := le_rfl
  room_pos := by norm_num
  knot_mem v y := by
    obtain ⟨h1, h2⟩ := gaugeStretch_mem v y
    rw [mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  image_mem _ _ := by norm_num

/-- The exchange of the Euclidean and the largest coordinate norm of a section. -/
def sectionPinch : RadialPinch (ℝ × ℝ) ℝ where
  gauge v := √(v.1 ^ 2 + v.2 ^ 2)
  knot _ z := 20 * radiusScale z
  image v _ := 5 * √(v.1 ^ 2 + v.2 ^ 2) / max |v.1| |v.2| ⊔ 5 ⊓ 26
  start := 0
  stop := 30
  room := 4
  continuous_gauge := by fun_prop
  gauge_nonneg _ := Real.sqrt_nonneg _
  eq_zero_of_gauge v h := by
    rw [Real.sqrt_eq_zero (by positivity)] at h
    refine Prod.ext ?_ ?_
    · exact sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg v.2]) (sq_nonneg _))
    · exact sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg v.1]) (sq_nonneg _))
  gauge_smul k v hk := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (k * v.1) ^ 2 + (k * v.2) ^ 2 = k ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le]
  continuousOn_knot := (continuous_const.mul
    (continuous_radiusScale.comp continuous_snd)).continuousOn
  continuousOn_image := by
    intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have hne : max |q.1.1| |q.1.2| ≠ 0 := fun h => hq (Prod.ext
      (abs_nonpos_iff.1 ((le_max_left _ _).trans h.le))
      (abs_nonpos_iff.1 ((le_max_right _ _).trans h.le)))
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ =>
        5 * √(q.1.1 ^ 2 + q.1.2 ^ 2) / max |q.1.1| |q.1.2|) q :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hne
    exact h1.max (continuousAt_const.min continuousAt_const)
  knot_smul _ _ _ _ := rfl
  image_smul k v z hk := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hk,
      ← mul_max_of_nonneg _ _ hk.le]
    rw [show (k * v.1) ^ 2 + (k * v.2) ^ 2 = k ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk.le,
      show 5 * (k * √(v.1 ^ 2 + v.2 ^ 2)) = k * (5 * √(v.1 ^ 2 + v.2 ^ 2)) by ring,
      mul_div_mul_left _ _ hk.ne']
  start_nonneg := le_rfl
  room_pos := by norm_num
  knot_mem _ z := by
    obtain ⟨h0, h1⟩ := radiusScale_mem z
    exact ⟨by linarith, by linarith⟩
  image_mem v _ := by
    refine ⟨le_trans (by norm_num) le_sup_right, sup_le ?_ (by norm_num)⟩
    refine div_le_of_le_mul₀ (le_max_of_le_left (abs_nonneg _)) (by norm_num) ?_
    have h1 : √(v.1 ^ 2 + v.2 ^ 2) ≤ |v.1| + |v.2| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs v.1, sq_abs v.2, mul_nonneg (abs_nonneg v.1) (abs_nonneg v.2)]
    linarith [le_max_left |v.1| |v.2|, le_max_right |v.1| |v.2|, abs_nonneg v.1]

/-- The support of the straightening of a top hook. -/
def topRoom : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 30 ∧ ((p.2.2 < 0 ∧ -100 < p.2.2 ∧ |p.2.1| < 100) ∨
    (0 ≤ p.2.2 ∧ 30 < |p.2.1| ∧ |p.2.1| < 90))}

/-- **A top hook is straightened.** -/
theorem exists_straightenTop :
    ∃ τ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ p ∉ topRoom, τ p = p) ∧
      (∀ p, max 0 (τ p).2.2 = max 0 p.2.2) ∧
      ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 240 → (τ p ∈ squareTop 5 ↔ p ∈ roundTop) := by
  -- the change of gauge
  let A : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ) × ℝ := Homeomorph.prodComm ℝ (ℝ × ℝ)
  obtain ⟨γ, hγ⟩ := gaugePinch.exists_homeomorph
  have hblank : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 ∨ 25 ≤ |p.1| → γ (A p) = A p := fun p hp => by
    rw [(hγ _).1]
    by_cases h0 : p.2 = 0
    · exact gaugePinch.toFun_of_gauge_le (by
        show squareGauge (p.2.1, -|p.2.2|) ≤ 0
        rw [h0, squareGauge_of_nonneg (by simp)]; simp)
    refine gaugePinch.toFun_of_knot_eq ?_
    show (65 : ℝ) = 65 / gaugeStretch p.2 p.1
    rcases hp with h | h
    · rw [gaugeStretch, gaugeRatio_of_nonneg h h0]; norm_num
    · rw [gaugeStretch, hookTaper, max_eq_left ((min_le_right _ _).trans (by linarith))]; simp
  -- the section
  obtain ⟨σ, hσ⟩ := sectionPinch.exists_homeomorph
  have hσY : ∀ q, (σ q).2 = q.2 := fun q => by rw [(hσ q).1]; rfl
  have hσfix : ∀ q, 30 ≤ |q.1.1| ∨ 30 ≤ |q.1.2| → σ q = q := fun q hq => by
    rw [(hσ q).1]
    refine sectionPinch.toFun_of_le_gauge ?_
    show (30 : ℝ) ≤ √(q.1.1 ^ 2 + q.1.2 ^ 2)
    rcases hq with h | h
    · exact h.trans (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    · exact h.trans (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  obtain ⟨ψ, hψ⟩ := exists_hookLift σ hσY fun q h => hσfix q (Or.inl h)
  let χ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := A.trans (γ.trans A.symm)
  have hχ : ∀ p, χ p = A.symm (γ (A p)) := fun _ => rfl
  have hχ1 : ∀ p, (χ p).1 = p.1 := fun p => by rw [hχ, (hγ (A p)).1]; rfl
  -- the change of gauge keeps the sign of the height
  have hχ2 : ∀ p : ℝ × ℝ × ℝ, p.2.2 < 0 → (χ p).2.2 < 0 ∧ ∃ k : ℝ, 0 < k ∧ (χ p).2 = k • p.2 := by
    intro p h
    have hv : (A p).1 ≠ 0 := fun e => by
      have : p.2 = 0 := e
      rw [this] at h; simp at h
    have hk := gaugePinch.factor_pos (A p) hv
    have e : (χ p).2 = _ • p.2 := congrArg Prod.fst (hγ (A p)).1
    refine ⟨?_, _, hk, e⟩
    rw [e]
    exact mul_neg_of_pos_of_neg hk h
  have hmax : ∀ p, max 0 (χ p).2.2 = max 0 p.2.2 := fun p => by
    rcases le_or_gt 0 p.2.2 with h | h
    · rw [hχ, hblank p (Or.inl h)]; rfl
    · rw [max_eq_left h.le, max_eq_left (hχ2 p h).1.le]
  have hχfix : ∀ p ∉ topRoom, χ p = p := fun p hp => by
    by_cases h : 0 ≤ p.2.2 ∨ 25 ≤ |p.1|
    · rw [hχ, hblank p h]; exact A.symm_apply_apply p
    rw [not_or, not_le, not_le] at h
    rw [hχ, show γ (A p) = A p from (hγ _).1.trans (gaugePinch.toFun_of_le_gauge ?_),
      A.symm_apply_apply]
    show (100 : ℝ) ≤ squareGauge (p.2.1, -|p.2.2|)
    by_contra hlt
    rw [not_le, abs_of_neg h.1, neg_neg] at hlt
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hlt
    exact hp ⟨by linarith [h.2], Or.inl ⟨h.1, by linarith, h3⟩⟩
  have hψfix : ∀ p ∉ topRoom, ψ p = p := fun p hp => by
    rw [(hψ p).1]
    refine hookMap_of_eq (hσfix _ ?_)
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    refine hp ⟨hc.2, ?_⟩
    have h1 := abs_lt.1 hc.1
    rcases le_or_gt 0 p.2.2 with h | h
    · simp only [squareGauge_of_nonneg h] at h1
      exact Or.inr ⟨h, by linarith, by linarith⟩
    · refine Or.inl ⟨h, ?_, ?_⟩
      · have := le_max_right |p.2.1| (-(5 / 3) * p.2.2)
        simp only [squareGauge] at h1; linarith
      · have := le_max_left |p.2.1| (-(5 / 3) * p.2.2)
        simp only [squareGauge] at h1; linarith
  refine ⟨χ.trans ψ, fun p hp => ?_, fun p => ?_, fun p hp => ?_⟩
  · show ψ (χ p) = p
    rw [hχfix p hp, hψfix p hp]
  · show max 0 (ψ (χ p)).2.2 = _
    rw [(hψ _).2.2.2.1, hmax]
  show ψ (χ p) ∈ squareTop 5 ↔ _
  -- after the change of gauge
  have h1 : p ∈ roundTop ↔ (squareGauge (χ p).2 - 60) ^ 2 + (χ p).1 ^ 2 <
      (20 * radiusScale (max 0 (χ p).2.2)) ^ 2 := by
    rw [hχ1, hmax]
    rcases le_or_gt 0 p.2.2 with h | h
    · rw [max_eq_right h, hχ, hblank p (Or.inl h)]
      show _ ↔ (squareGauge p.2 - 60) ^ 2 + _ < _
      rw [squareGauge_of_nonneg h, ← hookGauge_of_nonneg h]
      exact and_iff_right hp
    rw [max_eq_left h.le, radiusScale_of_le (by norm_num : (0 : ℝ) ≤ 96)]
    rw [show p ∈ roundTop ↔ (hookGauge p.2 - 60) ^ 2 + p.1 ^ 2 < (20 * radiusScale p.2.2) ^ 2 from
      and_iff_right hp, radiusScale_of_le (by linarith : p.2.2 ≤ 96)]
    rcases le_or_gt 15 |p.1| with hX | hX
    · constructor <;> intro hh <;>
        nlinarith [sq_abs p.1, sq_nonneg (hookGauge p.2 - 60), sq_nonneg (squareGauge (χ p).2 - 60)]
    have hv : (A p).1 ≠ 0 := fun e => by
      have : p.2 = 0 := e
      rw [this] at h; simp at h
    have hr : gaugeRatio p.2 ∈ Icc (1 : ℝ) 2 :=
      (gaugeRatio_mem p.2).resolve_left hv
    have hstretch : gaugeStretch p.2 p.1 = gaugeRatio p.2 := by
      rw [gaugeStretch, hookTaper, min_eq_left (by linarith), max_eq_right zero_le_one,
        min_eq_right hr.2, max_eq_right hr.1]
      ring
    have hG : ∀ v : ℝ × ℝ, v.2 < 0 → gaugePinch.gauge v = squareGauge v := fun v hv => by
      show squareGauge (v.1, -|v.2|) = _
      rw [abs_of_neg hv, neg_neg]
    obtain ⟨hneg, -, -, -⟩ := hχ2 p h
    have e : gaugePinch.gauge (γ (A p)).1 =
        pinch 0 (65 / gaugeStretch p.2 p.1) 65 100 (gaugePinch.gauge p.2) := (hγ (A p)).2
    rw [hG _ (show (γ (A p)).1.2 < 0 from hneg), hG _ h, hstretch] at e
    change squareGauge (χ p).2 = _ at e
    have hN : 0 < squareGauge p.2 := lt_max_of_lt_right (show 0 < -(5 / 3) * p.2.2 by linarith)
    have hrr := gaugeRatio_of_nonpos h.le
    rw [eq_div_iff hN.ne'] at hrr
    have hb : 65 / gaugeRatio p.2 ∈ Icc (25 : ℝ) 75 := by
      rw [mem_Icc, le_div_iff₀ (by linarith [hr.1]), div_le_iff₀ (by linarith [hr.1])]
      constructor <;> linarith [hr.1, hr.2]
    rcases le_or_gt (squareGauge p.2) (65 / gaugeRatio p.2) with hle | hgt
    · rw [pinch_left (by linarith [hb.1]) (by linarith [hb.2]) ⟨hN.le, hle⟩] at e
      have : squareGauge (χ p).2 = hookGauge p.2 := by
        have hr0 : gaugeRatio p.2 ≠ 0 := by linarith [hr.1]
        rw [e, ← hrr]; field_simp; ring
      rw [this]
    · have hlt := strictMono_pinch (a := 0) (b := 65 / gaugeRatio p.2) (c := 65) (d := 100)
        (by linarith [hb.1]) (by linarith [hb.2]) (by norm_num) (by norm_num) hgt
      rw [pinch_apply_knot (by linarith [hb.1]) (by linarith [hb.2]), ← e] at hlt
      rw [div_lt_iff₀ (by linarith [hr.1]), mul_comm, hrr] at hgt
      constructor <;> intro hh <;> nlinarith [sq_nonneg p.1]
  -- the section becomes square
  rw [h1]
  obtain ⟨-, hu, hX, -, -⟩ := hψ (χ p)
  set q : (ℝ × ℝ) × ℝ := ((squareGauge (χ p).2 - 60, (χ p).1), max 0 (χ p).2.2) with hq
  show |(ψ (χ p)).1| < 5 ∧ |squareGauge (ψ (χ p)).2 - 60| < 5 ↔ _
  rw [hX, hu, and_comm, ← max_lt_iff]
  by_cases h0 : q.1 = 0
  · have e : σ q = q := (hσ q).1.trans (sectionPinch.toFun_of_gauge_le (by
      show √(q.1.1 ^ 2 + q.1.2 ^ 2) ≤ 0
      rw [h0]; simp))
    rw [e, h0]
    have e1 : q.1.1 = 0 := by rw [h0]; rfl
    have e2 : q.1.2 = 0 := by rw [h0]; rfl
    simp only [hq] at e1 e2
    rw [e1, e2]
    have := (radiusScale_mem (max 0 (χ p).2.2)).1
    simp
    positivity
  have hP : 0 < max |q.1.1| |q.1.2| := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _))
    fun e => h0 (Prod.ext (abs_nonpos_iff.1 ((le_max_left _ _).trans e.ge))
      (abs_nonpos_iff.1 ((le_max_right _ _).trans e.ge)))
  have himg : sectionPinch.image q.1 q.2 = 5 * √(q.1.1 ^ 2 + q.1.2 ^ 2) / max |q.1.1| |q.1.2| := by
    refine max_eq_left (inf_le_left.trans ((le_div_iff₀ hP).2 ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact max_le (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hk := sectionPinch.factor_pos q h0
  have e : (σ q).1 = _ • q.1 := congrArg Prod.fst (hσ q).1
  set k := pinchFactor sectionPinch.start (sectionPinch.knot q.1 q.2) (sectionPinch.image q.1 q.2)
    sectionPinch.stop (sectionPinch.gauge q.1) with hkd
  have hg : sectionPinch.gauge (σ q).1 = k * sectionPinch.gauge q.1 := by
    rw [e]; exact sectionPinch.gauge_smul k q.1 hk
  rw [(hσ q).2, himg] at hg
  have hgpos : 0 < √(q.1.1 ^ 2 + q.1.2 ^ 2) := sectionPinch.gauge_pos h0
  obtain ⟨hd0, hd1⟩ := radiusScale_mem q.2
  have hmono := (strictMono_pinch (a := 0) (b := 20 * radiusScale q.2)
    (c := 5 * √(q.1.1 ^ 2 + q.1.2 ^ 2) / max |q.1.1| |q.1.2|) (d := 30) (by linarith) (by linarith)
    (div_pos (by linarith) hP) (by
      have := (sectionPinch.image_mem q.1 q.2).2
      rw [himg] at this
      exact this.trans_lt (by show (30 : ℝ) - 4 < 30; norm_num))).lt_iff_lt
    (a := √(q.1.1 ^ 2 + q.1.2 ^ 2)) (b := 20 * radiusScale q.2)
  rw [pinch_apply_knot (by linarith) (by linarith),
    show pinch 0 (20 * radiusScale q.2) _ 30 √(q.1.1 ^ 2 + q.1.2 ^ 2) =
      k * √(q.1.1 ^ 2 + q.1.2 ^ 2) from hg, Real.sqrt_lt' (by linarith),
    lt_div_iff₀ hP] at hmono
  rw [show (squareGauge (χ p).2 - 60) ^ 2 + (χ p).1 ^ 2 < (20 * radiusScale (max 0 (χ p).2.2)) ^ 2 ↔
    q.1.1 ^ 2 + q.1.2 ^ 2 < (20 * radiusScale q.2) ^ 2 from Iff.rfl, ← hmono, e]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hk,
    ← mul_max_of_nonneg _ _ hk.le]
  constructor <;> intro hh <;> nlinarith

/-- Near a straightened top hook the straightening of the bottom one moves nothing. -/
theorem turnHalf_notMem_topRoom {p : ℝ × ℝ × ℝ} (hX : |p.1| < 20)
    (h : p.2.2 ≤ 0 ∧ |p.1| ≤ 10 ∨ 0 ≤ p.2.2 ∧ 40 ≤ |p.2.1|) : turnHalf p ∉ topRoom := by
  rintro ⟨h1, h2⟩
  simp only [turnHalf_apply] at h1 h2
  rcases h2 with ⟨h2, -⟩ | ⟨h2, h3, -⟩
  · rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith
  · linarith

/-- **Both hooks of a clasp are straightened** by a homeomorphism fixed outside the middle of the
slab. -/
theorem exists_straighten :
    ∃ τ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ),
      (∀ p, ¬(|p.1| < 100 ∧ |p.2.1| < 100) → τ p = p) ∧
      (∀ p, (100 ≤ |p.2.2| → (τ p).2.2 = p.2.2) ∧ (100 ≤ |(τ p).2.2| → (τ p).2.2 = p.2.2)) ∧
      ∀ p : ℝ × ℝ × ℝ, |p.2.2| ≤ 240 →
        (τ p ∈ squareTop 5 ↔ p ∈ roundTop) ∧
        (turnHalf (τ p) ∈ squareTop 5 ↔ turnHalf p ∈ roundTop) := by
  obtain ⟨t, htfix, htmax, htiff⟩ := exists_straightenTop
  let b : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := turnHalf.trans (t.trans turnHalf)
  have hbfix : ∀ p, turnHalf p ∉ topRoom → b p = p := fun p hp => by
    show turnHalf (t (turnHalf p)) = p
    rw [htfix _ hp, turnHalf_turnHalf]
  have hround : ∀ p ∈ roundTop, |p.1| < 20 ∧
      (p.2.2 ≤ 0 ∧ |p.1| ≤ 10 ∨ 0 ≤ p.2.2 ∧ 40 ≤ |p.2.1|) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := roundTop_bounds hp
    refine ⟨h1, ?_⟩
    rcases le_total p.2.2 0 with h | h
    · exact Or.inl ⟨h, by linarith [h3 (by linarith)]⟩
    · rw [hookGauge_of_nonneg h, abs_lt] at h2
      exact Or.inr ⟨h, by linarith [h2.1]⟩
  have hsquare : ∀ p ∈ squareTop 5, |p.1| < 20 ∧
      (p.2.2 ≤ 0 ∧ |p.1| ≤ 10 ∨ 0 ≤ p.2.2 ∧ 40 ≤ |p.2.1|) := by
    rintro p ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rcases le_total p.2.2 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · rw [squareGauge_of_nonneg h, abs_lt] at h2
      exact Or.inr ⟨h, by linarith [h2.1]⟩
  -- a height far from the middle is not changed
  have hfar : ∀ p : ℝ × ℝ × ℝ,
      (100 ≤ |p.2.2| → (t p).2.2 = p.2.2) ∧ (100 ≤ |(t p).2.2| → (t p).2.2 = p.2.2) := fun p => by
    have hm := htmax p
    by_cases hp : p ∈ topRoom
    swap
    · rw [htfix p hp]; simp
    have hlow : p.2.2 < 0 → -100 < p.2.2 := fun h =>
      hp.2.elim (fun h' => h'.2.1) fun h' => absurd h (not_lt.2 h'.1)
    have hlow' : (t p).2.2 < 0 → -100 < (t p).2.2 := fun h => by
      by_contra hc
      have hnot : t p ∉ topRoom := fun hh =>
        hh.2.elim (fun h' => hc h'.2.1) fun h' => absurd h (not_lt.2 h'.1)
      rw [t.injective (htfix _ hnot)] at h hc
      exact hc (hlow h)
    rcases le_or_gt 0 p.2.2 with h | h
    · rw [max_eq_right h] at hm
      rcases le_or_gt 0 (t p).2.2 with h' | h'
      · rw [max_eq_right h'] at hm
        exact ⟨fun _ => hm, fun _ => hm⟩
      · rw [max_eq_left h'.le] at hm
        have := hlow' h'
        constructor <;> intro hh
        · rw [← hm, abs_zero] at hh; linarith
        · rw [abs_of_neg h'] at hh; linarith
    · rw [max_eq_left h.le] at hm
      have h' : (t p).2.2 ≤ 0 := max_eq_left_iff.1 hm
      constructor <;> intro hh
      · rw [abs_of_neg h] at hh; linarith [hlow h]
      · rw [abs_of_nonpos h'] at hh
        linarith [hlow' (by linarith)]
  have hbfar : ∀ p : ℝ × ℝ × ℝ,
      (100 ≤ |p.2.2| → (b p).2.2 = p.2.2) ∧ (100 ≤ |(b p).2.2| → (b p).2.2 = p.2.2) := fun p => by
    obtain ⟨h1, h2⟩ := hfar (turnHalf p)
    have e : (b p).2.2 = -(t (turnHalf p)).2.2 := rfl
    simp only [turnHalf_apply, abs_neg] at h1 h2
    rw [e, abs_neg]
    exact ⟨fun h => by rw [turnHalf_apply, h1 h, neg_neg],
      fun h => by rw [turnHalf_apply] at *; rw [h2 h, neg_neg]⟩
  refine ⟨t.trans b, fun p hp => ?_, fun p => ?_, fun p hz => ?_⟩
  · have h : p ∉ topRoom := fun h => hp ⟨by linarith [h.1], h.2.elim (fun h => h.2.2)
      fun h => by linarith [h.2.2]⟩
    show b (t p) = p
    rw [htfix p h]
    refine hbfix p fun h' => hp ?_
    have h1 := h'.1
    simp only [turnHalf_apply] at h1
    refine ⟨?_, by linarith⟩
    rcases h'.2 with h2 | h2
    · exact h2.2.2
    · exact h2.2.2.trans (by norm_num)
  · show (100 ≤ _ → (b (t p)).2.2 = _) ∧ (100 ≤ |(b (t p)).2.2| → _)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := (hfar p).1 h
      rw [(hbfar (t p)).1 (by rwa [h1]), h1]
    · have h1 := (hbfar (t p)).2 h
      show (b (t p)).2.2 = _
      rw [h1] at h ⊢
      exact (hfar p).2 h
  have hz' := abs_le.1 hz
  have htz : (t p).2.2 ≤ 240 ∧ -240 ≤ (t p).2.2 := by
    constructor
    · have h := le_max_right (0 : ℝ) (t p).2.2
      rw [htmax p] at h
      exact h.trans (max_le (by norm_num) hz'.2)
    · by_contra hc
      rw [not_le] at hc
      have := (hfar p).2 (by rw [abs_of_neg (by linarith : (t p).2.2 < 0)]; linarith)
      linarith
  have hbnd : ∀ q : ℝ × ℝ × ℝ, turnHalf (b q) = t (turnHalf q) := fun q =>
    turnHalf_turnHalf _
  constructor
  · show b (t p) ∈ squareTop 5 ↔ _
    rw [← htiff p hz'.2]
    constructor <;> intro h
    · obtain ⟨h1, h2⟩ := hsquare _ h
      rwa [b.injective (hbfix _ (turnHalf_notMem_topRoom h1 h2))] at h
    · obtain ⟨h1, h2⟩ := hsquare _ h
      rwa [hbfix _ (turnHalf_notMem_topRoom h1 h2)]
  · show turnHalf (b (t p)) ∈ squareTop 5 ↔ _
    rw [hbnd, htiff _ (by simp only [turnHalf_apply]; linarith [htz.2])]
    constructor <;> intro h
    · obtain ⟨h1, h2⟩ := hround _ h
      have := turnHalf_notMem_topRoom h1 h2
      rw [turnHalf_turnHalf] at this
      rwa [← t.injective (htfix _ this)]
    · obtain ⟨h1, h2⟩ := hround _ h
      have := turnHalf_notMem_topRoom h1 h2
      rw [turnHalf_turnHalf] at this
      rwa [htfix _ this]

end Clasp

end FiniteTypeFoundations

end
