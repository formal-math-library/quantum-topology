/-
Retraction of the domain of a star chart onto its spine, through embeddings of the domain into
itself.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.ChartOpen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The spine of a star chart

The spine of the chart domain of a constituent of a graph clasper consists of the segments from
the centre along the directions of the slots in use and, for a leaf, the unit circle.  The maps
`Clasper.spineMap S c lam`, `0 < lam ≤ 1`, are embeddings of the domain into itself, the
identity for `lam = 1`, and their limit at `lam = 0` maps the domain onto the spine.  Each is the
product of the scaling of the height by `lam` with the composite of two maps of the plane: the
first scales the transversal coordinate in the half planes `Re ζ > 8/5` of the slots, and the
second moves along the rays towards the circle of radius `c` away from these half planes.  On
the boxes around the bands they scale the height and the transversal coordinate by `lam`, so that
they commute with the changes of charts.

Here `c` is the radius of the core of the constituent, `1` for a leaf and `0` otherwise, and `S`
is the set of its slots.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Coordinates along and across a slot -/

/-- The coordinate along the direction of the slot `k`. -/
def slotX (k : Fin 3) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) (slotDir k)))

/-- The coordinate across the direction of the slot `k`. -/
def slotY (k : Fin 3) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) (slotDir k)))

/-- The coordinate along a slot is the real part after turning the slot back to slot `0`. -/
theorem slotX_apply (k : Fin 3) (ζ : ℂ) :
    slotX k ζ = ((starRingEnd ℂ) (slotDir k) * ζ).re := rfl

/-- The coordinate across a slot is the imaginary part after turning it back to slot `0`. -/
theorem slotY_apply (k : Fin 3) (ζ : ℂ) :
    slotY k ζ = ((starRingEnd ℂ) (slotDir k) * ζ).im := rfl

/-- The coordinates of a point given in the frame of the slot. -/
theorem slotX_slotDir_mul (k : Fin 3) (z : ℂ) : slotX k (slotDir k * z) = z.re := by
  rw [slotX_apply, conj_slotDir_mul_cancel]

/-- The coordinates of a point given in the frame of the slot. -/
theorem slotY_slotDir_mul (k : Fin 3) (z : ℂ) : slotY k (slotDir k * z) = z.im := by
  rw [slotY_apply, conj_slotDir_mul_cancel]

/-- A point is the combination of its coordinates at a slot. -/
theorem slotDir_mul_coord (k : Fin 3) (ζ : ℂ) :
    slotDir k * ((slotX k ζ : ℂ) + slotY k ζ * Complex.I) = ζ := by
  rw [slotX_apply, slotY_apply, Complex.re_add_im, slotDir_mul_conj_cancel]

/-- A point is determined by its coordinates at a slot. -/
theorem ext_slot {k : Fin 3} {ζ ζ' : ℂ} (hx : slotX k ζ = slotX k ζ')
    (hy : slotY k ζ = slotY k ζ') : ζ = ζ' := by
  rw [← slotDir_mul_coord k ζ, ← slotDir_mul_coord k ζ', hx, hy]

/-- The square of the norm in the coordinates of a slot. -/
theorem norm_sq_eq_slot (k : Fin 3) (ζ : ℂ) :
    ‖ζ‖ ^ 2 = slotX k ζ ^ 2 + slotY k ζ ^ 2 := by
  conv_lhs => rw [← slotDir_mul_coord k ζ, norm_mul, norm_slotDir, one_mul]
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The coordinate along a slot is at most the norm. -/
theorem slotX_le_norm (k : Fin 3) (ζ : ℂ) : slotX k ζ ≤ ‖ζ‖ := by
  nlinarith [norm_sq_eq_slot k ζ, norm_nonneg ζ, sq_nonneg (slotY k ζ)]

/-- The coordinate along a slot in terms of those of another slot. -/
theorem slotX_of_ne {k l : Fin 3} (h : k ≠ l) (ζ : ℂ) :
    slotX l ζ = -slotX k ζ / 2 + Real.sqrt 3 / 2 * slotY k ζ ∨
      slotX l ζ = -slotX k ζ / 2 - Real.sqrt 3 / 2 * slotY k ζ := by
  rcases slotDir_eq_mul_of_ne h.symm with hd | hd
  · right
    rw [slotX_apply l, ← slotDir_mul_coord k ζ, slotX_slotDir_mul, slotY_slotDir_mul, hd]
    rw [mul_assoc, conj_slotDir_mul_cancel]
    simp [Complex.mul_re]
    ring
  · left
    rw [slotX_apply l, ← slotDir_mul_coord k ζ, slotX_slotDir_mul, slotY_slotDir_mul, hd]
    rw [mul_assoc, conj_slotDir_mul_cancel]
    simp [Complex.mul_re]
    ring

/-! ### The cut-offs -/

/-- A smooth step which vanishes up to `a` and is `1` from `a + 1/10` on. -/
def spineStep (a x : ℝ) : ℝ := Real.smoothTransition (10 * (x - a))

/-- The step vanishes up to `a`. -/
theorem spineStep_zero {a x : ℝ} (h : x ≤ a) : spineStep a x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` from `a + 1/10` on. -/
theorem spineStep_one {a x : ℝ} (h : a + 1 / 10 ≤ x) : spineStep a x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step takes values in the unit interval. -/
theorem spineStep_mem (a x : ℝ) : spineStep a x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The step is monotone. -/
theorem monotone_spineStep (a : ℝ) : Monotone (spineStep a) := fun x y h => by
  exact Real.smoothTransition.monotone (by linarith)

/-- The step is smooth. -/
theorem contDiff_spineStep (a : ℝ) : ContDiff ℝ ∞ (spineStep a) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The step is flat up to `a`. -/
theorem deriv_spineStep_zero {a x : ℝ} (h : x ≤ a) : deriv (spineStep a) x = 0 :=
  IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun y => by rw [spineStep_zero h]; exact (spineStep_mem a y).1)

/-- The step does not decrease. -/
theorem deriv_spineStep_nonneg (a x : ℝ) : 0 ≤ deriv (spineStep a) x :=
  (monotone_spineStep a).deriv_nonneg

/-! ### The plane of a constituent -/

/-- The projection to the plane of the domain of the star chart of a constituent with slots `S`
and core radius `c`. -/
def spinePlane (S : Finset (Fin 3)) (c : ℝ) : Set ℂ :=
  {ζ | (‖ζ‖ < 3 ∨ ∃ k ∈ S, 0 < slotX k ζ ∧ slotX k ζ < 7 / 2 ∧ |slotY k ζ| < 11 / 5) ∧
    (c = 1 → 2 / 5 < ‖ζ‖)}

/-- A point of the plane of a constituent outside the disc of radius `3` lies far out in one of
its bands. -/
theorem spinePlane_far {S : Finset (Fin 3)} {c : ℝ} {ζ : ℂ} (h : ζ ∈ spinePlane S c)
    (h3 : ¬ ‖ζ‖ < 3) :
    ∃ k ∈ S, 2 < slotX k ζ ∧ slotX k ζ < 7 / 2 ∧ |slotY k ζ| < 11 / 5 := by
  obtain ⟨k, hk, h0, h1, h2⟩ := h.1.resolve_left h3
  refine ⟨k, hk, ?_, h1, h2⟩
  by_contra h'
  refine h3 ?_
  nlinarith [norm_sq_eq_slot k ζ, norm_nonneg ζ, sq_abs (slotY k ζ), abs_nonneg (slotY k ζ)]

/-- In the plane of a constituent a point is further than `3/2` along one slot only. -/
theorem slot_eq_of_spinePlane {S : Finset (Fin 3)} {c : ℝ} {ζ : ℂ} (h : ζ ∈ spinePlane S c)
    {k l : Fin 3} (hk : 3 / 2 < slotX k ζ) (hl : 3 / 2 < slotX l ζ) : k = l := by
  by_contra hne
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  by_cases h3 : ‖ζ‖ < 3
  · have hn := norm_sq_eq_slot k ζ
    have h9 : slotX k ζ ^ 2 + slotY k ζ ^ 2 < 9 := by nlinarith [norm_nonneg ζ]
    rcases slotX_of_ne hne ζ with e | e <;> rw [e] at hl <;>
      nlinarith [sq_nonneg (slotX k ζ * Real.sqrt 3 - slotY k ζ),
        sq_nonneg (slotX k ζ * Real.sqrt 3 + slotY k ζ)]
  · obtain ⟨m, -, h2, -, hy⟩ := spinePlane_far h h3
    have key : ∀ n, n ≠ m → slotX n ζ < 3 / 2 := by
      intro n hn
      rw [abs_lt] at hy
      rcases slotX_of_ne hn.symm ζ with e | e <;> rw [e] <;>
        nlinarith [hy.1, hy.2]
    by_cases hkm : k = m
    · exact absurd hl (not_lt.2 (key l fun e => hne (hkm.trans e.symm)).le)
    · exact absurd hk (not_lt.2 (key k hkm).le)

/-! ### Squeezing the bands -/

/-- The squeeze of the bands: the transversal coordinate at each slot is scaled beyond
`Re ζ = 3/2`. -/
def bandSqueeze (S : Finset (Fin 3)) (lam : ℝ) (ζ : ℂ) : ℂ :=
  ζ - (1 - lam) • ∑ k ∈ S, (spineStep (3 / 2) (slotX k ζ) * slotY k ζ) • (slotDir k * Complex.I)

/-- The squeeze of the bands is the identity away from them. -/
theorem bandSqueeze_of_forall_le {S : Finset (Fin 3)} {lam : ℝ} {ζ : ℂ}
    (h : ∀ k ∈ S, slotX k ζ ≤ 3 / 2) : bandSqueeze S lam ζ = ζ := by
  rw [bandSqueeze, Finset.sum_eq_zero fun k hk => by rw [spineStep_zero (h k hk), zero_mul,
    zero_smul], smul_zero, sub_zero]

variable {S : Finset (Fin 3)} {c lam : ℝ} {ζ : ℂ}

/-- The squeeze of the bands in the coordinates of a slot beyond `3/2`. -/
theorem bandSqueeze_slot (h : ζ ∈ spinePlane S c) {k : Fin 3} (hk : k ∈ S)
    (hx : 3 / 2 < slotX k ζ) :
    slotX k (bandSqueeze S lam ζ) = slotX k ζ ∧
      slotY k (bandSqueeze S lam ζ) =
        (1 - (1 - lam) * spineStep (3 / 2) (slotX k ζ)) * slotY k ζ := by
  have e : bandSqueeze S lam ζ = slotDir k * ((slotX k ζ : ℂ) +
      (((1 - (1 - lam) * spineStep (3 / 2) (slotX k ζ)) * slotY k ζ : ℝ) : ℂ) * Complex.I) := by
    rw [bandSqueeze, Finset.sum_eq_single k (fun l _ hlk => by
      rw [spineStep_zero (not_lt.1 fun hl => hlk (slot_eq_of_spinePlane h hx hl).symm), zero_mul,
        zero_smul]) (fun hk' => absurd hk hk')]
    conv_lhs => arg 1; rw [← slotDir_mul_coord k ζ]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [e, slotX_slotDir_mul, slotY_slotDir_mul]
  simp

/-- The squeeze of the bands keeps the plane of the constituent. -/
theorem bandSqueeze_mem (h : ζ ∈ spinePlane S c) (hl : lam ∈ Icc (0 : ℝ) 1) :
    bandSqueeze S lam ζ ∈ spinePlane S c := by
  by_cases hex : ∃ k ∈ S, 3 / 2 < slotX k ζ
  · obtain ⟨k, hk, hx⟩ := hex
    obtain ⟨hX, hY⟩ := bandSqueeze_slot (lam := lam) h hk hx
    obtain ⟨s0, s1⟩ := spineStep_mem (3 / 2) (slotX k ζ)
    have hf0 : 0 ≤ 1 - (1 - lam) * spineStep (3 / 2) (slotX k ζ) := by nlinarith [hl.1, hl.2]
    have hf1 : 1 - (1 - lam) * spineStep (3 / 2) (slotX k ζ) ≤ 1 := by nlinarith [hl.1, hl.2]
    have hYle : |slotY k (bandSqueeze S lam ζ)| ≤ |slotY k ζ| := by
      rw [hY, abs_mul, abs_of_nonneg hf0]
      exact mul_le_of_le_one_left (abs_nonneg _) hf1
    refine ⟨?_, fun _ => ?_⟩
    · by_cases h3 : ‖ζ‖ < 3
      · refine Or.inl (lt_of_le_of_lt ?_ h3)
        nlinarith [norm_sq_eq_slot k ζ, norm_sq_eq_slot k (bandSqueeze S lam ζ), norm_nonneg ζ,
          norm_nonneg (bandSqueeze S lam ζ), sq_le_sq.2 hYle]
      · obtain ⟨m, hm, h2, h7, hy⟩ := spinePlane_far h h3
        obtain rfl := slot_eq_of_spinePlane h hx (by linarith : 3 / 2 < slotX m ζ)
        exact Or.inr ⟨k, hk, by rw [hX]; linarith, by rw [hX]; exact h7, hYle.trans_lt hy⟩
    · have := slotX_le_norm k (bandSqueeze S lam ζ)
      rw [hX] at this
      linarith
  · push Not at hex
    rwa [bandSqueeze_of_forall_le hex]

/-- For a positive parameter the squeeze of the bands is injective. -/
theorem injOn_bandSqueeze (hl : lam ∈ Ioc (0 : ℝ) 1) :
    InjOn (bandSqueeze S lam) (spinePlane S c) := by
  have hl' : lam ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hl
  intro ζ h ζ' h' he
  have hpos : ∀ x, 0 < 1 - (1 - lam) * spineStep (3 / 2) x := fun x => by
    obtain ⟨s0, s1⟩ := spineStep_mem (3 / 2) x
    nlinarith [hl.1, hl.2]
  by_cases hex : ∃ k ∈ S, 3 / 2 < slotX k ζ ∨ 3 / 2 < slotX k ζ'
  · obtain ⟨k, hk, hx⟩ := hex
    have aux : ∀ {a b : ℂ}, a ∈ spinePlane S c → b ∈ spinePlane S c →
        bandSqueeze S lam a = bandSqueeze S lam b → 3 / 2 < slotX k a → a = b := by
      intro a b ha hb hab hxa
      obtain ⟨hX, hY⟩ := bandSqueeze_slot (lam := lam) ha hk hxa
      have hxb : 3 / 2 < slotX k b := by
        by_contra hn
        by_cases hexb : ∃ l ∈ S, 3 / 2 < slotX l b
        · obtain ⟨l, hlS, hxl⟩ := hexb
          have hXl := (bandSqueeze_slot (lam := lam) hb hlS hxl).1
          have hkl : k = l := slot_eq_of_spinePlane (bandSqueeze_mem ha hl') (by rw [hX]; exact hxa)
            (by rw [hab, hXl]; exact hxl)
          exact hn (hkl ▸ hxl)
        · push Not at hexb
          rw [hab, bandSqueeze_of_forall_le hexb] at hX
          exact hn (hX ▸ hxa)
      obtain ⟨hX', hY'⟩ := bandSqueeze_slot (lam := lam) hb hk hxb
      rw [hab, hX'] at hX
      rw [hab, hY', hX] at hY
      exact ext_slot hX.symm (mul_left_cancel₀ (hpos _).ne' hY).symm
    rcases hx with hx | hx
    · exact aux h h' he hx
    · exact (aux h' h he.symm hx).symm
  · push Not at hex
    rwa [bandSqueeze_of_forall_le fun k hk => (hex k hk).1,
      bandSqueeze_of_forall_le fun k hk => (hex k hk).2] at he

/-- The differential of the squeeze of the bands. -/
theorem hasFDerivAt_bandSqueeze (S : Finset (Fin 3)) (lam : ℝ) (ζ : ℂ) :
    HasFDerivAt (bandSqueeze S lam)
      (ContinuousLinearMap.id ℝ ℂ - (1 - lam) • ∑ k ∈ S,
        ((spineStep (3 / 2) (slotX k ζ) • slotY k + slotY k ζ •
          deriv (spineStep (3 / 2)) (slotX k ζ) • slotX k)).smulRight (slotDir k * Complex.I))
      ζ := by
  refine (hasFDerivAt_id ζ).sub ((HasFDerivAt.fun_sum fun k _ => ?_).fun_const_smul _)
  refine HasFDerivAt.smul_const ?_ _
  exact (((contDiff_spineStep _).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt ζ
    (slotX k).hasFDerivAt).mul (slotY k).hasFDerivAt

/-- For a positive parameter the squeeze of the bands has injective differential. -/
theorem injective_fderiv_bandSqueeze (h : ζ ∈ spinePlane S c) (hl : lam ∈ Ioc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (bandSqueeze S lam) ζ) := by
  rw [(hasFDerivAt_bandSqueeze S lam ζ).fderiv, injective_iff_map_eq_zero]
  intro v hv
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, smul_eq_mul] at hv
  by_cases hex : ∃ k ∈ S, 3 / 2 < slotX k ζ
  · obtain ⟨k, hk, hx⟩ := hex
    rw [Finset.sum_eq_single k (fun l _ hlk => by
      have hle : slotX l ζ ≤ 3 / 2 :=
        not_lt.1 fun hl' => hlk (slot_eq_of_spinePlane h hx hl').symm
      rw [spineStep_zero hle, deriv_spineStep_zero hle, zero_mul, zero_mul, mul_zero, add_zero,
        zero_smul]) (fun hk' => absurd hk hk')] at hv
    obtain ⟨s0, s1⟩ := spineStep_mem (3 / 2) (slotX k ζ)
    have h1 := congrArg (slotX k) hv
    have h2 := congrArg (slotY k) hv
    simp only [map_sub, map_smul, map_zero, slotX_slotDir_mul, slotY_slotDir_mul, Complex.I_re,
      Complex.I_im, smul_eq_mul, mul_zero, mul_one, sub_zero] at h1 h2
    rw [h1, mul_zero, mul_zero, add_zero] at h2
    have h3 : (1 - (1 - lam) * spineStep (3 / 2) (slotX k ζ)) * slotY k v = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · nlinarith [hl.1, hl.2]
    · exact ext_slot (k := k) (h1.trans (map_zero _).symm) (h4.trans (map_zero _).symm)
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk => by
      rw [spineStep_zero (hex k hk), deriv_spineStep_zero (hex k hk), zero_mul, zero_mul,
        mul_zero, add_zero, zero_smul], smul_zero, sub_zero] at hv
    exact hv

/-! ### Moving along the rays -/

/-- The weight of the move along the rays: `1` far out along the slots, the parameter near the
centre. -/
def radWeight (S : Finset (Fin 3)) (lam : ℝ) (ζ : ℂ) : ℝ :=
  lam + (1 - lam) * ∑ k ∈ S, spineStep (8 / 5) (slotX k ζ)

/-- The factor of the move along the rays towards the circle of radius `c`. -/
def radFactor (S : Finset (Fin 3)) (c lam : ℝ) (ζ : ℂ) : ℝ :=
  radWeight S lam ζ + (1 - radWeight S lam ζ) * (c / ‖ζ‖)

/-- The move along the rays towards the circle of radius `c`. -/
def radSqueeze (S : Finset (Fin 3)) (c lam : ℝ) (ζ : ℂ) : ℂ := radFactor S c lam ζ • ζ

/-- The sum of the cut-offs of the slots lies in the unit interval. -/
theorem sum_spineStep_mem (h : ζ ∈ spinePlane S c) :
    ∑ k ∈ S, spineStep (8 / 5) (slotX k ζ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun k _ => (spineStep_mem _ _).1, ?_⟩
  by_cases hex : ∃ k ∈ S, 3 / 2 < slotX k ζ
  · obtain ⟨k, hk, hx⟩ := hex
    rw [Finset.sum_eq_single k (fun l _ hlk => spineStep_zero (by
      have := not_lt.1 fun hl => hlk (slot_eq_of_spinePlane h hx hl).symm
      linarith)) (fun hk' => absurd hk hk')]
    exact (spineStep_mem _ _).2
  · push Not at hex
    rw [Finset.sum_eq_zero fun k hk => spineStep_zero (by linarith [hex k hk])]
    exact zero_le_one

/-- The weight lies between the parameter and one. -/
theorem radWeight_mem (h : ζ ∈ spinePlane S c) (hl : lam ≤ 1) :
    radWeight S lam ζ ∈ Icc lam 1 := by
  obtain ⟨h0, h1⟩ := sum_spineStep_mem h
  constructor <;> unfold radWeight <;> nlinarith

/-- Beyond `17/10` along a slot the move along the rays is the identity. -/
theorem radSqueeze_of_le (h : ζ ∈ spinePlane S c) {k : Fin 3} (hk : k ∈ S)
    (hx : 17 / 10 ≤ slotX k ζ) : radSqueeze S c lam ζ = ζ := by
  have hw : radWeight S lam ζ = 1 := by
    rw [radWeight, Finset.sum_eq_single k (fun l _ hlk => spineStep_zero (by
      have := not_lt.1 fun hl => hlk
        (slot_eq_of_spinePlane h (by linarith : 3 / 2 < slotX k ζ) hl).symm
      linarith)) (fun hk' => absurd hk hk'), spineStep_one (by linarith)]
    ring
  rw [radSqueeze, radFactor, hw, sub_self, zero_mul, add_zero, one_smul]

/-- Near the centre the weight is the parameter. -/
theorem radWeight_of_forall_le (h : ∀ k ∈ S, slotX k ζ ≤ 8 / 5) : radWeight S lam ζ = lam := by
  rw [radWeight, Finset.sum_eq_zero fun k hk => spineStep_zero (h k hk), mul_zero, add_zero]

/-- The weight does not decrease along the rays. -/
theorem radWeight_le_smul (hl : lam ≤ 1) {a : ℝ} (ha : 1 ≤ a) :
    radWeight S lam ζ ≤ radWeight S lam (a • ζ) := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
    (by linarith))
  rw [map_smul, smul_eq_mul]
  rcases le_or_gt 0 (slotX k ζ) with hx | hx
  · exact monotone_spineStep _ (by nlinarith)
  · rw [spineStep_zero (by linarith)]
    exact (spineStep_mem _ _).1

/-- The norm of the image under the move along the rays. -/
theorem norm_radSqueeze (hc : 0 ≤ c) (h : ζ ∈ spinePlane S c) (hl : lam ∈ Icc (0 : ℝ) 1)
    (hζ : ζ ≠ 0) :
    ‖radSqueeze S c lam ζ‖ = radWeight S lam ζ * ‖ζ‖ + (1 - radWeight S lam ζ) * c := by
  obtain ⟨w0, w1⟩ := radWeight_mem h hl.2
  have hn := norm_pos_iff.2 hζ
  have hf : 0 ≤ radFactor S c lam ζ :=
    add_nonneg (hl.1.trans w0) (mul_nonneg (by linarith) (div_nonneg hc hn.le))
  rw [radSqueeze, norm_smul, Real.norm_of_nonneg hf, radFactor]
  field_simp

/-- The move along the rays keeps the plane of the constituent. -/
theorem radSqueeze_mem (hc : c = 0 ∨ c = 1) (h : ζ ∈ spinePlane S c)
    (hl : lam ∈ Icc (0 : ℝ) 1) : radSqueeze S c lam ζ ∈ spinePlane S c := by
  by_cases h3 : ‖ζ‖ < 3
  · rcases eq_or_ne ζ 0 with rfl | hζ
    · rwa [radSqueeze, smul_zero]
    have hn := norm_radSqueeze (by rcases hc with rfl | rfl <;> norm_num) h hl hζ
    obtain ⟨w0, w1⟩ := radWeight_mem h hl.2
    have w0' := hl.1.trans w0
    refine ⟨Or.inl ?_, fun hc1 => ?_⟩
    · rw [hn]
      rcases hc with rfl | rfl <;> nlinarith [norm_nonneg ζ]
    · rw [hn, hc1]
      nlinarith [h.2 hc1]
  · obtain ⟨k, hk, h2, -⟩ := spinePlane_far h h3
    rwa [radSqueeze_of_le h hk (by linarith)]

/-- For a positive parameter the move along the rays is injective. -/
theorem injOn_radSqueeze (hc : c = 0 ∨ c = 1) (hl : lam ∈ Ioc (0 : ℝ) 1) :
    InjOn (radSqueeze S c lam) (spinePlane S c) := by
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have hl' : lam ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hl
  have hpos : ∀ ζ ∈ spinePlane S c, ζ ≠ 0 → 0 < radFactor S c lam ζ := fun ζ h hζ => by
    obtain ⟨w0, w1⟩ := radWeight_mem h hl.2
    exact add_pos_of_pos_of_nonneg (hl.1.trans_le w0)
      (mul_nonneg (by linarith) (div_nonneg hc0 (norm_nonneg _)))
  intro ζ h ζ' h' he
  rcases eq_or_ne ζ 0 with rfl | hζ
  · by_contra hne
    rw [radSqueeze, smul_zero, eq_comm, radSqueeze, smul_eq_zero] at he
    exact he.elim (hpos ζ' h' (Ne.symm hne)).ne' (Ne.symm hne)
  rcases eq_or_ne ζ' 0 with rfl | hζ'
  · rw [radSqueeze, radSqueeze, smul_zero, smul_eq_zero] at he
    exact he.elim (fun e => absurd e (hpos ζ h hζ).ne') id
  have key : ∀ {ζ : ℂ}, ζ ∈ spinePlane S c → ζ ≠ 0 → ∀ {a : ℝ}, 1 < a →
      a • ζ ∈ spinePlane S c → radSqueeze S c lam (a • ζ) ≠ radSqueeze S c lam ζ := by
    intro ζ h hζ a ha hb he
    have hn := congrArg (‖·‖) he
    rw [norm_radSqueeze hc0 hb hl' (smul_ne_zero (by linarith) hζ),
      norm_radSqueeze hc0 h hl' hζ, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ a)] at hn
    have hm := radWeight_le_smul (S := S) (ζ := ζ) hl.2 ha.le
    have hr := norm_pos_iff.2 hζ
    obtain ⟨w0, w1⟩ := radWeight_mem h hl.2
    obtain ⟨v0, v1⟩ := radWeight_mem hb hl.2
    rcases le_or_gt c ‖ζ‖ with hcr | hcr
    · have h5 : (radWeight S lam (a • ζ) - radWeight S lam ζ) * (a * ‖ζ‖ - c) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith [mul_pos (hl.1.trans_le w0) (mul_pos (by linarith : (0 : ℝ) < a - 1) hr)]
    · have hle : ∀ k ∈ S, slotX k ζ ≤ 8 / 5 := fun k _ => by
        have := slotX_le_norm k ζ
        rcases hc with rfl | rfl <;> linarith
      rw [radWeight_of_forall_le hle] at hn hm
      rcases le_or_gt c (a * ‖ζ‖) with hca | hca
      · nlinarith [mul_nonneg (hl.1.le.trans v0) (sub_nonneg.2 hca),
          mul_pos hl.1 (sub_pos.2 hcr)]
      · have hle' : ∀ k ∈ S, slotX k (a • ζ) ≤ 8 / 5 := fun k _ => by
          have h6 := slotX_le_norm k (a • ζ)
          rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ a)] at h6
          rcases hc with rfl | rfl <;> linarith
        rw [radWeight_of_forall_le hle'] at hn
        nlinarith [mul_pos hl.1 (mul_pos (by linarith : (0 : ℝ) < a - 1) hr)]
  have hf := hpos ζ h hζ
  have hf' := hpos ζ' h' hζ'
  set a := radFactor S c lam ζ / radFactor S c lam ζ' with ha
  have hζ'a : ζ' = a • ζ := by
    have h1 : (radFactor S c lam ζ')⁻¹ • (radSqueeze S c lam ζ) = ζ' := by
      rw [he, radSqueeze, smul_smul, inv_mul_cancel₀ hf'.ne', one_smul]
    rw [← h1, radSqueeze, smul_smul, ha, mul_comm, ← div_eq_mul_inv]
  rcases lt_trichotomy a 1 with hlt | heq | hgt
  · have hapos : 0 < a := div_pos hf hf'
    have hinv : ζ = a⁻¹ • ζ' := by rw [hζ'a, smul_smul, inv_mul_cancel₀ hapos.ne', one_smul]
    exact absurd (by rw [← hinv]; exact he)
      (key h' hζ' ((one_lt_inv₀ hapos).2 hlt) (hinv ▸ h))
  · rw [hζ'a, heq, one_smul]
  · exact absurd (by rw [← hζ'a]; exact he.symm) (key h hζ hgt (hζ'a ▸ h'))

/-- The move along the rays is smooth in the parameter and the point. -/
theorem contDiffAt_radSqueeze (hc : c = 0 ∨ c = 1) (lam : ℝ) (h : ζ ∈ spinePlane S c) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => radSqueeze S c p.1 p.2) (lam, ζ) := by
  have hw : ContDiff ℝ ∞ (fun p : ℝ × ℂ => radWeight S p.1 p.2) :=
    contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul (ContDiff.sum fun k _ =>
      (contDiff_spineStep _).comp ((slotX k).contDiff.comp contDiff_snd)))
  refine ContDiffAt.smul (hw.contDiffAt.add
    ((contDiffAt_const.sub hw.contDiffAt).mul ?_)) contDiffAt_snd
  rcases hc with rfl | rfl
  · simp only [zero_div]
    exact contDiffAt_const
  · have h0 : ζ ≠ 0 := by
      intro e
      have := h.2 rfl
      rw [e, norm_zero] at this
      norm_num at this
    exact contDiffAt_const.div ((contDiffAt_norm ℝ h0).comp (lam, ζ) contDiffAt_snd)
      (norm_ne_zero_iff.2 h0)

/-- For a positive parameter the move along the rays has injective differential. -/
theorem injective_fderiv_radSqueeze (hc : c = 0 ∨ c = 1) (h : ζ ∈ spinePlane S c)
    (hl : lam ∈ Ioc (0 : ℝ) 1) : Function.Injective (fderiv ℝ (radSqueeze S c lam) ζ) := by
  have hc0 : 0 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨w0, w1⟩ := radWeight_mem h hl.2
  have hsum : ∀ t : ℝ, HasDerivAt (fun s : ℝ => radWeight S lam (s • ζ))
      ((1 - lam) * ∑ k ∈ S, deriv (spineStep (8 / 5)) (slotX k (t • ζ)) * slotX k ζ) t := by
    intro t
    refine (HasDerivAt.const_mul (1 - lam) (HasDerivAt.fun_sum fun k _ => ?_)).const_add lam
    have hlin : HasDerivAt (fun s : ℝ => slotX k (s • ζ)) (slotX k ζ) t := by
      simp only [map_smul, smul_eq_mul]
      simpa using (hasDerivAt_id t).mul_const (slotX k ζ)
    exact (((contDiff_spineStep _).differentiable (by simp) _).hasDerivAt).comp t hlin
  set m : ℝ := (1 - lam) * ∑ k ∈ S, deriv (spineStep (8 / 5)) (slotX k ζ) * slotX k ζ with hm
  have hm0 : 0 ≤ m := mul_nonneg (by linarith [hl.2]) (Finset.sum_nonneg fun k _ => by
    rcases le_or_gt (slotX k ζ) (8 / 5) with hx | hx
    · rw [deriv_spineStep_zero hx, zero_mul]
    · exact mul_nonneg (deriv_spineStep_nonneg _ _) (by linarith))
  have hmc : m ≠ 0 → c ≤ ‖ζ‖ := fun hne => by
    by_contra hn
    refine hne (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_))
    have := slotX_le_norm k ζ
    rw [deriv_spineStep_zero (by rcases hc with rfl | rfl <;> linarith), zero_mul]
  have hd : ContDiffAt ℝ ∞ (radFactor S c lam) ζ := by
    refine ContDiffAt.add ?_ (ContDiffAt.mul (contDiffAt_const.sub ?_) ?_)
    · exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
        ((contDiff_spineStep _).comp (slotX k).contDiff).contDiffAt))
    · exact contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
        ((contDiff_spineStep _).comp (slotX k).contDiff).contDiffAt))
    · rcases hc with rfl | rfl
      · simp only [zero_div]
        exact contDiffAt_const
      · have h0 : ζ ≠ 0 := by
          intro e
          have := h.2 rfl
          rw [e, norm_zero] at this
          norm_num at this
        exact contDiffAt_const.div (contDiffAt_norm ℝ h0) (norm_ne_zero_iff.2 h0)
  have hF : HasFDerivAt (radSqueeze S c lam)
      (radFactor S c lam ζ • ContinuousLinearMap.id ℝ ℂ +
        (fderiv ℝ (radFactor S c lam) ζ).smulRight ζ) ζ :=
    ((hd.differentiableAt (by simp)).hasFDerivAt).smul (hasFDerivAt_id ζ)
  rw [hF.fderiv, injective_iff_map_eq_zero]
  intro v hv
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply] at hv
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [smul_zero, add_zero] at hv
    refine (smul_eq_zero.1 hv).resolve_left fun e => ?_
    rw [radFactor, norm_zero, div_zero, mul_zero, add_zero] at e
    linarith [hl.1]
  have hn := norm_pos_iff.2 hζ
  -- the derivative along the ray
  have hray : fderiv ℝ (radFactor S c lam) ζ ζ =
      m * (1 - c / ‖ζ‖) - (1 - radWeight S lam ζ) * (c / ‖ζ‖) := by
    have hlin : HasDerivAt (fun s : ℝ => s • ζ) ζ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const ζ
    have hat : HasFDerivAt (radFactor S c lam) (fderiv ℝ (radFactor S c lam) ζ) ((1 : ℝ) • ζ) := by
      rw [one_smul]; exact (hd.differentiableAt (by simp)).hasFDerivAt
    have h1 := hat.comp_hasDerivAt (1 : ℝ) hlin
    have hq : HasDerivAt (fun s : ℝ => c / ‖s • ζ‖) (-(c / ‖ζ‖)) 1 := by
      have e : (fun s : ℝ => c / ‖ζ‖ * s⁻¹) =ᶠ[𝓝 1] fun s : ℝ => c / ‖s • ζ‖ := by
        filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        field_simp
      refine HasDerivAt.congr_of_eventuallyEq ?_ e.symm
      simpa using ((hasDerivAt_inv (one_ne_zero (α := ℝ))).const_mul (c / ‖ζ‖))
    have hw := hsum 1
    have h2 : HasDerivAt (fun s : ℝ => radFactor S c lam (s • ζ))
        (m * (1 - c / ‖ζ‖) - (1 - radWeight S lam ζ) * (c / ‖ζ‖)) 1 := by
      have := hw.add ((hw.const_sub 1).mul hq)
      simp only [one_smul] at this
      exact this.congr_deriv (by rw [hm]; ring)
    exact h1.unique h2
  set a := fderiv ℝ (radFactor S c lam) ζ v with ha
  have hp : 0 < radFactor S c lam ζ + fderiv ℝ (radFactor S c lam) ζ ζ := by
    rw [hray, radFactor]
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0]
      linarith [hl.1]
    · have : c / ‖ζ‖ ≤ 1 := (div_le_one hn).2 (hmc h0)
      nlinarith [hl.1]
  have h5 := congrArg (fderiv ℝ (radFactor S c lam) ζ) hv
  rw [map_add, map_smul, map_smul, map_zero, ← ha, smul_eq_mul, smul_eq_mul] at h5
  have h6 : a = 0 := by
    rcases mul_eq_zero.1
      (show a * (radFactor S c lam ζ + fderiv ℝ (radFactor S c lam) ζ ζ) = 0 by linarith)
      with h7 | h7
    · exact h7
    · linarith
  rw [h6, zero_smul, add_zero] at hv
  refine (smul_eq_zero.1 hv).resolve_left (ne_of_gt ?_)
  exact add_pos_of_pos_of_nonneg (hl.1.trans_le w0)
    (mul_nonneg (by linarith) (div_nonneg hc0 hn.le))

/-! ### The retraction of the chart domain -/

/-- The retraction of a chart domain towards its spine: heights are scaled, bands squeezed and
the rest moved along the rays. -/
def spineMap (S : Finset (Fin 3)) (c lam : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (lam * p.1, radSqueeze S c lam (bandSqueeze S lam p.2))

/-- The spine map keeps the chart domain. -/
theorem spineMap_mem (hc : c = 0 ∨ c = 1) (hl : lam ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ}
    (h1 : |p.1| < 1) (h2 : p.2 ∈ spinePlane S c) :
    |(spineMap S c lam p).1| < 1 ∧ (spineMap S c lam p).2 ∈ spinePlane S c := by
  refine ⟨?_, radSqueeze_mem hc (bandSqueeze_mem h2 hl) hl⟩
  show |lam * p.1| < 1
  rw [abs_mul, abs_of_nonneg hl.1]
  nlinarith [hl.2, abs_nonneg p.1]

/-- At the parameter one the spine map is the identity. -/
theorem spineMap_one (S : Finset (Fin 3)) (c : ℝ) (p : ℝ × ℂ) : spineMap S c 1 p = p := by
  simp [spineMap, radSqueeze, radFactor, radWeight, bandSqueeze]

/-- For a positive parameter the spine map is injective. -/
theorem injOn_spineMap (hc : c = 0 ∨ c = 1) (hl : lam ∈ Ioc (0 : ℝ) 1) :
    InjOn (spineMap S c lam) {p | p.2 ∈ spinePlane S c} := by
  intro p hp q hq he
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
  have hl' : lam ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hl
  exact Prod.ext (mul_left_cancel₀ hl.1.ne' e1)
    (injOn_bandSqueeze hl hp hq
      (injOn_radSqueeze hc hl (bandSqueeze_mem hp hl') (bandSqueeze_mem hq hl') e2))

/-- On the box around the band at a slot the spine map scales the height and the transversal
coordinate. -/
theorem spineMap_slotRot {k : Fin 3} (hk : k ∈ S) {q : ℝ × ℂ} (hq : q ∈ stdOverlap)
    (hmem : (slotRot k q).2 ∈ spinePlane S c) (hl : lam ∈ Icc (0 : ℝ) 1) :
    spineMap S c lam (slotRot k q) =
      slotRot k (lam * q.1, (q.2.re : ℂ) + (lam * q.2.im : ℝ) * Complex.I) := by
  have hx : slotX k (slotRot k q).2 = q.2.re := slotX_slotDir_mul k q.2
  have hy : slotY k (slotRot k q).2 = q.2.im := slotY_slotDir_mul k q.2
  obtain ⟨hX, hY⟩ := bandSqueeze_slot (lam := lam) hmem hk (by rw [hx]; linarith [hq.2.1])
  rw [hx, spineStep_one (by linarith [hq.2.1]), hy] at hY
  rw [hx] at hX
  refine Prod.ext rfl ?_
  show radSqueeze S c lam (bandSqueeze S lam (slotRot k q).2) = slotDir k * _
  rw [radSqueeze_of_le (bandSqueeze_mem hmem hl) hk (by rw [hX]; linarith [hq.2.1])]
  refine ext_slot (k := k) ?_ ?_
  · rw [hX, slotX_slotDir_mul]; simp
  · rw [hY, slotY_slotDir_mul]; simp

/-- A point which the spine map sends beyond `17/10` along a slot has the same coordinate along
it, and its other coordinate there is scaled by the parameter. -/
theorem spineMap_preimage (hc : c = 0 ∨ c = 1) (hl : lam ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ}
    (hp : p.2 ∈ spinePlane S c) {k : Fin 3} (hk : k ∈ S)
    (hx : 17 / 10 < slotX k (spineMap S c lam p).2) :
    slotX k p.2 = slotX k (spineMap S c lam p).2 ∧
      slotY k (spineMap S c lam p).2 = lam * slotY k p.2 := by
  set z := bandSqueeze S lam p.2 with hz
  have hzmem := bandSqueeze_mem hp hl
  have hout : (spineMap S c lam p).2 = radSqueeze S c lam z := rfl
  rw [hout] at hx ⊢
  have hzx : 17 / 10 ≤ slotX k z := by
    rcases eq_or_ne z 0 with h0 | h0
    · rw [h0, radSqueeze, smul_zero, map_zero] at hx
      norm_num at hx
    have hn := norm_radSqueeze (by rcases hc with rfl | rfl <;> norm_num) hzmem hl h0
    obtain ⟨w0, w1⟩ := radWeight_mem hzmem hl.2
    have hle := slotX_le_norm k (radSqueeze S c lam z)
    have hzn := norm_pos_iff.2 h0
    rcases le_or_gt c ‖z‖ with hcz | hcz
    · have hfac : radFactor S c lam z ≤ 1 := by
        have : c / ‖z‖ ≤ 1 := (div_le_one hzn).2 hcz
        rw [radFactor]
        nlinarith
      have e : slotX k (radSqueeze S c lam z) = radFactor S c lam z * slotX k z := by
        rw [radSqueeze, map_smul, smul_eq_mul]
      rw [e] at hx
      have hf0 : 0 ≤ radFactor S c lam z := add_nonneg (hl.1.trans w0)
        (mul_nonneg (by linarith) (div_nonneg (by rcases hc with rfl | rfl <;> norm_num) hzn.le))
      nlinarith
    · rw [hn] at hle
      exfalso
      rcases hc with rfl | rfl <;> nlinarith [hl.1.trans w0]
  rw [radSqueeze_of_le hzmem hk hzx]
  by_cases hpk : 3 / 2 < slotX k p.2
  · obtain ⟨hX, hY⟩ := bandSqueeze_slot (lam := lam) hp hk hpk
    refine ⟨hX.symm, ?_⟩
    rw [hY, spineStep_one (by rw [← hX]; linarith)]
    ring
  · exfalso
    by_cases hex : ∃ l ∈ S, 3 / 2 < slotX l p.2
    · obtain ⟨l, hlS, hxl⟩ := hex
      obtain ⟨hX, -⟩ := bandSqueeze_slot (lam := lam) hp hlS hxl
      exact hpk (slot_eq_of_spinePlane hzmem (show 3 / 2 < slotX k z by linarith)
        (show 3 / 2 < slotX l z by rw [hX]; exact hxl) ▸ hxl)
    · push Not at hex
      rw [hz, bandSqueeze_of_forall_le hex] at hzx
      linarith

/-- The spine map is smooth in the parameter and the point. -/
theorem contDiffAt_spineMap (hc : c = 0 ∨ c = 1) (hl : lam ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ}
    (hp : p.2 ∈ spinePlane S c) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => spineMap S c q.1 q.2) (lam, p) := by
  have hb : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => bandSqueeze S q.1 q.2.2) :=
    (contDiff_snd.comp contDiff_snd).sub ((contDiff_const.sub contDiff_fst).smul
      (ContDiff.sum fun k _ => (((contDiff_spineStep _).comp
        ((slotX k).contDiff.comp (contDiff_snd.comp contDiff_snd))).mul
          ((slotY k).contDiff.comp (contDiff_snd.comp contDiff_snd))).smul contDiff_const))
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℂ) => (q.1, bandSqueeze S q.1 q.2.2)) (lam, p) :=
    contDiffAt_fst.prodMk hb.contDiffAt
  have h2 := ContDiffAt.comp (g := fun r : ℝ × ℂ => radSqueeze S c r.1 r.2) (lam, p)
    (contDiffAt_radSqueeze hc lam (bandSqueeze_mem hp hl)) h1
  exact (contDiffAt_fst.mul (contDiffAt_fst.comp _ contDiffAt_snd)).prodMk h2

/-- For a positive parameter the spine map has injective differential. -/
theorem injective_fderiv_spineMap (hc : c = 0 ∨ c = 1) (hl : lam ∈ Ioc (0 : ℝ) 1) {p : ℝ × ℂ}
    (hp : p.2 ∈ spinePlane S c) : Function.Injective (fderiv ℝ (spineMap S c lam) p) := by
  have hl' : lam ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hl
  have hr : DifferentiableAt ℝ (radSqueeze S c lam) (bandSqueeze S lam p.2) :=
    ((contDiffAt_radSqueeze hc lam (bandSqueeze_mem hp hl')).comp _
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have h1 := hr.hasFDerivAt.comp p ((hasFDerivAt_bandSqueeze S lam p.2).comp p hasFDerivAt_snd)
  have h2 : HasFDerivAt (spineMap S c lam) _ p := ((hasFDerivAt_fst).const_mul lam).prodMk h1
  rw [h2.fderiv, injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hv
  have hb := injective_fderiv_bandSqueeze (lam := lam) hp hl
  rw [(hasFDerivAt_bandSqueeze S lam p.2).fderiv] at hb
  refine Prod.ext ((mul_eq_zero.1 e1).resolve_left hl.1.ne') ?_
  exact (injective_iff_map_eq_zero _).1 hb v.2
    ((injective_iff_map_eq_zero _).1
      (injective_fderiv_radSqueeze hc (bandSqueeze_mem hp hl') hl) _ e2)

/-- At the parameter zero the spine map takes values on the spine. -/
theorem spineMap_zero_mem (hc : c = 0 ∨ c = 1) (hS : S.Nonempty) {p : ℝ × ℂ}
    (hp : p.2 ∈ spinePlane S c) :
    (spineMap S c 0 p).1 = 0 ∧
      ((∃ k ∈ S, ∃ s : ℝ, 0 ≤ s ∧ (spineMap S c 0 p).2 = s • slotDir k) ∨
        c = 1 ∧ ‖(spineMap S c 0 p).2‖ = 1) := by
  refine ⟨zero_mul _, ?_⟩
  set z := bandSqueeze S 0 p.2 with hz
  have hzmem := bandSqueeze_mem hp (lam := 0) ⟨le_rfl, zero_le_one⟩
  show (∃ k ∈ S, ∃ s : ℝ, 0 ≤ s ∧ radSqueeze S c 0 z = s • slotDir k) ∨
    c = 1 ∧ ‖radSqueeze S c 0 z‖ = 1
  by_cases hex : ∃ k ∈ S, 8 / 5 < slotX k p.2
  · obtain ⟨k, hk, hx⟩ := hex
    obtain ⟨hX, hY⟩ := bandSqueeze_slot (lam := 0) hp hk (by linarith)
    rw [spineStep_one (by linarith)] at hY
    have hY0 : slotY k z = 0 := by rw [hY]; ring
    have hzk : z = slotX k p.2 • slotDir k := by
      rw [← slotDir_mul_coord k z, hY0, hX, Complex.real_smul]
      simp [mul_comm]
    refine Or.inl ⟨k, hk, radFactor S c 0 z * slotX k p.2, mul_nonneg ?_ (by linarith), ?_⟩
    · obtain ⟨w0, w1⟩ := radWeight_mem hzmem (zero_le_one' ℝ)
      exact add_nonneg w0 (mul_nonneg (by linarith)
        (div_nonneg (by rcases hc with rfl | rfl <;> norm_num) (norm_nonneg _)))
    · rw [radSqueeze, hzk, smul_smul]
  · push Not at hex
    have hzx : ∀ k ∈ S, slotX k z ≤ 8 / 5 := by
      intro k hk
      by_cases hk' : 3 / 2 < slotX k p.2
      · rw [hz, (bandSqueeze_slot hp hk hk').1]
        exact hex k hk
      · by_contra hn
        by_cases hex' : ∃ l ∈ S, 3 / 2 < slotX l p.2
        · obtain ⟨l, hl, hxl⟩ := hex'
          obtain ⟨hX, -⟩ := bandSqueeze_slot (lam := 0) hp hl hxl
          exact hk' (slot_eq_of_spinePlane hzmem (show 3 / 2 < slotX k z by linarith)
            (show 3 / 2 < slotX l z by rw [hX]; exact hxl) ▸ hxl)
        · push Not at hex'
          rw [hz, bandSqueeze_of_forall_le hex'] at hn
          exact hn (by linarith [hex' k hk])
    rcases hc with rfl | rfl
    · obtain ⟨k, hk⟩ := hS
      refine Or.inl ⟨k, hk, 0, le_rfl, ?_⟩
      rw [radSqueeze, radFactor, radWeight_of_forall_le hzx, zero_div, mul_zero, add_zero,
        zero_smul, zero_smul]
    · refine Or.inr ⟨rfl, ?_⟩
      have hz0 : z ≠ 0 := by
        intro e
        have := hzmem.2 rfl
        rw [← hz, e, norm_zero] at this
        norm_num at this
      rw [norm_radSqueeze zero_le_one hzmem ⟨le_rfl, zero_le_one⟩ hz0,
        radWeight_of_forall_le hzx]
      ring

end Clasper
