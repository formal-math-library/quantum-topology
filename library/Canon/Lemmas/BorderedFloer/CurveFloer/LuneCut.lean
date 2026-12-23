/-
Turning over the pieces of the preimage of the axis in an immersed bigon.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneChord
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Turning over cuts

An immersed bigon carries a continuous angle of the images of the directions of its upper side. A
cut, that is a path along the preimage of the axis between two points of the upper side, makes
this angle drop by one half turn, whichever way along the axis it runs. This applies to chords and
to the lower side.

## Main results

* `BorderedFloer.CurveFloer.IsAxisLens.turning_of_cut`: the drop along a cut.
* `BorderedFloer.CurveFloer.IsAxisLens.turning_of_chord`: the drop along a chord.
* `BorderedFloer.CurveFloer.IsAxisLens.turning_of_lower`: the drop from end to end.
* `BorderedFloer.CurveFloer.IsAxisLens.turning_of_arc`: the turning over one arc.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace BorderedFloer.CurveFloer

/-- The image under an orientation preserving derivative of a vector and that vector seen from the
preimage of the axis have sines of the same sign and never opposite directions. -/
theorem sin_mul_sin_pos_and_cos_ne {f : ℝ × ℝ → ℝ × ℝ} {z v : ℝ × ℝ}
    (hz : 0 < planeJacobian f z) {κ α φ θ : ℝ} (hκ : 0 < κ)
    (hα : IsAngle α (κ • axisField f z)) (hφ : IsAngle φ v)
    (hθ : IsAngle θ (fderiv ℝ f z v)) :
    cos (θ - (φ - α)) ≠ -1 ∧
      (cross (axisField f z) v ≠ 0 → 0 < sin θ * sin (φ - α)) := by
  have hs := IsAxisLens.snd_fderiv hz v
  have hmap : ∀ μ : ℝ, v = μ • axisField f z → (fderiv ℝ f z v).1 = μ := fun μ h => by
    rw [h, map_smul, IsAxisLens.fderiv_axisField hz]
    simp
  have hcr : cross (κ • axisField f z) v = κ * cross (axisField f z) v := by
    simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  obtain ⟨r, hr, hrα⟩ := hα
  obtain ⟨s, hs', hsφ⟩ := hφ
  obtain ⟨q, hq, hqθ⟩ := hθ
  set X := axisField f z
  set L := fderiv ℝ f z
  set ψ := φ - α with hψ
  -- the sines
  have hsinψ : κ * cross X v = r * s * sin ψ := by
    rw [← hcr, hrα, hsφ, hψ, Real.sin_sub]
    simp only [cross]
    ring
  have hsinθ : q * sin θ = planeJacobian f z * cross X v := by
    rw [← hs, hqθ]
  set K := planeJacobian f z * r * s / (κ * q) with hK
  have hK0 : 0 < K := by positivity
  have hθψ : sin θ = K * sin ψ := by
    rw [hK, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination κ * hsinθ + planeJacobian f z * hsinψ
  refine ⟨fun hcos => ?_, fun hne => ?_⟩
  · have hsq : (cos θ + cos ψ) ^ 2 + (sin θ + sin ψ) ^ 2 = 0 := by
      rw [Real.cos_sub] at hcos
      linear_combination 2 * hcos + Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq ψ
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hsq
    rw [sq_eq_zero_iff] at h1 h2
    have hsψ : sin ψ = 0 := by
      have : (K + 1) * sin ψ = 0 := by linear_combination h2 - hθψ
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have hcross : cross X v = 0 := by
      rw [hsψ, mul_zero] at hsinψ
      exact (mul_eq_zero.1 hsinψ).resolve_left hκ.ne'
    have hrα1 : κ * X.1 = r * cos α := congrArg Prod.fst hrα
    have hrα2 : κ * X.2 = r * sin α := congrArg Prod.snd hrα
    set μ := κ * s * cos ψ / r with hμ
    have hv : v = μ • X := by
      rw [hψ, Real.sin_sub] at hsψ
      refine Prod.ext ?_ ?_
      · rw [hsφ, Prod.smul_fst, smul_eq_mul, hμ, hψ, Real.cos_sub]
        field_simp
        linear_combination
          (-(cos φ * cos α + sin φ * sin α)) * hrα1 - r * sin α * hsψ -
            r * cos φ * Real.sin_sq_add_cos_sq α
      · rw [hsφ, Prod.smul_snd, smul_eq_mul, hμ, hψ, Real.cos_sub]
        field_simp
        linear_combination
          (-(cos φ * cos α + sin φ * sin α)) * hrα2 + r * cos α * hsψ -
            r * sin φ * Real.sin_sq_add_cos_sq α
    have hfst := hmap μ hv
    rw [hqθ] at hfst
    have hcψ : cos ψ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ψ
      rw [hsψ] at this
      linarith
    have : q * cos θ * cos ψ = κ * s / r := by
      rw [show q * cos θ = μ from hfst, hμ]
      field_simp
      exact hcψ
    rw [show cos θ = -cos ψ by linarith] at this
    have hneg : q * -cos ψ * cos ψ = -q := by linear_combination (-q) * hcψ
    have : 0 < κ * s / r := by positivity
    linarith
  · have hsψ : sin ψ ≠ 0 := fun h => hne <| by
      rw [h, mul_zero] at hsinψ
      exact (mul_eq_zero.1 hsinψ).resolve_left hκ.ne'
    rw [hθψ, mul_assoc, ← sq]
    exact mul_pos hK0 (pow_two_pos_of_ne_zero hsψ)

/-- The rate at which the image of the upper side rises. -/
def riseRate (f : ℝ × ℝ → ℝ × ℝ) (u : ℝ) : ℝ :=
  (fderiv ℝ f (upperPoint u) (sideDirection u)).2

namespace IsAxisLens

variable {f : ℝ × ℝ → ℝ × ℝ} (hf : IsAxisLens f)
include hf

/-- The derivative kills no nonzero vector on the bigon. -/
theorem fderiv_ne_zero {z v : ℝ × ℝ} (hz : z ∈ lens) (hv : v ≠ 0) : fderiv ℝ f z v ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_fderiv_equiv (hf.jacobian_pos z hz)
  rw [← hL]
  exact fun h => hv (L.map_eq_zero_iff.1 h)

/-- The images of the directions of the upper side have a continuous angle on the bigon. -/
theorem exists_sideAngle : ∃ θ : ℝ × ℝ → ℝ, ContinuousOn θ lens ∧
    ∀ z ∈ lens, IsAngle (θ z) (fderiv ℝ f z (sideDirection z.1)) := by
  refine exists_angle convex_lens ⟨_, upperPoint_mem_lens (u := 0) (by simp)⟩
    (Continuous.continuousOn ?_) fun z hz => hf.fderiv_ne_zero hz (by simp [sideDirection])
  exact (hf.smooth.continuous_fderiv (by simp)).clm_apply
    (continuous_const.prodMk continuous_fst.neg)

/-- Along a cut that runs forward along the axis the angle drops by one half turn. -/
theorem turning_of_cut_of_pos {a b u v : ℝ} (hab : a < b) (huv : u < v) {c : ℝ → ℝ × ℝ}
    {κ : ℝ → ℝ} (hκ : ContinuousOn κ (Icc a b)) (hκ0 : ∀ t ∈ Icc a b, 0 < κ t)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt c (κ t • axisField f (c t)) (Icc a b) t)
    (hinj : InjOn c (Icc a b)) (hlens : ∀ t ∈ Icc a b, c t ∈ lens) (ha : c a = upperPoint u)
    (hb : c b = upperPoint v) (hu : u ∈ crossTimes f) (hv : v ∈ crossTimes f) {θ : ℝ × ℝ → ℝ}
    (hθ : ContinuousOn θ lens)
    (hθa : ∀ z ∈ lens, IsAngle (θ z) (fderiv ℝ f z (sideDirection z.1))) :
    0 < riseRate f u ∧ riseRate f v < 0 ∧
      halfTurns (θ (upperPoint v)) - halfTurns (θ (upperPoint u)) = -1 := by
  have hcc : ContinuousOn c (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
  have hJ : ∀ t ∈ Icc a b, 0 < planeJacobian f (c t) := fun t ht =>
    hf.jacobian_pos _ (hlens t ht)
  have hc' : ContinuousOn (fun t => κ t • axisField f (c t)) (Icc a b) :=
    hκ.smul (hf.continuousOn_axisField.comp hcc hJ)
  have h0 : ∀ t ∈ Icc a b, κ t • axisField f (c t) ≠ 0 := fun t ht h => by
    rw [smul_eq_zero] at h
    rcases h with h | h
    · exact (hκ0 t ht).ne' h
    · simpa [h] using (fderiv_axisField (hJ t ht)).symm
  obtain ⟨α, hα, hαa⟩ := exists_angle (convex_Icc a b) ⟨a, le_rfl, hab.le⟩ hc' h0
  have ham : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbm : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hend : ∀ t ∈ Icc a b, ∀ w ∈ crossTimes f, c t = upperPoint w →
      cross (sideDirection w) (κ t • axisField f (c t)) = κ t * cross (sideDirection w)
        (axisField f (upperPoint w)) ∧
      cross (axisField f (c t)) (sideDirection (c t).1) ≠ 0 ∧
      riseRate f w = planeJacobian f (c t) *
        -cross (sideDirection w) (axisField f (upperPoint w)) := fun t ht w hw he => by
    refine ⟨?_, ?_, ?_⟩
    · rw [he]; simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · rw [he]
      intro h
      refine hf.cross_axisField_ne hw ?_
      simp only [cross, upperPoint] at h ⊢
      linear_combination -h
    · rw [riseRate, ← he, snd_fderiv (hJ t ht)]
      simp only [cross]
      ring
  obtain ⟨ea, na, ra⟩ := hend a ham u hu ha
  obtain ⟨eb, nb, rb⟩ := hend b hbm v hv hb
  obtain ⟨h1, h2, h3⟩ := halfTurns_sub_of_crossCut hab huv hd hc' h0 hinj hlens ha hb
    (by rw [ea]; exact mul_ne_zero (hκ0 a ham).ne' (hf.cross_axisField_ne hu))
    (by rw [eb]; exact mul_ne_zero (hκ0 b hbm).ne' (hf.cross_axisField_ne hv)) hα hαa
  rw [ea] at h1
  rw [eb] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [ra]
    exact mul_pos (hJ a ham) (neg_pos.2 (neg_of_mul_neg_right h1 (hκ0 a ham).le))
  · rw [rb]
    exact mul_neg_of_pos_of_neg (hJ b hbm)
      (neg_neg_of_pos (pos_of_mul_pos_right h2 (hκ0 b hbm).le))
  have hpt := fun t (ht : t ∈ Icc a b) => sin_mul_sin_pos_and_cos_ne (hJ t ht) (hκ0 t ht)
    (hαa t ht) (isAngle_sideDirection (c t).1) (hθa _ (hlens t ht))
  have hmain := halfTurns_sub_eq isPreconnected_Icc (A := fun t => θ (c t))
    (B := fun t => arctan (-(c t).1) - α t) (hθ.comp hcc hlens)
    ((Real.continuous_arctan.comp_continuousOn hcc.fst.neg).sub hα)
    (fun t ht => (hpt t ht).1) hbm ham ((hpt b hbm).2 nb) ((hpt a ham).2 na)
  simp only [ha, hb] at hmain
  rw [hmain]
  simpa [upperPoint] using h3

/-- Along a cut that runs in one direction along the axis the angle drops by one half turn, and at
its first end the upper side rises exactly when the cut runs forward. -/
theorem turning_of_cut {a b u v : ℝ} (hab : a < b) (huv : u < v) {c : ℝ → ℝ × ℝ} {κ : ℝ → ℝ}
    (hκ : ContinuousOn κ (Icc a b)) (hκ0 : ∀ t ∈ Icc a b, κ t ≠ 0)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt c (κ t • axisField f (c t)) (Icc a b) t)
    (hinj : InjOn c (Icc a b)) (hlens : ∀ t ∈ Icc a b, c t ∈ lens) (ha : c a = upperPoint u)
    (hb : c b = upperPoint v) (hu : u ∈ crossTimes f) (hv : v ∈ crossTimes f) {θ : ℝ × ℝ → ℝ}
    (hθ : ContinuousOn θ lens)
    (hθa : ∀ z ∈ lens, IsAngle (θ z) (fderiv ℝ f z (sideDirection z.1))) :
    ((∀ t ∈ Icc a b, 0 < κ t) ∧ 0 < riseRate f u ∧ riseRate f v < 0 ∨
      (∀ t ∈ Icc a b, κ t < 0) ∧ riseRate f u < 0 ∧ 0 < riseRate f v) ∧
      halfTurns (θ (upperPoint v)) - halfTurns (θ (upperPoint u)) = -1 := by
  have ham : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hsign : ∀ t ∈ Icc a b, 0 < κ t * κ a := fun t ht => by
    rcases lt_or_gt_of_ne (hκ0 a ham) with h | h <;> rcases lt_or_gt_of_ne (hκ0 t ht) with h' | h'
    · exact mul_pos_of_neg_of_neg h' h
    · obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value ham ht hκ ⟨h.le, h'.le⟩
      exact absurd hx0 (hκ0 x hx)
    · obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value ht ham hκ ⟨h'.le, h.le⟩
      exact absurd hx0 (hκ0 x hx)
    · exact mul_pos h' h
  rcases lt_or_gt_of_ne (hκ0 a ham) with h | h
  · have hneg : ∀ t ∈ Icc a b, κ t < 0 := fun t ht => neg_of_mul_pos_left (hsign t ht) h.le
    have hrate : ∀ w, riseRate (fun z => -f z) w = -riseRate f w := fun w => by
      simp [riseRate, fderiv_fun_neg]
    obtain ⟨h1, h2, h3⟩ := hf.neg.turning_of_cut_of_pos hab huv (κ := fun t => -κ t) hκ.neg
      (fun t ht => neg_pos.2 (hneg t ht))
      (fun t ht => by rw [axisField_neg, neg_smul_neg]; exact hd t ht) hinj hlens ha hb
      ⟨hu.1, by simp [hu.2]⟩ ⟨hv.1, by simp [hv.2]⟩ (θ := fun z => θ z - π)
      (hθ.sub continuousOn_const) fun z hz => by simpa [fderiv_fun_neg] using (hθa z hz).neg
    rw [hrate] at h1 h2
    refine ⟨Or.inr ⟨hneg, neg_pos.1 h1, neg_lt_zero.1 h2⟩, ?_⟩
    have hsub : ∀ x, halfTurns (x - π) = halfTurns x - 1 := fun x => by
      obtain ⟨p1, p2⟩ := halfTurns_mem x
      exact halfTurns_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    simpa [hsub] using h3
  · have hpos : ∀ t ∈ Icc a b, 0 < κ t := fun t ht => pos_of_mul_pos_left (hsign t ht) h.le
    obtain ⟨h1, h2, h3⟩ :=
      hf.turning_of_cut_of_pos hab huv hκ hpos hd hinj hlens ha hb hu hv hθ hθa
    exact ⟨Or.inl ⟨hpos, h1, h2⟩, h3⟩

/-- Along a chord the angle drops by one half turn from the end that comes first on the upper
side; that end rises exactly when it lies to the left. -/
theorem turning_of_chord {a b u v : ℝ} (huv : u < v) (hu : u ∈ crossTimes f)
    (hv : v ∈ crossTimes f) {g : ℝ → ℝ × ℝ} (hg : IsChord f a b g)
    (hends : g a = upperPoint u ∧ g b = upperPoint v ∨ g b = upperPoint u ∧ g a = upperPoint v)
    {θ : ℝ × ℝ → ℝ} (hθ : ContinuousOn θ lens)
    (hθa : ∀ z ∈ lens, IsAngle (θ z) (fderiv ℝ f z (sideDirection z.1))) :
    ((f (upperPoint u)).1 < (f (upperPoint v)).1 ∧ 0 < riseRate f u ∧ riseRate f v < 0 ∨
      (f (upperPoint v)).1 < (f (upperPoint u)).1 ∧ riseRate f u < 0 ∧ 0 < riseRate f v) ∧
      halfTurns (θ (upperPoint v)) - halfTurns (θ (upperPoint u)) = -1 := by
  have ham : a ∈ Icc a b := ⟨le_rfl, hg.lt.le⟩
  have hbm : b ∈ Icc a b := ⟨hg.lt.le, le_rfl⟩
  have hinj : InjOn g (Icc a b) := fun s hs t ht h => by
    have := (hg.lift.2 s hs).2
    rw [h, (hg.lift.2 t ht).2] at this
    exact (congrArg Prod.fst this).symm
  rcases hends with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · obtain ⟨h, hn⟩ := hf.turning_of_cut hg.lt huv (κ := fun _ => 1) continuousOn_const
      (fun _ _ => one_ne_zero) (fun t ht => by
        rw [one_smul]; exact hf.hasDerivWithinAt_lift hg.lift ht)
      hinj (fun t ht => (hg.lift.2 t ht).1) hl hr hu hv hθ hθa
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · refine ⟨Or.inl ⟨?_, h⟩, hn⟩
      rw [← hl, ← hr, (hg.lift.2 a ham).2, (hg.lift.2 b hbm).2]
      exact hg.lt
    · exact absurd (h a ham) (by norm_num)
  · have hflip : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨h, hn⟩ := hf.turning_of_cut hg.lt huv (c := fun t => g (a + b - t)) (κ := fun _ => -1)
      continuousOn_const (fun _ _ => by norm_num) (fun t ht => by
        have := (hf.hasDerivWithinAt_lift hg.lift (hflip ht)).scomp t
          ((hasDerivWithinAt_id t (Icc a b)).const_sub (a + b)) hflip
        simpa [Function.comp_def] using this)
      (hinj.comp (fun s _ t _ h => by linarith [show a + b - s = a + b - t from h]) hflip)
      (fun t ht => (hg.lift.2 _ (hflip ht)).1) (by simpa using hr) (by simpa using hl) hu hv hθ hθa
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (h a ham) (by norm_num)
    · refine ⟨Or.inr ⟨?_, h⟩, hn⟩
      rw [← hl, ← hr, (hg.lift.2 a ham).2, (hg.lift.2 b hbm).2]
      exact hg.lt

/-- From end to end of the upper side the angle drops by one half turn, and the upper side starts
upwards exactly when its last end lies to the right of its first. -/
theorem turning_of_lower {θ : ℝ × ℝ → ℝ} (hθ : ContinuousOn θ lens)
    (hθa : ∀ z ∈ lens, IsAngle (θ z) (fderiv ℝ f z (sideDirection z.1))) :
    ((f (upperPoint (-1))).1 < (f (upperPoint 1)).1 ∧ 0 < riseRate f (-1) ∨
      (f (upperPoint 1)).1 < (f (upperPoint (-1))).1 ∧ riseRate f (-1) < 0) ∧
      halfTurns (θ (upperPoint 1)) - halfTurns (θ (upperPoint (-1))) = -1 := by
  set c : ℝ → ℝ × ℝ := fun s => (s, -lensHeight s)
  have hc : ∀ s, HasDerivAt c (1, s) s := fun s =>
    (hasDerivAt_id s).prodMk ((hasDerivAt_lensHeight s).neg.congr_deriv (neg_neg s))
  set κ : ℝ → ℝ := fun s => (fderiv ℝ f (c s) (1, s)).1 with hκ
  have hfc : ∀ s, HasDerivAt (fun s => f (c s)) (fderiv ℝ f (c s) (1, s)) s := fun s =>
    (hf.hasFDerivAt (c s)).comp_hasDerivAt s (hc s)
  have hκd : ∀ s, HasDerivAt (fun s => (f (c s)).1) (κ s) s := fun s =>
    (hfc s).hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp [κ])
  have hκc : ContinuousOn κ (Icc (-1 : ℝ) 1) := by
    refine (Continuous.fst ?_).continuousOn
    refine ((hf.smooth.continuous_fderiv (by simp)).comp ?_).clm_apply (by fun_prop)
    exact continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have hzero : ∀ s ∈ Icc (-1 : ℝ) 1, (fderiv ℝ f (c s) (1, s)).2 = 0 := fun s hs =>
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) s hs).eq_deriv _
      ((hfc s).hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)).hasDerivWithinAt
      ((hasDerivWithinAt_const s _ (0 : ℝ)).congr hf.lower (hf.lower s hs))
  have hvel : ∀ s ∈ Icc (-1 : ℝ) 1, κ s • axisField f (c s) = (1, s) ∧ κ s ≠ 0 := fun s hs => by
    have hz := lowerPoint_mem_lens hs
    obtain ⟨L, hL⟩ := exists_fderiv_equiv (hf.jacobian_pos _ hz)
    have he : L (κ s • axisField f (c s)) = L ((1, s) : ℝ × ℝ) := by
      rw [← L.coe_coe, hL, map_smul, fderiv_axisField (hf.jacobian_pos _ hz)]
      exact Prod.ext (by simp [κ, c]) (by simpa [c] using (hzero s hs).symm)
    refine ⟨L.injective he, fun h => ?_⟩
    have := L.injective he
    rw [h, zero_smul] at this
    simpa using congrArg Prod.fst this
  have hend : upperPoint (-1) = c (-1) ∧ upperPoint 1 = c 1 := by
    simp [upperPoint, c, lensHeight]
  have hcr : ∀ u : ℝ, u = -1 ∨ u = 1 → u ∈ crossTimes f := by
    rintro u (rfl | rfl)
    · refine ⟨by norm_num, ?_⟩
      rw [hend.1]; exact hf.lower _ (by norm_num)
    · refine ⟨by norm_num, ?_⟩
      rw [hend.2]; exact hf.lower _ (by norm_num)
  obtain ⟨h, hn⟩ := hf.turning_of_cut (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1)
    hκc (fun s hs => (hvel s hs).2)
    (fun s hs => (hvel s hs).1.symm ▸ (hc s).hasDerivWithinAt)
    (fun s _ t _ h => congrArg Prod.fst h) (fun s hs => lowerPoint_mem_lens hs) hend.1.symm
    hend.2.symm (hcr _ (Or.inl rfl)) (hcr _ (Or.inr rfl)) hθ hθa
  have hmono : ContinuousOn (fun s => (f (c s)).1) (Icc (-1 : ℝ) 1) := fun s _ =>
    (hκd s).continuousAt.continuousWithinAt
  refine ⟨?_, hn⟩
  rw [hend.1, hend.2]
  rcases h with ⟨h, h', -⟩ | ⟨h, h', -⟩
  · refine Or.inl ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) hmono (fun s hs => ?_)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num), h'⟩
    rw [(hκd s).deriv]
    exact h s (interior_subset hs)
  · refine Or.inr ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _) hmono (fun s hs => ?_)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num), h'⟩
    rw [(hκd s).deriv]
    exact h s (interior_subset hs)

/-- Over an arc of the upper side between two crossings the upper side leaves the axis on the side
to which it rises, comes back from it, and turns back by one half turn exactly when the arc runs
forward. -/
theorem turning_of_arc (hinj : InjOn (fun u => f (upperPoint u)) (Icc (-1) 1)) {a b : ℝ}
    (hab : a < b) (ha : a ∈ crossTimes f) (hb : b ∈ crossTimes f)
    (hgap : ∀ t ∈ Ioo a b, t ∉ crossTimes f) {θ : ℝ × ℝ → ℝ} (hθ : ContinuousOn θ lens)
    (hθa : ∀ z ∈ lens, IsAngle (θ z) (fderiv ℝ f z (sideDirection z.1))) :
    riseRate f a * riseRate f b < 0 ∧
      (∀ t ∈ Ioo a b, 0 < riseRate f a * (f (upperPoint t)).2) ∧
      (f (upperPoint a)).1 ≠ (f (upperPoint b)).1 ∧
      halfTurns (θ (upperPoint b)) - halfTurns (θ (upperPoint a)) =
        if (0 < riseRate f a ↔ (f (upperPoint a)).1 < (f (upperPoint b)).1) then -1 else 1 := by
  have hI : Icc a b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc ha.1.1 hb.1.2
  have hd : ∀ t, HasDerivAt (fun t => f (upperPoint t))
      (fderiv ℝ f (upperPoint t) (sideDirection t)) t := fun t =>
    (hf.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_upperPoint t)
  have hd2 : ∀ t, HasDerivAt (fun t => (f (upperPoint t)).2) (riseRate f t) t := fun t =>
    (hd t).hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp [riseRate])
  have hne : ∀ t ∈ Ioo a b, (f (upperPoint t)).2 ≠ 0 := fun t ht h =>
    hgap t ht ⟨hI (Ioo_subset_Icc_self ht), h⟩
  have hra : riseRate f a ≠ 0 := hf.transverse a ha.1 ha.2
  have hrb : riseRate f b ≠ 0 := hf.transverse b hb.1 hb.2
  have hca : ∀ᶠ t in 𝓝[>] a, 0 < riseRate f a * (f (upperPoint t)).2 := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      ((hd2 a).hasDerivWithinAt (s := Ioi a)) |>.const_mul (riseRate f a) |>.eventually
        (eventually_gt_nhds (mul_self_pos.2 hra))
    filter_upwards [hs, self_mem_nhdsWithin] with t ht (hat : a < t)
    rw [slope_def_field, ha.2, sub_zero, mul_div_assoc'] at ht
    exact (div_pos_iff_of_pos_right (sub_pos.2 hat)).1 ht
  have hcb : ∀ᶠ t in 𝓝[<] b, riseRate f b * (f (upperPoint t)).2 < 0 := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
      ((hd2 b).hasDerivWithinAt (s := Iio b)) |>.const_mul (riseRate f b) |>.eventually
        (eventually_gt_nhds (mul_self_pos.2 hrb))
    filter_upwards [hs, self_mem_nhdsWithin] with t ht (htb : t < b)
    rw [slope_def_field, hb.2, sub_zero, mul_div_assoc', div_pos_iff] at ht
    rcases ht with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · exact h
  obtain ⟨s, hs, hsI⟩ := (hca.and (Ioo_mem_nhdsGT hab)).exists
  have hside : ∀ t ∈ Ioo a b, 0 < riseRate f a * (f (upperPoint t)).2 := fun t ht => by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨x, hx, hx0⟩ := isPreconnected_Ioo.intermediate_value ht hsI
      (f := fun t => riseRate f a * (f (upperPoint t)).2)
      (continuous_iff_continuousAt.2 fun t => ((hd2 t).const_mul _).continuousAt).continuousOn
      ⟨hle, hs.le⟩
    exact (mul_eq_zero.1 hx0).elim hra (hne x hx)
  obtain ⟨r, hr, hrI⟩ := (hcb.and (Ioo_mem_nhdsLT hab)).exists
  have hab' : riseRate f a * riseRate f b < 0 := by
    have h2 := hside r hrI
    by_contra hle
    rw [not_lt] at hle
    nlinarith [mul_nonneg hle (mul_self_nonneg (f (upperPoint r)).2), mul_pos h2 (neg_pos.2 hr)]
  refine ⟨hab', hside, fun h => hab.ne (hinj ha.1 hb.1 (Prod.ext h (ha.2.trans hb.2.symm))), ?_⟩
  refine halfTurns_sub_of_arc hab (c := fun t => f (upperPoint t))
    (c' := fun t => fderiv ℝ f (upperPoint t) (sideDirection t))
    (fun t _ => (hd t).hasDerivWithinAt) ?_
    (fun t ht => hf.fderiv_ne_zero (upperPoint_mem_lens (hI ht)) (by simp [sideDirection]))
    (hinj.mono hI) ha.2 hb.2 hside (mul_self_pos.2 hra) hab'
    (θ := fun t => θ (upperPoint t)) ?_ ?_
  · exact (((hf.smooth.continuous_fderiv (by simp)).comp
      (continuous_iff_continuousAt.2 fun u => (hasDerivAt_upperPoint u).continuousAt)).clm_apply
        (continuous_const.prodMk continuous_neg)).continuousOn
  · exact hθ.comp (fun u _ => (hasDerivAt_upperPoint u).continuousAt.continuousWithinAt)
      fun u hu => upperPoint_mem_lens (hI hu)
  · exact fun t ht => hθa _ (upperPoint_mem_lens (hI ht))

end IsAxisLens

end BorderedFloer.CurveFloer

end
