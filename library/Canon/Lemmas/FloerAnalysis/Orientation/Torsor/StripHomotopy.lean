/-
Homotopic discs as homotopic strips that are constant near the ends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Strips of homotopic discs

The translation `z ↦ (z - i c) / (1 + i c z)` of the disc is defined on the real segment `[-1, 1]`
for all `c` in `[-1, 1]`, with the values `∓i` at `c = ±1`.  So the height of the strip may be
reparametrised to reach `±i` in finite time.  This turns a homotopy of Whitney discs into a
homotopy of strips that are constant beyond some time, provided its two ends are.  With flat
charts that homotopy becomes smooth.

## Main results

* `FloerAnalysis.Orientation.exists_static_homotopy`: homotopic discs, static homotopy of strips.
* `FloerAnalysis.Orientation.exists_smooth_homotopy_of_class`: strips of one class are smoothly
  homotopic.
-/

open Set Complex
open scoped Manifold ContDiff Real Topology
open HeegaardFloer (IsWhitneyDisk WhitneyClass diskExtension stripMap diskTranslationFun)

noncomputable section

namespace FloerAnalysis.Orientation

/-- At height `0` the strip lies on the real axis. -/
theorem im_stripMap_ofReal (s : ℝ) : (stripMap (s : ℂ)).im = 0 := by
  rw [stripMap, show (π : ℂ) * I * (s : ℂ) = ((π * s : ℝ) : ℂ) * I by push_cast; ring]
  generalize π * s = θ
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, div_im]
  simp [normSq_apply, -ofReal_cos, -ofReal_sin]
  rw [← sub_div, div_eq_zero_iff]
  left
  linear_combination -(Real.sin_sq_add_cos_sq θ)

/-- The translations are defined on the real axis for every parameter. -/
theorem one_add_I_mul_ne_zero_of_im {c : ℝ} {z : ℂ} (hz : z.im = 0) : 1 + I * c * z ≠ 0 :=
  fun h => by simpa [hz] using congrArg Complex.re h

/-- The point of the disc at horizontal coordinate `s` and height `a`, the height `±1` being that
of `±i`. -/
def heightPoint (a s : ℝ) : ℂ :=
  diskTranslationFun (-a) (stripMap (s : ℂ))

/-- It lies in the closed disc. -/
theorem heightPoint_mem {a s : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    heightPoint a s ∈ Metric.closedBall (0 : ℂ) 1 := by
  have hne := one_add_I_mul_ne_zero_of_im (c := -a) (im_stripMap_ofReal s)
  have hn : normSq (stripMap (s : ℂ)) ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _)
      (HeegaardFloer.norm_stripMap_le (by simpa using hs.1) (by simpa using hs.2))
  rw [mem_closedBall_zero_iff, heightPoint, diskTranslationFun, norm_div,
    div_le_one (norm_pos_iff.2 hne), norm_def, norm_def]
  have hc : 0 ≤ 1 - (-a) ^ 2 := by nlinarith [ha.1, ha.2]
  exact Real.sqrt_le_sqrt (sub_nonneg.1 ((HeegaardFloer.normSq_one_add_sub_normSq_sub _ _).symm ▸
    mul_nonneg hc (sub_nonneg.2 hn)))

/-- It depends continuously on height and horizontal coordinate. -/
theorem continuousOn_heightPoint :
    ContinuousOn (fun q : ℝ × ℝ => heightPoint q.1 q.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  intro q hq
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero (w := (q.2 : ℂ)) (by simpa using hq.2.1)
    (by simpa using hq.2.2)
  have hz : ContinuousAt (fun p : ℝ × ℝ => stripMap (p.2 : ℂ)) q :=
    ContinuousAt.comp (g := stripMap) (f := fun p : ℝ × ℝ => (p.2 : ℂ)) (x := q)
      (StripDisc.contDiffAt_stripMap (n := 0) hE).continuousAt
      (continuous_ofReal.comp continuous_snd).continuousAt
  have hc : ContinuousAt (fun p : ℝ × ℝ => I * ((-p.1 : ℝ) : ℂ)) q :=
    (continuous_const.mul (continuous_ofReal.comp continuous_fst.neg)).continuousAt
  exact ((hz.sub hc).div (continuousAt_const.add (hc.mul hz))
    (one_add_I_mul_ne_zero_of_im (im_stripMap_ofReal _))).continuousWithinAt

/-- The height `1` is that of `i`. -/
theorem heightPoint_one (s : ℝ) : heightPoint 1 s = I := by
  rw [heightPoint, diskTranslationFun,
    div_eq_iff (one_add_I_mul_ne_zero_of_im (im_stripMap_ofReal s))]
  push_cast
  linear_combination stripMap (s : ℂ) * I_mul_I

/-- The height `-1` is that of `-i`. -/
theorem heightPoint_neg_one (s : ℝ) : heightPoint (-1) s = -I := by
  rw [heightPoint, diskTranslationFun,
    div_eq_iff (one_add_I_mul_ne_zero_of_im (im_stripMap_ofReal s))]
  push_cast
  linear_combination stripMap (s : ℂ) * I_mul_I

/-- The time `t` of the strip is the height `tanh (π t / 2)`. -/
theorem heightPoint_tanh {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    heightPoint (Real.tanh (π * t / 2)) s = HeegaardFloer.stripPoint (s, t) := by
  rw [heightPoint, ← HeegaardFloer.stripMap_add_mul_I t (w := (s : ℂ)) (by simpa using hs.1)
    (by simpa using hs.2), stripMap, HeegaardFloer.stripPoint]
  ring_nf

/-- A height in `(-1, 1)` is that of a time. -/
theorem exists_tanh_eq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Real.tanh (π * (2 * Real.artanh a / π) / 2) = a := by
  rw [show π * (2 * Real.artanh a / π) / 2 = Real.artanh a by field_simp, Real.tanh_artanh ha]

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
  {u u' : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The edges of the reparametrised strip of a Whitney disc. -/
theorem heightPoint_edge (hu : IsWhitneyDisk Tα Tβ x y u) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    diskExtension u (heightPoint a 1) ∈ Tα ∧ diskExtension u (heightPoint a 0) ∈ Tβ := by
  have hbot : (-I : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have htop : (I : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rcases ha.1.eq_or_lt with rfl | h1
  · rw [heightPoint_neg_one, heightPoint_neg_one, StripDisc.diskExtension_apply hbot]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  rcases ha.2.eq_or_lt with rfl | h2
  · rw [heightPoint_one, heightPoint_one, StripDisc.diskExtension_apply htop]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  rw [← exists_tanh_eq ⟨h1, h2⟩, heightPoint_tanh ⟨zero_le_one, le_rfl⟩,
    heightPoint_tanh ⟨le_rfl, zero_le_one⟩, ← stripForm_eq_diskExtension,
    ← stripForm_eq_diskExtension]
  exact ⟨StripDisc.stripForm_mem_of_one hu _, StripDisc.stripForm_mem_of_zero hu _⟩

/-- A disc that is `y` above the time `R` is `y` at every height above that of such a time. -/
theorem heightPoint_above (hu : IsWhitneyDisk Tα Tβ x y u) {R : ℝ}
    (hR : ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 →
      diskExtension u (HeegaardFloer.stripPoint p) = y)
    {s t a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : R ≤ t)
    (ha : a ∈ Icc (Real.tanh (π * t / 2)) 1) : diskExtension u (heightPoint a s) = y := by
  have htop : (I : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rcases ha.2.eq_or_lt with rfl | h2
  · rw [heightPoint_one, StripDisc.diskExtension_apply htop]
    exact hu.2.1 _ rfl
  have h1 : -1 < a := (Real.neg_one_lt_tanh _).trans_le ha.1
  rw [← exists_tanh_eq ⟨h1, h2⟩, heightPoint_tanh hs]
  refine hR _ ⟨hs, mem_univ _⟩ (ht.trans ?_)
  show t ≤ 2 * Real.artanh a / π
  have := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) h2 ha.1
  rw [Real.artanh_tanh] at this
  rw [le_div_iff₀ Real.pi_pos]
  linarith

/-- A disc that is `x` below the time `-R` is `x` at every height below that of such a time. -/
theorem heightPoint_below (hu : IsWhitneyDisk Tα Tβ x y u) {R : ℝ}
    (hR : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R →
      diskExtension u (HeegaardFloer.stripPoint p) = x)
    {s t a : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ -R)
    (ha : a ∈ Icc (-1) (Real.tanh (π * t / 2))) : diskExtension u (heightPoint a s) = x := by
  have hbot : (-I : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  rcases ha.1.eq_or_lt with rfl | h1
  · rw [heightPoint_neg_one, StripDisc.diskExtension_apply hbot]
    exact hu.1 _ rfl
  have h2 : a < 1 := ha.2.trans_lt (Real.tanh_lt_one _)
  rw [← exists_tanh_eq ⟨h1, h2⟩, heightPoint_tanh hs]
  refine hR _ ⟨hs, mem_univ _⟩ (le_trans ?_ ht)
  show 2 * Real.artanh a / π ≤ t
  have := Real.artanh_le_artanh h1 (Real.tanh_lt_one _) ha.2
  rw [Real.artanh_tanh] at this
  rw [div_le_iff₀ Real.pi_pos]
  linarith

/-- The heights of the stages: the true one at the times `0` and `1`, the cut off one between the
thirds. -/
def stageHeight (τ t : ℝ) : ℝ :=
  Real.tanh (π * t / 2) + max 0 (min 1 (min (3 * τ) (3 - 3 * τ))) *
    (max (-1) (min 1 t) - Real.tanh (π * t / 2))

/-- The heights depend continuously on stage and time. -/
theorem continuous_stageHeight : Continuous fun q : ℝ × ℝ => stageHeight q.1 q.2 := by
  have h : Continuous fun q : ℝ × ℝ => Real.tanh (π * q.2 / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop))
      fun _ => (Real.cosh_pos _).ne'
  unfold stageHeight
  fun_prop

/-- The heights lie in `[-1, 1]`; above the time `1` they are above the true one and below the
time `-1` below it, and in the middle third they are `±1` there. -/
theorem stageHeight_spec (τ t : ℝ) :
    stageHeight τ t ∈ Icc (-1 : ℝ) 1 ∧ (1 ≤ t → Real.tanh (π * t / 2) ≤ stageHeight τ t ∧
      (τ ∈ Icc (1 / 3 : ℝ) (2 / 3) → stageHeight τ t = 1)) ∧
      (t ≤ -1 → stageHeight τ t ≤ Real.tanh (π * t / 2) ∧
      (τ ∈ Icc (1 / 3 : ℝ) (2 / 3) → stageHeight τ t = -1)) := by
  have hb := abs_lt.1 (Real.abs_tanh_lt_one (π * t / 2))
  rw [stageHeight]
  generalize Real.tanh (π * t / 2) = b at hb ⊢
  have hρ : τ ∈ Icc (1 / 3 : ℝ) (2 / 3) → max 0 (min 1 (min (3 * τ) (3 - 3 * τ))) = 1 := by
    intro h
    rw [min_eq_left (le_min (by linarith [h.1]) (by linarith [h.2])), max_eq_right zero_le_one]
  have hρI : max 0 (min 1 (min (3 * τ) (3 - 3 * τ))) ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  generalize max 0 (min 1 (min (3 * τ) (3 - 3 * τ))) = ρ at hρ hρI ⊢
  have hk : max (-1) (min 1 t) ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨⟨by nlinarith [hρI.1, hρI.2, hk.1, hk.2], by nlinarith [hρI.1, hρI.2, hk.1, hk.2]⟩,
    fun ht => ?_, fun ht => ?_⟩
  · rw [min_eq_left ht, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ⟨by nlinarith [hρI.1], fun h => by rw [hρ h]; ring⟩
  · rw [min_eq_right (by linarith : t ≤ 1), max_eq_left ht]
    exact ⟨by nlinarith [hρI.1], fun h => by rw [hρ h]; ring⟩

/-- **Static homotopies.** Homotopic Whitney discs whose strips are constant beyond the time `R`
have strips homotopic through strips that are constant beyond some time. -/
theorem exists_static_homotopy (hu : IsWhitneyDisk Tα Tβ x y u)
    (hu' : IsWhitneyDisk Tα Tβ x y u')
    (hom : ContinuousMap.HomotopicWith u u' (IsWhitneyDisk Tα Tβ x y)) {R : ℝ}
    (hx : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R →
      diskExtension u (HeegaardFloer.stripPoint p) = x ∧
        diskExtension u' (HeegaardFloer.stripPoint p) = x)
    (hy : ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 →
      diskExtension u (HeegaardFloer.stripPoint p) = y ∧
        diskExtension u' (HeegaardFloer.stripPoint p) = y) :
    ∃ H : ℝ → ℝ × ℝ → X,
      ContinuousOn (fun q : ℝ × ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ HeegaardFloer.strip) ∧
      EqOn (H 0) (fun p => diskExtension u (HeegaardFloer.stripPoint p)) HeegaardFloer.strip ∧
      EqOn (H 1) (fun p => diskExtension u' (HeegaardFloer.stripPoint p)) HeegaardFloer.strip ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (∀ t, H τ (1, t) ∈ Tα ∧ H τ (0, t) ∈ Tβ) ∧
        (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -max R 1 → H τ p = x) ∧
        ∀ p ∈ HeegaardFloer.strip, max R 1 ≤ p.2 → H τ p = y := by
  obtain ⟨F⟩ := hom
  let U : ℝ → C(Metric.closedBall (0 : ℂ) 1, X) := fun τ =>
    F.toHomotopy.curry (projIcc 0 1 zero_le_one (3 * τ - 1))
  have hU : ∀ τ, IsWhitneyDisk Tα Tβ x y (U τ) := fun τ => F.prop' _
  have hU0 : ∀ τ ≤ 1 / 3, U τ = u := fun τ h => ContinuousMap.ext fun z => by
    show F.toHomotopy (projIcc 0 1 zero_le_one (3 * τ - 1), z) = _
    rw [projIcc_of_le_left _ (by linarith)]
    exact F.toHomotopy.apply_zero z
  have hU1 : ∀ τ ≥ 2 / 3, U τ = u' := fun τ h => ContinuousMap.ext fun z => by
    show F.toHomotopy (projIcc 0 1 zero_le_one (3 * τ - 1), z) = _
    rw [projIcc_of_right_le _ (by linarith)]
    exact F.toHomotopy.apply_one z
  refine ⟨fun τ p => diskExtension (U τ) (heightPoint (stageHeight τ p.2) p.1), ?_,
    fun p hp => ?_, fun p hp => ?_, fun τ _ => ⟨fun t => ?_, fun p hp ht => ?_, fun p hp ht => ?_⟩⟩
  · have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip,
        heightPoint (stageHeight q.1 q.2.2) q.2.1 ∈ Metric.closedBall (0 : ℂ) 1 :=
      fun q hq => heightPoint_mem (stageHeight_spec _ _).1 hq.2.1
    have hz : ContinuousOn (fun q : ℝ × ℝ × ℝ => heightPoint (stageHeight q.1 q.2.2) q.2.1)
        (Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) :=
      continuousOn_heightPoint.comp (f := fun q : ℝ × ℝ × ℝ => (stageHeight q.1 q.2.2, q.2.1))
        (((continuous_stageHeight.comp (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd)).continuousOn) fun q hq => ⟨mem_univ _, hq.2.1⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have hτ : Continuous fun q : ↥(Icc (0 : ℝ) 1 ×ˢ HeegaardFloer.strip) =>
        projIcc (0 : ℝ) 1 zero_le_one (3 * (q : ℝ × ℝ × ℝ).1 - 1) :=
      continuous_projIcc.comp (by fun_prop)
    refine (F.toHomotopy.continuous.comp (hτ.prodMk
      ((continuousOn_iff_continuous_domRestrict.1 hz).subtype_mk fun q => hmem q q.2))).congr
      fun q => ?_
    exact (StripDisc.diskExtension_apply (u := U (q : ℝ × ℝ × ℝ).1) (hmem q q.2)).symm
  · show diskExtension (U 0) _ = _
    rw [hU0 0 (by norm_num), show stageHeight 0 p.2 = Real.tanh (π * p.2 / 2) by
      simp [stageHeight], heightPoint_tanh hp.1]
  · show diskExtension (U 1) _ = _
    rw [hU1 1 (by norm_num), show stageHeight 1 p.2 = Real.tanh (π * p.2 / 2) by
      simp [stageHeight], heightPoint_tanh hp.1]
  · exact heightPoint_edge (hU τ) (stageHeight_spec _ _).1
  · have ht' := le_max_left R 1
    have ht'' := le_max_right R 1
    obtain ⟨ha, -, hlo⟩ := stageHeight_spec τ p.2
    obtain ⟨hle, hmid⟩ := hlo (by linarith)
    show diskExtension (U τ) (heightPoint (stageHeight τ p.2) p.1) = x
    rcases le_total τ (1 / 3) with h | h
    · rw [hU0 τ h]
      exact heightPoint_below hu (fun q hq hq' => (hx q hq hq').1) hp.1 (by linarith) ⟨ha.1, hle⟩
    rcases le_total (2 / 3) τ with h' | h'
    · rw [hU1 τ h']
      exact heightPoint_below hu' (fun q hq hq' => (hx q hq hq').2) hp.1 (by linarith) ⟨ha.1, hle⟩
    rw [hmid ⟨h, h'⟩, heightPoint_neg_one, StripDisc.diskExtension_apply (by simp)]
    exact (hU τ).1 _ rfl
  · have ht' := le_max_left R 1
    have ht'' := le_max_right R 1
    obtain ⟨ha, hhi, -⟩ := stageHeight_spec τ p.2
    obtain ⟨hle, hmid⟩ := hhi (by linarith)
    show diskExtension (U τ) (heightPoint (stageHeight τ p.2) p.1) = y
    rcases le_total τ (1 / 3) with h | h
    · rw [hU0 τ h]
      exact heightPoint_above hu (fun q hq hq' => (hy q hq hq').1) hp.1 (by linarith) ⟨hle, ha.2⟩
    rcases le_total (2 / 3) τ with h' | h'
    · rw [hU1 τ h']
      exact heightPoint_above hu' (fun q hq hq' => (hy q hq hq').2) hp.1 (by linarith) ⟨hle, ha.2⟩
    rw [hmid ⟨h, h'⟩, heightPoint_one, StripDisc.diskExtension_apply (by simp)]
    exact (hU τ).2.1 _ rfl

/-- **Strips of one class.** Two smooth strips of discs of one class, constant beyond some time,
are smoothly homotopic through strips with the same edges, constant beyond some time. -/
theorem exists_smooth_homotopy_of_class {d : ℕ} [ChartedSpace (Fin d → ℂ) X]
    (hfl : HasFlatCharts (d := d) Tα Tβ) {φ : WhitneyClass Tα Tβ x y} {v₀ v₁ : ℝ × ℝ → X} {R : ℝ}
    (hv₀ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v₀ HeegaardFloer.strip)
    (hv₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v₁ HeegaardFloer.strip)
    (hx : ∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R → v₀ p = x ∧ v₁ p = x)
    (hy : ∀ p ∈ HeegaardFloer.strip, R ≤ p.2 → v₀ p = y ∧ v₁ p = y)
    (h₀ : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u),
      Quot.mk _ ⟨u, h⟩ = φ ∧
        ∀ p ∈ HeegaardFloer.strip, v₀ p = diskExtension u (HeegaardFloer.stripPoint p))
    (h₁ : ∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u),
      Quot.mk _ ⟨u, h⟩ = φ ∧
        ∀ p ∈ HeegaardFloer.strip, v₁ p = diskExtension u (HeegaardFloer.stripPoint p)) :
    ∃ (H : ℝ → ℝ × ℝ → X) (R' : ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, Fin d → ℂ) ∞ (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2)
        (Icc 0 1 ×ˢ HeegaardFloer.strip) ∧
      EqOn (H 0) v₀ HeegaardFloer.strip ∧ EqOn (H 1) v₁ HeegaardFloer.strip ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, (∀ t, H τ (1, t) ∈ Tα ∧ H τ (0, t) ∈ Tβ) ∧
        (∀ p ∈ HeegaardFloer.strip, p.2 ≤ -R' → H τ p = x) ∧
        ∀ p ∈ HeegaardFloer.strip, R' ≤ p.2 → H τ p = y := by
  obtain ⟨u, hu, rfl, hv₀u⟩ := h₀
  obtain ⟨u', hu', heq, hv₁u⟩ := h₁
  have key : ∀ a b : {w : C(Metric.closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y w},
      Relation.EqvGen (fun a b => ContinuousMap.HomotopicWith a.1 b.1 (IsWhitneyDisk Tα Tβ x y))
        a b → ContinuousMap.HomotopicWith a.1 b.1 (IsWhitneyDisk Tα Tβ x y) := by
    intro a b h
    induction h with
    | rel _ _ h => exact h
    | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨H, hH, hH0, hH1, hHs⟩ := exists_static_homotopy hu hu'
    (key ⟨u, hu⟩ ⟨u', hu'⟩ (Quot.eq.1 heq.symm)) (R := R)
    (fun p hp h => by rw [← hv₀u p hp, ← hv₁u p hp]; exact hx p hp h)
    (fun p hp h => by rw [← hv₀u p hp, ← hv₁u p hp]; exact hy p hp h)
  replace hH0 : EqOn (H 0) v₀ HeegaardFloer.strip := hH0.trans fun p hp => (hv₀u p hp).symm
  replace hH1 : EqOn (H 1) v₁ HeegaardFloer.strip := hH1.trans fun p hp => (hv₁u p hp).symm
  obtain ⟨H', R', hH', hH'0, hH'1, hH's⟩ := exists_smooth_homotopy hfl hH
    (fun τ hτ => (hHs τ hτ).1) (fun τ hτ => (hHs τ hτ).2.1) (fun τ hτ => (hHs τ hτ).2.2)
    (hv₀.congr hH0) (hv₁.congr hH1)
  exact ⟨H', R', hH', hH'0.trans hH0, hH'1.trans hH1, hH's⟩

end FloerAnalysis.Orientation
