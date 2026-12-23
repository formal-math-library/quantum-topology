/-
Surfaces of revolution in the cylinder over the unit disc.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.BarNatan.CylinderModels
import Canon.Lemmas.BarNatan.Reparam

/-!
# Surfaces of revolution in the cylinder over the unit disc

The surface of revolution with profile `ρ` consists of the points `(z, t)` of the solid cylinder
`D × [0, 1]` with `‖z‖ ^ 2 = ρ t`.  If `ρ` is smooth, stays below `1` and has only simple zeros,
none of them at the two ends, this is a cobordism between the round circles (or empty curves)
that are its bottom and its top level.  The file gives three profiles: a cap, which is the
curtain over the circle of radius `1 / 2` near the bottom disc and closes up below the level
`1 / 2`; its mirror image, a cup; and a round sphere.

## Main results

* `BarNatan.LevelSurface.isSmoothing_levelCurve`: a round circle inside the disc, or the empty
  curve, is a smoothing without boundary points.
* `BarNatan.LevelSurface.isCobordism_surface`: the surface of revolution is a cobordism.
* `BarNatan.LevelSurface.isCobordism_cap`, `BarNatan.LevelSurface.isCobordism_cup`,
  `BarNatan.LevelSurface.isCobordism_sphere`: the three examples.
* `BarNatan.LevelSurface.exists_collar`: a surface of revolution whose profile is constant, or
  negative, near the two ends is a product near the two discs.
-/

open Set Metric Filter Topology
open scoped ContDiff

namespace BarNatan

namespace LevelSurface

open CylinderCobordism CylinderModels

/-- The surface of revolution about the axis of the solid cylinder with the profile `ρ`: the
points `(z, t)` of the solid cylinder with `‖z‖ ^ 2 = ρ t`. -/
def surface (ρ : ℝ → ℝ) : Set (ℂ × ℝ) :=
  {q | q ∈ solidCylinder ∧ ‖q.1‖ ^ 2 = ρ q.2}

/-- A point `(z, t)` lies on the surface of revolution with the profile `ρ` exactly when it lies in
the solid cylinder and `‖z‖ ^ 2 = ρ t`. -/
theorem mem_surface {ρ : ℝ → ℝ} {z : ℂ} {t : ℝ} :
    (z, t) ∈ surface ρ ↔ (‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1) ∧ ‖z‖ ^ 2 = ρ t := by
  simp [surface, solidCylinder]

/-- A complex number whose norm has square less than `1` lies in the open unit disc. -/
theorem norm_lt_one_of_sq_lt {z : ℂ} (h : ‖z‖ ^ 2 < 1) : ‖z‖ < 1 := by
  by_contra hne
  have h1 : 1 ≤ ‖z‖ := not_lt.1 hne
  nlinarith

/-! ### Round circles -/

/-- The differential of the function `‖z‖ ^ 2 - c` of the plane. -/
theorem fderiv_normSq_sub_apply (c : ℝ) (q v : ℂ) :
    fderiv ℝ (fun z : ℂ => z.re ^ 2 + z.im ^ 2 - c) q v = 2 * q.re * v.re + 2 * q.im * v.im := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM q := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM q := Complex.imCLM.hasFDerivAt
  have h3 : HasFDerivAt (fun z : ℂ => z.re ^ 2 + z.im ^ 2 - c)
      ((2 • q.re ^ (2 - 1)) • Complex.reCLM + (2 • q.im ^ (2 - 1)) • Complex.imCLM) q :=
    ((h1.pow 2).add (h2.pow 2)).sub_const c
  rw [h3.fderiv]
  simp

/-- The curve `‖z‖ ^ 2 = c` is a smoothing without boundary points if `c < 1` and `c ≠ 0`: a
round circle inside the disc, or the empty curve. -/
theorem isSmoothing_levelCurve {c : ℝ} (hc : c ≠ 0) (hc' : c < 1) :
    IsSmoothing ∅ {z : ℂ | ‖z‖ ^ 2 = c} := by
  have hsub : {z : ℂ | ‖z‖ ^ 2 = c} ⊆ closedBall (0 : ℂ) 1 := fun z hz => by
    have hz' : ‖z‖ ^ 2 = c := hz
    exact mem_closedBall_zero_iff.2 (norm_lt_one_of_sq_lt (by rw [hz']; exact hc')).le
  refine ⟨finite_empty, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_eq (continuous_norm.pow 2) continuous_const) hsub, hsub, fun p hp => ?_, ?_⟩
  · have hp' : ‖p‖ ^ 2 = c := hp
    refine ⟨{q | q ≠ 0 ∧ ‖q‖ < 1}, fun z => z.re ^ 2 + z.im ^ 2 - c,
      isOpen_ne.inter (isOpen_lt continuous_norm continuous_const),
      ⟨fun h => hc (by rw [← hp', h, norm_zero]; norm_num),
        norm_lt_one_of_sq_lt (by rw [hp']; exact hc')⟩,
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const,
      fun q hq => ⟨q, fun h => absurd h hq.2.ne, ?_⟩, ?_⟩
    · rw [fderiv_normSq_sub_apply]
      have hpos : 0 < ‖q‖ ^ 2 := by
        have : q ≠ 0 := hq.1
        positivity
      rw [← re_mul_re_add_im_mul_im] at hpos
      nlinarith
    · ext q
      have h := re_mul_re_add_im_mul_im q
      constructor
      · rintro ⟨hq, hqU⟩
        have hq' : ‖q‖ ^ 2 = c := hq
        exact ⟨hqU, hsub hq, by linarith⟩
      · rintro ⟨hqU, -, hq⟩
        exact ⟨show ‖q‖ ^ 2 = c by linarith, hqU⟩
  · ext q
    constructor
    · rintro ⟨hq, hq1⟩
      have hq' : ‖q‖ ^ 2 = c := hq
      rw [mem_sphere_iff_norm, sub_zero] at hq1
      rw [hq1] at hq'
      linarith
    · exact fun h => absurd h (notMem_empty _)

/-- The curve `‖z‖ ^ 2 = 1 / 4` is the circle of radius `1 / 2` about the origin. -/
theorem setOf_norm_sq_eq_quarter : {z : ℂ | ‖z‖ ^ 2 = 1 / 4} = sphere (0 : ℂ) (1 / 2) := by
  ext z
  rw [mem_sphere_iff_norm, sub_zero]
  change ‖z‖ ^ 2 = 1 / 4 ↔ ‖z‖ = 1 / 2
  constructor
  · intro h
    have h0 := norm_nonneg z
    have : (‖z‖ - 1 / 2) * (‖z‖ + 1 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · intro h
    rw [h]
    norm_num

/-- The curve `‖z‖ ^ 2 = c` is empty if `c` is negative. -/
theorem setOf_norm_sq_eq_of_neg {c : ℝ} (hc : c < 0) : {z : ℂ | ‖z‖ ^ 2 = c} = ∅ := by
  ext z
  refine ⟨fun h => ?_, fun h => absurd h (notMem_empty _)⟩
  have h' : ‖z‖ ^ 2 = c := h
  have := sq_nonneg ‖z‖
  linarith

/-! ### Surfaces of revolution -/

/-- The equation of the surface of revolution with a smooth profile is smooth. -/
theorem contDiff_eqn {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re ^ 2 + q.1.im ^ 2 - ρ q.2 :=
  (((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
    ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).sub (hρ.comp contDiff_snd)

/-- The differential of the equation of the surface of revolution. -/
theorem fderiv_eqn_apply {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (q v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => q.1.re ^ 2 + q.1.im ^ 2 - ρ q.2) q v =
      2 * q.1.re * v.1.re + 2 * q.1.im * v.1.im - deriv ρ q.2 * v.2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => q.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hd : HasDerivAt ρ (deriv ρ q.2) q.2 := (hρ.differentiable (by simp) q.2).hasDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℝ => ρ q.2)
      (deriv ρ q.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) q := hd.comp_hasFDerivAt q hasFDerivAt_snd
  have h4 : HasFDerivAt (fun q : ℂ × ℝ => q.1.re ^ 2 + q.1.im ^ 2 - ρ q.2)
      ((2 • q.1.re ^ (2 - 1)) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
        (2 • q.1.im ^ (2 - 1)) • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
          deriv ρ q.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) q :=
    ((h1.pow 2).add (h2.pow 2)).sub h3
  rw [h4.fderiv]
  simp

/-- The surface of revolution with a smooth profile `ρ` which stays below `1` and has only simple
zeros, none of them at the two ends of the interval, is a cobordism from its bottom level to its
top level. -/
theorem isCobordism_surface {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hlt : ∀ t ∈ Icc (0 : ℝ) 1, ρ t < 1)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = 0 → 0 < t ∧ t < 1 ∧ deriv ρ t ≠ 0) :
    IsCobordism ∅ {z : ℂ | ‖z‖ ^ 2 = ρ 0} {z : ℂ | ‖z‖ ^ 2 = ρ 1} (surface ρ) := by
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnorm : ∀ q : ℂ × ℝ, q ∈ surface ρ → ‖q.1‖ < 1 := fun q hq =>
    norm_lt_one_of_sq_lt (by rw [hq.2]; exact hlt q.2 hq.1.2)
  have heqn : ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 = ρ q.2 ↔ q.1.re ^ 2 + q.1.im ^ 2 - ρ q.2 = 0 := fun q => by
    have h := re_mul_re_add_im_mul_im q.1
    constructor <;> intro h' <;> linarith
  refine ⟨isSmoothing_levelCurve (fun h => (hreg 0 zero h).1.ne rfl) (hlt 0 zero),
    isSmoothing_levelCurve (fun h => (hreg 1 one h).2.1.ne rfl) (hlt 1 one), ?_, fun q hq => hq.1,
    fun p hp => ?_, fun z => ?_, fun z => ?_, fun z t hz => ?_⟩
  · exact ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).inter_right
      (isClosed_eq ((continuous_norm.comp continuous_fst).pow 2)
        (hρ.continuous.comp continuous_snd))
  · by_cases hp0 : p.1 = 0
    · have hρ0 : ρ p.2 = 0 := by
        rw [← hp.2, hp0, norm_zero]
        norm_num
      obtain ⟨ht0, ht1, hd⟩ := hreg p.2 hp.1.2 hρ0
      refine ⟨{q | ‖q.1‖ < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧ deriv ρ q.2 ≠ 0},
        fun q => q.1.re ^ 2 + q.1.im ^ 2 - ρ q.2, ?_, ⟨hnorm p hp, ht0, ht1, hd⟩, contDiff_eqn hρ,
        fun q hq => ⟨(0, 1), ⟨fun h => absurd h hq.1.ne, fun h => ?_⟩, ?_⟩, ?_⟩
      · exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            ((isOpen_lt continuous_snd continuous_const).inter
              (isOpen_ne_fun ((hρ.continuous_deriv (by simp)).comp continuous_snd)
                continuous_const)))
      · rcases h with h | h
        · exact absurd h hq.2.1.ne'
        · exact absurd h hq.2.2.1.ne
      · rw [fderiv_eqn_apply hρ]
        simpa using hq.2.2.2
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (heqn q).1 hq.2⟩
        · rintro ⟨hqU, hqc, hq⟩
          exact ⟨⟨hqc, (heqn q).2 hq⟩, hqU⟩
    · refine ⟨{q | q.1 ≠ 0 ∧ ‖q.1‖ < 1}, fun q => q.1.re ^ 2 + q.1.im ^ 2 - ρ q.2, ?_,
        ⟨hp0, hnorm p hp⟩, contDiff_eqn hρ,
        fun q hq => ⟨(q.1, 0), ⟨fun h => absurd h hq.2.ne, fun _ => rfl⟩, ?_⟩, ?_⟩
      · exact (isOpen_ne_fun continuous_fst continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
      · rw [fderiv_eqn_apply hρ]
        have hpos : 0 < ‖q.1‖ ^ 2 := by
          have : q.1 ≠ 0 := hq.1
          positivity
        rw [← re_mul_re_add_im_mul_im] at hpos
        simp only [mul_zero, sub_zero]
        nlinarith
      · ext q
        constructor
        · rintro ⟨hq, hqU⟩
          exact ⟨hqU, hq.1, (heqn q).1 hq.2⟩
        · rintro ⟨hqU, hqc, hq⟩
          exact ⟨⟨hqc, (heqn q).2 hq⟩, hqU⟩
  · rw [mem_surface]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, le_rfl, zero_le_one⟩, h⟩⟩
    have h' : ‖z‖ ^ 2 = ρ 0 := h
    exact (norm_lt_one_of_sq_lt (by rw [h']; exact hlt 0 zero)).le
  · rw [mem_surface]
    refine ⟨fun h => h.2, fun h => ⟨⟨?_, zero_le_one, le_rfl⟩, h⟩⟩
    have h' : ‖z‖ ^ 2 = ρ 1 := h
    exact (norm_lt_one_of_sq_lt (by rw [h']; exact hlt 1 one)).le
  · refine ⟨fun h => ?_, fun h => absurd h.1 (notMem_empty _)⟩
    have := hnorm _ h
    rw [hz] at this
    exact absurd this (lt_irrefl _)

/-- A surface of revolution whose profile, near each of the two ends of the interval, is constant
or is negative there and at the end, is a product near the two discs: its levels near `0` are
its bottom level and its levels near `1` are its top level. -/
theorem exists_collar {ρ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t, 0 ≤ t → t < ε → ρ t = ρ 0 ∨ ρ t < 0 ∧ ρ 0 < 0)
    (h1 : ∀ t, 1 - ε < t → t ≤ 1 → ρ t = ρ 1 ∨ ρ t < 0 ∧ ρ 1 < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (0 ≤ t → t < ε → ((z, t) ∈ surface ρ ↔ (z, (0 : ℝ)) ∈ surface ρ)) ∧
      (1 - ε < t → t ≤ 1 → ((z, t) ∈ surface ρ ↔ (z, (1 : ℝ)) ∈ surface ρ)) := by
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  have key : ∀ (z : ℂ) (t e : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ e → e ≤ 1 →
      (ρ t = ρ e ∨ ρ t < 0 ∧ ρ e < 0) → ((z, t) ∈ surface ρ ↔ (z, e) ∈ surface ρ) := by
    intro z t e ht ht' he he' h
    rw [mem_surface, mem_surface]
    rcases h with h | ⟨h, h'⟩
    · rw [h]
      constructor
      · rintro ⟨⟨hz, -, -⟩, h2⟩
        exact ⟨⟨hz, he, he'⟩, h2⟩
      · rintro ⟨⟨hz, -, -⟩, h2⟩
        exact ⟨⟨hz, ht, ht'⟩, h2⟩
    · constructor
      · rintro ⟨-, h2⟩
        have := sq_nonneg ‖z‖
        linarith
      · rintro ⟨-, h2⟩
        have := sq_nonneg ‖z‖
        linarith
  refine ⟨min ε 1, hε', fun z t => ⟨fun ht ht' => ?_, fun ht ht' => ?_⟩⟩
  · exact key z t 0 ht (ht'.trans_le (min_le_right _ _)).le le_rfl zero_le_one
      (h0 t ht (ht'.trans_le (min_le_left _ _)))
  · have hgt : 1 - ε < t := lt_of_le_of_lt (by linarith [min_le_left ε 1]) ht
    have hgt0 : 0 < t := lt_of_le_of_lt (by linarith [min_le_right ε 1]) ht
    exact key z t 1 hgt0.le ht' zero_le_one le_rfl (h1 t hgt ht')

/-! ### A cap, a cup and a sphere -/

/-- The profile of a cap: `1 / 4` up to the level `1 / 4`, positive below the level `1 / 2` and
equal to `1 / 2 - t` from the level `3 / 8` on. -/
noncomputable def capProfile (t : ℝ) : ℝ :=
  1 / 4 - Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4)

/-- The profile of the cap is smooth. -/
theorem contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  contDiff_const.sub ((Reparam.contDiff_step _ _).mul (contDiff_id.sub contDiff_const))

/-- Up to the level `1 / 4` the profile of the cap is `1 / 4`. -/
theorem capProfile_of_le {t : ℝ} (h : t ≤ 1 / 4) : capProfile t = 1 / 4 := by
  rw [capProfile, Reparam.step_of_le (by norm_num) h]
  ring

/-- From the level `3 / 8` on the profile of the cap is `1 / 2 - t`. -/
theorem capProfile_of_ge {t : ℝ} (h : 3 / 8 ≤ t) : capProfile t = 1 / 2 - t := by
  rw [capProfile, Reparam.step_of_ge (by norm_num) h]
  ring

/-- The profile of the cap is at most `1 / 4`. -/
theorem capProfile_le (t : ℝ) : capProfile t ≤ 1 / 4 := by
  rcases le_total t (1 / 4) with h | h
  · rw [capProfile_of_le h]
  · have h1 := Reparam.step_nonneg (1 / 4) (3 / 8) t
    have h2 : 0 ≤ Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4) := mul_nonneg h1 (by linarith)
    rw [capProfile]
    linarith

/-- Below the level `1 / 2` the profile of the cap is positive. -/
theorem capProfile_pos {t : ℝ} (h : t < 1 / 2) : 0 < capProfile t := by
  rcases le_total t (1 / 4) with h1 | h1
  · rw [capProfile_of_le h1]
    norm_num
  rcases le_total t (3 / 8) with h2 | h2
  · have h3 := Reparam.step_le_one (1 / 4) (3 / 8) t
    have h4 : Reparam.step (1 / 4) (3 / 8) t * (t - 1 / 4) ≤ 1 * (1 / 8) :=
      mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    rw [capProfile]
    linarith
  · rw [capProfile_of_ge h2]
    linarith

/-- Above the level `3 / 8` the profile of the cap has derivative `-1`. -/
theorem deriv_capProfile {t : ℝ} (h : 3 / 8 < t) : deriv capProfile t = -1 := by
  have he : capProfile =ᶠ[𝓝 t] fun s => 1 / 2 - s := by
    filter_upwards [lt_mem_nhds h] with s hs
    exact capProfile_of_ge hs.le
  rw [he.deriv_eq]
  simp

/-- **The cap.**  The surface of revolution with the profile of a cap is a cobordism from the
circle of radius `1 / 2`, in the bottom disc, to the empty curve, in the top disc. -/
theorem isCobordism_cap : IsCobordism ∅ (sphere (0 : ℂ) (1 / 2)) ∅ (surface capProfile) := by
  have h := isCobordism_surface contDiff_capProfile
    (fun t _ => (capProfile_le t).trans_lt (by norm_num)) fun t ht h0 => by
      have ht' : 1 / 2 ≤ t := by
        by_contra hlt
        exact (capProfile_pos (not_le.1 hlt)).ne' h0
      rw [capProfile_of_ge (by linarith)] at h0
      have : t = 1 / 2 := by linarith
      rw [this, deriv_capProfile (by norm_num)]
      norm_num
  rwa [capProfile_of_le (by norm_num), setOf_norm_sq_eq_quarter, capProfile_of_ge (by norm_num),
    setOf_norm_sq_eq_of_neg (by norm_num)] at h

/-- The cap is a product near the two discs. -/
theorem exists_collar_cap :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (0 ≤ t → t < ε → ((z, t) ∈ surface capProfile ↔ (z, (0 : ℝ)) ∈ surface capProfile)) ∧
      (1 - ε < t → t ≤ 1 → ((z, t) ∈ surface capProfile ↔ (z, (1 : ℝ)) ∈ surface capProfile)) :=
  exists_collar (ε := 1 / 4) (by norm_num)
    (fun t _ ht => Or.inl (by rw [capProfile_of_le ht.le, capProfile_of_le (by norm_num)]))
    fun t ht _ => Or.inr ⟨by rw [capProfile_of_ge (by linarith)]; linarith,
      by rw [capProfile_of_ge (by norm_num)]; norm_num⟩

/-- The profile of a cup: the profile of a cap, run backwards. -/
noncomputable def cupProfile (t : ℝ) : ℝ :=
  capProfile (1 - t)

/-- The profile of the cup is smooth. -/
theorem contDiff_cupProfile : ContDiff ℝ ∞ cupProfile :=
  contDiff_capProfile.comp (contDiff_const.sub contDiff_id)

/-- Below the level `5 / 8` the profile of the cup has derivative `1`. -/
theorem deriv_cupProfile {t : ℝ} (h : t < 5 / 8) : deriv cupProfile t = 1 := by
  have he : cupProfile =ᶠ[𝓝 t] fun s => s - 1 / 2 := by
    filter_upwards [gt_mem_nhds h] with s hs
    rw [cupProfile, capProfile_of_ge (by linarith)]
    ring
  rw [he.deriv_eq]
  simp

/-- **The cup.**  The surface of revolution with the profile of a cup is a cobordism from the
empty curve, in the bottom disc, to the circle of radius `1 / 2`, in the top disc. -/
theorem isCobordism_cup : IsCobordism ∅ ∅ (sphere (0 : ℂ) (1 / 2)) (surface cupProfile) := by
  have h := isCobordism_surface contDiff_cupProfile
    (fun t _ => (capProfile_le (1 - t)).trans_lt (by norm_num)) fun t ht h0 => by
      have ht' : t ≤ 1 / 2 := by
        by_contra hlt
        exact (capProfile_pos (t := 1 - t) (by linarith [not_le.1 hlt])).ne' h0
      rw [cupProfile, capProfile_of_ge (by linarith)] at h0
      have : t = 1 / 2 := by linarith
      rw [this, deriv_cupProfile (by norm_num)]
      norm_num
  have e0 : cupProfile 0 = -(1 / 2) := by
    rw [cupProfile, capProfile_of_ge (by norm_num)]
    norm_num
  have e1 : cupProfile 1 = 1 / 4 := by
    rw [cupProfile, capProfile_of_le (by norm_num)]
  rwa [e0, setOf_norm_sq_eq_of_neg (by norm_num), e1, setOf_norm_sq_eq_quarter] at h

/-- The cup is a product near the two discs. -/
theorem exists_collar_cup :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (0 ≤ t → t < ε → ((z, t) ∈ surface cupProfile ↔ (z, (0 : ℝ)) ∈ surface cupProfile)) ∧
      (1 - ε < t → t ≤ 1 → ((z, t) ∈ surface cupProfile ↔ (z, (1 : ℝ)) ∈ surface cupProfile)) :=
  exists_collar (ε := 1 / 4) (by norm_num)
    (fun t _ ht => Or.inr ⟨by rw [cupProfile, capProfile_of_ge (by linarith)]; linarith,
      by rw [cupProfile, capProfile_of_ge (by norm_num)]; norm_num⟩)
    fun t ht _ => Or.inl (by
      rw [cupProfile, cupProfile, capProfile_of_le (by linarith), capProfile_of_le (by norm_num)])

/-- The profile of a round sphere of radius `1 / 4` about the point `(0, 1 / 2)`. -/
noncomputable def sphereProfile (t : ℝ) : ℝ :=
  1 / 16 - (t - 1 / 2) ^ 2

/-- The profile of the sphere is smooth. -/
theorem contDiff_sphereProfile : ContDiff ℝ ∞ sphereProfile :=
  contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)

/-- The derivative of the profile of the sphere at `t` is `-(2 * (t - 1 / 2))`. -/
theorem deriv_sphereProfile (t : ℝ) : deriv sphereProfile t = -(2 * (t - 1 / 2)) := by
  have h : HasDerivAt sphereProfile (0 - 2 * (t - 1 / 2) ^ (2 - 1) * 1) t :=
    (hasDerivAt_const t (1 / 16 : ℝ)).sub (((hasDerivAt_id t).sub_const (1 / 2)).pow 2)
  rw [h.deriv]
  ring

/-- **The round sphere.**  The surface of revolution with the profile of a sphere is a cobordism
from the empty curve to itself. -/
theorem isCobordism_sphere : IsCobordism ∅ ∅ ∅ (surface sphereProfile) := by
  have h := isCobordism_surface contDiff_sphereProfile
    (fun t _ => by
      have := sq_nonneg (t - 1 / 2)
      rw [sphereProfile]
      linarith) fun t ht h0 => by
      have h2 : (t - 1 / 2) ^ 2 = 1 / 16 := by
        rw [sphereProfile] at h0
        linarith
      have h3 : (t - 1 / 2 - 1 / 4) * (t - 1 / 2 + 1 / 4) = 0 := by nlinarith
      rw [deriv_sphereProfile]
      rcases mul_eq_zero.1 h3 with h4 | h4
      · have : t = 3 / 4 := by linarith
        rw [this]
        norm_num
      · have : t = 1 / 4 := by linarith
        rw [this]
        norm_num
  have e0 : sphereProfile 0 = -(3 / 16) := by
    rw [sphereProfile]
    norm_num
  have e1 : sphereProfile 1 = -(3 / 16) := by
    rw [sphereProfile]
    norm_num
  rwa [e0, e1, setOf_norm_sq_eq_of_neg (by norm_num)] at h

/-- The round sphere has a point, its south pole, and it lies between the levels `1 / 4` and
`3 / 4`. -/
theorem south_pole_mem : ((0 : ℂ), (1 / 4 : ℝ)) ∈ surface sphereProfile := by
  rw [mem_surface, sphereProfile]
  norm_num

/-- The points of the sphere have levels between `1 / 4` and `3 / 4`. -/
theorem level_of_mem_sphere {z : ℂ} {t : ℝ} (h : (z, t) ∈ surface sphereProfile) :
    1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
  rw [mem_surface, sphereProfile] at h
  have h1 := sq_nonneg ‖z‖
  have h2 : (t - 1 / 2) ^ 2 ≤ 1 / 16 := by linarith [h.2]
  constructor <;> nlinarith

/-- The round sphere is a product near the two discs: it does not come near them. -/
theorem exists_collar_sphere :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ) (t : ℝ),
      (0 ≤ t → t < ε → ((z, t) ∈ surface sphereProfile ↔ (z, (0 : ℝ)) ∈ surface sphereProfile)) ∧
      (1 - ε < t → t ≤ 1 →
        ((z, t) ∈ surface sphereProfile ↔ (z, (1 : ℝ)) ∈ surface sphereProfile)) := by
  refine ⟨1 / 4, by norm_num, fun z t => ⟨fun _ ht => ?_, fun ht _ => ?_⟩⟩
  · constructor <;> intro h
    · have := (level_of_mem_sphere h).1
      linarith
    · have := (level_of_mem_sphere h).1
      norm_num at this
  · constructor <;> intro h
    · have := (level_of_mem_sphere h).2
      linarith
    · have := (level_of_mem_sphere h).2
      norm_num at this

end LevelSurface

end BarNatan
