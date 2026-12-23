import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.DefectTQFT.AGS.CurveMonodromy
import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.DefectTQFT.AGS.StripDisc
import Canon.Lemmas.Surface.BandModelGeometry

/-!
# The surface of the standard pattern in the disc with crossed bands

The surface of the pattern of `g` punctured tori is carried onto the disc with `2 g` crossed bands
less its boundary circle.  The strip with its lower edge goes to the open disc with the arcs that
the bands are glued along, the foot over `j + 1/4 < x < j + 3/4` to the arc from `2 j` to
`2 j + 1` steps, linearly in `x`; a band goes to the band of the model, the coordinate across it
being affine and the coordinate along it measured from the middle of the band.

## Main definitions

* `DefectTQFT.AGS.modelMap g`: the map.

## Main results

* `DefectTQFT.AGS.continuous_modelMap`, `DefectTQFT.AGS.injective_modelMap`,
  `DefectTQFT.AGS.range_modelMap`.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface.BandModel

variable {g : ℕ}

namespace BandCoordinates

/-- An increasing map of the line onto the open interval from `-1` to `1`. -/
def squeeze (t : ℝ) : ℝ :=
  t / (1 + |t|)

/-- Half of the length of the stretch of the lower edge that carries the feet. -/
def halfEdge (g : ℕ) : ℝ :=
  2 * g - 1 / 4

/-- The angle, from the middle, of a point of the lower edge. -/
def edgeAngle (g : ℕ) (x : ℝ) : ℝ :=
  step g * 2 * max (-halfEdge g) (min (x - 2 * g) (halfEdge g)) +
    step g / 4 * squeeze (x - 2 * g - max (-halfEdge g) (min (x - 2 * g) (halfEdge g)))

/-- Half of the angle of the arc of the lower edge. -/
def halfArc (g : ℕ) : ℝ :=
  Real.pi - step g / 4

/-- The point of the disc of a point of the strip. -/
def discPoint (g : ℕ) (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Circle.exp (Real.pi - step g / 2) * StripDisc.point (halfArc g) (edgeAngle g (q 0)) (q 1)

/-- The middle of the two feet of a handle. -/
def handleMid (i : Fin (2 * g)) : ℝ :=
  4 * (((i : ℕ) / 2 : ℕ) : ℝ) + (((i : ℕ) % 2 : ℕ) : ℝ) + 3 / 2

/-- The coordinate across a band. -/
def across (i : Fin (2 * g)) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (2 * (|q 0 - handleMid i| - 3 / 4)) (-(q 1) - 1)

/-- The coordinate along a band. -/
def along (i : Fin (2 * g)) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + (q 0 - handleMid i) / (|q 0 - handleMid i| - q 1)) / 2

/-- The band of the model of a loop: `H` for a first loop and `V` for a second one. -/
def bandOf (i : Fin (2 * g)) : C(I × I, ℂ × ℝ) :=
  if (i : ℕ) % 2 = 0 then bandH g ⟨(i : ℕ) / 2, by omega⟩ else bandV g ⟨(i : ℕ) / 2, by omega⟩

/-- The point of the band of the model of a point of a band. -/
def bandPoint (i : Fin (2 * g)) (q : EuclideanSpace ℝ (Fin 2)) : ℂ × ℝ :=
  bandOf i (projIcc 0 1 zero_le_one (across i q), projIcc 0 1 zero_le_one (along i q))

theorem halfArc_pos (hg : 0 < g) : 0 < halfArc g := by
  have h1 := step_mul hg
  have h2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  unfold halfArc
  nlinarith [step_pos hg, Real.pi_pos]

theorem halfArc_lt_pi (hg : 0 < g) : halfArc g < Real.pi := by
  unfold halfArc
  linarith [step_pos hg]

theorem pi_eq (hg : 0 < g) : Real.pi = 4 * g * step g := by
  linarith [step_mul hg]

theorem halfEdge_pos (hg : 0 < g) : 0 < halfEdge g := by
  have h2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  unfold halfEdge
  linarith

theorem abs_squeeze_lt (t : ℝ) : |squeeze t| < 1 := by
  rw [squeeze, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |t|),
    div_lt_one (by positivity)]
  linarith

theorem strictMono_squeeze : StrictMono squeeze := by
  intro a b h
  unfold squeeze
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  · linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; nlinarith [mul_nonneg (neg_nonneg.2 ha) hb]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith

theorem squeeze_zero : squeeze 0 = 0 := by simp [squeeze]

theorem continuous_squeeze : Continuous squeeze :=
  continuous_id.div (by fun_prop) fun t => by positivity

theorem edgeAngle_of_abs_le {x : ℝ} (h : |x - 2 * g| ≤ halfEdge g) :
    edgeAngle g x = step g * 2 * (x - 2 * g) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [edgeAngle, min_eq_left h2, max_eq_right h1, sub_self, squeeze_zero, mul_zero, add_zero]

theorem edgeAngle_of_ge {x : ℝ} (hg : 0 < g) (h : halfEdge g ≤ x - 2 * g) :
    edgeAngle g x = step g * 2 * halfEdge g + step g / 4 * squeeze (x - 2 * g - halfEdge g) := by
  rw [edgeAngle, min_eq_right h, max_eq_right (by linarith [halfEdge_pos hg])]

theorem edgeAngle_of_le {x : ℝ} (hg : 0 < g) (h : x - 2 * g ≤ -halfEdge g) :
    edgeAngle g x = -(step g * 2 * halfEdge g) +
      step g / 4 * squeeze (x - 2 * g + halfEdge g) := by
  rw [edgeAngle, min_eq_left (by linarith [halfEdge_pos hg]), max_eq_left h]
  ring_nf

theorem abs_edgeAngle_lt (hg : 0 < g) (x : ℝ) : |edgeAngle g x| < halfArc g := by
  have hs := step_pos hg
  have hπ := pi_eq hg
  have hq := abs_lt.1 (abs_squeeze_lt
    (x - 2 * g - max (-halfEdge g) (min (x - 2 * g) (halfEdge g))))
  have hh := halfEdge_pos hg
  have h1 : max (-halfEdge g) (min (x - 2 * g) (halfEdge g)) ≤ halfEdge g :=
    max_le (by linarith) (min_le_right _ _)
  have h2 : -halfEdge g ≤ max (-halfEdge g) (min (x - 2 * g) (halfEdge g)) := le_max_left _ _
  rw [abs_lt]
  unfold edgeAngle halfArc
  have he : step g * 2 * halfEdge g = Real.pi - step g / 2 := by
    rw [hπ, halfEdge]; ring
  constructor <;> nlinarith

theorem strictMono_edgeAngle (hg : 0 < g) : StrictMono (edgeAngle g) := by
  have hs := step_pos hg
  intro a b hab
  set H := halfEdge g with hH
  set ca := max (-H) (min (a - 2 * g) H) with hca
  set cb := max (-H) (min (b - 2 * g) H) with hcb
  have hle : ca ≤ cb := max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  have hqa := abs_lt.1 (abs_squeeze_lt (a - 2 * g - ca))
  have hqb := abs_lt.1 (abs_squeeze_lt (b - 2 * g - cb))
  show step g * 2 * ca + step g / 4 * squeeze (a - 2 * g - ca) <
    step g * 2 * cb + step g / 4 * squeeze (b - 2 * g - cb)
  rcases hle.lt_or_eq with h | h
  · -- the two clamped values differ; the tails pull in the same direction
    have h1 : a - 2 * g - ca ≤ 0 := by
      by_contra hne
      have : ca = H := by
        rcases le_total (a - 2 * g) H with h' | h'
        · rw [hca, min_eq_left h'] at hne
          linarith [le_max_right (-H) (a - 2 * g)]
        · rw [hca, min_eq_right h', max_eq_right (by linarith [halfEdge_pos hg, hH])]
      linarith [max_le (show -H ≤ H by linarith [halfEdge_pos hg, hH])
        (min_le_right (b - 2 * g) H), hcb]
    have h2 : 0 ≤ b - 2 * g - cb := by
      by_contra hne
      have : cb = -H := by
        rcases le_total (-H) (b - 2 * g) with h' | h'
        · rw [hcb] at hne
          linarith [max_le h' (min_le_left (b - 2 * g) H)]
        · rw [hcb, max_eq_left ((min_le_left _ _).trans h')]
      linarith [le_max_left (-H) (min (a - 2 * g) H), hca]
    have e1 : squeeze (a - 2 * g - ca) ≤ 0 := squeeze_zero ▸ strictMono_squeeze.monotone h1
    have e2 : 0 ≤ squeeze (b - 2 * g - cb) := squeeze_zero ▸ strictMono_squeeze.monotone h2
    nlinarith
  · rw [h]
    have := strictMono_squeeze (show a - 2 * g - cb < b - 2 * g - cb by linarith)
    nlinarith

theorem exists_edgeAngle_eq (hg : 0 < g) {φ : ℝ} (hφ : |φ| < halfArc g) :
    ∃ x, edgeAngle g x = φ := by
  have hs := step_pos hg
  have hπ := pi_eq hg
  set H := halfEdge g with hH
  have he : step g * 2 * H = Real.pi - step g / 2 := by rw [hπ, hH, halfEdge]; ring
  have hH0 := halfEdge_pos hg
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hφ
  unfold halfArc at hlo hhi
  have hsolve : ∀ r : ℝ, |r| < 1 → ∃ t, squeeze t = r ∧ (0 ≤ r → 0 ≤ t) ∧ (r ≤ 0 → t ≤ 0) := by
    intro r hr
    have h1 : 0 < 1 - |r| := by linarith
    refine ⟨r / (1 - |r|), ?_, fun h => div_nonneg h h1.le,
      fun h => div_nonpos_of_nonpos_of_nonneg h h1.le⟩
    rw [squeeze, abs_div, abs_of_pos h1]
    field_simp
    ring
  by_cases h1 : step g * 2 * H < φ
  · obtain ⟨t, ht, ht0, -⟩ := hsolve ((φ - step g * 2 * H) / (step g / 4)) (by
      rw [abs_of_pos (div_pos (by linarith) (by linarith)), div_lt_one (by linarith)]
      linarith)
    refine ⟨2 * g + H + t, ?_⟩
    have h2 := ht0 (div_nonneg (by linarith) (by linarith))
    rw [edgeAngle_of_ge hg (by linarith), show 2 * (g : ℝ) + H + t - 2 * g - H = t by ring, ht]
    field_simp
    ring
  by_cases h2 : φ < -(step g * 2 * H)
  · obtain ⟨t, ht, -, ht0⟩ := hsolve ((φ + step g * 2 * H) / (step g / 4)) (by
      rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by linarith)), ← neg_div,
        div_lt_one (by linarith)]
      linarith)
    refine ⟨2 * g - H + t, ?_⟩
    have h3 := ht0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [edgeAngle_of_le hg (by linarith), show 2 * (g : ℝ) - H + t - 2 * g + H = t by ring, ht]
    field_simp
    ring
  refine ⟨2 * g + φ / (step g * 2), ?_⟩
  rw [edgeAngle_of_abs_le]
  · field_simp
    ring
  · rw [show 2 * (g : ℝ) + φ / (step g * 2) - 2 * g = φ / (step g * 2) by ring, abs_le,
      div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    constructor <;> linarith

theorem continuous_edgeAngle : Continuous (edgeAngle g) := by
  unfold edgeAngle
  have := continuous_squeeze
  fun_prop

theorem continuousOn_discPoint (hg : 0 < g) :
    ContinuousOn (discPoint g) {q | q 1 ∈ Icc (0 : ℝ) 1} := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) => (edgeAngle g (q 0), q 1) :=
    (continuous_edgeAngle.comp (PiLp.continuous_apply 2 _ 0)).prodMk (PiLp.continuous_apply 2 _ 1)
  have h := (StripDisc.continuousOn_point (halfArc_pos hg) (halfArc_lt_pi hg)).comp
    (f := fun q : EuclideanSpace ℝ (Fin 2) => (edgeAngle g (q 0), q 1))
        (s := {q : EuclideanSpace ℝ (Fin 2) | q 1 ∈ Icc (0 : ℝ) 1})
    hc.continuousOn fun q hq => hq
  unfold discPoint
  exact ContinuousOn.mul continuousOn_const h

theorem norm_discPoint_lt (hg : 0 < g) {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ∈ Ioo (0 : ℝ) 1) :
    ‖discPoint g q‖ < 1 := by
  rw [discPoint, norm_mul, Circle.norm_coe, one_mul]
  exact StripDisc.norm_point_lt (halfArc_lt_pi hg) (abs_edgeAngle_lt hg _) hq

theorem eq_of_discPoint_eq (hg : 0 < g) {q q' : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ∈ Icc (0 : ℝ) 1)
    (hq' : q' 1 ∈ Icc (0 : ℝ) 1) (h : discPoint g q = discPoint g q') : q = q' := by
  obtain ⟨h1, h2⟩ := StripDisc.eq_of_point_eq (halfArc_lt_pi hg) (abs_edgeAngle_lt hg _)
    (abs_edgeAngle_lt hg _) hq hq' (mul_left_cancel₀ (Circle.coe_ne_zero _) h)
  refine PiLp.ext fun i => ?_
  fin_cases i
  exacts [(strictMono_edgeAngle hg).injective h1, h2]

theorem exists_discPoint_eq (hg : 0 < g) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ q : EuclideanSpace ℝ (Fin 2), q 1 ∈ Ioo (0 : ℝ) 1 ∧ discPoint g q = w := by
  obtain ⟨φ, y, hφ, hy, h⟩ := StripDisc.exists_point_eq (halfArc_pos hg) (halfArc_lt_pi hg)
    (w := (Circle.exp (Real.pi - step g / 2) : ℂ)⁻¹ * w)
    (by rwa [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul])
  obtain ⟨x, hx⟩ := exists_edgeAngle_eq hg hφ
  refine ⟨!₂[x, y], by simpa using hy, ?_⟩
  have hne : (Circle.exp (Real.pi - step g / 2) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  show (Circle.exp (Real.pi - step g / 2) : ℂ) *
    StripDisc.point (halfArc g) (edgeAngle g x) y = w
  rw [hx, h, mul_inv_cancel_left₀ hne]

theorem handleMid_eq (i : Fin (2 * g)) :
    handleMid i = ((AGS.standardPattern g).toEquiv (.inl i) : ℕ) + 3 / 2 ∧
      ((AGS.standardPattern g).toEquiv (.inr i) : ℕ) =
        ((AGS.standardPattern g).toEquiv (.inl i) : ℕ) + 2 := by
  obtain ⟨h1, h2⟩ := _root_.AGS.foot_rep_puncturedTorus g i
  refine ⟨?_, by simp only [GluingPattern.foot] at h1 h2; exact h2.trans (by rw [h1])⟩
  rw [handleMid]
  simp only [GluingPattern.foot] at h1
  rw [h1]
  push_cast
  ring

/-- Where `y ≤ 0` a point lies over a band exactly when its coordinate across is inside. -/
theorem mem_band_iff (i : Fin (2 * g)) {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0) :
    q ∈ GluingPattern.markedInterval.band (AGS.standardPattern g) i ↔
      0 < across i q ∧ across i q < 1 := by
  obtain ⟨hm, hr⟩ := handleMid_eq i
  have hrR : ((((AGS.standardPattern g).toEquiv (.inr i) : ℕ)) : ℝ) =
      (((AGS.standardPattern g).toEquiv (.inl i) : ℕ) : ℝ) + 2 := by rw [hr]; push_cast; rfl
  simp only [GluingPattern.markedInterval.band, mem_ofPred_eq, Set.mem_Ioo, hrR, across, lt_max_iff,
    max_lt_iff]
  rw [hm]
  set j : ℝ := (((AGS.standardPattern g).toEquiv (.inl i) : ℕ) : ℝ)
  constructor
  · rintro ⟨h2, ⟨h3, h | h⟩ | ⟨h3, h⟩⟩
    · rw [abs_of_neg (by linarith)]
      exact ⟨Or.inl (by linarith), by linarith, by linarith⟩
    · rw [abs_of_pos (by linarith)]
      exact ⟨Or.inl (by linarith), by linarith, by linarith⟩
    · refine ⟨Or.inr (by linarith), ?_, by linarith⟩
      have : |q 0 - (j + 3 / 2)| < 5 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := abs_lt.1 (show |q 0 - (j + 3 / 2)| < 5 / 4 by linarith)
    refine ⟨by linarith, ?_⟩
    rcases h1 with h1 | h1
    · refine Or.inl ⟨by linarith, ?_⟩
      rcases le_total 0 (q 0 - (j + 3 / 2)) with h | h
      · rw [abs_of_nonneg h] at h1
        exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos h] at h1
        exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

theorem sub_pos_of_across_pos {i : Fin (2 * g)} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0)
    (h : 0 < across i q) :
    0 < |q 0 - handleMid i| - q 1 := by
  rcases lt_max_iff.1 h with h | h <;> linarith [abs_nonneg (q 0 - handleMid i)]

theorem along_mem {i : Fin (2 * g)} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0)
    (h : 0 < across i q) :
    along i q ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos_of_across_pos hq h
  have h1 : |(q 0 - handleMid i) / (|q 0 - handleMid i| - q 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_one hd]
    linarith
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact ⟨by rw [along]; linarith, by rw [along]; linarith⟩

theorem bandPoint_eq {i : Fin (2 * g)} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0)
    (h : 0 < across i q)
    (h' : across i q < 1) :
    bandPoint i q = bandOf i (⟨across i q, h.le, h'.le⟩, ⟨along i q, along_mem hq h⟩) := by
  rw [bandPoint, projIcc_of_mem _ (show across i q ∈ Icc (0 : ℝ) 1 from ⟨h.le, h'.le⟩),
    projIcc_of_mem _ (along_mem hq h)]

theorem eq_of_across_along {i : Fin (2 * g)} {q q' : EuclideanSpace ℝ (Fin 2)} (hq : q 1 ≤ 0)
    (hq' : q' 1 ≤ 0)
    (h : 0 < across i q) (h' : 0 < across i q') (hs : across i q = across i q')
    (ht : along i q = along i q') : q = q' := by
  have hd := sub_pos_of_across_pos hq h
  have hd' := sub_pos_of_across_pos hq' h'
  set m := handleMid i with hm
  set u := q 0 - m with hu
  set u' := q' 0 - m with hu'
  set n := |u| - q 1 with hn
  set n' := |u'| - q' 1 with hn'
  have hdir : u / n = u' / n' := by
    simp only [along, ← hm, ← hu, ← hu', ← hn, ← hn'] at ht
    linarith
  set d := u / n with hd0
  have e1 : u = n * d := by rw [hd0]; field_simp
  have e1' : u' = n' * d := by rw [hdir]; field_simp
  have a1 : |u| = n * |d| := by rw [e1, abs_mul, abs_of_pos hd]
  have a1' : |u'| = n' * |d| := by rw [e1', abs_mul, abs_of_pos hd']
  have e2 : -(q 1) = n * (1 - |d|) := by rw [mul_sub, mul_one, ← a1, hn]; ring
  have e2' : -(q' 1) = n' * (1 - |d|) := by rw [mul_sub, mul_one, ← a1', hn']; ring
  have hd1 : |d| ≤ 1 := by
    rw [hd0, abs_div, abs_of_pos hd, div_le_one hd]
    linarith [hn]
  simp only [across, ← hm, ← hu, ← hu', a1, a1', e2, e2'] at hs
  have hnn : n = n' := by
    have hlt : ∀ a b : ℝ, a < b →
        max (2 * (a * |d| - 3 / 4)) (a * (1 - |d|) - 1) <
          max (2 * (b * |d| - 3 / 4)) (b * (1 - |d|) - 1) ∨
        max (2 * (a * |d| - 3 / 4)) (a * (1 - |d|) - 1) ≤ 0 := by
      intro a b hab
      by_contra hcon
      rw [not_or, not_lt, not_le] at hcon
      obtain ⟨hle, hpos⟩ := hcon
      rcases max_choice (2 * (a * |d| - 3 / 4)) (a * (1 - |d|) - 1) with hc | hc <;>
        rw [hc] at hle hpos
      · rcases (abs_nonneg d).lt_or_eq with hh | hh
        · nlinarith [le_max_left (2 * (b * |d| - 3 / 4)) (b * (1 - |d|) - 1)]
        · rw [← hh] at hpos
          linarith
      · rcases (sub_nonneg.2 hd1).lt_or_eq with hh | hh
        · nlinarith [le_max_right (2 * (b * |d| - 3 / 4)) (b * (1 - |d|) - 1)]
        · rw [← hh] at hpos
          linarith
    have p1 : 0 < max (2 * (n * |d| - 3 / 4)) (n * (1 - |d|) - 1) := by
      simpa only [across, ← hm, ← hu, a1, e2] using h
    rcases lt_trichotomy n n' with hlt' | heq | hlt'
    · rcases hlt n n' hlt' with hh | hh <;> linarith
    · exact heq
    · rcases hlt n' n hlt' with hh | hh <;> linarith
  refine PiLp.ext fun k => ?_
  fin_cases k
  · show q 0 = q' 0
    have : u = u' := by rw [e1, e1', hnn]
    linarith
  · show q 1 = q' 1
    rw [hnn] at e2
    linarith

theorem exists_across_along (i : Fin (2 * g)) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q : EuclideanSpace ℝ (Fin 2), q 1 ≤ 0 ∧ across i q = s ∧ along i q = t := by
  set d := 2 * t - 1 with hd
  have hd1 : |d| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the multiple of the direction that reaches the level `s`
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℝ, 0 < n ∧
      max (2 * (n * |d| - 3 / 4)) (n * (1 - |d|) - 1) = s := by
    by_cases hcase : (1 + s) * |d| ≤ (1 - |d|) * (3 / 4 + s / 2)
    · have hpos : 0 < 1 - |d| := by
        rcases (sub_nonneg.2 hd1).lt_or_eq with hh | hh
        · exact hh
        · rw [← hh, show |d| = 1 by linarith] at hcase; linarith [hs.1]
      refine ⟨(1 + s) / (1 - |d|), div_pos (by linarith [hs.1]) hpos, ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne', max_eq_right]
      · ring
      · have : (1 + s) / (1 - |d|) * |d| ≤ 3 / 4 + s / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          linarith
        linarith
    · rw [not_le] at hcase
      have hpos : 0 < |d| := by
        rcases (abs_nonneg d).lt_or_eq with hh | hh
        · exact hh
        · rw [← hh] at hcase; nlinarith [hs.1]
      refine ⟨(3 / 4 + s / 2) / |d|, div_pos (by linarith [hs.1]) hpos, ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne', max_eq_left]
      · ring
      · have : (3 / 4 + s / 2) / |d| * (1 - |d|) ≤ 1 + s := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          linarith
        linarith
  refine ⟨!₂[handleMid i + n * d, -(n * (1 - |d|))], ?_, ?_, ?_⟩
  · show -(n * (1 - |d|)) ≤ 0
    nlinarith
  · simp only [across, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, abs_mul,
      abs_of_pos hn0, neg_neg]
    exact hn
  · simp only [along, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left, abs_mul,
      abs_of_pos hn0, sub_neg_eq_add]
    rw [show n * |d| + n * (1 - |d|) = n by ring, mul_div_cancel_left₀ _ hn0.ne', hd]
    ring

theorem bandOf_inter_disc (i : Fin (2 * g)) :
    range (bandOf i) ∩ range disc = bandOf i '' {p | p.2 = 0 ∨ p.2 = 1} := by
  unfold bandOf
  split_ifs
  · exact range_bandH_inter_range_disc _ _
  · exact range_bandV_inter_range_disc _ _

theorem eq_of_bandOf_eq {i i' : Fin (2 * g)} {p p' : I × I} (h : bandOf i p = bandOf i' p') :
    i = i' ∧ p = p' := by
  unfold bandOf at h
  split_ifs at h with h1 h2 h2
  · obtain ⟨e, e'⟩ := eq_of_bandH_eq h
    exact ⟨Fin.ext (by simp [Fin.ext_iff] at e; omega), e'⟩
  · exact absurd ⟨p', h.symm⟩ (disjoint_left.1 (disjoint_range_bandH_bandV _ _ _) ⟨p, rfl⟩)
  · exact absurd ⟨p, h⟩ (disjoint_left.1 (disjoint_range_bandH_bandV _ _ _) ⟨p', rfl⟩)
  · obtain ⟨e, e'⟩ := eq_of_bandV_eq h
    exact ⟨Fin.ext (by simp [Fin.ext_iff] at e; omega), e'⟩

/-- On the lower edge the map of the strip and that of a band agree, and both are linear in the
angle. -/
theorem bandPoint_edge (hg : 0 < g) {i : Fin (2 * g)} {q : EuclideanSpace ℝ (Fin 2)} (hq : q 1 = 0)
    (hb : q ∈ GluingPattern.markedInterval.band (AGS.standardPattern g) i) :
    bandPoint i q = ((Circle.exp (step g * (2 * q 0 - 1 / 2)) : ℂ), 0) ∧
      discPoint g q = Circle.exp (step g * (2 * q 0 - 1 / 2)) := by
  obtain ⟨h1, h2⟩ := (mem_band_iff i hq.le).1 hb
  have hR : ((i : ℕ) : ℝ) < 2 * g := by exact_mod_cast i.2
  have hdiv : 2 * (((i : ℕ) / 2 : ℕ) : ℝ) + (((i : ℕ) % 2 : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_add_mod (i : ℕ) 2
  have hk : (((i : ℕ) / 2 : ℕ) : ℝ) + 1 ≤ g := by
    have : (i : ℕ) / 2 + 1 ≤ g := by omega
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ (((i : ℕ) / 2 : ℕ) : ℝ) := by positivity
  have hp0 : (0 : ℝ) ≤ (((i : ℕ) % 2 : ℕ) : ℝ) := by positivity
  have hp1 : (((i : ℕ) % 2 : ℕ) : ℝ) ≤ 1 := by
    have : (i : ℕ) % 2 ≤ 1 := by omega
    exact_mod_cast this
  constructor
  · rw [bandPoint_eq hq.le h1 h2]
    set u := q 0 - handleMid i with hu
    have habs : 3 / 4 < |u| := by
      rcases lt_max_iff.1 h1 with h | h
      · linarith
      · rw [hq] at h; norm_num at h
    have hs : across i q = 2 * (|u| - 3 / 4) := by
      rw [across, hq, max_eq_left]
      linarith
    have hp : ((⟨along i q, along_mem hq.le h1⟩ : I) = 0 ∧ u < 0) ∨
        ((⟨along i q, along_mem hq.le h1⟩ : I) = 1 ∧ 0 < u) := by
      rcases lt_or_ge u 0 with h | h
      · refine Or.inl ⟨Subtype.ext ?_, h⟩
        show along i q = 0
        rw [along, hq, sub_zero, ← hu, abs_of_neg h, div_neg, div_self h.ne]
        norm_num
      · have h' : 0 < u := by
          rcases h.lt_or_eq with h | h
          · exact h
          · rw [← h, abs_zero] at habs; linarith
        refine Or.inr ⟨Subtype.ext ?_, h'⟩
        show along i q = 1
        rw [along, hq, sub_zero, ← hu, abs_of_pos h', div_self h'.ne']
        norm_num
    rcases hp with ⟨hp, hneg⟩ | ⟨hp, hposu⟩ <;> rw [hp] <;> unfold bandOf <;> split_ifs with hpar
    all_goals
      refine Prod.ext ?_ ?_
      · simp only [bandH, bandV, ContinuousMap.coe_mk, bandHeight_zero, bandHeight_one,
          bandAngle_zero, bandAngle_one, add_zero, Complex.ofReal_one, one_mul]
        congr 2
        rw [hs, show q 0 = u + handleMid i by rw [hu]; ring, handleMid]
        first
          | rw [abs_of_neg hneg]
          | rw [abs_of_pos hposu]
        first
          | rw [hpar]
          | rw [show (i : ℕ) % 2 = 1 by omega]
        push_cast
        ring
      · simp [bandH, bandV, bandHeight_zero, bandHeight_one]
  · rw [discPoint, hq, StripDisc.point_zero (halfArc_pos hg) (halfArc_lt_pi hg), ← Circle.coe_mul,
      ← Circle.exp_add, edgeAngle_of_abs_le]
    · congr 2
      rw [pi_eq hg]
      ring
    · have hx : |q 0 - handleMid i| < 5 / 4 := by
        have := (max_lt_iff.1 h2).1
        linarith
      obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
      rw [handleMid] at hx1 hx2
      rw [abs_le, halfEdge]
      constructor <;> linarith

end BandCoordinates

open BandCoordinates

/-- The map of the surface of the standard pattern to the disc with crossed bands. -/
def modelMap (g : ℕ) (m : GluingPattern.Carrier.{0} (standardPattern g)) : ℂ × ℝ :=
  open Classical in
  if 0 ≤ m.down.1.1 1 then (discPoint g m.down.1.1, 0)
  else if h : ∃ i : Fin (2 * g), m.down.1.1 ∈
      GluingPattern.markedInterval.band (standardPattern g) i ∧
      m.down.1.2 = ((i : ℕ) + 1 : ℝ) * m.down.1.1 1 then bandPoint h.choose m.down.1.1
  else 0

/-- A point of the surface lies over the open strip or on one sheet of a band. -/
theorem carrier_cases (m : GluingPattern.Carrier.{0} (standardPattern g)) :
    (0 < m.down.1.1 1 ∧ m.down.1.1 1 < 1 ∧ m.down.1.2 = 0) ∨
      (m.down.1.1 1 ≤ 0 ∧ ∃ i : Fin (2 * g),
        m.down.1.1 ∈ GluingPattern.markedInterval.band (standardPattern g) i ∧
          m.down.1.2 = ((i : ℕ) + 1 : ℝ) * m.down.1.1 1) := by
  rcases m.down.2 with h | ⟨i, hi, hz⟩
  · exact Or.inl h
  rcases le_or_gt (m.down.1.1 1) 0 with hy | hy
  · exact Or.inr ⟨hy, i, hi, by rw [hz, min_eq_left hy]⟩
  · refine Or.inl ⟨hy, ?_, by rw [hz, min_eq_right hy.le, mul_zero]⟩
    rcases hi.2 with h | h
    · exact h.1
    · linarith [h.1]

/-- The map on the strip. -/
theorem modelMap_of_nonneg {m : GluingPattern.Carrier.{0} (standardPattern g)}
    (h : 0 ≤ m.down.1.1 1) : modelMap g m = (discPoint g m.down.1.1, 0) :=
  if_pos h

/-- The map on a band. -/
theorem modelMap_of_band (hg : 0 < g) {m : GluingPattern.Carrier.{0} (standardPattern g)}
    {i : Fin (2 * g)} (hy : m.down.1.1 1 ≤ 0)
    (hi : m.down.1.1 ∈ GluingPattern.markedInterval.band (standardPattern g) i)
    (hz : m.down.1.2 = ((i : ℕ) + 1 : ℝ) * m.down.1.1 1) :
    modelMap g m = bandPoint i m.down.1.1 := by
  rcases hy.lt_or_eq with hy | hy
  · classical
    have h : ∃ j : Fin (2 * g), m.down.1.1 ∈
        GluingPattern.markedInterval.band (standardPattern g) j ∧
        m.down.1.2 = ((j : ℕ) + 1 : ℝ) * m.down.1.1 1 := ⟨i, hi, hz⟩
    rw [modelMap, if_neg hy.not_ge, dif_pos h]
    have := mul_right_cancel₀ hy.ne (h.choose_spec.2.symm.trans hz)
    rw [show h.choose = i from Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel this))]
  · rw [modelMap_of_nonneg hy.ge, (bandPoint_edge hg hy hi).1, (bandPoint_edge hg hy hi).2]

/-- The map is continuous. -/
theorem continuous_modelMap (hg : 0 < g) : Continuous (modelMap g) := by
  have hq : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern g) => m.down.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hz : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern g) => m.down.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_uliftDown)
  have hy : Continuous fun m : GluingPattern.Carrier.{0} (standardPattern g) => m.down.1.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp hq
  refine continuous_iff_continuousAt.2 fun m => ?_
  rcases carrier_cases m with ⟨h0, h1, -⟩ | ⟨hy0, i, hi, hzi⟩
  · have hW : IsOpen {p : GluingPattern.Carrier.{0} (standardPattern g) |
        p.down.1.1 1 ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage hy
    refine (ContinuousOn.congr ?_ fun p hp => modelMap_of_nonneg hp.1.le).continuousAt
      (hW.mem_nhds ⟨h0, h1⟩)
    exact ((continuousOn_discPoint hg).comp hq.continuousOn
      fun p hp => Ioo_subset_Icc_self hp).prodMk continuousOn_const
  · -- the sheet of the band
    let U : Set (GluingPattern.Carrier.{0} (standardPattern g)) :=
      {p | p.down.1.1 ∈ GluingPattern.markedInterval.band (standardPattern g) i} ∩
        ({p | -1 < p.down.1.1 1} ∪
          {p | |p.down.1.2 - ((i : ℕ) + 1 : ℝ) * p.down.1.1 1| < 1 / 2})
    have hUo : IsOpen U := ((GluingPattern.isOpen_band _ i).preimage hq).inter
      ((isOpen_lt continuous_const hy).union
        (isOpen_lt (hz.sub (continuous_const.mul hy)).abs continuous_const))
    have hU : ∀ p ∈ U, p.down.1.1 1 ≤ 0 → p.down.1.2 = ((i : ℕ) + 1 : ℝ) * p.down.1.1 1 := by
      rintro p ⟨hpi, hp⟩ hple
      obtain ⟨j, hj, hzj⟩ := ((carrier_cases p).resolve_left fun h => hple.not_gt h.1).2
      by_cases hgt : -1 < p.down.1.1 1
      · rwa [GluingPattern.eq_of_mem_band _ hpi hj hgt]
      · have h2 := hp.resolve_left hgt
        simp only [mem_ofPred_eq, hzj] at h2
        rcases eq_or_ne j i with rfl | hne
        · exact hzj
        · have h3 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| := by
            have : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| := by
              exact Int.one_le_abs fun h => hne (Fin.ext (by omega))
            exact_mod_cast this
          rw [show ((j : ℕ) + 1 : ℝ) * p.down.1.1 1 - ((i : ℕ) + 1 : ℝ) * p.down.1.1 1 =
            (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * p.down.1.1 1 by ring, abs_mul] at h2
          rw [not_lt] at hgt
          nlinarith [abs_of_neg (show p.down.1.1 1 < 0 by linarith)]
    refine ContinuousOn.continuousAt ?_ (hUo.mem_nhds ⟨hi, Or.inr (by simp [hzi])⟩)
    have hpiece : ContinuousOn (fun p : GluingPattern.Carrier.{0} (standardPattern g) =>
        bandPoint i p.down.1.1) (U ∩ {p | p.down.1.1 1 ≤ 0}) := by
      refine (bandOf i).continuous.comp_continuousOn ((continuous_projIcc.comp_continuousOn
        (Continuous.continuousOn ?_)).prodMk (continuous_projIcc.comp_continuousOn ?_))
      · unfold across
        fun_prop
      · refine ((continuousOn_const.add (ContinuousOn.div ?_ ?_ ?_)).div_const 2)
        · exact (((PiLp.continuous_apply 2 _ 0).comp hq).sub continuous_const).continuousOn
        · exact ((((PiLp.continuous_apply 2 _ 0).comp hq).sub continuous_const).abs.sub
            hy).continuousOn
        · rintro p ⟨hp, hple⟩
          exact (sub_pos_of_across_pos hple ((mem_band_iff i hple).1 hp.1).1).ne'
    have hdisc : ContinuousOn (fun p : GluingPattern.Carrier.{0} (standardPattern g) =>
        ((discPoint g p.down.1.1, 0) : ℂ × ℝ)) (U ∩ {p | 0 ≤ p.down.1.1 1}) := by
      refine ((continuousOn_discPoint hg).comp hq.continuousOn ?_).prodMk continuousOn_const
      rintro p ⟨⟨hp, -⟩, hp0⟩
      refine ⟨hp0, ?_⟩
      rcases hp.2 with h | h
      · exact h.1.le
      · linarith [h.1]
    intro p hp
    rcases lt_trichotomy (p.down.1.1 1) 0 with hlt | heq | hgt
    · refine ((hpiece.congr fun x hx => modelMap_of_band hg hx.2 hx.1.1 (hU x hx.1 hx.2))
        p ⟨hp, hlt.le⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset ((isOpen_Iio.preimage hy).mem_nhds hlt)
          fun x (hx : x.down.1.1 1 < 0) => show x.down.1.1 1 ≤ 0 from hx.le))
    · have e : U ⊆ (U ∩ {p | p.down.1.1 1 ≤ 0}) ∪ (U ∩ {p | 0 ≤ p.down.1.1 1}) := fun x hx =>
        (le_total (x.down.1.1 1) 0).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
      exact (((hpiece.congr fun x hx => modelMap_of_band hg hx.2 hx.1.1 (hU x hx.1 hx.2))
        p ⟨hp, heq.le⟩).union ((hdisc.congr fun x hx => modelMap_of_nonneg hx.2)
          p ⟨hp, heq.ge⟩)).mono e
    · refine ((hdisc.congr fun x hx => modelMap_of_nonneg hx.2)
        p ⟨hp, hgt.le⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (Filter.mem_of_superset ((isOpen_Ioi.preimage hy).mem_nhds hgt)
          fun x (hx : 0 < x.down.1.1 1) => show 0 ≤ x.down.1.1 1 from hx.le))

/-- A point of the strip goes into the open disc and one of a band into the inside of its band. -/
theorem modelMap_cases (hg : 0 < g) (m : GluingPattern.Carrier.{0} (standardPattern g)) :
    (m.down.1.1 1 ∈ Ioo (0 : ℝ) 1 ∧ m.down.1.2 = 0 ∧
        modelMap g m = (discPoint g m.down.1.1, 0) ∧ ‖discPoint g m.down.1.1‖ < 1) ∨
      ∃ (i : Fin (2 * g)) (p : I × I), m.down.1.1 1 ≤ 0 ∧
        m.down.1.2 = ((i : ℕ) + 1 : ℝ) * m.down.1.1 1 ∧ (p.1 : ℝ) = across i m.down.1.1 ∧
        (p.2 : ℝ) = along i m.down.1.1 ∧ 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 ∧
        modelMap g m = bandOf i p := by
  rcases carrier_cases m with ⟨h0, h1, h2⟩ | ⟨hy, i, hi, hz⟩
  · exact Or.inl ⟨⟨h0, h1⟩, h2, modelMap_of_nonneg h0.le, norm_discPoint_lt hg ⟨h0, h1⟩⟩
  · obtain ⟨hs, hs'⟩ := (mem_band_iff i hy).1 hi
    exact Or.inr ⟨i, (⟨_, hs.le, hs'.le⟩, ⟨_, along_mem hy hs⟩), hy, hz, rfl, rfl, hs, hs',
      (modelMap_of_band hg hy hi hz).trans (bandPoint_eq hy hs hs')⟩

/-- A point of the open disc lies on no band. -/
theorem bandOf_ne_of_norm_lt (i : Fin (2 * g)) (p : I × I) {w : ℂ} (hw : ‖w‖ < 1) :
    bandOf i p ≠ (w, 0) := by
  intro h
  have hmem : bandOf i p ∈ range (bandOf i) ∩ range disc :=
    ⟨⟨p, rfl⟩, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩, h.symm⟩
  rw [bandOf_inter_disc] at hmem
  obtain ⟨p', hp', he⟩ := hmem
  obtain rfl := (eq_of_bandOf_eq he).2
  have hg : 0 < g := by have := i.2; omega
  have h0 := (bandHeight_eq_zero_iff hg _).2 hp'
  have : ‖(bandOf i p').1‖ = 1 := by
    unfold bandOf
    split_ifs
    · rw [norm_bandH_fst, h0, add_zero]
    · exact Circle.norm_coe _
  rw [h] at this
  exact hw.ne this

/-- The map is one to one. -/
theorem injective_modelMap (hg : 0 < g) : Injective (modelMap g) := by
  intro m m' h
  have hext : ∀ a b : GluingPattern.Carrier.{0} (standardPattern g),
      a.down.1.1 = b.down.1.1 → a.down.1.2 = b.down.1.2 → a = b :=
    fun a b h1 h2 => ULift.ext _ _ (Subtype.ext (Prod.ext h1 h2))
  rcases modelMap_cases hg m with ⟨hy, hz, he, hw⟩ | ⟨i, p, hy, hz, hs, ht, hp, -, he⟩ <;>
    rcases modelMap_cases hg m' with
      ⟨hy', hz', he', hw'⟩ | ⟨i', p', hy', hz', hs', ht', hp', -, he'⟩
  · rw [he, he'] at h
    exact hext _ _ (eq_of_discPoint_eq hg (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hy')
      (congrArg Prod.fst h)) (hz.trans hz'.symm)
  · rw [he, he'] at h
    exact absurd h.symm (bandOf_ne_of_norm_lt i' p' hw)
  · rw [he, he'] at h
    exact absurd h (bandOf_ne_of_norm_lt i p hw')
  · rw [he, he'] at h
    obtain ⟨rfl, rfl⟩ := eq_of_bandOf_eq h
    have hq := eq_of_across_along hy hy' (hs ▸ hp) (hs' ▸ hp') (hs.symm.trans hs')
      (ht.symm.trans ht')
    exact hext _ _ hq (by rw [hz, hz', hq])

end DefectTQFT.AGS
