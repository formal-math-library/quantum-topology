/-
Bands and a disc for the circles of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.FloerAnalysis.HS.RoundBand
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision

/-!
# The base of the model of a handleslide

The target diagram of a slide has as upper circles the kept circle, the new circle and others.
A disc holds a widened pair of pants in normal form off the avoided set and off the other
circles, and disjoint bands surround the kept, the old and the other circles, those of the first
two being the round bands.  All the families of the quadruple are built from these data.

## Main results

* `FloerAnalysis.HS.SlideBase`: the data.
* `FloerAnalysis.HS.SlideBase.range_roundCurve_subset_window`: circles with ends near those of
  the pants lie in the window.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

namespace PantsShape

/-- The distance `t` is small against the diameters of the holes and the gaps. -/
def IsSmall (p : PantsShape) (t : ℝ) : Prop :=
  0 < t ∧ 2 * t < p.oldLeft - p.outLeft ∧ 2 * t < p.oldRight - p.oldLeft ∧
    2 * t < p.keptLeft - p.oldRight ∧ 2 * t < p.keptRight - p.keptLeft ∧
    2 * t < p.outRight - p.keptRight

/-- The pants with every boundary circle moved outwards by `t`. -/
def enlarge (p : PantsShape) {t : ℝ} (h : p.IsSmall t) : PantsShape where
  outLeft := p.outLeft - t
  oldLeft := p.oldLeft + t
  oldRight := p.oldRight - t
  keptLeft := p.keptLeft + t
  keptRight := p.keptRight - t
  outRight := p.outRight + t
  outLeft_lt := by linarith [h.1, p.outLeft_lt]
  old_lt := by linarith [h.2.2.1]
  oldRight_lt := by linarith [h.1, p.oldRight_lt]
  kept_lt := by linarith [h.2.2.2.2.1]
  keptRight_lt := by linarith [h.1, p.keptRight_lt]

/-- Moving the ends of a diameter outwards by `t` lowers the form by a constant. -/
theorem roundForm_sub_add (a b t : ℝ) (z : ℂ) :
    roundForm (a - t) (b + t) z = roundForm a b z - (t * (b - a) + t ^ 2) := by
  rw [roundForm_eq, roundForm_eq]
  ring

/-- The enlarged pants contain the pants. -/
theorem pants_subset_enlarge (p : PantsShape) {t : ℝ} (h : p.IsSmall t) :
    p.pants ⊆ (p.enlarge h).pants := by
  obtain ⟨ht, -, ho, -, hk, -⟩ := h
  rintro z ⟨h1, h2, h3⟩
  have e1 := roundForm_sub_add p.outLeft p.outRight t z
  have e2 := roundForm_sub_add (p.oldLeft + t) (p.oldRight - t) t z
  have e3 := roundForm_sub_add (p.keptLeft + t) (p.keptRight - t) t z
  rw [add_sub_cancel_right, sub_add_cancel] at e2 e3
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [enlarge] <;>
    nlinarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt]

/-- Small enlargements lie in every thickening. -/
theorem eventually_enlarge_subset (p : PantsShape) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ h : p.IsSmall t, (p.enlarge h).pants ⊆ p.thickened ε := by
  have hlt : ∀ c : ℝ, 0 < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * t < c := fun c hc => by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hc))] with t ht
    linarith [show t < c / 2 from ht]
  have hf : ∀ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), |t * c| + t ^ 2 < ε := fun c => by
    have : Continuous fun t : ℝ => |t * c| + t ^ 2 := by fun_prop
    exact nhdsWithin_le_nhds ((this.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hε))
  filter_upwards [self_mem_nhdsWithin, hlt _ (sub_pos.2 p.outLeft_lt), hlt _ (sub_pos.2 p.old_lt),
    hlt _ (sub_pos.2 p.oldRight_lt), hlt _ (sub_pos.2 p.kept_lt), hlt _ (sub_pos.2 p.keptRight_lt),
    hf (p.outRight - p.outLeft), hf (p.oldRight - p.oldLeft), hf (p.keptRight - p.keptLeft)]
    with t ht h1 h2 h3 h4 h5 g1 g2 g3
  refine ⟨⟨ht, h1, h2, h3, h4, h5⟩, ?_⟩
  rintro z ⟨z1, z2, z3⟩
  simp only [enlarge] at z1 z2 z3
  have e1 := roundForm_sub_add p.outLeft p.outRight t z
  have e2 := roundForm_sub_add (p.oldLeft + t) (p.oldRight - t) t z
  have e3 := roundForm_sub_add (p.keptLeft + t) (p.keptRight - t) t z
  rw [add_sub_cancel_right, sub_add_cancel] at e2 e3
  have : 0 < t := ht
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [le_abs_self (t * (p.outRight - p.outLeft)),
      le_abs_self (t * (p.oldRight - p.oldLeft)),
      le_abs_self (t * (p.keptRight - p.keptLeft))]

/-- The real points within `t` of the pants. -/
def axis (p : PantsShape) (t : ℝ) : Set ℝ :=
  Icc (p.outLeft - t) (p.oldLeft + t) ∪ Icc (p.oldRight - t) (p.keptLeft + t) ∪
    Icc (p.keptRight - t) (p.outRight + t)

/-- These points lie in the enlarged pants. -/
theorem ofReal_mem_enlarge (p : PantsShape) {t : ℝ} (h : p.IsSmall t) {x : ℝ}
    (hx : x ∈ p.axis t) : (x : ℂ) ∈ (p.enlarge h).pants := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have := p.outLeft_lt
  have := p.oldRight_lt
  have := p.keptRight_lt
  simp only [pants, enlarge, roundPants, mem_ofPred_eq, roundForm_eq, Complex.ofReal_re,
    Complex.ofReal_im]
  rcases hx with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- A circle whose ends lie within `t` of the pants lies in the enlarged pants. -/
theorem range_roundCurve_subset_enlarge (p : PantsShape) {t : ℝ} (h : p.IsSmall t) {a b : ℝ}
    (hab : a < b) (ha : a ∈ p.axis t) (hb : b ∈ p.axis t) :
    range (roundCurve a b) ⊆ (p.enlarge h).pants := by
  have hthick : (p.enlarge h).thickened 0 = (p.enlarge h).pants := by
    simp [thickened, pants, roundPants]
  rw [← hthick]
  exact (p.enlarge h).range_roundCurve_subset hab (hthick ▸ p.ofReal_mem_enlarge h ha)
    (hthick ▸ p.ofReal_mem_enlarge h hb)

/-- The pants are compact. -/
theorem isCompact_pants (p : PantsShape) : IsCompact p.pants := by
  have hcont : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [pants, roundPants, ofPred_and]
    exact (isClosed_le (hcont _ _) continuous_const).inter
      ((isClosed_le continuous_const (hcont _ _)).inter (isClosed_le continuous_const (hcont _ _)))
  · refine Bornology.IsBounded.subset
      (Metric.isBounded_closedBall (x := (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
        (r := (p.outRight - p.outLeft) / 2)) fun z hz => ?_
    have h1 := hz.1
    rw [roundForm_eq_norm] at h1
    rw [mem_closedBall_iff_norm]
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (by linarith [p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt])
      (by linarith)

end PantsShape

/-- The data from which the quadruple of a slide with target `D` is built; everything avoids the
set `K`. -/
structure SlideBase (D : PointedDiagram) (K : Set D.Surface) where
  /-- The kept circle. -/
  kept : Fin D.d
  /-- The slid circle. -/
  slid : Fin D.d
  kept_ne : kept ≠ slid
  /-- The normal form of the pants. -/
  shape : PantsShape
  /-- The unit of the small distances. -/
  δ : ℝ
  small : shape.IsSmall (8 * δ)
  /-- The chart of the pants. -/
  chart : ℂ → D.Surface
  /-- Its domain. -/
  domain : Set ℂ
  /-- The open window about the enlarged pants. -/
  window : Set ℂ
  isDisc : BP.IsDisc chart domain
  isOpen_window : IsOpen window
  isPreconnected_window : IsPreconnected window
  window_subset : window ⊆ domain
  enlarge_subset : (shape.enlarge small).pants ⊆ window
  disjoint_avoid : Disjoint (chart '' window) K
  /-- The bands about the circles, the two on the pants centred. -/
  shell : Fin D.d → ℝ × ℝ → D.Surface
  isBandFamily_shell : Isotopy.IsBandFamily K shell
  shell_kept : shell kept = roundBand chart ((shape.keptLeft + shape.keptRight) / 2)
    ((shape.keptRight - shape.keptLeft) / 2) δ
  shell_slid : shell slid = roundBand chart ((shape.oldLeft + shape.oldRight) / 2)
    ((shape.oldRight - shape.oldLeft) / 2) δ
  shell_window : ∀ l, l ≠ kept → l ≠ slid → ∀ p : ℝ × ℝ, |p.2| < 1 →
    shell l p ∉ chart '' window
  upper_slid : range (D.upper slid) = chart '' roundCircle shape.outLeft shape.outRight
  range_upper : ∀ l, l ≠ slid → range (D.upper l) = range fun θ => shell l (θ, 0)

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The unit is positive. -/
theorem δ_pos : 0 < B.δ := by linarith [B.small.1]

/-- A circle whose ends lie within `8 δ` of the pants is in the window. -/
theorem range_roundCurve_subset_window {a b : ℝ} (hab : a < b)
    (ha : a ∈ B.shape.axis (8 * B.δ)) (hb : b ∈ B.shape.axis (8 * B.δ)) :
    range (roundCurve a b) ⊆ B.window :=
  (B.shape.range_roundCurve_subset_enlarge B.small hab ha hb).trans B.enlarge_subset

end SlideBase

end FloerAnalysis.HS
