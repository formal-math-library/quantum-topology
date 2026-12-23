/-
Figures in the columns of a seam joined to the legs of the flip.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.CupSubstitution
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamColumn
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SketchColumn

/-!
# Figures in the columns of a seam

Straight contents of the column over each circle, from which two lines leave at the top at the
places of the legs of the flip, are continued by these legs to the two ends of the cylinder.  In
the column such a figure is the drawing of the contents, and outside it does not depend on them.
With the square of the copairing in every column it is the figure of the flip.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSeamContent`: the contents.
* `FieldTheoryResults.RTDefect.seamPart`, `FieldTheoryResults.RTDefect.seamFigure`: the figures.

## Main results

* `FieldTheoryResults.RTDefect.sep_seamPart_inside`, `FieldTheoryResults.RTDefect.sep_seamPart_outside`.
* `FieldTheoryResults.RTDefect.seamFigure_cupContent`: the flip.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS DefectTQFT.FrobeniusNetwork
open RibbonGraphB (unitSquare IsSameCoupon Figure)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Content

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- Contents of a column over a circle: rectangles inside the levels from `0` to `1`, between
which all ribbons run, save two lines which leave at the top at the places of the legs. -/
structure IsSeamContent (T : StraightData A) : Prop where
  /-- The rectangles are between the levels `0` and `1`. -/
  rect_level : ∀ c, 0 < (T.rect c).2.1 ∧ (T.rect c).2.2 < 1
  /-- Every ribbon starts at a rectangle. -/
  started : ∀ r, ∃ c, r ∈ T.above c
  /-- A ribbon ends at a rectangle unless it leaves. -/
  ended : ∀ r, (T.levels r).2 ≤ 1 → ∃ c, r ∈ T.below c
  /-- A ribbon which leaves does so at the place of a leg. -/
  through : ∀ r, 1 < (T.levels r).2 → (T.levels r).2 = 3 ∧ ∃ side, T.place r = legPlace side
  /-- At both places a ribbon leaves. -/
  legs : ∀ side, ∃ r, T.place r = legPlace side ∧ 1 < (T.levels r).2

/-- The side of the leg at a place. -/
def seamSide (p : ℝ) : Bool := decide (1 / 2 < p)

/-- The place of a leg is on its side. -/
@[simp]
theorem seamSide_legPlace (side : Bool) : seamSide (legPlace side) = side := by
  cases side <;> norm_num [seamSide, legPlace]

variable {T : StraightData A} (hT : IsSeamContent T)
include hT

/-- Every ribbon starts between the levels `0` and `1`. -/
theorem IsSeamContent.start_mem (r : T.Ribbon) : (T.levels r).1 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨c, hc⟩ := hT.started r
  obtain ⟨h0, h1⟩ := hT.rect_level c
  rw [(T.above_end c r hc).1]
  exact ⟨h0.trans (T.rect_mem c).2.2.2, h1⟩

/-- A ribbon ends below the level `1` or leaves. -/
theorem IsSeamContent.finish_lt (r : T.Ribbon) (h : (T.levels r).2 ≤ 1) :
    (T.levels r).2 < 1 := by
  obtain ⟨c, hc⟩ := hT.ended r h
  rw [(T.below_end c r hc).1]
  exact (T.rect_mem c).2.2.2.trans (hT.rect_level c).2

/-- A ribbon which enters a rectangle does not leave. -/
theorem IsSeamContent.finish_of_below {r : T.Ribbon} {c : T.Coupon} (h : r ∈ T.below c) :
    ¬ 1 < (T.levels r).2 := by
  rw [(T.below_end c r h).1]
  linarith [(T.rect_mem c).2.2.2, (hT.rect_level c).2]

/-- The levels `0` and `1` bound a window. -/
theorem IsSeamContent.isWindow : T.sketch.IsWindow 0 1 := by
  have hne : ∀ r, (T.levels r).2 ≠ 1 ∧ (T.levels r).2 ≠ 0 := fun r =>
    ⟨fun h => (hT.finish_lt r h.le).ne h,
      fun h => by linarith [(hT.start_mem r).1, T.levels_lt r]⟩
  refine StraightData.isWindow _ zero_lt_one (StraightData.isCut _ (fun r => ?_) fun c => ?_)
    (StraightData.isCut _ (fun r => ?_) fun c => ?_) fun r => ⟨Or.inr (hT.started r), ?_⟩
  · exact ⟨(hT.start_mem r).1.ne', (hne r).2⟩
  · exact Or.inl (hT.rect_level c).1
  · exact ⟨(hT.start_mem r).2.ne, (hne r).1⟩
  · exact Or.inr (hT.rect_level c).2
  · rcases le_or_gt (T.levels r).2 1 with h | h
    · exact Or.inr (hT.ended r h)
    · exact Or.inl (Or.inr h.le)

/-- Below and above the window all is still. -/
theorem IsSeamContent.isStill : T.sketch.IsStill (-1) 0 ∧ T.sketch.IsStill 1 2 := by
  refine ⟨StraightData.isStill _ fun r => Or.inr (Or.inl (hT.start_mem r).1.le),
    StraightData.isStill _ fun r => ?_⟩
  rcases le_or_gt (T.levels r).2 1 with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨(hT.start_mem r).2.le, by rw [(hT.through r h).1]; norm_num⟩)

end Content

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : BordismB.ExtendedSurface} (P : CircleModel θ S)
  (a : Fin P.count) (T : StraightData (P.algebra a).obj)

/-- The height of a ribbon of the contents at an angle. -/
def seamCurveHeight (r : T.Ribbon) (s : ℝ) : ℝ :=
  if 1 < (T.levels r).2 then flipHeight (seamSide (T.place r)) s else seamHeight (T.place r)

/-- Its angle. -/
def seamCurveTurn (r : T.Ribbon) (s : ℝ) : ℝ :=
  if 1 < (T.levels r).2 then flipTurn s else s

/-- A ribbon of the contents, continued by a leg if it leaves. -/
def seamCurve (r : T.Ribbon) (s : ℝ) : (BordismB.cylinder S.surface).carrier :=
  bandPoint P a (seamCurveHeight P a T r s, seamCurveTurn P a T r s, 0)

/-- Its framing across the circle. -/
def seamFraming (r : T.Ribbon) (s : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  bandFrame P a (seamCurveHeight P a T r s) (seamCurveTurn P a T r s)

/-- The parameters of a ribbon of the contents inside the cylinder. -/
def seamTimes (r : T.Ribbon) : Set ℝ :=
  if 1 < (T.levels r).2 then Ico (seamAngle (T.levels r).1) 1
  else Icc (seamAngle (T.levels r).1) (seamAngle (T.levels r).2)

/-- The rectangle of a coupon in the band. -/
def seamSquare (c : T.Coupon) (q : ℝ × ℝ) : (BordismB.cylinder S.surface).carrier :=
  seamColumn P a (T.sketch.cubeSquare 0 1 c q)

/-- The figure over one circle. -/
def seamPart : BordismFigure C (BordismB.cylinder S.surface).carrier :=
  (⋃ r : T.Ribbon, curveFigure (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamFraming P a T r)
      (P.algebra a).obj (seamTimes P a T r),
    {w | ∃ c : T.Coupon, w.2 = Arrow.mk (T.morph c) ∧
      IsSameCoupon (unitSquare.domRestrict (seamSquare P a T c)) w.1})

/-- **The figure of contents in all columns**, continued to the ends. -/
def seamFigure (T : ∀ a, StraightData (P.algebra a).obj) :
    BordismFigure C (BordismB.cylinder S.surface).carrier :=
  (⋃ a, (seamPart P a (T a)).1, ⋃ a, (seamPart P a (T a)).2)

variable {a T}

/-- A ribbon which leaves is a leg of the flip. -/
theorem seamCurve_of_through {r : T.Ribbon} (h : 1 < (T.levels r).2) :
    seamCurve P a T r = flipStrand P (a, seamSide (T.place r)) ∧
      seamFraming P a T r = flipFraming P (a, seamSide (T.place r)) := by
  constructor <;> funext s <;>
    simp [seamCurve, seamFraming, seamCurveHeight, seamCurveTurn, flipStrand, flipFraming, h]

/-- The levels of the contents as angles increase. -/
theorem seamAngle_le_iff {z z' : ℝ} : seamAngle z ≤ seamAngle z' ↔ z ≤ z' := by
  constructor <;> intro h <;> simp only [seamAngle] at h ⊢ <;> linarith

variable (hT : IsSeamContent T)
include hT

/-- **In the column a ribbon of the contents is vertical at its place.** -/
theorem seamCurve_eq_seamColumn (r : T.Ribbon) {z : ℝ} (hz : z ≤ 2) :
    seamCurve P a T r (seamAngle z) = seamColumn P a (1 / 2, T.place r, z) ∧
      seamFraming P a T r (seamAngle z) = bandFrame P a (seamHeight (T.place r)) (seamAngle z) := by
  by_cases h : 1 < (T.levels r).2
  · obtain ⟨-, side, hside⟩ := hT.through r h
    obtain ⟨e, e'⟩ := seamCurve_of_through P h
    have hs : seamAngle z ≤ 2 / 5 := by simp only [seamAngle]; linarith
    rw [e, e', hside, seamSide_legPlace, flipStrand_eq_seamColumn P a side hz]
    refine ⟨rfl, ?_⟩
    simp only [flipFraming]
    rw [flipHeight_eq_seamHeight side (by linarith), flipTurn_of_le (by linarith)]
  · simp [seamCurve, seamFraming, seamCurveHeight, seamCurveTurn, seamColumn, seamBox, h]

omit hT in
/-- A point of the column lies in the domain of its chart. -/
theorem mem_seamDomain (r : T.Ribbon) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 2) :
    ((1 / 2 : ℝ), T.place r, z) ∈ seamDomain :=
  column_subset_seamDomain
    ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self (T.place_mem r)⟩, hz⟩

/-- In the column a ribbon moves along the levels. -/
theorem seamCurve_velocity (r : T.Ribbon) {z : ℝ} (hz : z ∈ Ico (-1 : ℝ) 2) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) (1 / 2, T.place r, z)
        ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
      (3 / 10 : ℝ) • curveVel (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamAngle z) := by
  set g : ℝ → ℝ × ℝ × ℝ := fun s => (1 / 2, T.place r, s * (10 / 3) + 2 / 3)
  have hgz : g (seamAngle z) = (1 / 2, T.place r, z) := by
    simp only [g, seamAngle]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    ring
  have hev : seamCurve P a T r =ᶠ[𝓝 (seamAngle z)] seamColumn P a ∘ g := by
    filter_upwards [Iio_mem_nhds (show seamAngle z < 2 / 5 by
      simp only [seamAngle]; linarith [hz.2])] with s hs
    have h := (seamCurve_eq_seamColumn P hT r (z := s * (10 / 3) + 2 / 3)
      (by linarith [show s < 2 / 5 from hs])).1
    rwa [show seamAngle (s * (10 / 3) + 2 / 3) = s by simp only [seamAngle]; ring] at h
  have hg : HasDerivAt g (0, 0, (10 / 3 : ℝ)) (seamAngle z) :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (((hasDerivAt_id (seamAngle z)).mul_const _).add_const _ |>.congr_deriv (one_mul _)))
  have hd := (isSpaceChart_seamColumn P a).mdifferentiableAt
    (mem_seamDomain P r (Ico_subset_Icc_self hz))
  rw [← hgz] at hd ⊢
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) (g (seamAngle z))
  have hvel : curveVel (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamAngle z) =
      L (0, 0, (10 / 3 : ℝ)) := by
    rw [curveVel, hev.mfderiv_eq]
    refine (mfderiv_comp_apply (seamAngle z) hd hg.differentiableAt.mdifferentiableAt
      (1 : ℝ)).trans ?_
    refine congrArg L ?_
    rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  show L _ = _
  rw [hvel, ← map_smul]
  norm_num

/-- The class of a level of a ribbon in the column is its figure there. -/
theorem image_figureClass_seamColumn (r : T.Ribbon) {z : ℝ} (hz : z ∈ Ico (-1 : ℝ) 2) :
    (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (⟨seamColumn P a w.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) w.1 w.2.1,
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) w.1 w.2.2.1, w.2.2.2⟩ :
          Σ x : (BordismB.cylinder S.surface).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
            TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      figureClass (T.sketch.cubePoint 0 1 r z) (T.sketch.cubeSpeed 0 1 r z) (1, 0, 0)
        (P.algebra a).obj =
    curveFigure (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamFraming P a T r) (P.algebra a).obj
      {seamAngle z} := by
  have hp : T.sketch.cubePoint 0 1 r z = (1 / 2, T.place r, z) := by
    simp [GraphSketch.cubePoint]
  have hv : T.sketch.cubeSpeed 0 1 r z = (0, 0, 1) := by simp [GraphSketch.cubeSpeed]
  obtain ⟨hc, hw⟩ := seamCurve_eq_seamColumn P hT r hz.2.le
  have hdx := mfderiv_seamColumn_depth P a (mem_seamDomain P r (Ico_subset_Icc_self hz))
  rw [← hw] at hdx
  have hvel := seamCurve_velocity P hT r hz
  rw [hp, hv]
  let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (seamColumn P a) (1 / 2, T.place r, z)
  ext w
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, γ, rfl⟩, rfl⟩
    refine ⟨_, rfl, α * (3 / 10), by positivity, β, hβ, γ * (3 / 10),
      sigma_figure_ext (E := EuclideanSpace ℝ (Fin (2 + 1))) hc.symm ?_ ?_ _⟩
    · exact (map_smul L α _).trans (by rw [show L (0, 0, 1) = _ from hvel, smul_smul])
    · refine ((map_add L _ _).trans (congrArg₂ (· + ·) (map_smul L β _) (map_smul L γ _))).trans ?_
      rw [show L (0, 0, 1) = _ from hvel, show L (1, 0, 0) = _ from hdx, smul_smul]
  · rintro ⟨_, rfl, α, hα, β, hβ, γ, rfl⟩
    refine ⟨_, ⟨α / (3 / 10), by positivity, β, hβ, γ / (3 / 10), rfl⟩,
      sigma_figure_ext (E := EuclideanSpace ℝ (Fin (2 + 1))) hc.symm ?_ ?_ _⟩
    · refine (map_smul L _ _).trans ?_
      rw [show L (0, 0, 1) = _ from hvel, smul_smul, div_mul_cancel₀ α (by norm_num)]
    · refine ((map_add L _ _).trans (congrArg₂ (· + ·) (map_smul L _ _) (map_smul L _ _))).trans ?_
      rw [show L (0, 0, 1) = _ from hvel, show L (1, 0, 0) = _ from hdx, smul_smul,
        div_mul_cancel₀ γ (by norm_num)]

/-- A parameter of a ribbon is in the column or on a leg above it. -/
theorem seamTimes_cases {r : T.Ribbon} {s : ℝ} (hs : s ∈ seamTimes P a T r) :
    (∃ z ∈ Icc (0 : ℝ) 2, z ∈ Icc (T.levels r).1 (T.levels r).2 ∧ s = seamAngle z) ∨
      (1 < (T.levels r).2 ∧ 2 / 5 < s ∧ s < 1) := by
  set z := s * (10 / 3) + 2 / 3 with hz
  have hsz : s = seamAngle z := by simp only [hz, seamAngle]; ring
  have h0 := (hT.start_mem r).1
  by_cases h : 1 < (T.levels r).2
  · simp only [seamTimes, h, if_true] at hs
    have h1 : (T.levels r).1 ≤ z := seamAngle_le_iff.1 (hsz ▸ hs.1)
    rcases le_or_gt s (2 / 5) with h' | h'
    · exact Or.inl ⟨z, ⟨by linarith, by rw [hz]; linarith⟩,
        ⟨h1, by rw [(hT.through r h).1, hz]; linarith⟩, hsz⟩
    · exact Or.inr ⟨h, h', hs.2⟩
  · simp only [seamTimes, h, if_false] at hs
    have h1 : (T.levels r).1 ≤ z := seamAngle_le_iff.1 (hsz ▸ hs.1)
    have h2 : z ≤ (T.levels r).2 := seamAngle_le_iff.1 (hsz ▸ hs.2)
    exact Or.inl ⟨z, ⟨by linarith, by linarith⟩, ⟨h1, h2⟩, hsz⟩

omit hT in
/-- The levels of a ribbon up to the top of the column give parameters of it. -/
theorem seamAngle_mem_seamTimes {r : T.Ribbon} {z : ℝ}
    (hz : z ∈ Icc (T.levels r).1 (T.levels r).2) (h2 : z ≤ 2) :
    seamAngle z ∈ seamTimes P a T r := by
  by_cases h : 1 < (T.levels r).2
  · simp only [seamTimes, h, if_true]
    exact ⟨seamAngle_le_iff.2 hz.1, by simp only [seamAngle]; linarith⟩
  · simp only [seamTimes, h, if_false]
    exact ⟨seamAngle_le_iff.2 hz.1, seamAngle_le_iff.2 hz.2⟩

/-- A ribbon at a level below the top of the column is in its slab. -/
theorem seamCurve_mem_slab (r : T.Ribbon) {z : ℝ} (h0 : -1 < z) (h2 : z < 2) :
    seamCurve P a T r (seamAngle z) ∈ seamColumn P a '' columnSlab :=
  ⟨_, ⟨⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self (T.place_mem r)⟩, h0, h2⟩,
    (seamCurve_eq_seamColumn P hT r h2.le).1.symm⟩

/-- **In its column the figure over a circle is the drawing of the contents.** -/
theorem sep_seamPart_inside :
    {w ∈ (seamPart P a T).1 | w.1 ∈ seamColumn P a '' columnSlab} =
      (Figure.image (𝓡∂ (2 + 1)) (seamColumn P a) (drawingColumn (T.sketch.row 0 hT.isWindow.low)
        (T.sketch.row 1 hT.isWindow.high) (T.sketch.diagram hT.isWindow).figure)).1 := by
  have hmem := fun (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =>
    GraphSketch.mem_drawingColumn_diagram (z := x) hT.isWindow
      (by norm_num; exact hT.isStill.1) (by norm_num; exact hT.isStill.2)
  ext w
  constructor
  · rintro ⟨hw, x, hx, he⟩
    obtain ⟨r, v, hv, hwv⟩ := mem_iUnion.1 hw
    have hws : w.1 = seamCurve P a T r v := by
      obtain ⟨_, _, _, _, _, rfl⟩ := hwv
      rfl
    rcases seamTimes_cases P hT hv with ⟨z, hz, hzl, rfl⟩ | ⟨h, h5, h1⟩
    · rw [(seamCurve_eq_seamColumn P hT r hz.2).1] at hws
      obtain ⟨-, rfl⟩ := seamColumn_inj P
        (column_subset_seamDomain (DGGPR.Spanning.columnSlab_subset_column hx))
        (mem_seamDomain P r ⟨by linarith [hz.1], hz.2⟩) (he.trans hws)
      obtain ⟨hxy, hx0, hx1⟩ := hx
      have hz' : z ∈ Ico (-1 : ℝ) 2 := ⟨hx0.le, hx1⟩
      have hw' : w ∈ curveFigure (𝓡∂ (2 + 1)) (seamCurve P a T r) (seamFraming P a T r)
          (P.algebra a).obj {seamAngle z} := ⟨_, rfl, hwv⟩
      rw [← image_figureClass_seamColumn P hT r hz'] at hw'
      obtain ⟨y, hy, rfl⟩ := hw'
      have hy1 : y.1 = (1 / 2, T.place r, z) := by
        obtain ⟨_, -, _, -, _, rfl⟩ := hy
        simp [GraphSketch.cubePoint]
      refine mem_image_of_mem _ ((hmem y).2 ⟨?_, r, z, hzl, ?_, hy⟩)
      · rw [hy1]
        exact ⟨hxy, hx0, hx1⟩
      · norm_num
        exact ⟨hx0, hx1⟩
    · rw [(seamCurve_of_through P h).1] at hws
      exact absurd ⟨x, DGGPR.Spanning.columnSlab_subset_column hx, he.trans hws⟩
        (flipStrand_notMem_seamColumn P _ a h5 h1.le)
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hslab, r, z, hzl, hz, hyz⟩ := (hmem y).1 hy
    norm_num at hz
    refine ⟨mem_iUnion.2 ⟨r, ?_⟩, y.1, hslab, rfl⟩
    have h := (image_figureClass_seamColumn P hT r ⟨hz.1.le, hz.2⟩).subset ⟨y, hyz, rfl⟩
    obtain ⟨v, rfl, hv⟩ := h
    exact ⟨_, seamAngle_mem_seamTimes P hzl hz.2.le, hv⟩

/-- **Outside its column the figure over a circle consists of the two legs.** -/
theorem sep_seamPart_outside :
    {w ∈ (seamPart P a T).1 | w.1 ∉ seamColumn P a '' columnSlab} =
      ⋃ side, curveFigure (𝓡∂ (2 + 1)) (flipStrand P (a, side)) (flipFraming P (a, side))
        (P.algebra a).obj (Ico (2 / 5) 1) := by
  ext w
  constructor
  · rintro ⟨hw, hn⟩
    obtain ⟨r, v, hv, hwv⟩ := mem_iUnion.1 hw
    have hw1 : w.1 = seamCurve P a T r v := by
      obtain ⟨_, _, _, _, _, rfl⟩ := hwv
      rfl
    rw [hw1] at hn
    have hth : 1 < (T.levels r).2 ∧ 2 / 5 ≤ v ∧ v < 1 := by
      rcases seamTimes_cases P hT hv with ⟨z, hz, hzl, rfl⟩ | ⟨h, h5, h1⟩
      · have hz2 : z = 2 := le_antisymm hz.2 (le_of_not_gt fun h =>
          hn (seamCurve_mem_slab P hT r (by linarith [hz.1]) h))
        subst hz2
        refine ⟨?_, ?_, ?_⟩
        · linarith [hzl.2]
        all_goals norm_num [seamAngle]
      · exact ⟨h, h5.le, h1⟩
    obtain ⟨e, e'⟩ := seamCurve_of_through P hth.1
    rw [e, e'] at hwv
    exact mem_iUnion.2 ⟨_, v, hth.2, hwv⟩
  · rintro hw
    obtain ⟨side, v, hv, hwv⟩ := mem_iUnion.1 hw
    obtain ⟨r, hr, h⟩ := hT.legs side
    obtain ⟨e, e'⟩ := seamCurve_of_through P h
    rw [hr, seamSide_legPlace] at e e'
    refine ⟨mem_iUnion.2 ⟨r, v, ?_, e ▸ e' ▸ hwv⟩, ?_⟩
    · simp only [seamTimes, h, if_true]
      refine ⟨?_, hv.2⟩
      have := (hT.start_mem r).2
      simp only [seamAngle]
      linarith [hv.1]
    · obtain ⟨_, _, _, _, _, rfl⟩ := hwv
      rcases hv.1.eq_or_lt with rfl | h5
      · rintro ⟨x, hx, hx'⟩
        rw [show (2 / 5 : ℝ) = seamAngle 2 by norm_num [seamAngle],
          flipStrand_eq_seamColumn P a side le_rfl] at hx'
        obtain ⟨-, rfl⟩ := seamColumn_inj P
          (column_subset_seamDomain (DGGPR.Spanning.columnSlab_subset_column hx))
          (column_subset_seamDomain ⟨⟨⟨by norm_num, by norm_num⟩,
            by cases side <;> norm_num [legPlace]⟩, by norm_num, le_rfl⟩) hx'
        exact lt_irrefl _ hx.2.2
      · rintro ⟨x, hx, hx'⟩
        exact flipStrand_notMem_seamColumn P _ a h5 hv.2.le
          ⟨x, DGGPR.Spanning.columnSlab_subset_column hx, hx'⟩

/-- The coupons over a circle are those of the drawing of the contents. -/
theorem seamPart_snd :
    (seamPart P a T).2 = (Figure.image (𝓡∂ (2 + 1)) (seamColumn P a)
      (drawingColumn (T.sketch.row 0 hT.isWindow.low) (T.sketch.row 1 hT.isWindow.high)
        (T.sketch.diagram hT.isWindow).figure)).2 := by
  ext w
  simp only [Figure.image, GraphSketch.drawingColumn_diagram_snd]
  constructor
  · rintro ⟨c, hw, hs⟩
    exact ⟨_, ⟨c, hT.rect_level c, rfl⟩, hw, hs⟩
  · rintro ⟨_, ⟨c, -, rfl⟩, hw, hs⟩
    exact ⟨c, hw, hs⟩

/-- The figure over a circle stays out of the columns of the other circles. -/
theorem seamPart_apart {a' : Fin P.count} (ha : a' ≠ a) :
    (∀ w ∈ (seamPart P a T).1, w.1 ∉ seamColumn P a' '' column) ∧
      ∀ w ∈ (seamPart P a T).2, ∀ q, w.1 q ∉ seamColumn P a' '' column := by
  constructor
  · rintro w hw ⟨x, hx, he⟩
    obtain ⟨r, hr⟩ := mem_iUnion.1 hw
    obtain ⟨s, hs, hws⟩ := fst_mem_of_mem_curveFigure hr
    rcases seamTimes_cases P hT hs with ⟨z, hz, -, rfl⟩ | ⟨h, h5, h1⟩
    · rw [(seamCurve_eq_seamColumn P hT r hz.2).1] at hws
      exact ha (seamColumn_inj P (column_subset_seamDomain hx)
        (mem_seamDomain P r ⟨by linarith [hz.1], hz.2⟩) (he.trans hws)).1
    · rw [(seamCurve_of_through P h).1] at hws
      exact flipStrand_notMem_seamColumn P _ a' h5 h1.le ⟨x, hx, he.trans hws⟩
  · rintro w ⟨c, -, hs⟩ q ⟨x, hx, he⟩
    obtain ⟨e, he', -, -⟩ := id hs
    have hc := T.sketch.cubeSquare_mem zero_lt_one (c := c) (hT.rect_level c) (e q).2
    have hd : T.sketch.cubeSquare 0 1 c (e q) ∈ column :=
      ⟨⟨Ioo_subset_Icc_self hc.1.1, Ioo_subset_Icc_self hc.1.2⟩, by linarith [hc.2.1],
        by linarith [hc.2.2]⟩
    exact ha (seamColumn_inj P (column_subset_seamDomain hx) (column_subset_seamDomain hd)
      (he.trans (he' q))).1

omit hT

/-- The square of the copairing between the places of the legs. -/
abbrev cupContent (A : C) [FrobeniusObj A] : StraightData A :=
  cupSquare A (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)

/-- The bubble between the places of the legs. -/
abbrev bubbleContent (A : C) [FrobeniusObj A] : StraightData A :=
  bubbleFragment A (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The square of the copairing may stand in a column of a seam. -/
theorem isSeamContent_cupContent (A : C) [FrobeniusObj A] : IsSeamContent (cupContent A) where
  rect_level _ := by norm_num
  started r := ⟨(), by cases r <;> simp⟩
  ended r h := by cases r <;> norm_num at h
  through r _ := by
    cases r
    · exact ⟨rfl, false, rfl⟩
    · exact ⟨rfl, true, rfl⟩
  legs side := ⟨if side then .right else .left, by cases side <;> norm_num [legPlace]⟩

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The bubble may stand in a column of a seam. -/
theorem isSeamContent_bubbleContent (A : C) [FrobeniusObj A] :
    IsSeamContent (bubbleContent A) where
  rect_level c := by cases c <;> norm_num
  started r := by
    cases r
    all_goals first
      | (refine ⟨.fanLeft, ?_⟩; simp; done)
      | (refine ⟨.fanRight, ?_⟩; simp)
  ended r h := by
    cases r
    all_goals first
      | (norm_num at h; done)
      | (refine ⟨.inner, ?_⟩; simp; done)
      | (refine ⟨.outer, ?_⟩; simp)
  through r h := by
    cases r
    all_goals first
      | (norm_num at h; done)
      | exact ⟨rfl, false, rfl⟩
      | exact ⟨rfl, true, rfl⟩
  legs side := ⟨if side then .right else .left, by cases side <;> norm_num [legPlace]⟩

/-- **With the square of the copairing over every circle the figure is that of the flip.** -/
theorem seamFigure_cupContent (G : CobordismGraph (S := P.marked false) (S' := P.marked true)
    (BordismB.cylinder S.surface))
    (hG : G.figure = seamFigure P fun a => cupContent (P.algebra a).obj) : IsFlipGraph P G := by
  have h0 : seamAngle (2 / 3) = 0 := by norm_num [seamAngle]
  have hr : ∀ a (side : Bool),
      let r : (cupContent (P.algebra a).obj).Ribbon := if side then CupLine.right else CupLine.left
      seamCurve P a _ r = flipStrand P (a, side) ∧ seamFraming P a _ r = flipFraming P (a, side) ∧
        seamTimes P a _ r = Ico (0 : ℝ) 1 := by
    intro a side r
    have h : 1 < ((cupContent (P.algebra a).obj).levels r).2 := by
      cases side <;> norm_num [r]
    have hs : seamSide ((cupContent (P.algebra a).obj).place r) = side := by
      cases side <;> norm_num [r, seamSide]
    obtain ⟨e, e'⟩ := seamCurve_of_through P h
    rw [hs] at e e'
    refine ⟨e, e', ?_⟩
    simp only [seamTimes, h, if_true]
    cases side <;> simp [h0]
  have hsq : ∀ a, unitSquare.domRestrict (seamSquare P a (cupContent (P.algebra a).obj) ()) =
      unitSquare.domRestrict (flipSquare P a) := fun a => funext fun q => congrArg (bandPoint P a)
    (Prod.ext (by simp [seamBox, seamHeight, GraphSketch.cubeSquare, flipBox]; ring)
      (Prod.ext (by simp [seamBox, seamAngle, GraphSketch.cubeSquare, flipBox]; ring)
        (by simp [seamBox, GraphSketch.cubeSquare, flipBox])))
  have harr : ∀ a, Arrow.mk ((cupContent (P.algebra a).obj).morph ()) =
      Arrow.mk (fan (P.algebra a).obj 1) := fun a => by
    rw [fan_one]
    rfl
  refine hG.trans (Prod.ext (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
    (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩))
  · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
    obtain ⟨r, hz⟩ := mem_iUnion.1 hz
    obtain ⟨side, rfl⟩ : ∃ side : Bool, (if side then CupLine.right else CupLine.left) = r :=
      ⟨r = CupLine.right, by cases r <;> rfl⟩
    obtain ⟨e, e', e''⟩ := hr a side
    rw [e, e', e''] at hz
    exact mem_iUnion.2 ⟨(a, side), hz⟩
  · obtain ⟨⟨a, side⟩, hz⟩ := mem_iUnion.1 hz
    obtain ⟨e, e', e''⟩ := hr a side
    refine mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨if side then CupLine.right else CupLine.left, ?_⟩⟩
    rw [e, e', e'']
    exact hz
  · obtain ⟨a, c, hw, hs⟩ := mem_iUnion.1 hw
    exact ⟨a, hw.trans (harr a), hsq a ▸ hs⟩
  · obtain ⟨a, hw, hs⟩ := hw
    exact mem_iUnion.2 ⟨a, (), hw.trans (harr a).symm, (hsq a).symm ▸ hs⟩

end FieldTheoryResults.RTDefect

end
