/-
The ribbons round a circle to cut along, in the coordinates of the two tubes.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pictures
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.TubeReading
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.LoopArcs
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingFill

/-!
# The ring in the coordinates of the tubes

In the coordinates of the old tube the ribbons round the circle are the loop outside its four
rectangles, at the distance `l ρ` from the core over the point at the distance `ρ` from its
centre, and the two lines from it, one at the angle `0` and one through the core at the angle `π`.
Off the closed tube of radius `ρ` the exchange of the circles makes of them the picture of the
ring and of the two verticals in the new tube.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.framedPoints A q D ν`: a ribbon at one place.
* `DefectTQFT.FRS.ringCoords l A`: the ribbons round the circle.

## Main results

* `DefectTQFT.FRS.map_ringCoords`: their exchange.
* `DefectTQFT.FRS.ringCoords_core`: the line through the core.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Real
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {C : Type u} [Category.{v} C] (A : C)

/-- The points of a ribbon at the place `q`, running along `D`, framed by `ν`. -/
def framedPoints (q D ν : ℝ × ℝ × ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {y | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, y = (q, a • D, b • ν + c • D, A)}

omit [Category.{v} C] in
/-- Only the rays of the direction and of the framing matter. -/
theorem framedPoints_smul (q D ν : ℝ × ℝ × ℝ) {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) :
    framedPoints A q (κ • D) (μ • ν) = framedPoints A q D ν := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    exact ⟨a * κ, mul_pos ha hκ, b * μ, mul_pos hb hμ, c * κ, by simp only [smul_smul]⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨a / κ, div_pos ha hκ, b / μ, div_pos hb hμ, c / κ, ?_⟩
    simp only [smul_smul, div_mul_cancel₀ _ hκ.ne', div_mul_cancel₀ _ hμ.ne']

/-- The ribbon along a curve, place by place. -/
theorem curveFigureOn_fst (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (curveFigureOn I γ ν σ A).1 = ⋃ s ∈ I, framedPoints A (γ s) (σ • deriv γ s) (ν s) := by
  refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine mem_iUnion₂.2 ⟨s, hs, a, ha, b, hb, c / σ, ?_⟩
    simp only [smul_smul, div_mul_cancel₀ _ hσ]
  · obtain ⟨s, hs, a, ha, b, hb, c, rfl⟩ := mem_iUnion₂.1 hy
    exact ⟨s, hs, a, ha, b, hb, c * σ, by simp only [smul_smul]⟩

omit [Category.{v} C] in
/-- A linear change of coordinates takes a ribbon to a ribbon. -/
theorem map_framedPoints (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q D ν : ℝ × ℝ × ℝ) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2)) '' framedPoints A q D ν =
      framedPoints A (h q) (fderiv ℝ h q D) (fderiv ℝ h q ν) := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, c, by simp only [map_smul, map_add]⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, c, rfl⟩, by simp only [map_smul, map_add]⟩

/-! ### Velocities -/

/-- The velocity of a straight line in the angle and the distance from the centre of the loop. -/
theorem hasDerivAt_ringPolar_line (φ ρ a b : ℝ) :
    HasDerivAt (fun s => ringPolar (φ + a * s, ρ + b * s))
      (!₂[a * (ρ * cos φ) + b * sin φ, a * -(ρ * sin φ) + b * cos φ] : Plane) 0 := by
  have hφ : HasDerivAt (fun s => φ + a * s) a 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add φ).congr_deriv (mul_one a)
  have hρ : HasDerivAt (fun s => ρ + b * s) b 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add ρ).congr_deriv (mul_one b)
  have h : HasDerivAt (fun s => ((ρ + b * s) * sin (φ + a * s)) • (!₂[1, 0] : Plane) +
      (3 + (ρ + b * s) * cos (φ + a * s)) • (!₂[0, 1] : Plane))
      ((b * sin φ + ρ * (cos φ * a)) • !₂[1, 0] + (b * cos φ + ρ * (-sin φ * a)) • !₂[0, 1]) 0 := by
    refine (HasDerivAt.smul_const ?_ _).add (HasDerivAt.smul_const ?_ _)
    · exact (hρ.mul hφ.sin).congr_deriv (by simp)
    · exact ((hρ.mul hφ.cos).const_add 3).congr_deriv (by simp)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · ext i; fin_cases i <;> simp [ringPolar]
  · ext i; fin_cases i <;> simp <;> ring

/-- Every velocity at a point off the centre is that of such a line. -/
theorem exists_ringPolar_line {z : Plane} (hz : z ≠ !₂[0, 3]) (w : Plane) :
    ∃ φ ρ a b, 0 < ρ ∧ ringPolar (φ, ρ) = z ∧
      HasDerivAt (fun s => ringPolar (φ + a * s, ρ + b * s)) w 0 := by
  obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
  set ρ := ‖z - !₂[0, 3]‖
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  refine ⟨φ, ρ, (w 0 * cos φ - w 1 * sin φ) / ρ, w 0 * sin φ + w 1 * cos φ, hρ, hφ,
    (hasDerivAt_ringPolar_line _ _ _ _).congr_deriv ?_⟩
  have hcs := sin_sq_add_cos_sq φ
  ext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination w 0 * hcs
  · linear_combination w 1 * hcs

/-- The exchange on the level. -/
theorem fderiv_exchangeCoord_level (φ a b : ℝ) {x : ℝ} :
    (0 < x → fderiv ℝ exchangeCoord (φ, x, 0) (a, b, 0) =
      (0, b * cos φ - x * sin φ * a, b * sin φ + x * cos φ * a)) ∧
    (x < 0 → fderiv ℝ exchangeCoord (φ, x, 0) (a, b, 0) =
      (0, -(b * cos φ - x * sin φ * a), -(b * sin φ + x * cos φ * a))) := by
  have hφ : HasDerivAt (fun s => φ + a * s) a 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add φ).congr_deriv (mul_one a)
  have hx' : HasDerivAt (fun s => x + b * s) b 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add x).congr_deriv (mul_one b)
  have key : ∀ hx : x ≠ 0, HasDerivAt (fun s => exchangeCoord (φ + a * s, x + b * s, 0))
      (fderiv ℝ exchangeCoord (φ, x, 0) (a, b, 0)) 0 := fun hx =>
    (differentiableAt_exchangeCoord φ hx).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hφ.prodMk (hx'.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))) (by simp)
  refine ⟨fun hx => (key hx.ne').unique ?_, fun hx => (key hx.ne).unique ?_⟩
  · refine (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hx'.mul hφ.cos).prodMk
      (hx'.mul hφ.sin))).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hx'.continuousAt.eventually (Ioi_mem_nhds (show (0 : ℝ) < x + b * 0 by
        simpa using hx))] with s hs
      exact exchangeCoord_of_pos _ hs
    · simp
      constructor <;> ring
  · refine (((hasDerivAt_const (0 : ℝ) π).prodMk ((hx'.neg.mul hφ.cos).prodMk
      (hx'.neg.mul hφ.sin))).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hx'.continuousAt.eventually (Iio_mem_nhds (show x + b * 0 < (0 : ℝ) by
        simpa using hx))] with s hs
      exact exchangeCoord_of_neg _ hs
    · simp
      constructor <;> ring

/-! ### The rectangles -/

/-- Outside the rectangles the loop is on a segment, with its velocity. -/
theorem exists_segTime_of_notMem {t : ℝ} (ht : CapPiece.loop t ∉ ⋃ i, apexInside i) :
    ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, CapPiece.loop (CapPiece.segTime true σ s) = CapPiece.loop t ∧
      CapPiece.loopVel (CapPiece.segTime true σ s) = CapPiece.loopVel t := by
  obtain ⟨σ, s, hs, e⟩ := (CapPiece.mem_apex_or_segTime t).resolve_left fun ⟨i, hi⟩ =>
    ht (mem_iUnion.2 ⟨i, mem_apexInside_iff.2 hi⟩)
  refine ⟨σ, s, hs, e, ?_⟩
  have e0 := congrArg (fun z : Plane => z 0) e
  have e1 := congrArg (fun z : Plane => z 1) e
  simp [CapPiece.loop] at e0 e1
  rw [e0] at e1
  simp [CapPiece.loopVel, e0, mul_left_cancel₀ two_ne_zero (add_left_cancel (add_right_cancel e1))]

/-- Outside the rectangles the loop rises or falls. -/
theorem loopVel_one_ne_zero {t : ℝ} (ht : CapPiece.loop t ∉ ⋃ i, apexInside i) :
    CapPiece.loopVel t 1 ≠ 0 := fun h => by
  obtain ⟨σ, s, hs, -, ev⟩ := exists_segTime_of_notMem ht
  have := CapPiece.segDir_mul_loopVel_pos σ hs
  rw [ev, h, mul_zero] at this
  exact lt_irrefl _ this

/-- The loop of a window outside its rectangles, place by place, rising. -/
theorem windowLoop_fst (b : Bool) (c o : ℝ) :
    (windowLoop b c o (⋃ i, apexInside i) A).1 =
      ⋃ t ∈ {t | CapPiece.loop t ∉ ⋃ i, apexInside i}, framedPoints A
        (windowPlace b c o (CapPiece.loop t)) (CapPiece.loopVel t 1 •
          deriv (fun t => windowPlace b c o (CapPiece.loop t)) t) (windowFraming b) := by
  simp only [windowLoop, Prod.fst_sup, sup_eq_union]
  rw [curveFigureOn_fst A _ _ _ one_ne_zero,
    curveFigureOn_fst A _ _ _ (by norm_num : (-1 : ℝ) ≠ 0)]
  refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro (hy | hy) <;> obtain ⟨t, ⟨ht, hv⟩, hy⟩ := mem_iUnion₂.1 hy <;>
      refine mem_iUnion₂.2 ⟨t, ht, ?_⟩
    · rw [← framedPoints_smul A _ _ _ hv one_pos, one_smul, one_smul] at hy
      exact hy
    · rw [← framedPoints_smul A _ _ _ (neg_pos.2 hv) one_pos, one_smul, smul_smul,
        mul_neg_one, neg_neg] at hy
      exact hy
  · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    rcases lt_or_gt_of_ne (loopVel_one_ne_zero ht) with hv | hv
    · refine Or.inr (mem_iUnion₂.2 ⟨t, ⟨ht, hv⟩, ?_⟩)
      rwa [← framedPoints_smul A _ _ _ (neg_pos.2 hv) one_pos, one_smul, smul_smul, mul_neg_one,
        neg_neg]
    · refine Or.inl (mem_iUnion₂.2 ⟨t, ⟨ht, hv⟩, ?_⟩)
      rwa [← framedPoints_smul A _ _ _ hv one_pos, one_smul, one_smul]

/-! ### The ring -/

/-- The places of the line to the side `b` in the tube of radius one. -/
def lineReach (l : ℝ) (b : Bool) : Set ℝ :=
  {x | |x| ≤ 1 ∧ side b * (l * (2 + side b * CapPiece.apexHeight (exitSite b))) ≤ side b * x}

/-- **The ribbons round the circle in the coordinates of the old tube.** -/
def ringCoords (l : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {y | ∃ t φ ρ a b, CapPiece.loop t ∉ ⋃ i, apexInside i ∧ 0 < ρ ∧
      ringPolar (φ, ρ) = CapPiece.loop t ∧
      HasDerivAt (fun s => ringPolar (φ + a * s, ρ + b * s))
        (CapPiece.loopVel t 1 • CapPiece.loopVel t) 0 ∧
      y ∈ framedPoints A (φ, l * ρ, 0) (a, l * b, 0) (0, 0, 1)} ∪
    ⋃ b, ⋃ x ∈ lineReach l b, framedPoints A (sideAngle b, x, 0) (0, side b, 0) (0, 0, 1)

variable {A} {l ρ : ℝ}

/-- The height at the bottom exit is below two, the line reaches past the core. -/
theorem mem_lineReach_false_of_le (hl : 0 < l) (hl' : l ≤ 1 / 32) {x : ℝ} (hx : |x| ≤ l) :
    x ∈ lineReach l false := by
  refine ⟨hx.trans (by linarith), ?_⟩
  have := le_abs_self x
  simp [side, exitSite, CapPiece.apexHeight]
  nlinarith

/-- The loop in the old tube lies between the radii `l` and one. -/
theorem abs_loopRadius (hl : 0 < l) (hl' : l ≤ 1 / 32) {t φ σ : ℝ} (hσ : 0 < σ)
    (e : ringPolar (φ, σ) = CapPiece.loop t) : l < |l * σ| ∧ |l * σ| ≤ 1 := by
  have h := CapPiece.one_lt_norm_loop_sub t
  rw [← e, norm_ringPolar_sub hσ.le] at h
  rw [abs_of_pos (mul_pos hl hσ)]
  constructor <;> nlinarith

omit [Category.{v} C] in
/-- The ribbons round the circle lie on the level, in the tube of radius one. -/
theorem ringCoords_place (hl : 0 < l) (hl' : l ≤ 1 / 32) {y} (hy : y ∈ ringCoords A l) :
    |y.1.2.1| ≤ 1 ∧ y.1.2.2 = 0 := by
  rcases hy with ⟨t, φ, σ, a, b, -, hσ, e, -, α, -, β, -, c, rfl⟩ | hy
  · exact ⟨(abs_loopRadius hl hl' hσ e).2, rfl⟩
  · obtain ⟨b, x, hx, α, -, β, -, c, rfl⟩ := by simpa only [mem_iUnion] using hy
    exact ⟨hx.1, rfl⟩

omit [Category.{v} C] in
/-- **Within `ρ` of the core is only the line at the angle `π`.** -/
theorem ringCoords_core (hl : 0 < l) (hl' : l ≤ 1 / 32) (hρ : ρ ∈ Ioc 0 l) :
    {y ∈ ringCoords A l | |y.1.2.1| ≤ ρ} = {z | ∃ x ∈ Icc (-ρ) ρ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
      ∃ c : ℝ, z = ((π, x, 0), (0, -a, 0), (0, c, b), A)} := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨⟨t, φ, σ, a, b, -, hσ, e, -, α, -, β, -, c, rfl⟩ | hy, hyρ⟩
    · exact absurd (hyρ.trans hρ.2) (not_le.2 (abs_loopRadius hl hl' hσ e).1)
    obtain ⟨b, x, ⟨-, hx⟩, α, hα, β, hβ, c, rfl⟩ := by simpa only [mem_iUnion] using hy
    obtain ⟨h1, h2⟩ := abs_le.1 (show |x| ≤ ρ from hyρ)
    cases b
    · exact ⟨x, ⟨h1, h2⟩, α, hα, β, hβ, -c, by simp [sideAngle, side]⟩
    · simp [side, exitSite, CapPiece.apexHeight] at hx
      nlinarith [hρ.2]
  · rintro ⟨x, hx, a, ha, b, hb, c, rfl⟩
    refine ⟨Or.inr ?_, abs_le.2 hx⟩
    simp only [mem_iUnion]
    exact ⟨false, x, mem_lineReach_false_of_le hl hl' ((abs_le.2 hx).trans hρ.2),
      a, ha, b, hb, -c, by simp [sideAngle, side]⟩

omit [Category.{v} C] in
/-- The exchange of the loop. -/
theorem map_loopCoord (hl : 0 < l) {t φ σ a b : ℝ} (hσ : 0 < σ)
    (e : ringPolar (φ, σ) = CapPiece.loop t)
    (hd : HasDerivAt (fun s => ringPolar (φ + a * s, σ + b * s))
      (CapPiece.loopVel t 1 • CapPiece.loopVel t) 0) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (exchangeCoord z.1,
        fderiv ℝ exchangeCoord z.1 z.2.1, fderiv ℝ exchangeCoord z.1 z.2.2.1, z.2.2.2)) ''
        framedPoints A (φ, l * σ, 0) (a, l * b, 0) (0, 0, 1) =
      framedPoints A (windowPlace false l 3 (CapPiece.loop t)) (CapPiece.loopVel t 1 •
        deriv (fun t => windowPlace false l 3 (CapPiece.loop t)) t) (windowFraming false) := by
  have hx : 0 < l * σ := mul_pos hl hσ
  rw [map_framedPoints, fderiv_exchangeCoord_up φ hx.ne', exchangeCoord_of_pos φ hx,
    (fderiv_exchangeCoord_level φ a (l * b)).1 hx,
    (hasDerivAt_windowPlace false l 3 (CapPiece.hasDerivAt_loop t)).deriv]
  have hw := (hasDerivAt_ringPolar_line φ σ a b).unique hd
  have h0 := congrArg (fun z : Plane => z 0) hw
  have h1 := congrArg (fun z : Plane => z 1) hw
  simp at h0 h1
  have eν : ((1 / (l * σ), 0, 0) : ℝ × ℝ × ℝ) = (1 / (l * σ)) • windowFraming false := by
    simp [windowFraming, side]
  have eD : ((0, l * b * cos φ - l * σ * sin φ * a, l * b * sin φ + l * σ * cos φ * a) :
      ℝ × ℝ × ℝ) = (1 : ℝ) • (CapPiece.loopVel t 1 • (0, -side false *
        (l * CapPiece.loopVel t 1), l * CapPiece.loopVel t 0) : ℝ × ℝ × ℝ) := by
    simp [side]
    constructor
    · linear_combination l * h1
    · linear_combination l * h0
  have eq : ((0, l * σ * cos φ, l * σ * sin φ) : ℝ × ℝ × ℝ) =
      windowPlace false l 3 (CapPiece.loop t) := by
    rw [← e]
    simp [windowPlace, ringPolar, capAngle, side]
    constructor <;> ring
  rw [eν, eD, eq, framedPoints_smul A _ _ _ one_pos (one_div_pos.2 hx)]

omit [Category.{v} C] in
/-- The exchange of a line. -/
theorem map_lineCoord (hl : 0 < l) (b : Bool) {x : ℝ} (hx : x ≠ 0) (hb : b = true → 0 < x) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (exchangeCoord z.1,
        fderiv ℝ exchangeCoord z.1 z.2.1, fderiv ℝ exchangeCoord z.1 z.2.2.1, z.2.2.2)) ''
        framedPoints A (sideAngle b, x, 0) (0, side b, 0) (0, 0, 1) =
      if x < 0 then framedPoints A (windowPlace true 1 0 !₂[0, -x])
        ((1 : ℝ) • deriv (fun t => windowPlace true 1 0 !₂[0, t]) (-x)) (windowFraming true)
      else framedPoints A (windowPlace false l 3 !₂[0, 3 + side b * (x / l)])
        ((1 : ℝ) • deriv (fun t => windowPlace false l 3 !₂[0, t]) (3 + side b * (x / l)))
        (windowFraming false) := by
  have hax : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (!₂[0, t] : Plane)) !₂[0, 1] t := fun t =>
    (((hasDerivAt_id' t).smul_const (!₂[0, 1] : Plane)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by ext i; fin_cases i <;> simp)).congr_deriv (one_smul _ _)
  rw [map_framedPoints, fderiv_exchangeCoord_up _ hx, one_smul, one_smul,
    (hasDerivAt_windowPlace true 1 0 (hax _)).deriv,
    (hasDerivAt_windowPlace false l 3 (hax _)).deriv]
  rcases hx.lt_or_gt with hneg | hpos
  · obtain rfl : b = false := Bool.eq_false_iff.2 fun h => (hb h).not_gt hneg
    have eν : ((1 / x, 0, 0) : ℝ × ℝ × ℝ) = (-(1 / x)) • windowFraming true := by
      simp [windowFraming, side]
    have hp : 0 < -(1 / x) := neg_pos.2 (one_div_neg.2 hneg)
    rw [if_pos hneg, exchangeCoord_of_neg _ hneg, (fderiv_exchangeCoord_level _ _ _).2 hneg, eν]
    refine Eq.trans ?_ (framedPoints_smul A _ _ _ one_pos hp)
    simp [windowPlace, sideAngle, capAngle, side]
  · have eν : ((1 / x, 0, 0) : ℝ × ℝ × ℝ) = (1 / x) • windowFraming false := by
      simp [windowFraming, side]
    rw [if_neg hpos.not_gt, exchangeCoord_of_pos _ hpos, (fderiv_exchangeCoord_level _ _ _).1 hpos,
      eν]
    refine Eq.trans ?_ (framedPoints_smul A _ _ _ (one_div_pos.2 hl) (one_div_pos.2 hpos))
    congr 1
    · cases b <;> simp [windowPlace, sideAngle, capAngle, side, mul_div_cancel₀ _ hl.ne']
    · cases b <;> simp [sideAngle, side, hl.ne']

/-- **Off the tube of radius `ρ` the exchange makes the picture of the ring.** -/
theorem map_ringCoords (hl : 0 < l) (hl' : l ≤ 1 / 32) (hρ : ρ ∈ Ioc 0 l) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (exchangeCoord z.1,
        fderiv ℝ exchangeCoord z.1 z.2.1, fderiv ℝ exchangeCoord z.1 z.2.2.1, z.2.2.2)) ''
        {y ∈ ringCoords A l | ρ < |y.1.2.1|} =
      {z ∈ (windowLoop false l 3 (⋃ i, apexInside i) A).1 ∪
          (windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) 3 ∪
            Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
          (windowLine true 1 0 (Ici 0) A).1 |
        (ρ < |z.1.2.1| ∨ z.1.2.2 ≠ 0) ∧ z.1.2.1 ^ 2 + z.1.2.2 ^ 2 ≤ 1} := by
  set E := fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C => (exchangeCoord z.1,
    fderiv ℝ exchangeCoord z.1 z.2.1, fderiv ℝ exchangeCoord z.1 z.2.2.1, z.2.2.2)
  rw [windowLoop_fst, windowLine, windowLine, curveFigureOn_fst A _ _ _ one_ne_zero,
    curveFigureOn_fst A _ _ _ one_ne_zero]
  -- the exchange keeps the distance from the core
  have hkey : ∀ {y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}, y.1.2.2 = 0 → y.1.2.1 ≠ 0 →
      (ρ < |(E y).1.2.1| ∨ (E y).1.2.2 ≠ 0 ∨ |y.1.2.1| ≤ ρ) ∧
      (E y).1.2.1 ^ 2 + (E y).1.2.2 ^ 2 = y.1.2.1 ^ 2 := by
    rintro ⟨⟨φ, x, z⟩, v⟩ (rfl : z = 0) (hx : x ≠ 0)
    show (ρ < |(exchangeCoord (φ, x, 0)).2.1| ∨ (exchangeCoord (φ, x, 0)).2.2 ≠ 0 ∨ |x| ≤ ρ) ∧
      (exchangeCoord (φ, x, 0)).2.1 ^ 2 + (exchangeCoord (φ, x, 0)).2.2 ^ 2 = x ^ 2
    have hcs := sin_sq_add_cos_sq φ
    have hcos : sin φ = 0 → |cos φ| = 1 := fun h => by
      rcases sin_eq_zero_iff_cos_eq.1 h with h | h <;> simp [h]
    rcases hx.lt_or_gt with h | h <;> [rw [exchangeCoord_of_neg φ h];
      rw [exchangeCoord_of_pos φ h]] <;>
      refine ⟨?_, by linear_combination x ^ 2 * hcs⟩ <;>
      (by_cases hs : sin φ = 0
       · rcases le_or_gt |x| ρ with hle | hgt
         · exact Or.inr (Or.inr hle)
         · exact Or.inl (by simpa [abs_mul, hcos hs] using hgt)
       · exact Or.inr (Or.inl (by simp [hs, hx])))
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨hy, hyρ⟩, rfl⟩
    obtain ⟨hy1, hy2⟩ := ringCoords_place hl hl' hy
    have hyne : y.1.2.1 ≠ 0 := fun h => by
      rw [h, abs_zero] at hyρ
      exact hρ.1.not_gt hyρ
    obtain ⟨hfar, hsq⟩ := hkey hy2 hyne
    refine ⟨?_, hfar.imp_right fun h => h.resolve_right hyρ.not_ge,
      hsq.trans_le ((sq_le_one_iff_abs_le_one _).2 hy1)⟩
    rcases hy with ⟨t, φ, σ, a, b, ht, hσ, e, hd, hy⟩ | hy
    · refine Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, ht, ?_⟩))
      rw [← map_loopCoord hl hσ e hd]
      exact mem_image_of_mem E hy
    simp only [mem_iUnion] at hy
    obtain ⟨b, x, hx, hy⟩ := hy
    have hxne : x ≠ 0 := by
      obtain ⟨α, -, β, -, c, rfl⟩ := hy
      exact hyne
    obtain ⟨hx1, hx2⟩ := hx
    have hbt : b = true → 0 < x := by
      rintro rfl
      simp [side, exitSite, CapPiece.apexHeight] at hx2
      nlinarith
    have hm := (map_lineCoord (A := A) hl b hxne hbt).subset (mem_image_of_mem E hy)
    rcases hxne.lt_or_gt with hneg | hpos
    · rw [if_pos hneg] at hm
      exact Or.inr (mem_iUnion₂.2 ⟨-x, mem_Ici.2 (neg_nonneg.2 hneg.le), hm⟩)
    rw [if_neg hpos.not_gt] at hm
    refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, ?_, hm⟩))
    cases b <;> simp [side, exitSite] at hx2 ⊢
    · refine Or.inl ⟨?_, (div_pos hpos hl).le⟩
      have : x / l ≤ 2 - CapPiece.apexHeight 0 := by rw [div_le_iff₀ hl]; linarith
      linarith
    · refine Or.inr ?_
      have : 2 + CapPiece.apexHeight 1 ≤ x / l := by rw [le_div_iff₀ hl]; linarith
      linarith
  · rintro ⟨hz, hfar, hball⟩
    -- it suffices to find an element over the point
    suffices h : ∃ y ∈ ringCoords A l, y.1.2.1 ≠ 0 ∧ E y = z by
      obtain ⟨y, hy, hyne, rfl⟩ := h
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      obtain ⟨hy1, hy2⟩ := ringCoords_place hl hl' hy
      obtain ⟨-, hsq⟩ := hkey hy2 hyne
      rcases hfar with h | h
      · exact h.trans_le (sq_le_sq.1 (by nlinarith [sq_nonneg (E y).1.2.2]))
      · rcases hy with ⟨t, φ, σ, a, b, -, hσ, e, -, α, -, β, -, c, rfl⟩ | hy'
        · exact hρ.2.trans_lt (abs_loopRadius hl hl' hσ e).1
        · obtain ⟨b, x, -, α, -, β, -, c, rfl⟩ := by simpa only [mem_iUnion] using hy'
          refine absurd ?_ h
          show (exchangeCoord (sideAngle b, x, 0)).2.2 = 0
          rcases lt_or_gt_of_ne (show x ≠ 0 from hyne) with hx | hx
          · rw [exchangeCoord_of_neg _ hx]; cases b <;> simp [sideAngle]
          · rw [exchangeCoord_of_pos _ hx]; cases b <;> simp [sideAngle]
    rcases hz with (hz | hz) | hz <;> obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
    · obtain ⟨φ, σ, a, b, hσ, e, hd⟩ := exists_ringPolar_line
        (fun h : CapPiece.loop t = !₂[0, 3] => by
          have := (CapPiece.one_lt_norm_loop_sub t).1
          rw [h, sub_self, norm_zero] at this
          linarith)
        (CapPiece.loopVel t 1 • CapPiece.loopVel t)
      obtain ⟨y, hy, rfl⟩ := (map_loopCoord hl hσ e hd).symm.subset hz
      refine ⟨y, Or.inl ⟨t, φ, σ, a, b, ht, hσ, e, hd, hy⟩, ?_, rfl⟩
      obtain ⟨α, -, β, -, c, rfl⟩ := hy
      exact (mul_pos hl hσ).ne'
    · -- on the vertical of the ring
      obtain ⟨α, hα, β, hβ, c, hz'⟩ := id hz
      rw [hz'] at hball hfar
      simp [windowPlace, side, abs_mul, abs_of_pos hl] at hball hfar
      have hne : t - 3 ≠ 0 := fun h0 => by
        rw [h0] at hfar
        simp at hfar
        linarith [hρ.1]
      set b : Bool := decide (3 < t)
      set x := l * |t - 3| with hxdef
      have hxpos : 0 < x := mul_pos hl (abs_pos.2 hne)
      have hside : side b * |t - 3| = t - 3 := by
        by_cases h3 : 3 < t
        · simp [b, h3, side, abs_of_pos (sub_pos.2 h3)]
        · simp [b, h3, side, abs_of_nonpos (sub_nonpos.2 (not_lt.1 h3))]
      have hreach : x ∈ lineReach l b := by
        refine ⟨?_, ?_⟩
        · rw [abs_of_pos hxpos]
          exact hball
        rcases ht with ⟨h1, h2⟩ | h1
        · have hb : b = false := decide_eq_false (not_lt.2 h2)
          simp [hb, side, exitSite, hxdef, abs_of_nonpos (sub_nonpos.2 h2)]
          nlinarith
        · have h3 : 3 < t := by
            have := (CapPiece.apex_pos 1).2.1
            linarith [mem_Ici.1 h1]
          have hb : b = true := decide_eq_true h3
          simp [hb, side, exitSite, hxdef, abs_of_pos (sub_pos.2 h3)]
          nlinarith [mem_Ici.1 h1]
      have ht' : 3 + side b * (x / l) = t := by
        rw [hxdef, mul_div_cancel_left₀ _ hl.ne', hside]
        ring
      have hm := map_lineCoord (A := A) hl b hxpos.ne' fun _ => hxpos
      rw [if_neg hxpos.not_gt, ht'] at hm
      obtain ⟨y, hy, rfl⟩ := hm.symm.subset hz
      refine ⟨y, Or.inr (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨x, hreach, hy⟩⟩), ?_, rfl⟩
      obtain ⟨α, -, β, -, c, rfl⟩ := hy
      exact hxpos.ne'
    · -- below the core
      obtain ⟨α, hα, β, hβ, c, hz'⟩ := id hz
      rw [hz'] at hball hfar
      simp [windowPlace, side] at hball hfar
      have htpos : 0 < t := by
        rcases (mem_Ici.1 ht).eq_or_lt with h0 | h0
        · rw [← h0] at hfar
          simp at hfar
          linarith [hρ.1]
        · exact h0
      have hreach : -t ∈ lineReach l false := by
        refine ⟨by rw [abs_neg]; exact hball, ?_⟩
        simp [side, exitSite, CapPiece.apexHeight]
        nlinarith
      have hm := map_lineCoord (A := A) hl false (x := -t) (by linarith) (by simp)
      rw [if_pos (by linarith), neg_neg] at hm
      obtain ⟨y, hy, rfl⟩ := hm.symm.subset hz
      refine ⟨y, Or.inr (mem_iUnion.2 ⟨false, mem_iUnion₂.2 ⟨-t, hreach, hy⟩⟩), ?_, rfl⟩
      obtain ⟨α, -, β, -, c, rfl⟩ := hy
      exact (neg_neg_of_pos htpos).ne

end DefectTQFT.FRS

end
