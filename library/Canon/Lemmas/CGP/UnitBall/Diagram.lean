/-
The drawing of the ribbon of the unit ball: one arc in the cube with both ends on the top face.
-/
import Canon.Lemmas.CGP.UnitBall.Tube
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledTensor
import Canon.RibbonGraph.Meridian
import Canon.RibbonGraph.Monoidal

/-!
# The arc of the unit ball, drawn in the cube

The ribbon of the unit ball is drawn in the cube as the core of the tube `CGP.UnitBall.cubeTube`:
an arc which leaves the top face at the point `(1/4, 1/2)`, goes down, across and up, and
comes back to the top face at the point `(3/4, 1/2)`.  It is coloured by `V_0`, framed by the
vector `(0, -1, 0)` and directed from its first end to its second end.

## Main definitions

* `CGP.UnitBall.topBoundary r`: the two points of the top face.
* `CGP.UnitBall.arc`: the arc.
* `CGP.UnitBall.diagram r`: the ribbon diagram of the arc.
-/

open scoped ContDiff Topology
open RibbonGraphB QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP.UnitBall

/-- The arc of the unit ball in the cube: the core of the tube, run from its end over
`(1/4, 1/2)` to its end over `(3/4, 1/2)`. -/
def arc (s : ℝ) : ℝ × ℝ × ℝ :=
  cubeTube (1 - 2 * s, 0, 0)

/-- The coordinates of the arc. -/
theorem arc_apply (s : ℝ) :
    arc s = (1 / 2 - 1 / 4 * bendSide (1 - 2 * s), 1 / 2,
      1 / 2 + (1 - 2 * s) ^ 2 / 2 - 1 / 4 * bendCap (1 - 2 * s)) := by
  simp [arc, cubeTube]

/-- The arc starts at the point `(1 / 4, 1 / 2, 1)` of the top face. -/
theorem arc_zero : arc 0 = (1 / 4, 1 / 2, 1) := by
  rw [arc_apply, bendSide_of_ge (by norm_num), bendCap_of_le_abs (by norm_num)]
  norm_num

/-- The arc ends at the point `(3 / 4, 1 / 2, 1)` of the top face. -/
theorem arc_one : arc 1 = (3 / 4, 1 / 2, 1) := by
  rw [arc_apply, bendSide_of_le (by norm_num), bendCap_of_le_abs (by norm_num)]
  norm_num

/-- Near its first end the arc is the vertical segment under `(1/4, 1/2, 1)`. -/
theorem arc_of_le {s : ℝ} (hs : s ≤ 1 / 4) :
    arc s = (1 / 4, 1 / 2, 1 / 2 + (1 - 2 * s) ^ 2 / 2) := by
  rw [arc_apply, bendSide_of_ge (by linarith), bendCap_of_le_abs (by
    rw [le_abs]; left; linarith)]
  norm_num

/-- Near its second end the arc is the vertical segment under `(3/4, 1/2, 1)`. -/
theorem arc_of_ge {s : ℝ} (hs : 3 / 4 ≤ s) :
    arc s = (3 / 4, 1 / 2, 1 / 2 + (1 - 2 * s) ^ 2 / 2) := by
  rw [arc_apply, bendSide_of_le (by linarith), bendCap_of_le_abs (by
    rw [le_abs]; right; linarith)]
  norm_num

/-- The arc is smooth. -/
theorem contDiff_arc : ContDiff ℝ ∞ arc :=
  contDiff_cubeTube.comp
    (((contDiff_const.sub (contDiff_const.mul contDiff_id)).prodMk contDiff_const))

/-- The axis of the tube lies in its domain. -/
theorem axis_mem_tubeDomain {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
  refine ⟨?_, by norm_num⟩
  change |1 - 2 * s| < 1
  rw [abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- Between its ends, the arc lies in the open cube. -/
theorem arc_mem_openCube {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : arc s ∈ openCube :=
  cubeTube_mem_openCube (axis_mem_tubeDomain hs)

/-- Between its ends, the arc lies in the tube. -/
theorem arc_mem_tubeNhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : arc s ∈ tubeNhd :=
  ⟨_, axis_mem_tubeDomain hs, rfl⟩

/-- The velocity of the arc. -/
theorem deriv_arc (s : ℝ) :
    deriv arc s = (-2 : ℝ) • fderiv ℝ cubeTube (1 - 2 * s, 0, 0) (1, 0, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) ((-2 : ℝ), 0, 0) s := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
  have h2 := ((contDiff_cubeTube.differentiable (by simp)
    ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have h3 : (((-2 : ℝ), 0, 0) : ℝ × ℝ × ℝ) = (-2 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by
    simp
  rw [h3, map_smul] at h2
  exact h2

/-- The derivative of the height of the arc near its ends. -/
theorem hasDerivAt_arcHeight (s : ℝ) :
    HasDerivAt (fun s : ℝ => 1 / 2 + (1 - 2 * s) ^ 2 / 2) (-2 * (1 - 2 * s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
  refine (((h1.pow 2).div_const 2).const_add (1 / 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The velocity of the arc at its ends. -/
theorem deriv_arc_of_le {s : ℝ} (hs : s < 1 / 4) : deriv arc s = (0, 0, -2 * (1 - 2 * s)) := by
  have h1 : arc =ᶠ[𝓝 s] fun s => ((1 / 4 : ℝ), (1 / 2 : ℝ), 1 / 2 + (1 - 2 * s) ^ 2 / 2) := by
    filter_upwards [Iio_mem_nhds hs] with x hx
    exact arc_of_le (le_of_lt hx)
  rw [h1.deriv_eq]
  exact ((hasDerivAt_const s (1 / 4 : ℝ)).prodMk
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hasDerivAt_arcHeight s))).deriv

/-- Near its end, the arc is vertical. -/
theorem deriv_arc_of_ge {s : ℝ} (hs : 3 / 4 < s) : deriv arc s = (0, 0, -2 * (1 - 2 * s)) := by
  have h1 : arc =ᶠ[𝓝 s] fun s => ((3 / 4 : ℝ), (1 / 2 : ℝ), 1 / 2 + (1 - 2 * s) ^ 2 / 2) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact arc_of_ge (le_of_lt hx)
  rw [h1.deriv_eq]
  exact ((hasDerivAt_const s (3 / 4 : ℝ)).prodMk
    ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (hasDerivAt_arcHeight s))).deriv

/-- The velocity of the arc has no second coordinate, and does not vanish. -/
theorem deriv_arc_spec (s : ℝ) :
    (deriv arc s).2.1 = 0 ∧ ((deriv arc s).1 ≠ 0 ∨ (deriv arc s).2.2 ≠ 0) := by
  rcases lt_or_ge s (1 / 4) with h0 | h0
  · rw [deriv_arc_of_le h0]
    exact ⟨rfl, Or.inr (by simp only [ne_eq, mul_eq_zero, not_or]; constructor <;> linarith)⟩
  rcases lt_or_ge (3 / 4) s with h1 | h1
  · rw [deriv_arc_of_ge h1]
    exact ⟨rfl, Or.inr (by simp only [ne_eq, mul_eq_zero, not_or]; constructor <;> linarith)⟩
  have hp := axis_mem_tubeDomain (s := s) ⟨by linarith, by linarith⟩
  have hdet := det3_fderiv_cubeTube_pos hp
  rw [fderiv_cubeTube_two, fderiv_cubeTube_three, fderiv_cubeTube_one] at hdet
  rw [deriv_arc, fderiv_cubeTube_one]
  refine ⟨by simp, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : -(1 / 4 + (0 : ℝ)) * deriv bendSide (1 - 2 * s) = 0 := by
    have : (-2 : ℝ) * (-(1 / 4 + (0 : ℝ)) * deriv bendSide (1 - 2 * s)) = 0 := h1
    linarith
  have h2' : (1 - 2 * s) - (1 / 4 + (0 : ℝ)) * deriv bendCap (1 - 2 * s) = 0 := by
    have : (-2 : ℝ) * ((1 - 2 * s) - (1 / 4 + (0 : ℝ)) * deriv bendCap (1 - 2 * s)) = 0 := h2
    linarith
  simp only [det3] at hdet
  rw [h1', h2'] at hdet
  simp at hdet

/-- The framing vector `(0, -1, 0)` is nowhere tangent to the arc. -/
theorem linearIndependent_deriv_arc (s : ℝ) :
    LinearIndependent ℝ ![deriv arc s, ((0, -1, 0) : ℝ × ℝ × ℝ)] := by
  obtain ⟨h1, h2⟩ := deriv_arc_spec s
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have e1 : a * (deriv arc s).1 = 0 := by simpa using congrArg Prod.fst hab
  have e2 : a * (deriv arc s).2.1 + b * -1 = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  have e3 : a * (deriv arc s).2.2 = 0 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  have ha : a = 0 := by
    rcases h2 with h2 | h2
    · exact (mul_eq_zero.1 e1).resolve_right h2
    · exact (mul_eq_zero.1 e3).resolve_right h2
  refine ⟨ha, ?_⟩
  rw [ha, zero_mul, zero_add] at e2
  linarith

/-- The arc does not meet itself. -/
theorem arc_injOn : InjOn arc (Icc 0 1) := by
  have hint : ∀ s ∈ Ioo (0 : ℝ) 1, (arc s).2.2 < 1 := fun s hs => (arc_mem_openCube hs).2.2
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ s' → arc s = arc s' → s = s' := by
    intro s hs s' hs' hle h
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      rcases eq_or_lt_of_le hs'.2 with h1 | h1
      · subst h1
        rw [arc_zero, arc_one] at h
        have := congrArg Prod.fst h
        norm_num at this
      · rcases eq_or_lt_of_le hs'.1 with h2 | h2
        · exact h2
        · have := hint s' ⟨h2, h1⟩
          rw [← h, arc_zero] at this
          exact (lt_irrefl _ this).elim
    · rcases eq_or_lt_of_le hs'.2 with h1 | h1
      · subst h1
        rcases eq_or_lt_of_le hs.2 with h2 | h2
        · exact h2
        · have := hint s ⟨h0, h2⟩
          rw [h, arc_one] at this
          exact (lt_irrefl _ this).elim
      · have h2 := injOn_cubeTube (axis_mem_tubeDomain ⟨h0, lt_of_le_of_lt hle h1⟩)
          (axis_mem_tubeDomain ⟨lt_of_lt_of_le h0 hle, h1⟩) h
        have h3 := congrArg Prod.fst h2
        simp only at h3
        linarith
  intro s hs s' hs' h
  rcases le_total s s' with hle | hle
  · exact key s hs s' hs' hle h
  · exact (key s' hs' s hs hle h.symm).symm

variable (r : ℕ) [NeZero r]

/-- The two points of the top face where the arc of the unit ball ends: `(1/4, 1/2)`, directed
downwards, and `(3/4, 1/2)`, directed upwards, both coloured by `V_0` and framed by the vector
`(0, -1)`. -/
def topBoundary : Boundary (WeightModuleB r) where
  pts := {((1 / 4, 1 / 2), (0, -1), typicalModule r 0, false),
    ((3 / 4, 1 / 2), (0, -1), typicalModule r 0, true)}
  finite := toFinite _
  mem_openSquare := by
    rintro a (rfl | rfl) <;> simp only [openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro a (rfl | rfl) <;> simp
  position_injective := by
    rintro a (rfl | rfl) b (rfl | rfl) h
    · rfl
    · simp only [Prod.mk.injEq] at h
      norm_num at h
    · simp only [Prod.mk.injEq] at h
      norm_num at h
    · rfl

/-- The ribbon diagram of the arc of the unit ball: one ribbon coloured by `V_0`, framed by the
vector `(0, -1, 0)`, directed from its end over `(1/4, 1/2)` to its end over `(3/4, 1/2)`. -/
def diagram : Diagram (Boundary.empty : Boundary (WeightModuleB r)) (topBoundary r) where
  graph := strandGraph true
  colouring := ⟨fun _ => typicalModule r 0, fun c => c.elim0⟩
  strand := fun _ => arc
  framing := fun _ _ => (0, -1, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · simp [Boundary.empty] at ha
    · rcases ha with rfl | rfl
      · exact ⟨((0 : Fin 1), false), strandGraph_isFree true _, arc_zero⟩
      · exact ⟨((0 : Fin 1), true), strandGraph_isFree true _, arc_one⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => contDiff_arc
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := by
    intro _ s _
    exact linearIndependent_deriv_arc s
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro ρ ρ' s s' hs hs' h
    exact ⟨Subsingleton.elim (α := Fin 1) ρ ρ', Or.inl (arc_injOn hs hs' h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro ρ s hs h
    have h0 : s ≠ 0 := h false (strandGraph_isFree true _)
    have h1 : s ≠ 1 := h true (strandGraph_isFree true _)
    exact arc_mem_openCube ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨ρ, e⟩ -
    cases e
    · refine ⟨true, ((1 / 4, 1 / 2), (0, -1), typicalModule r 0, false), Or.inl rfl, rfl, rfl,
        arc_zero, rfl, ?_⟩
      have h1 : Iio (1 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [h1] with s hs
      rw [arc_of_le (le_of_lt hs)]
      exact ⟨rfl, rfl, rfl⟩
    · refine ⟨true, ((3 / 4, 1 / 2), (0, -1), typicalModule r 0, true), Or.inr rfl, rfl, rfl,
        arc_one, rfl, ?_⟩
      have h1 : Ioi (3 / 4 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
      filter_upwards [h1] with s hs
      rw [arc_of_ge (le_of_lt hs)]
      exact ⟨rfl, rfl, rfl⟩

variable {r}

/-! ### The arc in the tube, and its image under the chart of the tube -/

/-- The part of the arc in the open cube lies in the tube. -/
theorem support_diagram_subset :
    (diagram r).support ∩ openCube ⊆ tubeNhd := by
  rintro p ⟨hp, hcube⟩
  rcases hp with hp | hp
  · obtain ⟨ρ, hρ⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hρ
    change arc s ∈ openCube at hcube
    have hlt : (arc s).2.2 < 1 := hcube.2.2
    have h0 : s ≠ 0 := by
      rintro rfl
      rw [arc_zero] at hlt
      exact lt_irrefl _ hlt
    have h1 : s ≠ 1 := by
      rintro rfl
      rw [arc_one] at hlt
      exact lt_irrefl _ hlt
    exact arc_mem_tubeNhd ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  · obtain ⟨c, -⟩ := mem_iUnion.1 hp
    exact c.elim0

/-- The part of the drawing in the open cube is the arc without its two ends. -/
theorem support_diagram_inter_openCube :
    (diagram r).support ∩ openCube = arc '' Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    rcases hp with hp | hp
    · obtain ⟨-, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
      change arc s ∈ openCube at hc
      have h0 : s ≠ 0 := by
        rintro rfl
        rw [arc_zero] at hc
        exact lt_irrefl _ hc.2.2
      have h1 : s ≠ 1 := by
        rintro rfl
        rw [arc_one] at hc
        exact lt_irrefl _ hc.2.2
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩, rfl⟩
    · obtain ⟨-, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), s, ⟨hs.1.le, hs.2.le⟩, rfl⟩), arc_mem_openCube hs⟩

/-- The points of the flat disc of radius `1/16` across the arc are points of the tube. -/
theorem meridianDisc_eq_cubeTube (a b : ℝ) :
    ((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) + a • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ) = cubeTube (3 / 4, -b / 16, -a / 16) := by
  rw [cubeTube, bendSide_of_ge (by norm_num), bendCap_of_le_abs (by norm_num [abs_of_pos])]
  ext <;> simp <;> ring

/-- The parameters of the points of the flat disc across the arc lie in the domain of the tube. -/
theorem meridianDisc_mem_tubeDomain {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ((3 / 4, -b / 16, -a / 16) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
  refine ⟨by norm_num [abs_of_pos], ?_⟩
  show (-b / 16) ^ 2 + (-a / 16) ^ 2 < (1 / 8) ^ 2
  nlinarith

/-- The flat disc across the arc lies in the tube. -/
theorem meridianDisc_mem_tubeNhd {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) + a • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ) ∈ tubeNhd := by
  rw [meridianDisc_eq_cubeTube]
  exact ⟨_, meridianDisc_mem_tubeDomain h, rfl⟩

/-- The chart of the tube carries the flat disc across the arc to a radial disc of the ball. -/
theorem tubeChart_meridianDisc {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    tubeChart (((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) + a • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ)) =
      (3 / 4 : ℝ) • (Real.sqrt (1 - (-b / 16) ^ 2 - (-a / 16) ^ 2), -b / 16, -a / 16) := by
  rw [meridianDisc_eq_cubeTube, tubeChart_cubeTube (meridianDisc_mem_tubeDomain h),
    ballTube_of_ge (by norm_num)]

/-- The flat disc across the arc at the height `25/32` is a meridian disc of the ribbon. -/
theorem isMeridianDisc_diagram :
    (diagram r).IsMeridianDisc (0 : Fin 1) (1 / 4, 1 / 2, 25 / 32) (1 / 16, 0, 0)
      (0, -1 / 16, 0) := by
  refine ⟨1 / 8, by norm_num, ?_, ?_, ?_⟩
  · show ((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) = arc (1 / 8)
    rw [arc_of_le (by norm_num)]
    norm_num
  · intro x y hxy hmem
    rw [meridianDisc_eq_cubeTube] at hmem
    have hdom := meridianDisc_mem_tubeDomain hxy
    rcases hmem with hmem | hmem
    · obtain ⟨_, ⟨ρ, rfl⟩, s, hs, hs'⟩ := hmem
      change arc s = _ at hs'
      have hlt : (cubeTube (3 / 4, -y / 16, -x / 16)).2.2 < 1 :=
        (cubeTube_mem_openCube hdom).2.2
      have h0 : s ≠ 0 := by
        rintro rfl
        rw [← hs', arc_zero] at hlt
        exact lt_irrefl _ hlt
      have h1 : s ≠ 1 := by
        rintro rfl
        rw [← hs', arc_one] at hlt
        exact lt_irrefl _ hlt
      have hs0 : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
      have h2 := injOn_cubeTube (axis_mem_tubeDomain hs0) hdom hs'
      have h3 : (0 : ℝ) = -y / 16 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h2
      have h4 : (0 : ℝ) = -x / 16 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h2
      constructor <;> linarith
    · obtain ⟨_, ⟨c, rfl⟩, _⟩ := hmem
      exact c.elim0
  · show 0 < det3 (1 / 16, 0, 0) (0, -1 / 16, 0) (outward true • deriv arc (1 / 8))
    rw [deriv_arc_of_le (by norm_num)]
    norm_num [det3, outward]

/-- The chart of the tube carries the arc onto the diameter of the ball. -/
theorem tubeChart_arc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    tubeChart (arc s) = (1 - 2 * s, 0, 0) := by
  rw [arc, tubeChart_cubeTube (axis_mem_tubeDomain hs), ballTube_axis]

/-- The chart of the tube carries the velocity of the arc to the vector `(-2, 0, 0)`. -/
theorem fderiv_tubeChart_deriv_arc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ tubeChart (arc s) (deriv arc s) = (-2, 0, 0) := by
  rw [deriv_arc, map_smul, arc, fderiv_tubeChart_comp (axis_mem_tubeDomain hs),
    fderiv_ballTube_axis_one]
  simp

/-- The chart of the tube carries the framing vector of the arc to a multiple of itself. -/
theorem fderiv_tubeChart_framing {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ tubeChart (arc s) (0, -1, 0) =
      ballScale (1 - 2 * s) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have h1 : ((0, -1, 0) : ℝ × ℝ × ℝ) =
      (-1 : ℝ) • fderiv ℝ cubeTube (1 - 2 * s, 0, 0) (0, 1, 0) := by
    rw [fderiv_cubeTube_two]
    simp
  rw [h1, map_smul, arc, fderiv_tubeChart_comp (axis_mem_tubeDomain hs),
    fderiv_ballTube_axis_two, ← h1]
  simp

/-- The velocity of the diameter of the ball, run from `(1, 0, 0)` to `(-1, 0, 0)`. -/
theorem deriv_diameter (s : ℝ) :
    deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s = (-2, 0, 0) := by
  have h1 : HasDerivAt (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) ((-2 : ℝ), 0, 0) s := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
  exact h1.deriv

variable (r) in
/-- The points in the open cube of the figure of the arc form the ribbon along the open arc. -/
theorem strandFigure_diagram_inter_openCube :
    {z ∈ (diagram r).figure.1 | z.1 ∈ openCube} =
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (arc s, a • deriv arc s, b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv arc s,
          typicalModule r 0)} := by
  have ho : ∀ a : ℝ, a * outward true = a := fun a => by simp [outward]
  ext z
  constructor
  · rintro ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hz⟩
    have hz' : arc s ∈ openCube := hz
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
      · rintro rfl
        rw [arc_zero] at hz'
        exact lt_irrefl _ hz'.2.2
      · rintro rfl
        rw [arc_one] at hz'
        exact lt_irrefl _ hz'.2.2
    refine ⟨s, hs', a, ha, b, hb, c, ?_⟩
    change (arc s, (a * outward true) • deriv arc s, _, _) = _
    rw [ho]
    rfl
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨⟨(0 : Fin 1), s, ⟨hs.1.le, hs.2.le⟩, a, ha, b, hb, c, ?_⟩, arc_mem_openCube hs⟩
    change _ = (arc s, (a * outward true) • deriv arc s, _, _)
    rw [ho]
    rfl

variable (r) in
/-- The drawing of the arc has no coupon. -/
theorem couponFigure_diagram : (diagram r).figure.2 = ∅ := by
  ext w
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨c, -⟩
  exact c.elim0

end CGP.UnitBall
