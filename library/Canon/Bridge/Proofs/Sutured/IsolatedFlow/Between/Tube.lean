/-
The tube about a sheet swept by a field that turns its angle at unit speed.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Other.Proofs.Lemmas.Manifold.FlowSpeed
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tubes about a sheet

A field that turns the angle of a map to the circle at unit speed next to the sheet where the map
is one, and keeps the height next to the edge, sweeps out a tube: the orbit of a point of the sheet
for a time `t` below the width lies in the side, on the edge exactly if the point does, at angle
`t`, and every point of the side with small angle is reached so from one point of the sheet.  A
function with rate zero along the field is the same at both ends of such an orbit.  A field on the
sheet is spread over the tube by the flow: its curves move along the sheet.

## Main definitions

* `Canon.Sutured.SheetTube`, `SheetTube.foot`, `SheetTube.spread`

## Main results

* `Canon.Sutured.exists_sheetTube`
* `Canon.Sutured.SheetTube.arg_flow`, `SheetTube.foot_flow`, `SheetTube.foot_spec`
* `Canon.Sutured.SheetTube.rateAlong_spread`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A tube about the sheet `φ = 1` of the side `0 ≤ h`. -/
structure SheetTube (h : N → ℝ) (φ : N → ℂ) where
  /-- The field across the sheet. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- Its flow. -/
  flow : ℝ → N → N
  /-- Where the angle turns at unit speed. -/
  domain : Set N
  /-- The greatest time of the tube. -/
  width : ℝ
  /-- The greatest height at which the field keeps the height. -/
  depth : ℝ
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, field x⟩ : TangentBundle (𝓡 3) N)
  isFlow : IsFlowOf flow field
  isOpen_domain : IsOpen domain
  width_pos : 0 < width
  width_lt_one : width < 1
  depth_pos : 0 < depth
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  contMDiff_map : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ
  norm_eq_one : ∀ x, 0 ≤ h x → ‖φ x‖ = 1
  mem_slitPlane : ∀ x ∈ domain, φ x ∈ Complex.slitPlane
  rate_angle : ∀ x ∈ domain, rateAlong field (fun y => (φ y).arg) x = 1
  rate_height : ∀ x ∈ domain, |h x| < depth → rateAlong field h x = 0
  segment : ∀ x, 0 ≤ h x → φ x = 1 → ∀ t, |t| ≤ width → flow t x ∈ domain ∧ 0 ≤ h (flow t x) ∧
    (h (flow t x) < depth → h (flow t x) = h x)
  cover : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ width →
    y ∈ domain ∧ 0 ≤ h (flow (-(φ y).arg) y) ∧ φ (flow (-(φ y).arg) y) = 1

omit [IsManifold (𝓡 3) ∞ N] in
/-- The angle of a smooth map to the plane is smooth off the negative axis. -/
theorem contMDiffOn_arg_comp {φ : N → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).arg) (φ ⁻¹' Complex.slitPlane) :=
  fun y hy => by
    have h : ContDiffAt ℝ ∞ (fun z : ℂ => z.arg) (φ y) := by
      simp_rw [← Complex.log_im]
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log hy).restrict_scalars ℝ)
    exact (h.contMDiffAt.comp y (hφ y)).contMDiffWithinAt

/-- A function with constant rate along a field on an open set changes linearly along the orbit of
a point over an interval on which the orbit stays in the set. -/
theorem apply_flow_eq_add_mul [T2Space N] {X : N → EuclideanSpace ℝ (Fin 3)} {Φ : ℝ → N → N}
    (hΦ : IsFlowOf Φ X) {u : N → ℝ} {W : Set N} (hW : IsOpen W)
    (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u W) {c : ℝ} (hc : ∀ y ∈ W, rateAlong X u y = c)
    {x : N} {t : ℝ} (hmem : ∀ r ∈ uIcc 0 t, Φ r x ∈ W) : u (Φ t x) = u x + t * c := by
  have hder : ∀ r ∈ uIcc 0 t,
      HasDerivWithinAt (fun r => u (Φ r x) - r * c) 0 (uIcc 0 t) r := fun r hr => by
    have h := (hasDerivAt_map_curve (hΦ.isIntegralCurve x)
      ((hu.contMDiffAt (hW.mem_nhds (hmem r hr))).mdifferentiableAt (by simp))
      (v := c) (hc _ (hmem r hr))).fun_sub ((hasDerivAt_id' r).mul_const c)
    simpa using h.hasDerivWithinAt
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
    (fun r _ => by simp) left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, hΦ.map_zero] at h
  linarith

/-- Near a point whose orbit over an interval lies in an open set the orbits do so too. -/
theorem eventually_orbit_mem {X : N → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → N → N} (hΦ : IsFlowOf Φ X) {W : Set N} (hW : IsOpen W) {x : N} {S : Set ℝ}
    (hS : IsCompact S) (hmem : ∀ r ∈ S, Φ r x ∈ W) : ∀ᶠ y in 𝓝 x, ∀ r ∈ S, Φ r y ∈ W :=
  hS.eventually_forall_of_forall_eventually fun r hr =>
    ((hΦ.continuous.comp continuous_swap).tendsto (x, r)).eventually (hW.mem_nhds (hmem r hr))

/-- Orbits of short time from a compact set stay in an open set around it. -/
theorem exists_pos_orbit_mem {X : N → EuclideanSpace ℝ (Fin 3)}
    {Φ : ℝ → N → N} (hΦ : IsFlowOf Φ X) {K : Set N} (hK : IsCompact K) {W : Set (N × N)}
    (hW : IsOpen W) (hKW : ∀ x ∈ K, (x, x) ∈ W) :
    ∃ δ > (0 : ℝ), ∀ x ∈ K, ∀ t, |t| ≤ δ → (x, Φ t x) ∈ W := by
  have hc : Continuous fun p : ℝ × N => (p.2, Φ p.1 p.2) := continuous_snd.prodMk hΦ.continuous
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t x => (x, Φ t x) ∈ W)
    fun x hx => (hc.tendsto (0, x)).eventually
      (hW.mem_nhds (show (x, Φ 0 x) ∈ W by rw [hΦ.map_zero]; exact hKW x hx))
  obtain ⟨δ, hδ, hδW⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨δ / 2, half_pos hδ, fun x hx t ht =>
    hδW (by rw [Real.dist_eq, sub_zero]; linarith) x hx⟩

/-- **Tubes exist.**  A field that turns the angle at unit speed next to a sheet in a compact side
and keeps the height next to its rim sweeps out a tube. -/
theorem exists_sheetTube [T2Space N] [CompactSpace N] {h : N → ℝ} {φ : N → ℂ}
    {v : N → EuclideanSpace ℝ (Fin 3)} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hn : ∀ x, 0 ≤ h x → ‖φ x‖ = 1)
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) N))
    (hsheet : ∀ᶠ x in 𝓝ˢ {x | 0 ≤ h x ∧ φ x = 1}, φ x ∈ Complex.slitPlane ∧
      rateAlong v (fun y => (φ y).arg) x = 1)
    (hrim : ∀ᶠ x in 𝓝ˢ {x | h x = 0 ∧ φ x = 1}, rateAlong v h x = 0) :
    ∃ T : SheetTube h φ, T.field = v := by
  obtain ⟨Φ, hΦ⟩ := exists_isFlowOf hv
  obtain ⟨A, hA, hSA, hA1⟩ := eventually_nhdsSet_iff_exists.1 hsheet
  obtain ⟨R, hR, hRR, hR1⟩ := eventually_nhdsSet_iff_exists.1 hrim
  set S := {x | 0 ≤ h x ∧ φ x = 1} with hSdef
  have hhc := hh.continuous
  have hφc := hφ.continuous
  have hS : IsCompact S :=
    ((isClosed_le continuous_const hhc).inter (isClosed_eq hφc continuous_const)).isCompact
  -- a height below which the sheet is where the height is kept
  obtain ⟨d, hd, hdR⟩ : ∃ d > 0, ∀ x ∈ S, |h x| ≤ d → x ∈ R := by
    have hK : IsCompact (S \ R) := hS.diff hR
    rcases (S \ R).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun hxR => he.le ⟨hx, hxR⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hhc.continuousOn
    have h0 : 0 < h x₀ := hx₀.1.1.lt_of_ne fun e => hx₀.2 (hRR ⟨e.symm, hx₀.1.2⟩)
    refine ⟨h x₀ / 2, half_pos h0, fun x hx hle => by_contra fun hxR => ?_⟩
    have : h x₀ ≤ h x := hmin ⟨hx, hxR⟩
    linarith [le_abs_self (h x)]
  set D := A ∩ (R ∪ {y | d / 2 < |h y|})
  have hD : IsOpen D := hA.inter (hR.union (isOpen_lt continuous_const hhc.abs))
  have hSD : ∀ x ∈ S, x ∈ D := fun x hx => ⟨hSA hx,
    (le_or_gt |h x| d).imp (hdR x hx) fun h' => show d / 2 < |h x| by linarith⟩
  have hDrate : ∀ y ∈ D, |h y| < d / 2 → rateAlong v h y = 0 := fun y hy hlt =>
    hR1 y (hy.2.resolve_right (not_lt.2 hlt.le))
  -- the time of the tube
  obtain ⟨w, hw, hwW⟩ := exists_pos_orbit_mem hΦ hS
    (W := {p : N × N | p.2 ∈ D ∧ |h p.2 - h p.1| < d / 16})
    ((hD.preimage continuous_snd).inter (isOpen_lt
      ((hhc.comp continuous_snd).sub (hhc.comp continuous_fst)).abs continuous_const))
    fun x hx => ⟨hSD x hx, by simp; positivity⟩
  have hseg : ∀ x ∈ S, ∀ t, |t| ≤ w → 0 ≤ h (Φ t x) ∧ (h (Φ t x) < d / 8 → h (Φ t x) = h x) := by
    intro x hx t ht
    have hmem : ∀ r ∈ uIcc 0 t, |r| ≤ w := fun r hr => by
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith [abs_le.1 ht], by linarith [abs_le.1 ht]⟩
    rcases lt_or_ge (h x) (d / 4) with hsmall | hbig
    · have hconst : h (Φ t x) = h x := by
        have := apply_flow_eq_add_mul hΦ (W := D ∩ {y | |h y| < d / 2})
          (hD.inter (isOpen_lt hhc.abs continuous_const)) hh.contMDiffOn (c := 0)
          (fun y hy => hDrate y hy.1 hy.2) (x := x) (t := t) fun r hr =>
            ⟨(hwW x hx r (hmem r hr)).1,
            show |h (Φ r x)| < d / 2 by
              have := abs_lt.1 (hwW x hx r (hmem r hr)).2
              rw [abs_lt]
              constructor <;> linarith [hx.1]⟩
        simpa using this
      exact ⟨hconst ▸ hx.1, fun _ => hconst⟩
    · have := abs_lt.1 (hwW x hx t ht).2
      exact ⟨by linarith, fun hlt => by linarith⟩
  -- points of small angle come from the sheet
  have hθs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).arg) D :=
    (contMDiffOn_arg_comp hφ).mono fun y hy => (hA1 y hy.1).1
  have hangle : ∀ {y : N} {t : ℝ}, (∀ r ∈ uIcc 0 t, Φ r y ∈ D) →
      (φ (Φ t y)).arg = (φ y).arg + t := fun {y t} hy => by
    simpa using apply_flow_eq_add_mul hΦ hD hθs (c := 1) (fun z hz => (hA1 z hz.1).2) hy
  have hone : ∀ {y : N}, 0 ≤ h y → (φ y).arg = 0 → φ y = 1 := fun {y} hy h0 => by
    have := Complex.norm_mul_exp_arg_mul_I (φ y)
    rw [hn y hy, h0] at this
    simpa using this.symm
  have hcov : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, 0 ≤ h y →
      y ∈ D ∧ 0 ≤ h (Φ (-(φ y).arg) y) ∧ φ (Φ (-(φ y).arg) y) = 1 := by
    intro x hx
    obtain ⟨δ, hδ, hδW⟩ : ∃ δ > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ t, |t| ≤ δ →
        Φ t y ∈ D ∧ |h (Φ t y) - h x| < d / 16 := by
      have hc : IsOpen {z | z ∈ D ∧ |h z - h x| < d / 16} :=
        hD.inter (isOpen_lt (hhc.sub continuous_const).abs continuous_const)
      obtain ⟨δ, hδ, hδ'⟩ := exists_pos_orbit_mem hΦ (isCompact_singleton (x := x))
        (W := univ ×ˢ {z | z ∈ D ∧ |h z - h x| < d / 16}) (isOpen_univ.prod hc)
        fun z hz => ⟨mem_univ _, by rw [hz]; exact ⟨hSD x hx, by simp; positivity⟩⟩
      refine ⟨δ, hδ, (eventually_orbit_mem hΦ hc (S := Icc (-δ) δ) isCompact_Icc fun t ht =>
        (hδ' x rfl t (abs_le.2 ht)).2).mono fun y hy t ht => hy t (abs_le.1 ht)⟩
    have hsmall : ∀ᶠ y in 𝓝 x, |(φ y).arg| < δ :=
      ((hθs.contMDiffAt (hD.mem_nhds (hSD x hx))).continuousAt.abs).eventually_lt_const
        (show |(φ x).arg| < δ by rw [hx.2]; simpa using hδ)
    filter_upwards [hδW, hsmall, hD.mem_nhds (hSD x hx)] with y hy hyθ hyD hy0
    set t := -(φ y).arg
    have hmem : ∀ r ∈ uIcc 0 t, |r| ≤ δ := fun r hr => by
      have ht : |t| ≤ δ := by rw [abs_neg]; exact hyθ.le
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith [abs_le.1 ht], by linarith [abs_le.1 ht]⟩
    have h0 : (φ (Φ t y)).arg = 0 := by
      rw [hangle fun r hr => (hy r (hmem r hr)).1]
      exact add_neg_cancel _
    have hge : 0 ≤ h (Φ t y) := by
      rcases lt_or_ge (h x) (d / 4) with hsx | hbx
      · have := apply_flow_eq_add_mul hΦ (W := D ∩ {z | |h z| < d / 2})
          (hD.inter (isOpen_lt hhc.abs continuous_const)) hh.contMDiffOn (c := 0)
          (fun z hz => hDrate z hz.1 hz.2) (x := y) (t := t) fun r hr => ⟨(hy r (hmem r hr)).1,
            show |h (Φ r y)| < d / 2 by
              have := abs_lt.1 (hy r (hmem r hr)).2
              rw [abs_lt]
              constructor <;> linarith [hx.1]⟩
        rw [mul_zero, add_zero] at this
        rw [this]
        exact hy0
      · have := abs_lt.1 (hy t (hmem t right_mem_uIcc)).2
        linarith
    exact ⟨hyD, hge, hone hge h0⟩
  obtain ⟨O, hO, hSO, hO1⟩ := eventually_nhdsSet_iff_exists.1 (eventually_nhdsSet_iff_forall.2 hcov)
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ y, 0 ≤ h y → |(φ y).arg| ≤ ε → y ∈ O := by
    have hK : IsCompact ({y | 0 ≤ h y} \ O) :=
      ((isClosed_le continuous_const hhc).sdiff hO).isCompact
    rcases ({y | 0 ≤ h y} \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy _ => by_contra fun hyO => he.le ⟨hy, hyO⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne (f := fun y => ‖φ y - 1‖) (by fun_prop)
    have h0 : 0 < ‖φ y₀ - 1‖ :=
      norm_sub_pos_iff.2 fun e => hy₀.2 (hSO ⟨hy₀.1, e⟩)
    refine ⟨‖φ y₀ - 1‖ / 2, half_pos h0, fun y hy hle => by_contra fun hyO => ?_⟩
    have h1 : ‖φ y₀ - 1‖ ≤ ‖φ y - 1‖ := hmin ⟨hy, hyO⟩
    have h2 : ‖φ y - 1‖ ≤ |(φ y).arg| := by
      have := Complex.norm_mul_exp_arg_mul_I (φ y)
      rw [hn y hy, Complex.ofReal_one, one_mul] at this
      set a := (φ y).arg
      rw [← this, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
        abs_two]
      have := Real.abs_sin_le_abs (x := a / 2)
      rw [abs_div, abs_two] at this
      linarith
    linarith
  let T : SheetTube h φ :=
    { field := v
      flow := Φ
      domain := D
      width := min w (min ε (1 / 2))
      depth := d / 8
      contMDiff_field := hv
      isFlow := hΦ
      isOpen_domain := hD
      width_pos := lt_min hw (lt_min hε one_half_pos)
      width_lt_one := by
        linarith [min_le_right w (min ε (1 / 2)), min_le_right ε (1 / 2 : ℝ)]
      depth_pos := by positivity
      contMDiff_height := hh
      contMDiff_map := hφ
      norm_eq_one := hn
      mem_slitPlane := fun x hx => (hA1 x hx.1).1
      rate_angle := fun x hx => (hA1 x hx.1).2
      rate_height := fun x hx hlt => hDrate x hx (by linarith)
      segment := fun x h0 h1 t ht =>
        have ht' : |t| ≤ w := ht.trans (min_le_left _ _)
        ⟨(hwW x ⟨h0, h1⟩ t ht').1, hseg x ⟨h0, h1⟩ t ht'⟩
      cover := fun y hy ht =>
        hO1 y (hεO y hy (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))) hy }
  exact ⟨T, rfl⟩

namespace SheetTube

variable {h : N → ℝ} {φ : N → ℂ} (T : SheetTube h φ)

/-- Where the orbit of a point meets the sheet. -/
def foot (y : N) : N := T.flow (-(φ y).arg) y

/-- A field of the sheet spread over the tube by the flow. -/
def spread (X : N → EuclideanSpace ℝ (Fin 3)) (y : N) : EuclideanSpace ℝ (Fin 3) :=
  mfderiv (𝓡 3) (𝓡 3) (T.flow (φ y).arg) (T.foot y) (X (T.foot y))

theorem orbit_mem {x : N} (hx : 0 ≤ h x) (h1 : φ x = 1) {t : ℝ} (ht : |t| ≤ T.width) :
    ∀ r ∈ uIcc 0 t, T.flow r x ∈ T.domain := fun r hr => by
  refine (T.segment x hx h1 r ?_).1
  rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.2 ⟨by linarith [abs_le.1 ht], by linarith [abs_le.1 ht]⟩

theorem contMDiffOn_arg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (φ y).arg) T.domain :=
  (contMDiffOn_arg_comp T.contMDiff_map).mono T.mem_slitPlane

theorem arg_eq_add [T2Space N] {y : N} {t : ℝ} (hy : ∀ r ∈ uIcc 0 t, T.flow r y ∈ T.domain) :
    (φ (T.flow t y)).arg = (φ y).arg + t := by
  simpa using apply_flow_eq_add_mul T.isFlow T.isOpen_domain T.contMDiffOn_arg (c := 1)
    T.rate_angle hy

/-- The angle of the orbit of a point of the sheet is the time. -/
theorem arg_flow [T2Space N] {x : N} (hx : 0 ≤ h x) (h1 : φ x = 1) {t : ℝ} (ht : |t| ≤ T.width) :
    (φ (T.flow t x)).arg = t := by
  rw [T.arg_eq_add (T.orbit_mem hx h1 ht), h1, Complex.arg_one, zero_add]

theorem map_flow [T2Space N] {x : N} (hx : 0 ≤ h x) (h1 : φ x = 1) {t : ℝ} (ht : |t| ≤ T.width) :
    φ (T.flow t x) = Complex.exp (t * Complex.I) := by
  have h2 := Complex.norm_mul_exp_arg_mul_I (φ (T.flow t x))
  rw [T.norm_eq_one _ (T.segment x hx h1 t ht).2.1, T.arg_flow hx h1 ht] at h2
  simpa using h2.symm

/-- The foot of a point of the tube is the point of the sheet it comes from. -/
theorem foot_flow [T2Space N] {x : N} (hx : 0 ≤ h x) (h1 : φ x = 1) {t : ℝ} (ht : |t| ≤ T.width) :
    T.foot (T.flow t x) = x := by
  rw [foot, T.arg_flow hx h1 ht, ← T.isFlow.map_add, neg_add_cancel, T.isFlow.map_zero]

/-- A point of small angle in the side is on the orbit of its foot, which is on the sheet. -/
theorem foot_spec {y : N} (hy : 0 ≤ h y) (ha : |(φ y).arg| ≤ T.width) :
    0 ≤ h (T.foot y) ∧ φ (T.foot y) = 1 ∧ T.flow (φ y).arg (T.foot y) = y :=
  ⟨(T.cover y hy ha).2.1, (T.cover y hy ha).2.2, by
    rw [foot, ← T.isFlow.map_add, add_neg_cancel, T.isFlow.map_zero]⟩

/-- A function with rate zero along the field where the height is below a bound is the same along
the tube there. -/
theorem apply_flow_eq [T2Space N] {u : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {W : Set N}
    (hW : IsOpen W) (hc : ∀ y ∈ W, rateAlong T.field u y = 0) {x : N} {t : ℝ}
    (hmem : ∀ r ∈ uIcc 0 t, T.flow r x ∈ W) : u (T.flow t x) = u x := by
  simpa using apply_flow_eq_add_mul T.isFlow hW hu.contMDiffOn hc hmem

theorem contMDiff_flow_apply (t : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (T.flow t) :=
  T.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- Along a spread field a function kept by the flow on an open set has the rate it has along the
field on the sheet. -/
theorem rateAlong_spread [T2Space N] {u : N → ℝ} {W : Set N} (hW : IsOpen W)
    (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u W) {c : ℝ} (hc : ∀ y ∈ W, rateAlong T.field u y = c)
    (X : N → EuclideanSpace ℝ (Fin 3)) {x : N} (hx : 0 ≤ h x) (h1 : φ x = 1) {t : ℝ}
    (ht : |t| ≤ T.width) (hmem : ∀ r ∈ uIcc 0 t, T.flow r x ∈ W) :
    rateAlong (T.spread X) u (T.flow t x) = rateAlong X u x := by
  have hev : (fun y => u (T.flow t y)) =ᶠ[𝓝 x] fun y => u y + t * c := by
    filter_upwards [eventually_orbit_mem T.isFlow hW isCompact_uIcc hmem] with y hy
    exact apply_flow_eq_add_mul T.isFlow hW hu hc hy
  have hxW : x ∈ W := by simpa [T.isFlow.map_zero] using hmem 0 left_mem_uIcc
  have hux : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x :=
    (hu.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
  have hd := hev.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))
  rw [show (fun y => u (T.flow t y)) = u ∘ T.flow t from rfl, mfderiv_comp x
    ((hu.contMDiffAt (hW.mem_nhds (hmem t right_mem_uIcc))).mdifferentiableAt (by simp))
    ((T.contMDiff_flow_apply t x).mdifferentiableAt (by simp)),
    show (fun y => u y + t * c) = u + fun _ => t * c from rfl,
    (hux.hasMFDerivAt.add (hasMFDerivAt_const (t * c) x)).mfderiv] at hd
  rw [rateAlong, rateAlong, spread, T.arg_flow hx h1 ht, T.foot_flow hx h1 ht]
  exact (DFunLike.congr_fun hd (X x)).trans (add_zero _)

end SheetTube

end Canon.Sutured
