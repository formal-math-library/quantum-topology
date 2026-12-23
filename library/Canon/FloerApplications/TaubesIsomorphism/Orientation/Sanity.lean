/-
Tests of the orientations of ends and of the signs of currents.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.CoherentOrientation
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.CoherentReversal
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.PlaneOrientation
import Canon.Lemmas.FloerApplications.Taubes.Components.TrivialCylinder
import Canon.Lemmas.FloerApplications.Taubes.FlatTube
import Canon.Lemmas.FloerApplications.Taubes.Signs.Translation
import Canon.Lemmas.GaugeAnalysis.TaubesCarried
import Canon.Lemmas.GaugeAnalysis.TaubesOrientationValues
import Canon.Lemmas.Supplements.PlaneSignedBorder
import Canon.Manifold3.ReebOrbit.Sanity

/-!
# Tests of orientations and signs

* The frame coordinates undo the frame, the coordinate of an end undoes its circles, and on the
  cylinder over the axis both are computed at every point.
* The area tube has no closed orbit, so every choice of starts, frames, framings and order is
  orientation data there.  With such data the switch, the carried framings and the sections read on
  an end have their values on the cylinder.
* A listing has the ends of one sign in the order of the orbits and is unique when the orbits
  differ.  A labelling has the signs, orbits and degrees of the ends; on the twist tube the turn
  of an end is zero and half a turn is wrong.
* The twist tube has orientation data with empty framings, and the hyperboloid, whose orbit is
  hyperbolic, has data whose framing has one equation, where none would be too few.  Framings
  vanish far out.  A doubled frame is none, and a structure that reverses the planes has no
  orientation data, nor has the flat tube, whose orbits are degenerate and not hyperbolic.
* Complex framings exist along immersed curves in a closed manifold and give one orientation, of
  which the opposite is not complex.  Along the plane in the hyperboloid the empty border is one,
  and all of them have its orientation; a form, its multiple by `i` and the two parts of a complex
  linear equation are another, but not with one of the signs reversed.
* The coherent orientation is one orientation: some framing gives it, with it those that give the
  same orientation, and no other.  It changes with the order of the ends and with the framing of a
  hyperbolic orbit.  The trivial cylinder over the elliptic axis has that of the empty border, and
  the plane in the hyperboloid that of the height at the origin, read downwards.
* Each regular current of index one has one sign, that of translation in the coherent orientation.
  It does not change when the current is translated, nor when a current without normal deformations
  is joined to it, and is reversed with the framing of a hyperbolic orbit.  On the hyperboloid each
  translate of the plane has the sign minus one.  The empty current has none.
-/

noncomputable section

namespace FarFloer.Taubes.OrientationSanity

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact EmbeddedContact.StandardTube
open SingularInstanton
open Canon.Models.RiemannSphereOnePoint
open SaddleCylinder (cylinder cyl one map_axis mem_interior_iff form str)
open AreaTube

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-! ### Frames and coordinates -/

/-- The frame coordinates undo the frame, wherever the frame spans a nonzero area. -/
theorem frameCoordinate_frameMap {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
    (ψ : (x : M) → TangentSpace (𝓡 3) x) (y : M) (z : ℂ)
    (h : (show Space [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α y)
      ![(show Space from ψ y), (show Space from J y (ψ y))] ≠ 0) :
    frameCoordinate α J ψ y (frameMap J ψ y z).2 = z := by
  let D : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α y
  let a : Space := ψ y
  let b : Space := J y (ψ y)
  have lin : ∀ (u : Space) (p q : ℝ),
      D ![u, p • a + q • b] = p * D ![u, a] + q * D ![u, b] := fun u p q => by
    have e : ∀ v : Space, (![u, v] : Fin 2 → Space) = Function.update ![u, 0] 1 v := fun v => by
      funext i
      fin_cases i <;> simp
    rw [e, e a, e b, D.map_update_add, D.map_update_smul, D.map_update_smul, smul_eq_mul,
      smul_eq_mul]
  have hz : ∀ u : Space, D ![u, u] = 0 := fun u =>
    D.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) (by simp) (by decide)
  have hs : D ![b, a] = -D ![a, b] := by
    have := D.toAlternatingMap.map_swap ![a, b] (i := 0) (j := 1) (by decide)
    rw [show (![b, a] : Fin 2 → Space) = ![a, b] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) by
      funext i; fin_cases i <;> simp]
    exact this
  have hv : (frameMap J ψ y z).2 = z.re • a + z.im • b := by
    simp [frameMap, a, b]
  rw [hv]
  show (⟨-D ![b, _] / D ![a, b], D ![a, _] / D ![a, b]⟩ : ℂ) = z
  rw [lin, lin, hz, hz, hs]
  have h' : D ![a, b] ≠ 0 := h
  apply Complex.ext <;> dsimp only <;> field_simp <;> ring

/-- The factor of the coordinate of an end is real. -/
theorem endFactor_eq (σ : ℤˣ) :
    -(((σ : ℤ) : ℂ) / (2 * Real.pi)) = ((-(((σ : ℤ) : ℝ) / (2 * Real.pi)) : ℝ) : ℂ) := by
  push_cast
  ring

/-- The coordinate of the point at radius `exp (-σ 2π S)` and time `t` of the turn is `S + i t`. -/
theorem endCoordinate_endPoint {M : Type} (v : Parametrisation M) (p : v.Domain) (σ : ℤˣ)
    {S t : ℝ} (ht : |t| < 1 / 2)
    (hS : Metric.closedBall (chartAt ℂ p p) (Real.exp (-((σ : ℤ) : ℝ) * (2 * Real.pi) * S)) ⊆
      (chartAt ℂ p).target) :
    endCoordinate v p σ (v.endPoint p σ (Real.exp (-((σ : ℤ) : ℝ) * (2 * Real.pi) * S), t)) =
      ⟨S, t⟩ := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  set e : ℂ := ((Real.exp (-((σ : ℤ) : ℝ) * (2 * Real.pi) * S) : ℝ) : ℂ) *
    Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * t : ℝ) * Complex.I) with he
  have hmem : chartAt ℂ p p + e ∈ (chartAt ℂ p).target := hS <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, he, norm_mul,
      Complex.norm_real, Complex.norm_exp]
    simp
  show _ * Complex.log (chartAt ℂ p ((chartAt ℂ p).symm (chartAt ℂ p p + e)) - _) = _
  rw [(chartAt ℂ p).right_inv hmem, add_sub_cancel_left, he, Complex.ofReal_exp,
    ← Complex.exp_add, endFactor_eq]
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
  · rw [Complex.log_exp (by simp; nlinarith) (by simp; nlinarith)]
    apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> simp <;>
      field_simp

/-! ### Orientation data on the area tube -/

/-- The set of the axis. -/
abbrev axisSet : Set SolidTube := range SaddleTube.axis

/-- A border of two unknowns and two equations: the values at the origin, times the degree. -/
def border (k : ℕ) : Border CylinderField CylinderField :=
  ⟨2, 2, ![fun s t => ⟨s, t⟩, fun s t => ⟨-t, s⟩],
    fun f => ![k * (f 0 0).re, k * (f 0 0).im], 0⟩

/-- Example: on the area tube, which has no closed orbit, any choices are orientation data. -/
def data : OrientationData areaForm (str 0) where
  start _ := none
  period _ := 1
  frame _ _ := show Space from (2 : ℝ) • basisVec 0
  framing _ k := border k
  order := @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  isReebOrbit C h := absurd h (notMem_reebOrbits C)
  isFrame C h := absurd h (notMem_reebOrbits C)
  isFraming C h := absurd h (notMem_reebOrbits C)
  isCanonical C h := absurd h (notMem_reebOrbits C)

/-- The structure turns the frame of the data to the other axis of the plane, doubled. -/
theorem dataFrame_turn (c : ℝ) :
    (show Space from str 0 (SaddleTube.axis c) (data.frame axisSet (SaddleTube.axis c))) =
      (2 : ℝ) • basisVec 1 := by
  refine (SaddleStructure.structureMap_apply 0 _ ((2 : ℝ) • basisVec 0)).trans ?_
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    norm_num [SaddleTube.axis, basisVec, SaddleStructure.fieldUpstairs,
      SaddleStructure.turnedUpstairs]

/-- The frame map is twice the plane coordinates. -/
theorem frameMap_data (c : ℝ) (z : ℂ) :
    frameMap (str 0) (data.frame axisSet) (SaddleTube.axis c) z = (0, planeVector z) := by
  show z.re • ((0 : ℝ), ((2 : ℝ) • basisVec 0 : Space)) +
    z.im • ((0 : ℝ), (show Space from str 0 (SaddleTube.axis c) _)) = _
  rw [dataFrame_turn]
  refine Prod.ext (by simp) (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [planeVector, basisVec] <;> ring

/-- The frame coordinates are half the plane coordinates and do not see the axis direction. -/
theorem frameCoordinate_data (c : ℝ) (v : Space) :
    frameCoordinate areaForm (str 0) (data.frame axisSet) (SaddleTube.axis c) v =
      ⟨v 0 / 2, v 1 / 2⟩ := by
  let D : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) areaForm (SaddleTube.axis c)
  have hD : ∀ a b : Space, D ![a, b] = a 0 * b 1 - a 1 * b 0 := extDeriv_areaForm _
  let b : Space := str 0 (SaddleTube.axis c) (data.frame axisSet (SaddleTube.axis c))
  have hb : b = (2 : ℝ) • basisVec 1 := dataFrame_turn c
  show (⟨-D ![b, v] / D ![(2 : ℝ) • basisVec 0, b],
    D ![(2 : ℝ) • basisVec 0, v] / D ![(2 : ℝ) • basisVec 0, b]⟩ : ℂ) = _
  rw [hb, hD, hD, hD]
  apply Complex.ext <;> simp [basisVec] <;> ring

/-- The labels of the cylinder: a negative end at the origin and a positive one at infinity, with
the turns `τ` and `τ'`. -/
def labels (τ τ' : ℝ) : EndLabels cyl := fun _ p =>
  OnePoint.rec ((1 : ℤˣ), axisSet, 1, τ') (fun _ => (-1, axisSet, 1, τ)) p

/-- The negative end. -/
abbrev negEnd : Σ k : Unit, (cyl k).Domain := ⟨(), origin⟩

/-- The positive end. -/
abbrev posEnd : Σ k : Unit, (cyl k).Domain := ⟨(), far⟩

/-- The coordinate of the negative end of the cylinder is `log z / 2π`. -/
theorem endCoordinate_negEnd (w : ℂ) :
    endCoordinate cylinder origin (-1) (w : OnePoint ℂ) = Complex.log w / (2 * Real.pi) := by
  simp only [endCoordinate]
  erw [chart_sub_origin]
  simp [div_eq_mul_inv]
  ring

/-- The coordinate of the positive end of the cylinder is the same. -/
theorem endCoordinate_posEnd {w : ℂ} (hw : w ≠ 0) (harg : w.arg ≠ Real.pi) :
    endCoordinate cylinder far 1 (w : OnePoint ℂ) = Complex.log w / (2 * Real.pi) := by
  simp only [endCoordinate]
  erw [chart_sub_far hw]
  rw [Complex.log_inv w harg]
  simp [div_eq_mul_inv]
  ring

/-- The differential of both coordinates is `h ↦ h / 2π z`. -/
theorem endCoordinateDeriv_cylinder {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    endCoordinateDeriv cylinder origin (-1) (w : OnePoint ℂ) h = h / (2 * Real.pi * w) ∧
      endCoordinateDeriv cylinder far 1 (w : OnePoint ℂ) h = h / (2 * Real.pi * w) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · refine (congrArg₂ (fun (z : ℂ) (L : ℂ →L[ℝ] ℂ) => -((((-1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) *
      z⁻¹ * L h) (chart_sub_origin w) (chart_deriv_origin w)).trans ?_
    simp
    field_simp
  · refine (congrArg₂ (fun (z v : ℂ) => -((((1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) * z⁻¹ * v)
      (chart_sub_far hw) (chart_deriv_far hw h)).trans ?_
    simp
    field_simp

/-! ### The switch -/

/-- At the height `h` the switch is one for `h ≤ -T - 1` and zero for `T ≤ h`, whatever the
parameter, and the parameter between. -/
theorem switchFunction_cylinder (τ τ' r : ℝ) {T : ℝ} (hT : 0 ≤ T) {w : ℂ} (hw : w ≠ 0) :
    ((cylinder.map (w : OnePoint ℂ)).1 ≤ -T - 1 →
      (labels τ τ').switchFunction T r () (w : OnePoint ℂ) = 1) ∧
    (T ≤ (cylinder.map (w : OnePoint ℂ)).1 →
      (labels τ τ').switchFunction T r () (w : OnePoint ℂ) = 0) ∧
    (-T ≤ (cylinder.map (w : OnePoint ℂ)).1 → (cylinder.map (w : OnePoint ℂ)).1 ≤ T - 1 →
      (labels τ τ').switchFunction T r () (w : OnePoint ℂ) = r) := by
  set h := (cylinder.map (w : OnePoint ℂ)).1
  have hh : h = Real.log ‖w‖ / (2 * Real.pi) := height_coe w
  have hd : origin ≠ far := OnePoint.coe_ne_infty _
  have hc : ((endCoordinate cylinder origin (-1) (w : OnePoint ℂ)).re = h) ∧
      (endCoordinate cylinder far 1 (w : OnePoint ℂ)).re = h := by
    rw [hh]
    constructor <;>
    · simp only [endCoordinate, chart_sub_origin, chart_sub_far hw, endFactor_eq,
        Complex.re_ofReal_mul]
      simp [Complex.log_re, Real.log_inv]
      ring
  have e : (labels τ τ').switchFunction T r () (w : OnePoint ℂ) =
      (1 - r) * Real.smoothTransition (-(h + T)) + r * Real.smoothTransition (T - h) := by
    have hs : ∀ f : (cyl ()).Domain → ℝ, ∀ σ : ℤˣ,
        (∑ p ∈ (cyl ()).punctures with (labels τ τ').sign () p = σ, f p) =
          (if -1 = σ then f origin else 0) + if 1 = σ then f far else 0 := fun f σ => by
      classical
      rw [Finset.sum_filter]
      exact Finset.sum_pair hd
    simp only [EndLabels.switchFunction, hs, hc.1, hc.2]
    erw [if_pos (coe_mem_origin w), if_pos (coe_mem_far hw)]
    simp [(by decide : (1 : ℤˣ) ≠ -1), (by decide : (-1 : ℤˣ) ≠ 1)]
    left
    rw [if_pos]
    · ring
    · exact coe_mem_far hw
  rw [e]
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_⟩
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring

/-- So at the parameter zero only the far part of the negative end is switched, and at one all
but the far part of the positive end. -/
theorem switchFunction_zero_one (τ τ' : ℝ) {w : ℂ} (hw : w ≠ 0)
    (h : (cylinder.map (w : OnePoint ℂ)).1 = 0) :
    (labels τ τ').switchFunction 1 0 () (w : OnePoint ℂ) = 0 ∧
      (labels τ τ').switchFunction 1 1 () (w : OnePoint ℂ) = 1 :=
  ⟨(switchFunction_cylinder τ τ' 0 zero_le_one hw).2.2 (by linarith) (by linarith),
    (switchFunction_cylinder τ τ' 1 zero_le_one hw).2.2 (by linarith) (by linarith)⟩

/-- The cut-offs of distinct ends do not meet, whatever the sources of their charts: in a Hausdorff
domain, for every choice of neighbourhoods of the punctures and all large `T`, the switch at the
parameter zero vanishes and at one is one outside those neighbourhoods, and for parameters in
`[0, 1]` it takes values in `[0, 1]` everywhere. -/
theorem switchFunction_localised {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {ι : Type} {u : ι → Parametrisation M} (lab : EndLabels u) (k : ι)
    [T2Space (u k).Domain] (W : (u k).Domain → Set (u k).Domain)
    (hW : ∀ p ∈ (u k).punctures, W p ∈ 𝓝 p) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ z : (u k).Domain,
      ((∀ p ∈ (u k).punctures, z ∉ W p) →
        lab.switchFunction T 0 k z = 0 ∧ lab.switchFunction T 1 k z = 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, lab.switchFunction T r k z ∈ Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨U, hU, hdisj⟩ := (u k).punctures.finite_toSet.t2_separation
  have key : ∀ p ∈ (u k).punctures, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ z ∈ (chartAt ℂ p).source,
      ((endCoordinate (u k) p (-1) z).re < -T ∨ T - 1 < (endCoordinate (u k) p 1 z).re) →
        z ∈ W p ∩ U p := by
    intro p hp
    set φ := chartAt ℂ p
    have hN : φ '' ((W p ∩ U p) ∩ φ.source) ∈ 𝓝 (φ p) := φ.image_mem_nhds (mem_chart_source ℂ p)
      (inter_mem (inter_mem (hW p hp) ((hU p).2.mem_nhds (hU p).1))
        (φ.open_source.mem_nhds (mem_chart_source ℂ p)))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨max 1 (1 - Real.log ε / (2 * Real.pi)), fun T hT z hz h => ?_⟩
    have hre : ∀ σ : ℤˣ, (endCoordinate (u k) p σ z).re =
        -((σ : ℤ) : ℝ) * (Real.log ‖φ z - φ p‖ / (2 * Real.pi)) := fun σ => by
      rw [endCoordinate, show -(((σ : ℤ) : ℂ) / (2 * (Real.pi : ℂ))) =
          ((-((σ : ℤ) : ℝ) / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.log_re]
      ring
    have hl : Real.log ‖φ z - φ p‖ / (2 * Real.pi) < 1 - T := by
      rw [hre, hre] at h
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg, one_mul,
        neg_mul] at h
      rcases h with h | h <;> linarith
    have hT' := le_trans (le_max_right _ _) hT
    have hd : ‖φ z - φ p‖ < ε := by
      rcases eq_or_lt_of_le (norm_nonneg (φ z - φ p)) with h0 | h0
      · rwa [← h0]
      · refine (Real.log_lt_log_iff h0 hε).1 ((div_lt_div_iff_of_pos_right
          (mul_pos two_pos Real.pi_pos)).1 ?_)
        linarith
    obtain ⟨y, hy, e⟩ := hb (Metric.mem_ball.2 ((dist_eq_norm _ _).trans_lt hd))
    exact (φ.injOn hy.2 hz e) ▸ hy.1
  choose! T₁ hT₁ using key
  refine ⟨∑ p ∈ (u k).punctures, |T₁ p|, fun T hT z => ?_⟩
  have hge : ∀ p ∈ (u k).punctures, T₁ p ≤ T := fun p hp =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun q _ => abs_nonneg _) hp).trans hT)
  let f : ℤˣ → (u k).Domain → ℝ := fun σ p =>
    if z ∈ (chartAt ℂ p).source then
      if σ = -1 then Real.smoothTransition (-((endCoordinate (u k) p (-1) z).re + T))
      else 1 - Real.smoothTransition (T - (endCoordinate (u k) p 1 z).re)
    else 0
  have hmem : ∀ σ, ∀ p ∈ (u k).punctures, f σ p ≠ 0 → z ∈ W p ∩ U p := by
    intro σ p hp hne
    simp only [f] at hne
    split_ifs at hne with hz hσ
    · refine hT₁ p hp T (hge p hp) z hz (Or.inl ?_)
      by_contra hh
      exact hne (Real.smoothTransition.zero_of_nonpos (by linarith))
    · refine hT₁ p hp T (hge p hp) z hz (Or.inr ?_)
      by_contra hh
      exact hne (by rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self])
    · exact absurd rfl hne
  have hf : ∀ σ p, f σ p ∈ Icc (0 : ℝ) 1 := fun σ p => by
    simp only [f]
    split_ifs <;> constructor <;>
      linarith [Real.smoothTransition.nonneg (-((endCoordinate (u k) p (-1) z).re + T)),
        Real.smoothTransition.le_one (-((endCoordinate (u k) p (-1) z).re + T)),
        Real.smoothTransition.nonneg (T - (endCoordinate (u k) p 1 z).re),
        Real.smoothTransition.le_one (T - (endCoordinate (u k) p 1 z).re)]
  have hsum : ∀ σ, (∑ p ∈ (u k).punctures with lab.sign k p = σ, f σ p) ∈ Icc (0 : ℝ) 1 := by
    intro σ
    by_cases h : ∃ p ∈ (u k).punctures.filter fun p => lab.sign k p = σ, f σ p ≠ 0
    · obtain ⟨p, hp, hne⟩ := h
      rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp => by
        by_contra hq0
        exact (hdisj.elim_set (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hp).1 z
          (hmem σ q (Finset.mem_filter.1 hq).1 hq0).2
          (hmem σ p (Finset.mem_filter.1 hp).1 hne).2 |> hqp).elim]
      exact hf σ p
    · rw [Finset.sum_eq_zero fun p hp => not_not.1 fun hne => h ⟨p, hp, hne⟩]
      exact ⟨le_rfl, zero_le_one⟩
  have e : ∀ r, lab.switchFunction T r k z =
      (1 - r) * (∑ p ∈ (u k).punctures with lab.sign k p = -1, f (-1) p) +
        r * (1 - ∑ p ∈ (u k).punctures with lab.sign k p = 1, f 1 p) := fun r => by
    simp [EndLabels.switchFunction, f]
  refine ⟨fun hout => ?_, fun r hr => ?_⟩
  · have h0 : ∀ σ, (∑ p ∈ (u k).punctures with lab.sign k p = σ, f σ p) = 0 := fun σ =>
      Finset.sum_eq_zero fun p hp => not_not.1 fun hne =>
        hout p (Finset.mem_filter.1 hp).1 (hmem σ p (Finset.mem_filter.1 hp).1 hne).1
    simp [e, h0]
  · have hn := hsum (-1)
    have hp := hsum 1
    rw [e]
    constructor <;> nlinarith [hn.1, hn.2, hp.1, hp.2, hr.1, hr.2]

/-! ### Sections read on an end and framings carried to it -/

/-- The height and angle are read `shift` earlier and turned back, on both ends. -/
theorem readSection_coordSection (τ τ' shift s t : ℝ) :
    (|t - τ| < 1 / 2 →
      (labels τ τ').readSection data negEnd shift coordSection s t = ⟨s + shift, t - τ⟩) ∧
    (|t - τ'| < 1 / 2 →
      (labels τ τ').readSection data posEnd shift coordSection s t = ⟨s + shift, t - τ'⟩) := by
  have key : ∀ t' : ℝ, |t'| < 1 / 2 →
      frameCoordinate areaForm (str 0) (data.frame axisSet)
        (cylinder.map
          (polar (Real.exp (2 * Real.pi * (s + shift))) t' : OnePoint ℂ)).2
        (coordSection ()
          (polar (Real.exp (2 * Real.pi * (s + shift))) t' : OnePoint ℂ)).2 =
        ⟨s + shift, t'⟩ := fun t' ht' => by
    obtain ⟨c, hc⟩ := map_axis (polar (Real.exp (2 * Real.pi * (s + shift))) t' : OnePoint ℂ)
    obtain ⟨h1, h2⟩ := height_angle_polar (S := s + shift) ht'
    rw [hc, frameCoordinate_data]
    apply Complex.ext <;> simp [coordSection, h1, h2]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · refine Eq.trans ?_ (key _ ht)
    show frameCoordinate areaForm (str 0) (data.frame axisSet)
      (cylinder.map (cylinder.endPoint origin (-1)
        (Real.exp (-((((-1) : ℤˣ) : ℤ) : ℝ) * (2 * Real.pi) * (s + shift)), t - τ))).2
      (coordSection () (cylinder.endPoint origin (-1)
        (Real.exp (-((((-1) : ℤˣ) : ℤ) : ℝ) * (2 * Real.pi) * (s + shift)), t - τ))).2 = _
    rw [endPoint_origin]
    simp
  · refine Eq.trans ?_ (key _ ht)
    show frameCoordinate areaForm (str 0) (data.frame axisSet)
      (cylinder.map (cylinder.endPoint far 1
        (Real.exp (-(((1 : ℤˣ) : ℤ) : ℝ) * (2 * Real.pi) * (s + shift)), t - τ'))).2
      (coordSection () (cylinder.endPoint far 1
        (Real.exp (-(((1 : ℤˣ) : ℤ) : ℝ) * (2 * Real.pi) * (s + shift)), t - τ'))).2 = _
    rw [endPoint_far (Real.exp_pos _)]
    simp [← Real.exp_neg]

/-- A right-hand side carried to an end of the cylinder, at a point of its chart. -/
theorem carryTarget_apply (τ τ' shift : ℝ) (f : CylinderField) (e : Σ k : Unit, (cyl k).Domain)
    (he : (labels τ τ').orbit e.1 e.2 = axisSet) {w : ℂ} (hw : w ≠ 0)
    (hmem : (w : OnePoint ℂ) ∈ (chartAt ℂ e.2).source) (h : ℂ) :
    (labels τ τ').carryTarget data e shift f () (w : OnePoint ℂ) h =
      let ζ := endCoordinate cylinder e.2 ((labels τ τ').sign e.1 e.2) (w : OnePoint ℂ)
      (0, planeVector (f (ζ.re - shift) (ζ.im + (labels τ τ').turn e.1 e.2) *
        starRingEnd ℂ (endCoordinateDeriv cylinder e.2 ((labels τ τ').sign e.1 e.2)
          (w : OnePoint ℂ) h))) := by
  obtain ⟨⟨⟩, p⟩ := e
  obtain ⟨c, hc⟩ := map_axis (w : OnePoint ℂ)
  have hi : (w : OnePoint ℂ) ∈ cylinder.interior := mem_interior_iff.2 ⟨w, hw, rfl⟩
  simp only [EndLabels.carryTarget, Function.update_self]
  rw [if_pos ⟨hi, hmem⟩, he]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
  rw [hc, frameMap_data]
  exact normalPart_area hw _ _

/-- A right-hand side carried to the negative end: `shift` later, turned, on `∂/∂S` in the
frame, conjugate linear in the tangent vector. -/
theorem carryTarget_negEnd (τ τ' shift : ℝ) (f : CylinderField) {w : ℂ} (hw : w ≠ 0) (h : ℂ) :
    (labels τ τ').carryTarget data negEnd shift f () (w : OnePoint ℂ) h =
      (0, planeVector (f (Real.log ‖w‖ / (2 * Real.pi) - shift) (w.arg / (2 * Real.pi) + τ) *
        starRingEnd ℂ (h / (2 * Real.pi * w)))) := by
  refine (carryTarget_apply τ τ' shift f negEnd rfl hw (coe_mem_origin w) h).trans ?_
  show ((0 : ℝ), planeVector (f ((endCoordinate cylinder origin (-1) _).re - shift)
    ((endCoordinate cylinder origin (-1) _).im + τ) *
      starRingEnd ℂ (endCoordinateDeriv cylinder origin (-1) _ h))) = _
  rw [(endCoordinateDeriv_cylinder hw h).1, endCoordinate_negEnd,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.log_re, Complex.log_im]

/-- The same on the positive end, away from the cut of the logarithm. -/
theorem carryTarget_posEnd (τ τ' shift : ℝ) (f : CylinderField) {w : ℂ} (hw : w ≠ 0)
    (harg : w.arg ≠ Real.pi) (h : ℂ) :
    (labels τ τ').carryTarget data posEnd shift f () (w : OnePoint ℂ) h =
      (0, planeVector (f (Real.log ‖w‖ / (2 * Real.pi) - shift) (w.arg / (2 * Real.pi) + τ') *
        starRingEnd ℂ (h / (2 * Real.pi * w)))) := by
  refine (carryTarget_apply τ τ' shift f posEnd rfl hw (coe_mem_far hw) h).trans ?_
  show ((0 : ℝ), planeVector (f ((endCoordinate cylinder far 1 _).re - shift)
    ((endCoordinate cylinder far 1 _).im + τ') *
      starRingEnd ℂ (endCoordinateDeriv cylinder far 1 _ h))) = _
  rw [(endCoordinateDeriv_cylinder hw h).2, endCoordinate_posEnd hw harg,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.log_re, Complex.log_im]

/-- A right-hand side carried to an end is zero at the punctures and off the chart of the end. -/
theorem carryTarget_puncture (τ τ' shift : ℝ) (f : CylinderField) :
    (labels τ τ').carryTarget data negEnd shift f () origin = 0 ∧
      (labels τ τ').carryTarget data negEnd shift f () far = 0 ∧
      (labels τ τ').carryTarget data posEnd shift f () far = 0 := by
  have h : ∀ p ∈ ({origin, far} : Set cylinder.Domain), p ∉ cylinder.interior := by
    intro p hp hi
    obtain ⟨w, hw, rfl⟩ := mem_interior_iff.1 hi
    rcases hp with hp | hp
    · exact hw (OnePoint.coe_injective hp)
    · exact OnePoint.coe_ne_infty w hp
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [EndLabels.carryTarget, Function.update_self]
    exact if_neg fun hh => h _ (by simp) hh.1

/-- On the other curves a carried right-hand side is zero. -/
theorem carryTarget_other_curve {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type}
    {u : ι → Parametrisation M} (d : OrientationData α J) (lab : EndLabels u)
    (e : Σ k, (u k).Domain) (shift : ℝ) (f : CylinderField) {k : ι} (hk : k ≠ e.1) :
    lab.carryTarget d e shift f k = 0 := by
  classical
  exact Function.update_of_ne hk _ _

/-- The framing of an end is read `T` earlier and turned back by the turn of that end. -/
theorem endBorder_equations {τ τ' : ℝ} (hτ : |τ| < 1 / 2) (hτ' : |τ'| < 1 / 2) (T : ℝ)
    (i : Fin 2) :
    ((labels τ τ').endBorder data negEnd T).Q coordSection i = ![T, -τ] i ∧
      ((labels τ τ').endBorder data posEnd T).Q coordSection i = ![T, -τ'] i := by
  have hneg := (readSection_coordSection τ τ' T 0 0).1 (by simpa using hτ)
  have hpos := (readSection_coordSection τ τ' T 0 0).2 (by simpa using hτ')
  fin_cases i
  · constructor
    · show (1 : ℕ) * ((labels τ τ').readSection data negEnd T coordSection 0 0).re = T
      simp [hneg]
    · show (1 : ℕ) * ((labels τ τ').readSection data posEnd T coordSection 0 0).re = T
      simp [hpos]
  · constructor
    · show (1 : ℕ) * ((labels τ τ').readSection data negEnd T coordSection 0 0).im = -τ
      simp [hneg]
    · show (1 : ℕ) * ((labels τ τ').readSection data posEnd T coordSection 0 0).im = -τ'
      simp [hpos]

/-- The vectors of a framing are carried to the time `T` and turned. -/
theorem endBorder_vector (τ τ' T : ℝ) :
    ((labels τ τ').endBorder data negEnd T).ψ ⟨0, Nat.two_pos⟩ () one 1 =
      (0, planeVector (⟨-T, τ⟩ / (2 * Real.pi))) := by
  refine (carryTarget_negEnd τ τ' T (fun s t => ⟨s, t⟩) one_ne_zero 1).trans ?_
  simp [Complex.arg_one, div_eq_mul_inv, Complex.conj_ofReal, map_ofNat]

/-- Labels with triple covers at both punctures. -/
def tripleLabels : EndLabels cyl := fun _ _ => (-1, axisSet, 3, 0)

/-- The framing at an end is the one of the cover there. -/
theorem endBorder_cover (T : ℝ) :
    (tripleLabels.endBorder data negEnd T).Q coordSection ⟨0, Nat.two_pos⟩ = 3 * T := by
  have h := (readSection_coordSection 0 0 T 0 0).1 (by norm_num)
  show ((3 : ℕ) : ℝ) * ((labels 0 0).readSection data negEnd T coordSection 0 0).re = 3 * T
  simp [h]

/-! ### Listings and labellings -/

/-- The two punctures. -/
theorem mem_punctures : origin ∈ cylinder.punctures ∧ far ∈ cylinder.punctures := by
  classical
  exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The cylinder lists one end of each sign, once. -/
theorem isListing_cylinder (τ τ' : ℝ) :
    (labels τ τ').IsListing data (-1) [negEnd] ∧ (labels τ τ').IsListing data 1 [posEnd] ∧
      ¬ (labels τ τ').IsListing data (-1) [] ∧ ¬ (labels τ τ').IsListing data (-1) [posEnd] ∧
      ¬ (labels τ τ').IsListing data (-1) [negEnd, negEnd] := by
  classical
  have hmem := mem_punctures
  have key : ∀ e : Σ k : Unit, (cyl k).Domain, e.2 ∈ (cyl e.1).punctures →
      e = negEnd ∨ e = posEnd := by
    rintro ⟨⟨⟩, p⟩ hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Or.inl rfl
    · obtain rfl := Finset.mem_singleton.1 hp
      exact Or.inr rfl
  refine ⟨⟨List.nodup_singleton _, fun e => ⟨?_, ?_⟩, List.pairwise_singleton _ _⟩,
    ⟨List.nodup_singleton _, fun e => ⟨?_, ?_⟩, List.pairwise_singleton _ _⟩, ?_, ?_, ?_⟩
  · rintro he
    obtain rfl := List.mem_singleton.1 he
    exact ⟨hmem.1, rfl⟩
  · rintro ⟨hp, hs⟩
    rcases key e hp with rfl | rfl
    · exact List.mem_singleton.2 rfl
    · exact absurd hs (by decide : ¬ ((1 : ℤˣ) = -1))
  · rintro he
    obtain rfl := List.mem_singleton.1 he
    exact ⟨hmem.2, rfl⟩
  · rintro ⟨hp, hs⟩
    rcases key e hp with rfl | rfl
    · exact absurd hs (by decide : ¬ ((-1 : ℤˣ) = 1))
    · exact List.mem_singleton.2 rfl
  · exact fun h => List.not_mem_nil ((h.2.1 negEnd).2 ⟨hmem.1, rfl⟩)
  · exact fun h => (by decide : ¬ ((1 : ℤˣ) = -1)) ((h.2.1 posEnd).1 (List.mem_singleton.2 rfl)).2
  · exact fun h => (List.nodup_cons.1 h.1).1 (List.mem_singleton.2 rfl)

/-- Two spheres with one puncture each. -/
abbrev twoPlanes : Bool → Parametrisation SolidTube :=
  fun _ => { Domain := OnePoint ℂ, punctures := {far}, map := fun _ => (0, SaddleTube.axis 0) }

/-- Their ends, both negative, at the orbits `A` and `B`. -/
def twoLabels (A B : Set SolidTube) : EndLabels twoPlanes :=
  fun k _ => (-1, if k then A else B, 1, 0)

/-- The end of one of the planes. -/
abbrev planeEnd (k : Bool) : Σ k, (twoPlanes k).Domain :=
  ⟨k, (OnePoint.infty : OnePoint ℂ)⟩

/-- Ends are written in the order of their orbits. -/
theorem isListing_order {A B : Set SolidTube} (hne : A ≠ B) (h : data.order.le A B) :
    (twoLabels A B).IsListing data (-1) [planeEnd true, planeEnd false] ∧
      ¬ (twoLabels A B).IsListing data (-1) [planeEnd false, planeEnd true] := by
  have hd : planeEnd true ≠ planeEnd false := fun e => by simpa using congrArg Sigma.fst e
  refine ⟨⟨by simp [hd], fun e => ⟨fun he => ?_, ?_⟩,
    List.pairwise_pair.2 h⟩, fun h' => ?_⟩
  · rcases List.mem_cons.1 he with rfl | he
    · exact ⟨Finset.mem_singleton_self _, rfl⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨Finset.mem_singleton_self _, rfl⟩
  · obtain ⟨k, p⟩ := e
    rintro ⟨hp, -⟩
    obtain rfl := Finset.mem_singleton.1 hp
    cases k <;> simp
  · exact hne (data.order.le_antisymm _ _ h
      ((List.pairwise_cons.1 h'.2.2).1 _ (List.mem_singleton.2 rfl)))

/-- Ends at different orbits have only one listing. -/
theorem isListing_unique {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type}
    {u : ι → Parametrisation M} (d : OrientationData α J) (lab : EndLabels u) (σ : ℤˣ)
    {L L' : List (Σ k, (u k).Domain)} (h : lab.IsListing d σ L) (h' : lab.IsListing d σ L')
    (hinj : ∀ e ∈ L, ∀ e' ∈ L, lab.orbit e.1 e.2 = lab.orbit e'.1 e'.2 → e = e') : L = L' :=
  ((List.perm_ext_iff_of_nodup h.1 h'.1).2 fun e =>
      (h.2.1 e).trans (h'.2.1 e).symm).eq_of_pairwise
    (fun a b ha hb hab hba => hinj a ha b ((h.2.1 b).2 ((h'.2.1 b).1 hb))
      (d.order.le_antisymm _ _ hab hba)) h.2.2 h'.2.2

/-- A labelling has the sign, orbit and degree of each end. -/
theorem isLabelling_unique {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {ι : Type}
    {u : ι → Parametrisation M} (d : OrientationData α J) {lab : EndLabels u}
    (h : lab.IsLabelling d) {k : ι} {p : (u k).Domain} (hp : p ∈ (u k).punctures) {σ : ℤˣ}
    {C : Set M} {m : ℕ} (he : (u k).IsEnd α p σ C m) :
    lab.sign k p = σ ∧ lab.orbit k p = C ∧ lab.cover k p = m :=
  (h k p hp).1.unique he

/-- Non-example: on the area tube the punctures of the cylinder are no ends. -/
theorem not_isLabelling_area (τ τ' : ℝ) : ¬ (labels τ τ').IsLabelling data := fun h => by
  obtain ⟨-, γ, T, c, hγ, -⟩ := (h () far mem_punctures.2).1
  exact notMem_reebOrbits _ ⟨γ, T, hγ, rfl⟩

/-- On the twist tube the cylinder is labelled without turns, and with half a turn it is not. -/
theorem isLabelling_cylinder :
    (labels 0 0).IsLabelling TwistModel.orientationData ∧
      ¬ (labels (1 / 2) 0).IsLabelling TwistModel.orientationData := by
  refine ⟨fun k p hp => ?_, fun h => ?_⟩
  · have h := TwistCylinder.isOrderedLabelling_endLabels (κ := Unit).1 k p hp
    have e : TwistCylinder.endLabels Unit k p = labels 0 0 k p := by
      rcases TwistCylinder.mem_punctures_iff.1 hp with rfl | rfl
      exacts [congrArg (·, _) TwistCylinder.endSign_origin,
        congrArg (·, _) TwistCylinder.endSign_far]
    simpa only [EndLabels.sign, EndLabels.orbit, EndLabels.cover, EndLabels.turn, e] using h
  · have h2 := (h () origin mem_punctures.1).2 _ (TwistModel.isReebFlow_flow 1) _ rfl
    have hne : SaddleTube.axis 0 ≠ SaddleTube.axis (1 / 2) := fun e => by
      have := SaddleTube.axis_injOn (by norm_num) (by norm_num) e
      norm_num at this
    refine hne (Parametrisation.eq_of_eventually_mem (l := 𝓝[>] (0 : ℝ))
      (f := fun _ => SaddleTube.axis 0) (fun W hW => ?_) fun W hW => ?_)
    · exact Eventually.of_forall fun _ => subset_of_mem_nhdsSet hW rfl
    · filter_upwards [h2 W hW, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
      have h0 : ((cylinder.map (cylinder.endPoint origin (-1) (r, 0))).2,
          TwistTube.flow 1 (((1 : ℕ) : ℝ) * 1 * (0 + 1 / 2)) (SaddleTube.axis 0)) ∈ W := hr 0
      rwa [(TwistCylinder.map_endPoint hr0 0).1, TwistModel.flow_axis,
        show (0 : ℝ) + ((1 : ℕ) : ℝ) * 1 * (0 + 1 / 2) = 1 / 2 by push_cast; ring] at h0

/-! ### Orientation data and signs -/

/-- A hyperbolic orbit is the end of its simple cover alone; otherwise of every positive one. -/
theorem isEndCover_axis {s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    (IsEndCover (form s) axisSet k ↔ k = 1) ∧ (IsEndCover (form 0) axisSet k ↔ 0 < k) := by
  refine ⟨⟨fun h => h.2 (ReebOrbitSanity.isHyperbolicOrbit_axis hs), ?_⟩,
    ⟨fun h => h.1, fun h => ⟨h, fun hh => absurd hh ?_⟩⟩⟩
  · rintro rfl
    exact ⟨one_pos, fun _ => rfl⟩
  · exact ReebOrbitSanity.not_isHyperbolicOrbit_flat _

/-- Example: the twist tube has orientation data, whose framings have no unknown. -/
theorem exists_orientationData :
    ∃ d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1),
      d.start axisSet = some (SaddleTube.axis 0) ∧ d.period axisSet = 1 ∧
        d.frame axisSet = TwistStructure.field 1 ∧
        ∀ C k, (d.framing C k).m = 0 ∧ (d.framing C k).n = 0 :=
  ⟨TwistModel.orientationData, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Example: on the hyperboloid, whose one orbit is positive hyperbolic, there are orientation
data.  In their frame the potential of the simple cover is `v ↦ 2π v̄`, the framing has one
equation, and the border without equations frames nothing. -/
theorem exists_orientationData_hyperboloid :
    ∃ d : OrientationData Hyperboloid.form Hyperboloid.adaptedStructure,
      (d.framing (range Hyperboloid.circle) 1).m = 0 ∧
      (d.framing (range Hyperboloid.circle) 1).n = 1 ∧
      (∀ t, asymptoticPotential Hyperboloid.form Hyperboloid.adaptedStructure
          (d.frame (range Hyperboloid.circle)) Hyperboloid.flow (Hyperboloid.circle 0)
          (d.period (range Hyperboloid.circle)) t =
        (2 * Real.pi) • Complex.conjCLE.toContinuousLinearMap) ∧
      ¬ emptyBorder.IsFraming (endOperator Hyperboloid.form Hyperboloid.adaptedStructure
          (d.frame (range Hyperboloid.circle)) Hyperboloid.flow (Hyperboloid.circle 0)
          (d.period (range Hyperboloid.circle)))
        cylinderFields cylinderFields cylinderForms := by
  refine ⟨Hyperbolic.orientationData, rfl, rfl, Hyperbolic.asymptoticPotential_circle, fun h => ?_⟩
  change emptyBorder.IsFraming (endOperator Hyperboloid.form Hyperboloid.adaptedStructure
    Hyperbolic.radialField Hyperboloid.flow (Hyperboloid.circle 0) (2 * Real.pi)) _ _ _ at h
  rw [Hyperbolic.endOperator_circle] at h
  have h0 : (0 : CylinderField) ∈ cylinderFields :=
    mem_cylinderFields ⟨contDiff_const, fun _ _ => rfl⟩ zero_lt_one
      fun a _ _ => ⟨0, fun s t => by simp⟩
  have hex : ∀ u : CylinderField, u ∈ cylinderFields →
      cylinderOperator Hyperbolic.potential u = 0 →
      (u, (Fin.elim0 : Fin emptyBorder.m → ℝ)).1 ∈ cylinderFields ∧
        Border.extend (cylinderOperator Hyperbolic.potential) emptyBorder.ψ emptyBorder.Q
          emptyBorder.M (u, Fin.elim0) = (0, fun i => i.elim0) := fun u hu hD =>
    ⟨hu, Prod.ext (by simp only [Border.extend, hD, zero_add]
                      exact Finset.sum_eq_zero fun j _ => j.elim0) (funext fun i => i.elim0)⟩
  have h1 := (h.2.2.2.2 0 h0 fun i => i.elim0).unique
    (hex _ h0 (funext₂ fun s t => by simp [cylinderOperator]))
    (hex _ Hyperbolic.kernelField_mem (funext₂ fun s t =>
      (Hyperbolic.cylinderOperator_potential _ s t).trans (Hyperbolic.operator_kernel s t)))
  have h2 := congrFun₂ (congrArg Prod.fst h1) 0 0
  simp [Hyperbolic.kernelField, Hyperbolic.factor_zero] at h2

/-- The period of the data is the least one: on the twist tube every orientation data starts on
the axis and goes once round it, in time one. -/
theorem start_period_axis
    (d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1)) :
    (∃ a, d.start axisSet = some (SaddleTube.axis a)) ∧ d.period axisSet = 1 :=
  GaugeAnalysis.TaubesOrientation.exists_start_axis_period_eq_one d

/-- Every cover of an elliptic orbit, not the simple one alone, has its complex orientation: on
the twist tube in the frame `∂x` it is that of the empty border. -/
theorem relSign_framing_every_cover
    (d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1))
    (hf : d.frame axisSet = TwistStructure.field 1) {k : ℕ} (hk : 0 < k) :
    relSign (cylinderOperator fun _ _ => ((-(k : ℝ) : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      cylinderFields cylinderFields cylinderForms (d.framing axisSet k)
      FarFloer.Taubes.emptyBorder = 1 :=
  GaugeAnalysis.TaubesOrientation.relSign_framing_axis
    ReebOrbitSanity.not_isHyperbolicOrbit_elliptic d hf hk

/-- A framing has evenly many unknowns: on the hyperboloid in the radial frame, where the index
is odd, every orientation data has an odd number of equations. -/
theorem odd_framing_circle (d : OrientationData Hyperboloid.form Hyperboloid.adaptedStructure)
    (hs : d.start (range Hyperboloid.circle) = some (Hyperboloid.circle 0))
    (hp : d.period (range Hyperboloid.circle) = 2 * Real.pi)
    (hf : d.frame (range Hyperboloid.circle) = Hyperbolic.radialField) :
    Odd (d.framing (range Hyperboloid.circle) 1).n :=
  GaugeAnalysis.TaubesOrientation.odd_framing_circle d hs hp hf

/-- Non-example: the doubled field is a frame in no orientation data; its area is four. -/
theorem frame_ne_double
    (d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1)) :
    (show Space from d.frame axisSet (SaddleTube.axis 0)) ≠ (2 : ℝ) • basisVec 0 := fun h => by
  have hC : axisSet ∈ reebOrbits (TwistTube.twistForm 1) := by
    rw [TwistModel.reebOrbits_eq]; rfl
  have h1 : Manifold.extDeriv (𝓡 3) (TwistTube.twistForm 1) (SaddleTube.axis 0)
      ![(show Space from d.frame axisSet (SaddleTube.axis 0)),
        (show Space from TwistStructure.structureMap 1 (SaddleTube.axis 0)
          (show Space from d.frame axisSet (SaddleTube.axis 0)))] = 1 :=
    (d.isFrame _ hC).2.2 _ (mem_range_self 0)
  rw [h] at h1
  erw [(TwistCylinder.pairing_axis 1 0 _ _).1] at h1
  norm_num [basisVec] at h1

/-- The vectors of the framings vanish far out. -/
theorem framing_eventually_zero
    (d : OrientationData (TwistTube.twistForm 1) (TwistStructure.structureMap 1))
    (j : Fin (d.framing axisSet 1).m) (t : ℝ) :
    ∀ᶠ s in atTop, (d.framing axisSet 1).ψ j s t = 0 := by
  have hC : axisSet ∈ reebOrbits (TwistTube.twistForm 1) := by
    rw [TwistModel.reebOrbits_eq]; rfl
  obtain ⟨γ, -, -, hx⟩ := d.isReebOrbit _ hC
  obtain ⟨R, hR⟩ := (d.isFraming _ hC 1 ⟨one_pos, fun _ => rfl⟩ _
    (TwistModel.isReebFlow_flow 1) (γ 0) hx).2.2 j
  filter_upwards [eventually_gt_atTop |R|] with s hs
  exact hR s t ((le_abs_self R).trans_lt (hs.trans_le (le_abs_self s)))

/-- Non-example: a structure with no positive area on the planes has no orientation data. -/
theorem isEmpty_orientationData (s : ℝ) :
    IsEmpty (OrientationData (form s) fun _ => 0) ∧
      IsEmpty (OrientationData (form s) fun q => -str s q) := by
  have hC : axisSet ∈ reebOrbits (form s) := ⟨_, 1, ReebOrbitSanity.isReebOrbit_axis s, rfl⟩
  have h0 : SaddleTube.axis 0 ∈ axisSet := mem_range_self 0
  refine ⟨⟨fun d => ?_⟩, ⟨fun d => ?_⟩⟩
  · have h := (d.isFrame _ hC).2.2 _ h0
    exact one_ne_zero (h.symm.trans ((show Space [⋀^Fin 2]→L[ℝ] ℝ from
      Manifold.extDeriv (𝓡 3) (form s) (SaddleTube.axis 0)).map_coord_zero
        (m := ![(show Space from d.frame axisSet (SaddleTube.axis 0)), 0]) 1 rfl))
  · obtain ⟨-, hα, ha⟩ := d.isFrame _ hC
    have h := ha _ h0
    let v : Space := d.frame axisSet (SaddleTube.axis 0)
    have hv : v ≠ 0 := fun e => by
      have h' : Manifold.extDeriv (𝓡 3) (form s) (SaddleTube.axis 0)
          ![v, -(show Space from str s (SaddleTube.axis 0) v)] = 1 := h
      rw [e] at h'
      erw [SaddleTube.extDeriv_saddleForm] at h'
      simp at h'
    have hpos := SaddleStructure.extDeriv_structureMap_pos s _ v (hα _) hv
    have h' : Manifold.extDeriv (𝓡 3) (form s) (SaddleTube.axis 0)
        ![v, -(show Space from str s (SaddleTube.axis 0) v)] = 1 := h
    obtain ⟨w, hw⟩ : ∃ w : Space, (show Space from str s (SaddleTube.axis 0) v) = w := ⟨_, rfl⟩
    rw [hw] at h'
    replace hpos : 0 < Manifold.extDeriv (𝓡 3) (form s) (SaddleTube.axis 0) ![v, w] :=
      hw ▸ hpos
    erw [SaddleTube.extDeriv_saddleForm] at h' hpos
    simp [SaddleTube.axis] at h' hpos
    linarith

/-- Non-example: the flat tube has no orientation data, as its axis is degenerate and not
hyperbolic. -/
theorem isEmpty_orientationData_flat : IsEmpty (OrientationData (form 0) (str 0)) := by
  refine ⟨fun d => ?_⟩
  have hC : axisSet ∈ reebOrbits (form 0) := ⟨_, 1, ReebOrbitSanity.isReebOrbit_axis 0, rfl⟩
  obtain ⟨γ, hγ, hr, hx⟩ := d.isReebOrbit _ hC
  obtain ⟨c, hc⟩ : γ 0 ∈ axisSet := hr ▸ mem_range_self 0
  obtain ⟨hs, -, ha⟩ := d.isFrame _ hC
  have hflow : ∀ a, SaddleTube.flow 0 a (SaddleTube.axis c) = SaddleTube.axis (c + a) := fun a => by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [SaddleTube.flow, SaddleTube.axis]
  refine FlatTube.not_isCanonicalFraming hs (fun a => ha _ (mem_range_self a)) (c := c)
    (τ := ((1 : ℕ) : ℝ) * d.period axisSet) ?_ (d.framing axisSet 1)
    (d.isCanonical _ hC (ReebOrbitSanity.not_isHyperbolicOrbit_flat _) 1 one_pos _
      ((ReebOrbitSanity.isReebFlow_saddle_iff 0 _).2 rfl) _ (hc ▸ hx))
  obtain ⟨-, ht, hp, -⟩ := hγ
  have hfl : IsReebFlow (form 0) (SaddleTube.flow 0) :=
    (ReebOrbitSanity.isReebFlow_saddle_iff 0 _).2 rfl
  have hlam : γ (d.period axisSet) = SaddleTube.flow 0 (d.period axisSet) (γ 0) :=
    congrFun (Reeb.trajectory_eq (SaddleTube.isContactForm_saddleForm 0) hfl ht (hfl.2.2 (γ 0))
      (hfl.2.1 (γ 0)).symm) _
  rw [Nat.cast_one, one_mul, ← hflow, hc, ← hlam]
  simpa using hp 0

/-! ### Translation and complex framings -/

/-- A constant map of the sphere, without punctures. -/
abbrev constantMap : Unit → Parametrisation SolidTube :=
  fun _ => { Domain := OnePoint ℂ, punctures := ∅, map := fun _ => (0, SaddleTube.axis 0) }

/-- Along a constant map translation is the height: the border that reads off the height has the
positive signs on it, and the opposite border the negative ones. -/
theorem hasSignOnTranslation_constant (σ : ℤ) :
    (HasSignOnTranslation areaForm (str 0) constantMap
        ⟨0, 1, Fin.elim0, fun η _ => (η () origin).1, 0⟩ σ ↔ 0 < σ) ∧
      (HasSignOnTranslation areaForm (str 0) constantMap
        ⟨0, 1, Fin.elim0, fun η _ => -(η () origin).1, 0⟩ σ ↔ σ < 0) := by
  have key : (translationField areaForm (str 0) constantMap () origin).1 = 1 := by
    have h : ∀ h : ℂ, curveDeriv (constantMap ()) origin h = 0 := fun h => by
      simp [curveDeriv, Parametrisation.heightDeriv, Parametrisation.projDeriv, mfderiv_const]
      rfl
    simp [translationField, normalPart, h]
  constructor
  · change (∀ _ : Fin 1,
      0 < (σ : ℝ) * (translationField areaForm (str 0) constantMap () origin).1) ↔ _
    rw [forall_const, key, mul_one, Int.cast_pos]
  · change (∀ _ : Fin 1,
      0 < (σ : ℝ) * -(translationField areaForm (str 0) constantMap () origin).1) ↔ _
    rw [forall_const, key, mul_neg_one, neg_pos, Int.cast_lt_zero]

/-- Example: along the plane in the hyperboloid the complex linear part of the normal operator is
bijective, so that the empty border is a complex framing.  The height at the origin, a framing of
the normal operator itself, is none. -/
theorem isComplexNormalFraming_plane :
    IsComplexNormalFraming Hyperboloid.form Hyperboloid.adaptedStructure
        HyperboloidPlane.planeCurve ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ ∧
      ¬ IsComplexNormalFraming Hyperboloid.form Hyperboloid.adaptedStructure
        HyperboloidPlane.planeCurve HyperboloidPlane.heightBorder := by
  obtain ⟨P⟩ := HyperboloidPlane.nonempty_planeChart_plane
  have : ∀ k, IsManifold 𝓘(ℂ) ω (HyperboloidPlane.planeCurve k).Domain := fun _ =>
    Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  exact ⟨HyperboloidPlane.isComplexNormalFraming_empty fun _ => P, fun h =>
    one_ne_zero (HyperboloidPlane.IsFraming.eq_of_complex h.isFraming_and_even.1)⟩

open HyperboloidPlane HyperboloidPlane.PlaneChart in
/-- **The complex orientation of the plane**: along the plane in the hyperboloid every complex framing
gives the orientation of the empty border. -/
theorem complexOrientation_plane {c : Border (SectionAlong planeCurve) (FormAlong planeCurve)}
    (hc : IsComplexNormalFraming Hyperboloid.form Hyperboloid.adaptedStructure planeCurve c) :
    relSign (normalOperator Hyperboloid.form Hyperboloid.adaptedStructure planeCurve 1)
      (normalSections Hyperboloid.form Hyperboloid.adaptedStructure planeCurve)
      (normalTargets Hyperboloid.form Hyperboloid.adaptedStructure planeCurve)
      (normalForms planeCurve) c ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ = 1 := by
  obtain ⟨P⟩ := nonempty_planeChart_plane
  have : ∀ k, IsManifold 𝓘(ℂ) ω (planeCurve k).Domain := fun _ =>
    Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  have hI : ∀ {h}, IsPlaneSection h → IsPlaneSection fun w => Complex.I * h w := fun hh => by
    obtain ⟨hc, δ, hδ, C, hC⟩ := hh
    exact ⟨contDiff_const.mul hc, δ, hδ, C, fun w => by simpa using hC w⟩
  have hI' : ∀ {h}, IsPlaneTarget h → IsPlaneTarget fun w => Complex.I * h w := fun hh => by
    obtain ⟨hc, δ, hδ, C, hC⟩ := hh
    exact ⟨contDiff_const.mul hc, δ, hδ, C, fun w => by simpa using hC w⟩
  refine FarTopology.InstantonClosed.relSign_eq_one_of_isComplexFraming
    (U0 := sectionSpace (u := planeCurve) fun _ => P)
    (T0 := targetSpace (u := planeCurve) fun _ => P)
    (isLinearMap_normalOperator (fun _ => P) 1) ?_ ?_ ⟨fun g g' => ?_, fun c g => ?_⟩ ?_ ?_ hc
    (isComplexNormalFraming_empty fun _ => P)
  · intro η hη
    obtain ⟨h, hh, rfl⟩ := (mem_sectionSpace fun _ => P).1 hη
    rw [rotateSection_sectionOf]
    exact sectionOf_mem _ (hI hh)
  · intro η hη
    obtain ⟨h, hh, rfl⟩ := (mem_sectionSpace fun _ => P).1 hη
    rw [rotateSection_sectionOf, normalOperator_eq_switched _ 1 (hI hh),
      normalOperator_eq_switched _ 1 hh, rotateForm_formOf]
    exact congrArg _ (funext fun w => switchedEquation_one_I (hh.1.differentiable (by simp)) w)
  · exact funext fun k => funext fun z => ContinuousLinearMap.comp_add _ _ _
  · exact funext fun k => funext fun z => ContinuousLinearMap.comp_smul _ _ _
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := (mem_targetSpace fun _ => P).1 hg
    rw [rotateForm_formOf]
    exact (mem_targetSpace fun _ => P).2 ⟨_, hI' hf, rfl⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := (mem_targetSpace fun _ => P).1 hg
    rw [rotateForm_formOf, rotateForm_formOf, ← neg_one_smul ℝ (formOf (fun _ => P) f), ← formOf_smul]
    exact congrArg _ (funext fun w => by rw [← mul_assoc, Complex.I_mul_I]; simp)

open HyperboloidPlane in
/-- Example: along the plane a form and its multiple by `i` with the real and the imaginary part of
a complex linear equation are a complex framing.  With the sign of the second unknown or of the
second equation reversed the border is a framing still, but it is not complex. -/
theorem isComplexNormalFraming_signedBorder :
    ∃ (ψ : FormAlong planeCurve) (q : SectionAlong planeCurve → ℂ),
      IsComplexNormalFraming Hyperboloid.form Hyperboloid.adaptedStructure planeCurve
        (Supplements.signedBorder ψ q 1 1) ∧
      ∀ b ∈ ({Supplements.signedBorder ψ q (-1) 1, Supplements.signedBorder ψ q 1 (-1)} :
          Set (Border (SectionAlong planeCurve) (FormAlong planeCurve))),
        b.IsFraming (normalOperator Hyperboloid.form Hyperboloid.adaptedStructure planeCurve 1)
          (normalSections Hyperboloid.form Hyperboloid.adaptedStructure planeCurve)
          (normalTargets Hyperboloid.form Hyperboloid.adaptedStructure planeCurve)
          (normalForms planeCurve) ∧
        ¬ IsComplexNormalFraming Hyperboloid.form Hyperboloid.adaptedStructure planeCurve b := by
  obtain ⟨ψ, q, -, hq, hs⟩ := Supplements.exists_signedBorder
  have h1 : (((1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
  have h2 : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
  refine ⟨ψ, q, ⟨1, 1, fun _ => ψ, fun η _ => q η, 0, ?_, fun η hη _ => hq η hη,
    h1 ▸ (hs 1 1).1⟩, ?_⟩
  · refine congrArg
      (fun z => (⟨2, 2, z⟩ : Border (SectionAlong planeCurve) (FormAlong planeCurve)))
      (Prod.ext (funext fun j => ?_) (Prod.ext (funext fun η => funext fun i => ?_)
        (Matrix.ext fun i j => ?_)))
    · fin_cases j
      · rfl
      · exact one_smul ℝ _
    · fin_cases i
      · rfl
      · exact one_mul _
    · fin_cases i <;> fin_cases j <;> simp [Fin.modNat]
  · rintro b (rfl | rfl)
    · have h := hs (-1) 1
      rw [h1, h2] at h
      exact ⟨h.1, fun hc => absurd (h.2.symm.trans (complexOrientation_plane hc)) (by decide)⟩
    · have h := hs 1 (-1)
      rw [h1, h2] at h
      exact ⟨h.1, fun hc => absurd (h.2.symm.trans (complexOrientation_plane hc)) (by decide)⟩

/-- **The complex orientation**: along immersed holomorphic curves in a closed manifold with
nondegenerate orbits there are complex framings, all of them give one orientation, and the opposite
of one is none. -/
theorem complexOrientation {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) {ι : Type} [Finite ι] {u : ι → Parametrisation M}
    (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) :
    (∃ c, IsComplexNormalFraming α J u c) ∧ ∀ c, IsComplexNormalFraming α J u c →
      (∀ c', IsComplexNormalFraming α J u c' → relSign (normalOperator α J u 1)
        (normalSections α J u) (normalTargets α J u) (normalForms u) c c' = 1) ∧
      ∀ i, ¬ IsComplexNormalFraming α J u (c.negRow i) := by
  refine ⟨exists_isComplexNormalFraming hα hn hJ hu hi, fun c hc => ⟨fun c' =>
    hc.relSign_eq_one hα hn hJ hu hi, fun i hc' => ?_⟩⟩
  have h1 := hc'.relSign_eq_one hα hn hJ hu hi hc
  have h2 := hc.relSign_eq_one hα hn hJ hu hi hc
  obtain ⟨-, F, hF⟩ := isLinearOn_normalOperator hα hn hJ hu hi 1
  rw [← hF] at h1 h2
  rw [relSign_negRow_left (fun _ => neg_mem_normalForms) F.zero_mem
    (fun a ha b hb => F.sub_mem ha hb), h2] at h1
  exact absurd h1 (by decide)

/-! ### Coherent orientations -/

/-- The empty family in the tube. -/
abbrev noCurves : Empty → Parametrisation SolidTube := Empty.elim

/-- The empty border. -/
def noBorder : Border (SectionAlong noCurves) (FormAlong noCurves) :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- The empty border gives the coherent orientation of the empty family. -/
theorem isCoherentOrientation_noCurves : IsCoherentOrientation data noCurves noBorder := by
  have hU : normalSections areaForm (str 0) noCurves = (⊤ : Submodule ℝ (SectionAlong noCurves)) :=
    Set.eq_univ_of_forall fun η k => k.elim
  have hT : normalTargets areaForm (str 0) noCurves = (⊤ : Submodule ℝ (FormAlong noCurves)) :=
    Set.eq_univ_of_forall fun f k => k.elim
  let D : SectionAlong noCurves → FormAlong noCurves := fun _ k => k.elim
  have hD : ∀ s, normalOperator areaForm (str 0) noCurves s = D :=
    fun s => funext fun η => funext fun k => k.elim
  have hlin : IsLinearMap ℝ fun η : (⊤ : Submodule ℝ (SectionAlong noCurves)) => D η :=
    ⟨fun _ _ => funext fun k => k.elim, fun _ _ => funext fun k => k.elim⟩
  have hf : noBorder.IsFraming D (⊤ : Submodule ℝ (SectionAlong noCurves))
      (⊤ : Submodule ℝ (FormAlong noCurves)) (normalForms noCurves) :=
    ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, fun f _ y => ⟨(fun k => k.elim, fun j => j.elim0),
        ⟨Submodule.mem_top, Prod.ext (funext fun k => k.elim) (funext fun i => i.elim0)⟩,
        fun x _ => Prod.ext (funext fun k => k.elim) (funext fun j => j.elim0)⟩⟩
  refine ⟨fun k => k.elim, ⟨0, rfl⟩, by rwa [hD, hU, hT], fun k => k.elim, [], [], noBorder,
    fun k => k.elim, ⟨List.nodup_nil, fun e => e.1.elim, List.Pairwise.nil⟩,
    ⟨List.nodup_nil, fun e => e.1.elim, List.Pairwise.nil⟩,
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, ?_, fun _ _ i => i.elim0, by rwa [hD, hU, hT]⟩,
    Eventually.of_forall fun T => ?_⟩
  · exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun j => j.elim0)
      (Prod.ext (funext fun _ => funext fun i => i.elim0) (Matrix.ext fun i => i.elim0))))))
  · simp only [hD, hU, hT]
    exact ⟨fun _ _ => IsLinearOn.of_isLinearMap hlin, 0, ![0, 1], fun _ => noBorder, rfl, rfl,
      Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp, fun _ _ _ => hf,
      fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩, by
        have h1 := relSign_self hf Submodule.mem_top Submodule.mem_top (funext fun k => k.elim)
        simp only [Submodule.top_coe] at h1
        simp [h1]⟩

/-- Example: the normal operator of the trivial cylinder over the elliptic axis is bijective and
complex linear, and the empty border gives its coherent orientation. -/
theorem isCoherentOrientation_cylinder :
    IsCoherentOrientation TwistModel.orientationData cyl TwistCylinder.emptyAlong := by
  have h0 : TwistCylinder.emptyAlong.m = 0 ∧ TwistCylinder.emptyAlong.n = 0 := ⟨rfl, rfl⟩
  refine isCoherentOrientation_iff.2 ⟨fun _ => TwistCylinder.isCurve_cylinder 1,
    fun _ _ => TwistCylinder.injective_curveDeriv, ⟨0, rfl⟩,
    TwistCylinder.isFraming_of_level_zero h0 _, TwistCylinder.endLabels Unit, _, _,
    TwistCylinder.emptyAlong, TwistCylinder.isOrderedLabelling_endLabels,
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, TwistCylinder.eq_of_level_zero h0 ⟨rfl, rfl⟩,
      fun _ _ i => i.elim0, TwistCylinder.isFraming_of_level_zero h0 _⟩, 0, fun T _ => ?_⟩
  exact TwistCylinder.transportSign_of_level_zero (TwistCylinder.withEnds_level _ _ h0 _)
    (TwistCylinder.withEnds_level _ _ h0 _) _

/-- Example: along the plane in the hyperboloid the coherent orientation is the one that reads the
height at the origin downwards, and not upwards, for the data in which the end at the circle reads
the real part in the radial frame. -/
theorem isCoherentOrientation_plane :
    IsCoherentOrientation Hyperbolic.orientationData HyperboloidPlane.planeCurve
        (HyperboloidPlane.heightBorder.negRow (0 : Fin 1)) ∧
      ¬ IsCoherentOrientation Hyperbolic.orientationData HyperboloidPlane.planeCurve
        HyperboloidPlane.heightBorder :=
  HyperboloidPlane.isCoherentOrientation_heightBorder

/-- Non-example: on the area tube, where the punctures of the cylinder are no ends, it has no
coherent orientation. -/
theorem not_isCoherentOrientation_area (b : Border (SectionAlong cyl) (FormAlong cyl)) :
    ¬ IsCoherentOrientation data cyl b := by
  rintro ⟨-, -, -, lab, -, -, -, h, -⟩
  obtain ⟨-, γ, T, c, hγ, -⟩ := (h () far mem_punctures.2).1
  exact notMem_reebOrbits _ ⟨γ, T, hγ, rfl⟩

section Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

variable (α J) in
/-- The immersed curves `u` parametrise the current `𝒞` from `p` to `m`, admissible orbit sets of a
contact form with nondegenerate orbits. -/
def IsImmersed (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (u : ↥𝒞.support → Parametrisation M) :
    Prop :=
  (∃ o : Manifold.Orientation (𝓡 3) M, IsContactForm o α) ∧ IsNondegenerateReeb α ∧
    IsCompatibleStructure α J ∧ IsAdmissibleOrbitSet α p ∧ IsAdmissibleOrbitSet α m ∧
    Parametrises α J p m 𝒞 u ∧ ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)

/-- The data `d'` differ from `d` in the order of the orbits alone, and for the ends with the labels
`lab` the neighbouring negative ends `x` and `y` change places. -/
def IsExchange {ι : Type} {u : ι → Parametrisation M} (d d' : OrientationData α J)
    (lab : EndLabels u) (x y : Σ k, (u k).Domain) : Prop :=
  (d'.start = d.start ∧ d'.period = d.period ∧ d'.frame = d.frame ∧ d'.framing = d.framing) ∧
    lab.IsLabelling d ∧ (∃ L, lab.IsListing d 1 L ∧ lab.IsListing d' 1 L) ∧
    ∃ L L', lab.IsListing d (-1) (L ++ x :: y :: L') ∧ lab.IsListing d' (-1) (L ++ y :: x :: L')

variable [CompactSpace M] [T2Space M] {d : OrientationData α J} {p m : Set M →₀ ℕ}
  {𝒞 : Set (ℝ × M) →₀ ℕ} {u : ↥𝒞.support → Parametrisation M} (hu : IsImmersed α J p m 𝒞 u)
include hu

/-- **The coherent orientation is one orientation**: between admissible orbit sets of a closed
manifold with nondegenerate orbits some framing of immersed curves gives it, exactly those framings
do that give the same orientation, and exactly one of two opposite ones does. -/
theorem coherentOrientation (h𝒞 : 𝒞 ≠ 0) :
    ∃ b, IsCoherentOrientation d u b ∧ ∀ b' : Border (SectionAlong u) (FormAlong u),
      b'.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
        (normalForms u) → Even b'.m → 0 < b'.n →
      (IsCoherentOrientation d u b' ↔ relSign (normalOperator α J u 0) (normalSections α J u)
        (normalTargets α J u) (normalForms u) b b' = 1) ∧
      ∀ i, IsCoherentOrientation d u (b'.negRow i) ↔ ¬ IsCoherentOrientation d u b' := by
  obtain ⟨⟨o, hα⟩, hn, hJ, hp, hm, hu, hi⟩ := hu
  obtain ⟨b, hb⟩ := exists_isCoherentOrientation (d := d) hα hn hJ hp hm hu hi h𝒞
  exact ⟨b, hb, fun b' hb' he h0 => ⟨hb.iff_relSign_eq_one hα hn hJ hp hm hu hi hb' he h0,
    isCoherentOrientation_negRow_iff hα hn hJ hp hm hu hi hb' he⟩⟩

/-- **The order of the ends**: the coherent orientation is reversed when two neighbouring negative
ends at hyperbolic orbits, whose framings have odd numbers of equations, change places. -/
theorem isCoherentOrientation_exchange {d' : OrientationData α J} {lab : EndLabels u}
    {x y : Σ k, (u k).Domain} (hd : IsExchange d d' lab x y)
    (hx : Odd (d.framing (lab.orbit x.1 x.2) (lab.cover x.1 x.2)).n)
    (hy : Odd (d.framing (lab.orbit y.1 y.2) (lab.cover y.1 y.2)).n)
    {b : Border (SectionAlong u) (FormAlong u)} (h : IsCoherentOrientation d u b) (i : Fin b.n) :
    IsCoherentOrientation d' u (b.negRow i) := by
  obtain ⟨⟨o, hα⟩, hn, hJ, hp, hm, hu, hi⟩ := hu
  obtain ⟨hd, hl, ⟨pos, hpos, hpos'⟩, L, L', hneg, hneg'⟩ := hd
  exact h.exchange hα hn hJ hp hm hu hi hd hl hneg hneg' hpos hpos' hx hy i

/-- **Each regular current of index one has exactly one sign**: the sign on its translation of
any coherent framing with one equation. -/
theorem existsUnique_hasCurrentSign (hs : ∀ f ∈ normalTargets α J u, ∃ η ∈ normalSections α J u,
      normalOperator α J u 0 η = f) {f : Border (SectionAlong u) (FormAlong u)}
    (hf : f.IsFraming (normalOperator α J u 0) (normalSections α J u) (normalTargets α J u)
      (normalForms u)) (h1 : f.n = f.m + 1) (h0 : translationField α J u ≠ 0) :
    ∃ σ, HasCurrentSign d p m 𝒞 σ ∧ ∀ b, IsCoherentOrientation d u b → b.m = 0 → b.n = 1 →
      ∀ τ, IsUnit τ → (HasSignOnTranslation α J u b τ ↔ τ = σ) := by
  obtain ⟨⟨o, hα⟩, hn, hJ, hp, hm, hu, hi⟩ := hu
  obtain ⟨b, hb⟩ := exists_isTranslationBorder hα hn hJ hu.isCurve hi hs hf h1 h0
  obtain ⟨σ, hσ, -⟩ := FarFloer.Taubes.existsUnique_hasCurrentSign hα hn hJ d hp hm hu hi hb
  refine ⟨σ, hσ, fun b' hb' hm' hn' τ hτ =>
    ⟨fun h => hσ.2 τ ⟨hτ, u, b', hu, hb', hm', hn', h⟩, ?_⟩⟩
  rintro rfl
  obtain ⟨τ', hτ', h⟩ := exists_hasSignOnTranslation hα hn hJ hu.isCurve hi hb'.2.2.1 hm' hn' h0
  exact hσ.2 τ' ⟨hτ', u, b', hu, hb', hm', hn', h⟩ ▸ h

end Closed

/-- **The coherent orientation depends on the orientations of the ends**: when the framing of a
hyperbolic orbit `C` is reversed, it stays for curves with an even number of ends there and is
reversed for curves with an odd number. -/
theorem isCoherentOrientation_reversal {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (d : OrientationData α J)
    {C : Set M} (hC : IsHyperbolicOrbit α C) (i : Fin (d.framing C 1).n) {p m : Set M →₀ ℕ}
    (hp : p C ≤ 1) (hm : m C ≤ 1) {𝒞 : Set (ℝ × M) →₀ ℕ} {u : ↥𝒞.support → Parametrisation M}
    (hu : Parametrises α J p m 𝒞 u) {b : Border (SectionAlong u) (FormAlong u)}
    (h : IsCoherentOrientation d u b) :
    (Even (p C + m C) → IsCoherentOrientation (d.reverseAt C hC i) u b) ∧
      (Odd (p C + m C) → ∀ j, IsCoherentOrientation (d.reverseAt C hC i) u (b.negRow j)) :=
  (d.isReversalAt_reverseAt C hC i).isCoherentOrientation hu hp hm h

/-! ### Signs of currents -/

/-- Reversing an equation in the framing of a hyperbolic orbit `C` multiplies a sign by minus one
to the power of the two multiplicities of `C`, when each is at most one. -/
theorem hasCurrentSign_reversal {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (d : OrientationData α J)
    {C : Set M} (hC : IsHyperbolicOrbit α C) (i : Fin (d.framing C 1).n) {p m : Set M →₀ ℕ}
    (hp : p C ≤ 1) (hm : m C ≤ 1) {𝒞 : Set (ℝ × M) →₀ ℕ} {σ : ℤ}
    (h : HasCurrentSign d p m 𝒞 σ) :
    (d.reverseAt C hC i).framing C 1 = (d.framing C 1).negRow i ∧
      HasCurrentSign (d.reverseAt C hC i) p m 𝒞 ((-1) ^ (p C + m C) * σ) := by
  refine ⟨?_, (d.isReversalAt_reverseAt C hC i).hasCurrentSign hp hm h⟩
  classical
  exact if_pos ⟨rfl, rfl⟩

/-- A sign is one or minus one and comes with a current between the orbit sets. -/
theorem hasCurrentSign_spec {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d : OrientationData α J}
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {σ : ℤ} (h : HasCurrentSign d p m 𝒞 σ) :
    (σ = 1 ∨ σ = -1) ∧ IsCurrent α J p m 𝒞 := by
  obtain ⟨⟨hσ, u, -, hu, -⟩, -⟩ := h
  obtain ⟨P, N, h1, h2, h3⟩ := hu.exists_ends
  exact ⟨Int.isUnit_iff.1 hσ, u, hu.isCurve, hu.image_eq, P, N, h1, h2, h3⟩

/-- A current has one sign at most, whatever parametrisation, labels and borders give it. -/
theorem hasCurrentSign_unique {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d : OrientationData α J}
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {σ σ' : ℤ} (h : HasCurrentSign d p m 𝒞 σ)
    (h' : HasCurrentSign d p m 𝒞 σ') : σ = σ' :=
  h'.2 σ h.1

/-- **Signs multiply over components**: a current keeps its sign when curves without hyperbolic ends
are joined to it whose normal operator is bijective and has the coherent orientation of the empty
border. -/
theorem hasCurrentSign_add {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {d : OrientationData α J}
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {p m p' m' : Set M →₀ ℕ} {𝒞 𝒯 : Set (ℝ × M) →₀ ℕ}
    {v : ↥𝒯.support → Parametrisation M} (hv : Parametrises α J p' m' 𝒯 v)
    {e : Border (SectionAlong v) (FormAlong v)} (he : IsCoherentOrientation d v e)
    (h0 : e.m = 0 ∧ e.n = 0) (hd : Disjoint 𝒞.support 𝒯.support)
    (hell : ∀ C ∈ p'.support ∪ m'.support, ¬ IsHyperbolicOrbit α C) {σ ρ : ℤ}
    (h : HasCurrentSign d p m 𝒞 σ) (hρ : HasCurrentSign d (p + p') (m + m') (𝒞 + 𝒯) ρ) : ρ = σ := by
  obtain ⟨-, h2, -, hf, lab, neg, pos, c, hl, hc, hg⟩ := isCoherentOrientation_iff.1 he
  exact (eq_mul_of_hasCurrentSign_add hφ h ⟨isUnit_one, v, hv, h2, lab, neg, pos, e, c, hl, h0.1,
    h0.2, hf, hc, hg⟩ hd hell hρ).trans (mul_one σ)

/-- A current keeps its sign when the trivial cylinder over the elliptic axis of the twist tube is
joined to it. -/
theorem hasCurrentSign_add_cylinder (p m : Set SolidTube →₀ ℕ) (𝒞 : Set (ℝ × SolidTube) →₀ ℕ)
    (hd : univ ×ˢ axisSet ∉ 𝒞.support) {σ ρ : ℤ}
    (h : HasCurrentSign TwistModel.orientationData p m 𝒞 σ)
    (hρ : HasCurrentSign TwistModel.orientationData (p + Finsupp.single axisSet 1)
      (m + Finsupp.single axisSet 1) (𝒞 + Finsupp.single (univ ×ˢ axisSet) 1) ρ) : ρ = σ :=
  (hρ.2 σ (TwistCylinder.isGivenSign_add_cylinder h.1 hd)).symm

/-- **The sign is invariant under translation**: a current and its translates have the same signs,
on every manifold and for all orientation data. -/
theorem hasCurrentSign_translate {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} (d : OrientationData α J)
    (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (c : ℝ) (σ : ℤ) :
    HasCurrentSign d p m (translate c 𝒞) σ ↔ HasCurrentSign d p m 𝒞 σ :=
  hasCurrentSign_translate_iff c

/-- **A current with a sign**: on the hyperboloid every translate of the plane has the sign minus
one for the data in which the end at the circle reads the real part in the radial frame, and not
the sign one. -/
theorem hasCurrentSign_plane (c : ℝ) :
    HasCurrentSign Hyperbolic.orientationData (Finsupp.single (range Hyperboloid.circle) 1) 0
        (translate c Hyperboloid.planeCurrent) (-1) ∧
      ¬ HasCurrentSign Hyperbolic.orientationData (Finsupp.single (range Hyperboloid.circle) 1) 0
        (translate c Hyperboloid.planeCurrent) 1 :=
  ⟨HyperboloidPlane.hasCurrentSign_translate c, fun h => by
    have := (HyperboloidPlane.hasCurrentSign_translate c).2 1 h.1
    omega⟩

/-- The opposite orientation of the circle gives the plane the sign one. -/
theorem hasCurrentSign_plane_reversed (c : ℝ) :
    HasCurrentSign (Hyperbolic.orientationData.reverseAt (range Hyperboloid.circle)
        Hyperboloid.isHyperbolicOrbit_circle
        (show Fin (Hyperbolic.orientationData.framing (range Hyperboloid.circle) 1).n from
          (0 : Fin 1)))
      (Finsupp.single (range Hyperboloid.circle) 1) 0 (translate c Hyperboloid.planeCurrent) 1 := by
  have h := (hasCurrentSign_reversal Hyperbolic.orientationData
    Hyperboloid.isHyperbolicOrbit_circle
    (show Fin (Hyperbolic.orientationData.framing (range Hyperboloid.circle) 1).n from
      (0 : Fin 1))
    (p := Finsupp.single (range Hyperboloid.circle) 1) (m := 0) (by simp) (by simp)
    (hasCurrentSign_plane c).1).2
  simpa using h

/-- What is carried to an end is a target of the normal operator: along translates of the plane in
the hyperboloid, whose normal planes are not the contact planes, its values are normal. -/
theorem carryTarget_normal_translates {ι : Type*}
    {u : ι → Parametrisation Manifold3.RadialForm.Space3}
    (P : ∀ k, HyperboloidPlane.PlaneChart (u k))
    (d : OrientationData Hyperboloid.form Hyperboloid.adaptedStructure) (lab : EndLabels u)
    (e : Σ k, (u k).Domain) (T : ℝ) (f : CylinderField) {z : (u e.1).Domain}
    (hz : z ∈ (u e.1).interior) (h : ℂ) :
    normalPart Hyperboloid.form Hyperboloid.adaptedStructure (u e.1) z
        (lab.carryTarget d e T f e.1 z h) = lab.carryTarget d e T f e.1 z h :=
  GaugeAnalysis.TaubesOrientation.normalPart_carryTarget P d lab e T f hz h

/-- Non-example: no choices give the empty current a sign, as it has no translation. -/
theorem not_isGivenSign_zero (p m : Set SolidTube →₀ ℕ) (σ : ℤ) :
    ¬ IsGivenSign data p m 0 σ ∧ ¬ HasCurrentSign data p m 0 σ := by
  have h : ¬ IsGivenSign data p m 0 σ := by
    rintro ⟨-, u, b, -, ⟨-, -, hb, -⟩, hm, hn, -⟩
    obtain ⟨k, -⟩ := hb.2.1 (Fin.cast hn.symm 0)
    exact Finsupp.mem_support_iff.1 k.2 rfl
  exact ⟨h, fun h' => h h'.1⟩

end FarFloer.Taubes.OrientationSanity

end
