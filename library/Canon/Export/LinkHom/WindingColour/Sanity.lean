/-
Tests for winding numbers and winding colours.
-/
import Canon.Export.LinkHom.WindingColour
import Canon.Diagram.Presents.Sanity
import Canon.Lemmas.Diagram.PlaneAngle
import Canon.Lemmas.Diagram.PlanePictures
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for winding colours

* A winding number exists about every point off the curve and is unique; the colour is unique.
* The round circle winds once about its inside and not about the outside: just left of it the
  parity is odd counterclockwise and even clockwise.  So the unknot has the colour `true` in every
  frame that draws it as the counterclockwise circle, and `false` drawn clockwise.
* Two nested counterclockwise circles have opposite parities, the inner one even: the other
  circles count, by the number of them around the strand.
* The figure eight with one crossing: the darts are coloured `false` on the lobe run clockwise
  and `true` on the lobe run counterclockwise.
-/

noncomputable section

namespace Export.WindingColourSanity

open Diagram Diagram.Example Filter Topology Real
open scoped Manifold

variable {n : ℕ} {D : PlaneDiagram n} {i : Fin n} {q : EuclideanSpace ℝ (Fin 2)}

/-- The winding number is unique. -/
theorem isWindingNumber_unique {k k' : ℤ} (h : IsWindingNumber D i q k)
    (h' : IsWindingNumber D i q k') : k = k' := by
  obtain ⟨hq, θ, hc, hθ, hk⟩ := h
  obtain ⟨-, θ', hc', hθ', hk'⟩ := h'
  have key : ∀ t, ∃ m : ℤ, θ t - θ' t = 2 * π * m := by
    intro t
    have e := (hθ t).symm.trans (hθ' t)
    have hne : ‖D i t - q‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hq t))
    have e' := smul_right_injective _ hne e
    have e0 : cos (θ t) = cos (θ' t) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e'
    have e1 : sin (θ t) = sin (θ' t) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e'
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e0 e1)
  choose m hm using key
  have hcast : Continuous fun t => ((m t : ℤ) : ℝ) := by
    have : (fun t => ((m t : ℤ) : ℝ)) = fun t => (θ t - θ' t) / (2 * π) := funext fun t => by
      rw [hm t]; field_simp
    rw [this]
    fun_prop
  have hmc : Continuous m := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hcast
  have e := PreconnectedSpace.constant inferInstance hmc (x := 2 * π) (y := 0)
  have h1 : 2 * π * ((k : ℝ) - k') = 0 := by
    have := hm (2 * π)
    rw [hk, hk', e] at this
    linear_combination this - hm 0
  have : (k : ℝ) - k' = 0 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  exact_mod_cast sub_eq_zero.1 this

/-- About every point off the curve there is a winding number. -/
theorem exists_isWindingNumber (hq : ∀ t, D i t ≠ q) : ∃ k, IsWindingNumber D i q k := by
  let z : ℝ → ℂ := fun t => ⟨(D i t - q) 0, (D i t - q) 1⟩
  have hzc : Continuous z := by
    have hD : Continuous (D i) := (D.contDiff i).continuous
    have : z = fun t => Complex.equivRealProdCLM.symm ((D i t - q) 0, (D i t - q) 1) :=
      funext fun t => by apply Complex.ext <;> simp [z]
    rw [this]
    fun_prop
  have hnorm : ∀ t, ‖z t‖ = ‖D i t - q‖ := fun t => by
    rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.normSq_apply]
    simp [z, sq]
  have hpos : ∀ t, 0 < ‖z t‖ := fun t => by
    rw [hnorm]; exact norm_pos_iff.2 (sub_ne_zero.2 (hq t))
  have hu : ∀ t, ((‖z t‖⁻¹ : ℝ) : ℂ) * z t ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (hpos t).ne']
  have huc : Continuous fun t => ((‖z t‖⁻¹ : ℝ) : ℂ) * z t :=
    (Complex.continuous_ofReal.comp
      ((continuous_norm.comp hzc).inv₀ fun t => (hpos t).ne')).mul hzc
  let f : C(ℝ, Circle) := ⟨fun t => ⟨_, hu t⟩, huc.subtype_mk hu⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 e₀ he₀
  have hθt : ∀ t, Circle.exp (θ t) = f t := fun t => congrFun hθ t
  have hper : f (2 * π) = f 0 := Subtype.ext (by
    show ((‖z (2 * π)‖⁻¹ : ℝ) : ℂ) * z (2 * π) = ((‖z 0‖⁻¹ : ℝ) : ℂ) * z 0
    rw [show z (2 * π) = z 0 by simp only [z, (D.periodic' i).eq]])
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hθt (2 * π)).trans (hper.trans (hθt 0).symm))
  refine ⟨k, hq, θ, θ.continuous, fun t => ?_, by rw [hk]; ring⟩
  have e : (Complex.exp (θ t * Complex.I)) = ((‖z t‖⁻¹ : ℝ) : ℂ) * z t :=
    congrArg Subtype.val (hθt t)
  have e0 : cos (θ t) = ‖z t‖⁻¹ * (z t).re := by
    simpa [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re e
  have e1 : sin (θ t) = ‖z t‖⁻¹ * (z t).im := by
    simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im e
  rw [← hnorm]
  ext j
  fin_cases j
  · show (z t).re = ‖z t‖ * cos (θ t)
    rw [e0, mul_inv_cancel_left₀ (hpos t).ne']
  · show (z t).im = ‖z t‖ * sin (θ t)
    rw [e1, mul_inv_cancel_left₀ (hpos t).ne']

/-- The parity on the left is unique. -/
theorem isLeftParity_unique {t : ℝ} {b b' : Bool} (h : IsLeftParity D i t b)
    (h' : IsLeftParity D i t b') : b = b' := by
  obtain ⟨x, ⟨w, hw, hb⟩, w', hw', hb'⟩ := (h.and h').exists
  obtain rfl : w = w' := funext fun j => isWindingNumber_unique (hw j) (hw' j)
  exact Bool.eq_iff_iff.2 (hb.trans hb'.symm)

/-- A frame has at most one winding colour. -/
theorem isWindingColour_unique {X : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X}
    {k k' : ClarkMorrisonWalker.CodePoint X → Bool} (h : IsWindingColour F k)
    (h' : IsWindingColour F k') : k = k' := by
  funext p
  rcases p with d | l
  · obtain ⟨a, ha, ha'⟩ := ((h.1 d).and (h'.1 d)).exists
    exact isLeftParity_unique ha ha'
  · exact isLeftParity_unique (h.2 l 0) (h'.2 l 0)

/-- The round circle winds once about the points inside. -/
theorem isWindingNumber_roundPlane_zero :
    IsWindingNumber roundPlane 0 0 1 := by
  have hn : ∀ t, ‖roundCurve t‖ = 1 := fun t => by
    simp [roundCurve, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine ⟨fun t h => ?_, fun t => t, continuous_id, fun t => ?_, by simp⟩
  · have := hn t
    rw [show roundCurve t = 0 from h] at this
    simp at this
  · show roundCurve t - 0 = _
    rw [sub_zero, show roundPlane 0 t = roundCurve t from rfl, sub_zero, hn, one_smul]
    rfl

/-- It does not wind about the origin twice, nor zero times. -/
theorem not_isWindingNumber_roundPlane_zero (k : ℤ) (hk : k ≠ 1) :
    ¬ IsWindingNumber roundPlane 0 0 k :=
  fun h => hk (isWindingNumber_unique h isWindingNumber_roundPlane_zero)

/-- A point on the curve has no winding number. -/
theorem not_isWindingNumber_self (k : ℤ) : ¬ IsWindingNumber D i (D i 0) k :=
  fun h => h.1 0 rfl

theorem deriv_roundCurve (t : ℝ) : deriv roundCurve t = !₂[-sin t, cos t] := by
  refine HasDerivAt.deriv ?_
  have h : HasDerivAt (fun s => ![cos s, sin s]) ![-sin t, cos t] t := by
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · exact hasDerivAt_cos t
    · exact hasDerivAt_sin t
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h

/-- The round circle winds once about every point inside it. -/
theorem winding_inside {t r : ℝ} {k : ℤ} (hr : 0 < r) (hr1 : r < 1)
    (hk : IsWindingNumber roundPlane 0 (r • roundCurve t) k) : k = 1 := by
  let x : ℝ → ℝ := fun s => 1 - r * cos (s - t)
  let y : ℝ → ℝ := fun s => r * sin (s - t)
  have hx : ∀ s, 0 < x s := fun s => by
    have := mul_le_mul_of_nonneg_left (cos_le_one (s - t)) hr.le
    simp only [x]; linarith
  let ρ : ℝ → ℝ := fun s => x s * √(1 + (y s / x s) ^ 2)
  let φ : ℝ → ℝ := fun s => arctan (y s / x s)
  have hρ : ∀ s, 0 < ρ s := fun s => mul_pos (hx s) (sqrt_pos.2 (by positivity))
  have hφx : ∀ s, ρ s * cos (φ s) = x s := fun s => by
    simp only [φ, ρ, cos_arctan]
    field_simp
  have hφy : ∀ s, ρ s * sin (φ s) = y s := fun s => by
    simp only [φ, ρ, sin_arctan]
    have : √(1 + (y s / x s) ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    calc x s * √(1 + (y s / x s) ^ 2) * (y s / x s / √(1 + (y s / x s) ^ 2))
        = x s * (y s / x s) * (√(1 + (y s / x s) ^ 2) / √(1 + (y s / x s) ^ 2)) := by ring
      _ = y s := by rw [div_self this, mul_one, mul_div_cancel₀ _ (hx s).ne']
  have hv : ∀ s, roundCurve s - r • roundCurve t = ρ s • !₂[cos (s + φ s), sin (s + φ s)] := by
    intro s
    have a := hφx s
    have b := hφy s
    have ht : t = s - (s - t) := by ring
    ext j
    fin_cases j
    · show cos s - r * cos t = ρ s * cos (s + φ s)
      rw [cos_add]
      conv_lhs => rw [ht, cos_sub s (s - t)]
      simp only [x, y] at a b
      linear_combination (-cos s) * a + sin s * b
    · show sin s - r * sin t = ρ s * sin (s + φ s)
      rw [sin_add]
      conv_lhs => rw [ht, sin_sub s (s - t)]
      simp only [x, y] at a b
      linear_combination (-sin s) * a - cos s * b
  refine isWindingNumber_unique hk ⟨hk.1, fun s => s + φ s, ?_, fun s => ?_, ?_⟩
  · exact continuous_id.add (continuous_arctan.comp (Continuous.div (by fun_prop) (by fun_prop)
      fun s => (hx s).ne'))
  · have hn : ‖roundCurve s - r • roundCurve t‖ = ρ s := by
      rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ s),
        EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    show roundCurve s - r • roundCurve t = ‖roundCurve s - r • roundCurve t‖ • _
    rw [hn]
    exact hv s
  · have e : ∀ u : ℝ, φ (2 * π + u) = φ u := fun u => by
      simp only [φ, x, y, show 2 * π + u - t = (u - t) + 2 * π by ring, cos_add_two_pi,
        sin_add_two_pi]
    have := e 0
    simp only [add_zero] at this
    show 2 * π + φ (2 * π) = 0 + φ 0 + 2 * π * ((1 : ℤ) : ℝ)
    rw [this]; push_cast; ring

/-- Just left of the counterclockwise circle it winds once. -/
theorem isLeftParity_roundPlane (t : ℝ) : IsLeftParity roundPlane 0 t true := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with h hh
  have hp : leftPoint roundPlane 0 t h = (1 - h) • roundCurve t := by
    show roundCurve t + h • !₂[-(deriv roundCurve t 1), deriv roundCurve t 0] = _
    rw [deriv_roundCurve]
    ext j
    fin_cases j <;> simp [roundCurve] <;> ring
  obtain ⟨k, hk⟩ := exists_isWindingNumber (D := roundPlane) (i := 0)
    (q := leftPoint roundPlane 0 t h) fun s e => by
      have hn : ∀ t, ‖roundCurve t‖ = 1 := fun t => by
        simp [roundCurve, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have := congrArg (‖·‖) (e.trans hp)
      change ‖roundCurve s‖ = ‖(1 - h) • roundCurve t‖ at this
      rw [hn, norm_smul, hn, Real.norm_eq_abs,
        abs_of_pos (by linarith [hh.2])] at this
      linarith [hh.1]
  obtain rfl : k = 1 := winding_inside (t := t) (r := 1 - h) (by linarith [hh.2])
    (by linarith [hh.1]) (hp ▸ hk)
  exact ⟨fun _ => 1, fun j => by rwa [Subsingleton.elim j 0], by simp⟩

/-- A point from which some ray misses the curve has winding number zero. -/
theorem winding_eq_zero {k : ℤ} {γ : ℝ} (hk : IsWindingNumber D i q k)
    (hγ : ∀ t, turn γ (D i t - q) ∈ Complex.slitPlane) : k = 0 := by
  obtain ⟨-, θ, hθc, hθ, hk⟩ := hk
  have h := angle_eq_of_slit (v := fun t => D i t - q)
    ((D.contDiff i).continuous.sub continuous_const) hθc hθ hγ (a := 0) (b := 2 * π)
    (by simp only [(D.periodic i).eq])
  rw [h] at hk
  have : 2 * π * (k : ℝ) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.1 this).resolve_left (by positivity)

/-- A curve in the unit circle does not wind about a point outside it. -/
theorem winding_outside {t r : ℝ} {k : ℤ} (hr : 1 < r) (hD : ∀ s, ∃ u, D i s = roundCurve u)
    (hk : IsWindingNumber D i (r • roundCurve t) k) : k = 0 :=
  winding_eq_zero (γ := π - t) hk fun s => by
    obtain ⟨u, hu⟩ := hD s
    exact hu ▸ turn_roundCurve_mem_slitPlane hr

/-- The winding number of a circle about the origin does not depend on its radius. -/
theorem isWindingNumber_smul_circle {c : ℝ} (hc : 0 < c) (hD : ∀ s, D i s = c • roundCurve s)
    {k : ℤ} (h : IsWindingNumber roundPlane 0 q k) : IsWindingNumber D i (c • q) k := by
  obtain ⟨hq, θ, hθc, hθ, hk⟩ := h
  refine ⟨fun s e => hq s (smul_right_injective _ hc.ne' ((hD s).symm.trans e)), θ, hθc,
    fun s => ?_, hk⟩
  have e : roundCurve s - q = ‖roundCurve s - q‖ • !₂[cos (θ s), sin (θ s)] := hθ s
  rw [hD s, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_smul]
  exact congrArg (fun v => c • v) e

/-- The round circle winds once about a point inside it and not about a point outside it. -/
theorem isWindingNumber_roundPlane_radial (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (r < 1 → IsWindingNumber roundPlane 0 (r • roundCurve t) 1) ∧
      (1 < r → IsWindingNumber roundPlane 0 (r • roundCurve t) 0) := by
  have hne : r ≠ 1 → ∀ s, roundPlane 0 s ≠ r • roundCurve t := fun h s e => h (by
    have := congrArg (‖·‖) e
    simp only [roundPlane_apply, norm_roundCurve, norm_smul, Real.norm_of_nonneg hr.le,
      mul_one] at this
    exact this.symm)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := exists_isWindingNumber (hne h.ne)
    exact winding_inside hr h hk ▸ hk
  · obtain ⟨k, hk⟩ := exists_isWindingNumber (hne h.ne')
    exact winding_outside h (fun s => ⟨s, rfl⟩) hk ▸ hk

/-- Nesting counts: of two concentric counterclockwise circles the inner one has the even parity
on its left, inside both, and the outer one the odd parity, inside itself alone. -/
theorem isLeftParity_nestedPlane (t : ℝ) :
    IsLeftParity nestedPlane 0 t false ∧ IsLeftParity nestedPlane 1 t true := by
  have h0 : ∀ s, nestedPlane 0 s = (1 : ℝ) • roundCurve s := fun s => by
    show nestedCurve 0 s = _
    simp [nestedCurve]
  have h1 : ∀ s, nestedPlane 1 s = (2 : ℝ) • roundCurve s := fun s => by
    show nestedCurve 1 s = _
    norm_num [nestedCurve]
  have hleft : ∀ (i : Fin 2) (c : ℝ), (∀ s, nestedPlane i s = c • roundCurve s) → ∀ h : ℝ,
      leftPoint nestedPlane i t h = (c * (1 - h)) • roundCurve t := fun i c hi h => by
    have hd : deriv (nestedPlane i) t = c • deriv roundCurve t := by
      rw [show nestedPlane i = fun s => c • roundCurve s from funext hi]
      exact ((hasDerivAt_roundCurve t).const_smul c).deriv.trans
        (by rw [(hasDerivAt_roundCurve t).deriv])
    show nestedPlane i t + h • !₂[-(deriv (nestedPlane i) t 1), deriv (nestedPlane i) t 0] = _
    rw [hd, hi, deriv_roundCurve]
    ext j
    fin_cases j <;> simp [roundCurve] <;> ring
  constructor
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh
    have a := isWindingNumber_smul_circle one_pos h0
      ((isWindingNumber_roundPlane_radial t (r := 1 - h) (by linarith [hh.2])).1
        (by linarith [hh.1]))
    have b := isWindingNumber_smul_circle two_pos h1
      ((isWindingNumber_roundPlane_radial t (r := (1 - h) / 2) (by linarith [hh.2])).1
        (by linarith [hh.1]))
    rw [smul_smul, show (2 : ℝ) * ((1 - h) / 2) = 1 * (1 - h) by ring, ← hleft 0 1 h0] at b
    rw [smul_smul, ← hleft 0 1 h0] at a
    exact ⟨![1, 1], Fin.forall_fin_two.2 ⟨a, b⟩, by simp [Fin.sum_univ_two]⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh
    have a := isWindingNumber_smul_circle one_pos h0
      ((isWindingNumber_roundPlane_radial t (r := 2 * (1 - h)) (by linarith [hh.2])).2
        (by linarith [hh.2]))
    have b := isWindingNumber_smul_circle two_pos h1
      ((isWindingNumber_roundPlane_radial t (r := 1 - h) (by linarith [hh.2])).1
        (by linarith [hh.1]))
    rw [one_smul, ← hleft 1 2 h1] at a
    rw [smul_smul, ← hleft 1 2 h1] at b
    exact ⟨![0, 1], Fin.forall_fin_two.2 ⟨a, b⟩, by simp [Fin.sum_univ_two]⟩

/-- Example: of two nested counterclockwise circles the inner one, of depth one, has the colour
`false` and the outer one, of depth zero, the colour `true`. -/
theorem exists_isWindingColour_nested (o : (unlink 2).Orientation) :
    ∃ F : Knot.Frame ⟨unlink 2, o⟩, F.n = 2 ∧ (∀ l : Fin 2, ((F.loop l).1 : ℕ) = (l : ℕ)) ∧
      (∀ (i : Fin F.n) t, ‖F.diagram i t‖ = ((i : ℕ) : ℝ) + 1) ∧
      IsWindingColour F (Sum.elim (fun _ => false) fun l : Fin 2 => decide (l = 1)) := by
  have hc : nestedPlane.crossings = ∅ := PlaneDiagram.crossings_nestedPlane
  have hm : (unlink 2).IsMarking o nestedPlane (fun d => d.1.elim0) (fun d => d.1.elim0) := by
    refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
      fun d => d.1.elim0, ?_⟩
    · rw [hc]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · show 2 = Nat.card {i : Fin 2 // ∀ t, nestedPlane i t ∉ nestedPlane.crossings}
      rw [hc]
      simp
  obtain ⟨L, hL⟩ := nestedPlane.exists_isProjectionOf
  have hall : ∀ i : Fin 2, ∀ t, nestedPlane i t ∉ nestedPlane.crossings := fun i t => by
    rw [hc]; simp
  refine ⟨⟨2, L, nestedPlane, hL, _, _, hm, (Equiv.subtypeUnivEquiv hall).symm⟩, rfl,
    fun l => rfl, fun i t => norm_nestedCurve i t, fun d => d.1.elim0, fun l t => ?_⟩
  have key : ∀ i : Fin 2, IsLeftParity nestedPlane i t (decide (i = 1)) :=
    Fin.forall_fin_two.2 ⟨by simpa using (isLeftParity_nestedPlane t).1,
      by simpa using (isLeftParity_nestedPlane t).2⟩
  exact key l

/-- Just left of the clockwise circle the winding number is zero. -/
theorem isLeftParity_roundPlane_reverse (t : ℝ) : IsLeftParity roundPlane.reverse 0 t false := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hc : ∀ s, roundPlane.reverse 0 s = roundCurve (-s) := fun s => rfl
  have hp : leftPoint roundPlane.reverse 0 t h = (1 + h) • roundCurve (-t) := by
    have hd : deriv (roundPlane.reverse 0) t = -deriv roundCurve (-t) := by
      rw [show roundPlane.reverse 0 = fun s => roundCurve (-s) from funext hc, deriv_comp_neg]
    show roundPlane.reverse 0 t + h • !₂[-(deriv (roundPlane.reverse 0) t 1),
      deriv (roundPlane.reverse 0) t 0] = _
    rw [hd, deriv_roundCurve, hc]
    ext j
    fin_cases j <;> simp [roundCurve] <;> ring
  obtain ⟨k, hk⟩ := exists_isWindingNumber (D := roundPlane.reverse) (i := 0)
    (q := leftPoint roundPlane.reverse 0 t h) fun s e => by
      have := congrArg (fun v => v 0 ^ 2 + v 1 ^ 2) ((hc s).symm.trans (e.trans hp))
      simp [roundCurve, mul_pow] at this
      nlinarith [sin_sq_add_cos_sq t]
  obtain rfl : k = 0 := winding_outside (t := -t) (r := 1 + h) (by linarith)
    (fun s => ⟨-s, hc s⟩) (hp ▸ hk)
  exact ⟨fun _ => 0, fun j => by rwa [Subsingleton.elim j 0], by simp⟩

/-- A frame of the unknot without crossings has one component. -/
theorem n_eq_one {o : (unlink 1).Orientation} (F : Knot.Frame ⟨unlink 1, o⟩) : F.n = 1 := by
  have : IsEmpty (unlink 1).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  have hc : F.diagram.crossings = ∅ :=
    F.isMarking.2.2.2.2.1.image_eq ▸ Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)
  have e : Fin 1 ≃ Fin F.n := F.loop.trans (Equiv.subtypeUnivEquiv fun i t => by simp [hc])
  simpa using (Fintype.card_congr e).symm

/-- A parity on the left of a sole component depends on its curve alone. -/
theorem isLeftParity_congr {D D' : PlaneDiagram 1} (h : D 0 = D' 0) {t : ℝ} {b : Bool}
    (hb : IsLeftParity D 0 t b) : IsLeftParity D' 0 t b := by
  simpa only [IsLeftParity, IsWindingNumber, leftPoint, Fin.forall_fin_one, h] using hb

/-- **The unknot.** The direction of a free loop is that of its curve in the frame, whatever its
bit in the code.  Drawn as the round circle the unknot has the colour `true` if the circle runs
counterclockwise, -/
theorem isWindingColour_unknot {o : (unlink 1).Orientation} (F : Knot.Frame ⟨unlink 1, o⟩)
    (hF : ∀ i, F.diagram i = roundCurve) : IsWindingColour F fun _ => true := by
  have hn := n_eq_one F
  obtain ⟨n, L, D, hL, comp, par, hm, e⟩ := F
  subst hn
  refine ⟨fun d => d.1.elim0, fun l t => ?_⟩
  have key : ∀ i : Fin 1, IsLeftParity D i t true := fun i =>
    Subsingleton.elim 0 i ▸ isLeftParity_congr (hF 0).symm (isLeftParity_roundPlane t)
  exact key _

/-- and the colour `false` if it runs clockwise. -/
theorem isWindingColour_unknot_reverse {o : (unlink 1).Orientation}
    (F : Knot.Frame ⟨unlink 1, o⟩) (hF : ∀ i t, F.diagram i t = roundCurve (-t)) :
    IsWindingColour F fun _ => false := by
  have hn := n_eq_one F
  obtain ⟨n, L, D, hL, comp, par, hm, e⟩ := F
  subst hn
  refine ⟨fun d => d.1.elim0, fun l t => ?_⟩
  have key : ∀ i : Fin 1, IsLeftParity D i t false := fun i =>
    Subsingleton.elim 0 i ▸ isLeftParity_congr (funext fun t => (hF 0 t).symm)
      (isLeftParity_roundPlane_reverse t)
  exact key _

/-- Both drawings of the unknot exist, for either bit of its free loop. -/
theorem exists_frame_unknot (o : (unlink 1).Orientation) :
    (∃ F : Knot.Frame ⟨unlink 1, o⟩, ∀ i, F.diagram i = roundCurve) ∧
      ∃ F : Knot.Frame ⟨unlink 1, o⟩, ∀ i t, F.diagram i t = roundCurve (-t) := by
  have key : ∀ D : PlaneDiagram 1, D.crossings = ∅ →
      ∃ F : Knot.Frame ⟨unlink 1, o⟩, ∃ e : F.n = 1, ∀ i, F.diagram i = D (e ▸ i) := fun D hD => by
    have hm : (unlink 1).IsMarking o D (fun d => d.1.elim0) (fun d => d.1.elim0) := by
      refine ⟨fun d => d.1.elim0, fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, ?_,
        fun d => d.1.elim0, ?_⟩
      · rw [hD]
        exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
      · show 1 = Nat.card {i : Fin 1 // ∀ t, D i t ∉ D.crossings}
        rw [hD]
        simp
    obtain ⟨L, hL⟩ := D.exists_isProjectionOf
    exact ⟨⟨1, L, D, hL, _, _, hm, (Equiv.subtypeUnivEquiv fun i t => by simp [hD]).symm⟩, rfl,
      fun i => rfl⟩
  obtain ⟨F, e, hF⟩ := key roundPlane roundPlane_crossings
  obtain ⟨F', e', hF'⟩ := key roundPlane.reverse
    ((PlaneDiagram.crossings_reorient roundPlane _).trans roundPlane_crossings)
  exact ⟨⟨F, hF⟩, F', fun i t => congrFun (hF' i) t⟩

/-- Above or below both lobes the figure eight does not wind. -/
theorem winding_kinkPlane_outside {k : ℤ} (hk : IsWindingNumber kinkPlane 0 q k)
    (hF : 0 < kinkFun q) (h1 : q 1 ≠ 0) : k = 0 := by
  obtain ⟨γ, hγ⟩ := exists_turn_kinkCurve_mem_slitPlane hF h1
  exact winding_eq_zero hk hγ

/-- The figure eight winds once about the points of its left lobe. -/
theorem winding_kinkPlane_left {k : ℤ} (hk : IsWindingNumber kinkPlane 0 q k)
    (hF : kinkFun q < 0) (h0 : q 0 < 0) : k = 1 := by
  obtain ⟨-, θ, hθc, hθ, hk⟩ := hk
  have h := angle_kinkCurve_left hθc hθ hF h0
  rw [hk] at h
  have : 2 * π * ((k : ℝ) - 1) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left (by positivity)
  exact_mod_cast sub_eq_zero.1 this

/-- Just left of the right lobe the winding is even, just left of the left lobe odd. -/
theorem isLeftParity_kinkPlane {t : ℝ} (hs : sin t ≠ 0) (hc : cos t ≠ 0) :
    IsLeftParity kinkPlane 0 t (decide (sin t < 0)) := by
  have hpt : Continuous fun h : ℝ => leftPoint kinkPlane 0 t h := by
    unfold leftPoint; fun_prop
  have h0 : leftPoint kinkPlane 0 t 0 = kinkCurve t := by simp [leftPoint, kinkPlane_apply]
  rcases hs.lt_or_gt with hs' | hs'
  · rw [decide_eq_true hs']
    filter_upwards [eventually_kinkFun.2 hs', nhdsWithin_le_nhds
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp hpt |>.continuousAt.eventually
        (eventually_lt_nhds (b := (0 : ℝ)) (by simp [Function.comp, h0, kinkCurve, hs'])))]
      with h hF hx
    replace hF : kinkFun (leftPoint kinkPlane 0 t h) < 0 := hF
    obtain ⟨k, hk⟩ := exists_isWindingNumber (D := kinkPlane) (i := 0)
      (q := leftPoint kinkPlane 0 t h) fun u e => by
        rw [← e, kinkPlane_apply, kinkFun_kinkCurve] at hF; exact lt_irrefl _ hF
    obtain rfl : k = 1 := winding_kinkPlane_left hk hF hx
    exact ⟨fun _ => 1, fun j => by rwa [Subsingleton.elim j 0], by simp⟩
  · rw [decide_eq_false hs'.not_gt]
    filter_upwards [eventually_kinkFun.1 hs', nhdsWithin_le_nhds
      (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).comp hpt |>.continuousAt.eventually
        (eventually_ne_nhds (b := (0 : ℝ)) (by simp [Function.comp, h0, kinkCurve, hs, hc])))]
      with h hF hy
    replace hF : 0 < kinkFun (leftPoint kinkPlane 0 t h) := hF
    obtain ⟨k, hk⟩ := exists_isWindingNumber (D := kinkPlane) (i := 0)
      (q := leftPoint kinkPlane 0 t h) fun u e => by
        rw [← e, kinkPlane_apply, kinkFun_kinkCurve] at hF; exact lt_irrefl _ hF
    obtain rfl : k = 0 := winding_kinkPlane_outside hk hF hy
    exact ⟨fun _ => 0, fun j => by rwa [Subsingleton.elim j 0], by simp⟩

/-- The figure eight with one crossing: the two darts on the clockwise lobe are coloured `false`
and the two on the counterclockwise lobe `true`. -/
theorem isWindingColour_kink
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : kinkPlane.IsProjectionOf L)
    (hm : (kinkCode true).IsMarking (kinkCodeOrientation true) kinkPlane (fun _ => 0)
      (kinkPar π 0))
    (e : Fin (kinkCode true).loops ≃
      {i : Fin 1 // ∀ θ, kinkPlane i θ ∉ kinkPlane.crossings}) :
    IsWindingColour (X := ⟨kinkCode true, kinkCodeOrientation true⟩)
      ⟨1, L, kinkPlane, hL, fun _ => 0, kinkPar π 0, hm, e⟩
      (Sum.elim (fun d => decide (d.2 = 2 ∨ d.2 = 3)) fun _ => true) := by
  refine ⟨fun d => ?_, fun l => l.elim0⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by positivity)] with a ha
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, pi_pos])
  have hca : cos a ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [ha.1, pi_pos], ha.2⟩).ne'
  obtain ⟨c, j⟩ := d
  show IsLeftParity kinkPlane 0 (if decide (j = 1 ∨ j = 2) = true then kinkPar π 0 (c, j) + a
    else kinkPar π 0 (c, j) - a) (decide (j = 2 ∨ j = 3))
  fin_cases j
  · have := isLeftParity_kinkPlane (t := π - a) (by simpa using hsa.ne') (by simpa using hca)
    rw [decide_eq_false (by simpa using hsa.le)] at this
    exact this
  · have := isLeftParity_kinkPlane (t := 0 + a) (by simpa using hsa.ne') (by simpa using hca)
    rw [decide_eq_false (by simpa using hsa.le)] at this
    exact this
  · have := isLeftParity_kinkPlane (t := π + a) (by simpa [sin_add] using hsa.ne')
      (by simpa [cos_add] using hca)
    rw [decide_eq_true (by simpa [sin_add] using hsa)] at this
    exact this
  · have := isLeftParity_kinkPlane (t := 0 - a) (by simpa using hsa.ne') (by simpa using hca)
    rw [decide_eq_true (by simpa using hsa)] at this
    exact this

/-- The figure eight with one crossing has a winding colour, and it is not constant. -/
theorem exists_isWindingColour_kink :
    ∃ (F : Knot.Frame ⟨kinkCode true, kinkCodeOrientation true⟩)
      (k : ClarkMorrisonWalker.CodePoint ⟨kinkCode true, kinkCodeOrientation true⟩ → Bool),
      IsWindingColour F k ∧ ∀ b, k ≠ fun _ => b := by
  obtain ⟨L, hL⟩ := kinkPlane.exists_isProjectionOf
  have hm : (kinkCode true).IsMarking (kinkCodeOrientation true) kinkPlane (fun _ => 0)
      (kinkPar π 0) :=
    ⟨fun d => ⟨rfl, kinkPar_opp π 0 d⟩,
    fun _ => ⟨(kinkPlane_zero_eq_pi 0 0).symm, not_sameParam_pi_zero 0 0⟩,
    fun _ => ⟨fun _ => kinkPlane_isOver_zero 0, fun _ => rfl⟩,
    fun _ => ⟨fun h => absurd h (show ¬ (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) =
        decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 2)) by decide), fun h => absurd h (by
      show ¬ 0 < planeDet (deriv (kinkPlane 0) π) (deriv (kinkPlane 0) 0)
      rw [planeDet_deriv_kinkPlane_pi_zero]
      norm_num)⟩,
    bijOn_kinkPlane 0 sin_pi,
    fun d hd => kinkPlane_arcs sin_pi sin_zero sameParam_pi_zero_add_pi
      sameParam_zero_pi_add_pi d hd,
    card_kinkPlane_free.symm⟩
  have hcard : (kinkCode true).loops =
      Nat.card {i : Fin 1 // ∀ θ, kinkPlane i θ ∉ kinkPlane.crossings} := card_kinkPlane_free.symm
  refine ⟨_, _, isWindingColour_kink L hL hm ((finCongr hcard).trans (Finite.equivFin _).symm),
    fun b h => ?_⟩
  have h₁ := congrFun h (Sum.inl ((⟨0, Nat.one_pos⟩ : Fin 1), (1 : ZMod 4)))
  have h₂ := congrFun h (Sum.inl ((⟨0, Nat.one_pos⟩ : Fin 1), (2 : ZMod 4)))
  exact absurd (h₁.trans h₂.symm) (show ¬ (decide ((1 : ZMod 4) = 2 ∨ (1 : ZMod 4) = 3) =
    decide ((2 : ZMod 4) = 2 ∨ (2 : ZMod 4) = 3)) by decide)

end Export.WindingColourSanity

end
