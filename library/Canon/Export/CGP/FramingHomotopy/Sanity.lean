import Canon.Export.CGP.FramingHomotopy
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Topology.CircleDegree

/-!
# Tests for homotopy of framings

* A framing of a component of a framed link is homotopic to itself, and the relation is symmetric.
* Homotopic fields are framings: periodic and nowhere tangent.
* On the round circle of space the upward and the downward vertical fields are homotopic, and
  the field that turns once about the circle is homotopic to itself and not to the upward field.
-/

noncomputable section

namespace Export.FramingHomotopyTest

open scoped ContDiff unitInterval
open Real

/-- A framing of a component is homotopic to itself. -/
theorem homotopic_refl {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (L : Knot.FramedLink F n) (i : Fin n) :
    IsHomotopicThroughFramings (L.toFun i) (L.framing i) (L.framing i) :=
  ⟨fun _ => L.framing i, (L.contDiff_framing' i).comp contDiff_snd, fun _ => L.periodic_framing' i,
    fun _ => L.not_tangent' i, rfl, rfl⟩

/-- The relation is symmetric. -/
theorem homotopic_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ w w' : ℝ → F}
    (h : IsHomotopicThroughFramings γ w w') : IsHomotopicThroughFramings γ w' w := by
  obtain ⟨G, hG, hp, hn, h0, h1⟩ := h
  exact ⟨fun u => G (1 - u), hG.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd),
    fun u => hp _, fun u => hn _, by simpa using h1, by simpa using h0⟩

/-- Both fields are periodic and nowhere tangent. -/
theorem homotopic_framings {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ w w' : ℝ → F}
    (h : IsHomotopicThroughFramings γ w w') :
    Function.Periodic w (2 * π) ∧ Function.Periodic w' (2 * π) ∧
      (∀ t (a : ℝ), w t ≠ a • deriv γ t) ∧ ∀ t (a : ℝ), w' t ≠ a • deriv γ t := by
  obtain ⟨G, -, hp, hn, rfl, rfl⟩ := h
  exact ⟨hp 0, hp 1, hn 0, hn 1⟩

/-- The round circle of radius one about the origin in the horizontal plane. -/
def round (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos t, sin t, 0]

/-- The field of constant length in the normal planes at the angle `θ` from the outward radius
towards the vertical axis. -/
def normalField (θ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos θ * cos t, cos θ * sin t, sin θ]

/-- The velocity of the round circle. -/
theorem deriv_round (t : ℝ) : deriv round t = !₂[-sin t, cos t, 0] := by
  refine HasDerivAt.deriv ?_
  have : HasDerivAt (fun t => ![cos t, sin t, (0 : ℝ)]) ![-sin t, cos t, 0] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    exacts [hasDerivAt_cos t, hasDerivAt_sin t, hasDerivAt_const t 0]
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt t this

/-- A normal field is nowhere tangent to the round circle. -/
theorem normalField_not_tangent (θ t a : ℝ) : normalField θ t ≠ a • deriv round t := by
  intro h
  rw [deriv_round] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [normalField] at h0 h1 h2
  have : cos θ = 0 := by
    linear_combination cos t * h0 + sin t * h1 - cos θ * sin_sq_add_cos_sq t
  nlinarith [sin_sq_add_cos_sq θ]

/-- On the round circle the upward and the downward vertical fields are homotopic. -/
theorem homotopic_up_down :
    IsHomotopicThroughFramings round (normalField (π / 2)) (normalField (-(π / 2))) := by
  refine ⟨fun u => normalField (π / 2 - u * π), ?_, fun u t => ?_, fun u => normalField_not_tangent _,
    by simp, ?_⟩
  · refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [normalField] <;> fun_prop
  · simp [normalField, cos_add_two_pi, sin_add_two_pi]
  · simp only [show π / 2 - 1 * π = -(π / 2) by ring]

/-- The field that turns once about the round circle is homotopic to itself. -/
theorem homotopic_turn_self :
    IsHomotopicThroughFramings round (fun t => normalField t t) fun t => normalField t t := by
  refine ⟨fun _ t => normalField t t, ?_, fun _ t => ?_, fun _ t => normalField_not_tangent t t,
    rfl, rfl⟩
  · refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [normalField] <;> fun_prop
  · simp [normalField, cos_add_two_pi, sin_add_two_pi]

/-- The complex number of a vector in the normal plane at the parameter `t` of the round circle:
its component along the outward radius and its vertical component. -/
def normalPart (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨v 0 * cos t + v 1 * sin t, v 2⟩

/-- A vector that is not tangent has a normal part. -/
theorem normalPart_ne_zero {t : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ a : ℝ, v ≠ a • deriv round t) : normalPart t v ≠ 0 := by
  intro h0
  obtain ⟨hr, h2⟩ := Complex.ext_iff.1 h0
  simp [normalPart] at hr h2
  refine h (-(v 0) * sin t + v 1 * cos t) ?_
  rw [deriv_round]
  ext i
  fin_cases i <;> simp
  · linear_combination cos t * hr - v 0 * sin_sq_add_cos_sq t
  · linear_combination sin t * hr - v 1 * sin_sq_add_cos_sq t
  · exact h2

/-- The field that turns once about the round circle is not homotopic to the upward field. -/
theorem not_homotopic_turn :
    ¬ IsHomotopicThroughFramings round (normalField (π / 2)) fun t => normalField t t := by
  rintro ⟨G, hG, hp, hn, h0, h1⟩
  have hne : ∀ u t, normalPart t (G u t) ≠ 0 := fun u t => normalPart_ne_zero (hn u t)
  have hv : Continuous fun p : ℝ × ℝ => G p.1 p.2 := hG.continuous
  have hc : Continuous fun p : ℝ × ℝ => normalPart p.2 (G p.1 p.2) := by
    have : (fun p : ℝ × ℝ => normalPart p.2 (G p.1 p.2)) = fun p : ℝ × ℝ =>
        ((G p.1 p.2 0 * cos p.2 + G p.1 p.2 1 * sin p.2 : ℝ) : ℂ) +
          ((G p.1 p.2 2 : ℝ) : ℂ) * Complex.I := by
      funext p; simp [normalPart, Complex.ext_iff, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [this]
    fun_prop
  -- the direction of the normal part, as a periodic curve of paths in the circle
  have hc' : Continuous fun p : ℝ × I => normalPart p.1 (G p.2 p.1) :=
    hc.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
  obtain ⟨dir, hdir⟩ : ∃ dir : C(ℝ × I, Circle), ∀ p : ℝ × I, (dir p : ℂ) =
      normalPart p.1 (G p.2 p.1) / (‖normalPart p.1 (G p.2 p.1)‖ : ℂ) :=
    ⟨⟨fun p => ⟨normalPart p.1 (G p.2 p.1) / (‖normalPart p.1 (G p.2 p.1)‖ : ℂ),
      (mem_sphere_zero_iff_norm (a := normalPart p.1 (G p.2 p.1) / (‖normalPart p.1 (G p.2 p.1)‖ : ℂ))).2 (by simp [hne])⟩,
      (hc'.div (Complex.continuous_ofReal.comp hc'.norm)
        fun p => by simpa using hne p.2 p.1).subtype_mk _⟩, fun _ => rfl⟩
  have hper : Function.Periodic dir.curry (2 * π) := fun t => ContinuousMap.ext fun u =>
    Subtype.ext (by simp [hdir, normalPart, hp (u : ℝ) t])
  let lp : C(Circle, C(I, Circle)) := Knot.curveLoop dir.curry dir.curry.continuous hper
  let H : C(I × Circle, Circle) := lp.uncurry.comp
    ⟨Prod.swap, continuous_swap⟩
  have key : ∀ (u : I) (t : ℝ), H (u, Circle.exp t) = dir (t, u) := fun u t => by
    simp [H, lp, Knot.curveLoop_exp]
  let f : I → C(Circle, Circle) := fun u => H.comp ⟨fun z => (u, z), by fun_prop⟩
  have hom : (f 0).Homotopic (f 1) := ⟨⟨H, fun z => rfl, fun z => rfl⟩⟩
  have hdir0 : ∀ t : ℝ, dir (t, 0) = Circle.exp (π / 2) := fun t => Subtype.ext (by
    rw [hdir]
    have hn0 : normalPart t (normalField (π / 2) t) = Complex.I := by
      simp [normalPart, normalField, Complex.ext_iff]
    simp [h0, hn0, Circle.coe_exp, Complex.exp_mul_I])
  have hdir1 : ∀ t : ℝ, dir (t, 1) = Circle.exp t := fun t => Subtype.ext (by
    have hn1 : normalPart t (normalField t t) = Complex.exp (t * Complex.I) := by
      simp [normalPart, normalField, Complex.exp_mul_I, Complex.ext_iff, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
      linear_combination cos t * sin_sq_add_cos_sq t
    rw [hdir]
    simp [h1, hn1, Circle.coe_exp, Complex.norm_exp])
  have e0 : f 0 = ContinuousMap.const Circle (Circle.exp (π / 2)) := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := (Circle.leftInverse_exp_arg.surjective) z
    simp [f, key, hdir0]
  have e1 : f 1 = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := (Circle.leftInverse_exp_arg.surjective) z
    simp [f, key, hdir1]
  have := Circle.degree_eq_of_homotopic hom
  rw [e0, e1, Circle.degree_const, Circle.degree_id] at this
  exact zero_ne_one this

end Export.FramingHomotopyTest

end
