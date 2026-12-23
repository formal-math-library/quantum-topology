import Canon.Geometry.Hyperbolic.GluingData
import Canon.Lemmas.KnotResurgence.ConedTorus
import Canon.Lemmas.KnotResurgence.FigureEightBasis

/-!
# Tests: Thurston's gluing and completeness equations

The example is the figure-eight knot complement, glued from `Δ(z)` and `Δ(w)` with the two edges of
exponents `(2, 1, 0)`, `(1, 0, 2)` and `(0, 1, 2)`, `(1, 2, 0)`, with its short meridian and the
longitude through all eight truncation triangles.

* The regular shapes solve both groups, as `z, w` and as values prescribed by the three forms of
  decoration; they are the only solution of both.
* A flat pair solves the gluing equations and not the completeness equations; the conjugate pair
  has every product `1` and the angle sum `-2π`; each curve's equation is needed.
* A meridian taken twice does not generate the homology, and neither a curve that crosses itself
  nor a gluing that is not one-cusped carries data.
-/

noncomputable section

namespace GluingData.Sanity

open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace Finset Complex
open IdealExamples FigureEightCusp
open SpineCalculus.LoopExamples (longLoop)
open IndexExamples (periods mem_peripheralBoundaries_iff)
open FigureEightQuads (isPeripheralCurve_shortLoop isOneCusped_standard)
open FigureEightBasis
open scoped Real

/-- The figure-eight knot complement with a variable for each of its two tetrahedra. -/
def figureEightData :
    GluingData (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 2 where
  triangulation := figureEight
  isOneCusped := isOneCusped_standard
  meridian := shortLoop
  longitude := longLoop
  isPeripheralCurve_meridian := isPeripheralCurve_shortLoop
  isPeripheralCurve_longitude := isPeripheralCurve_longLoop
  generates := generates_shortLoop_longLoop
  shape := fun z (t : Bool) => if t then z 1 else z 0
  isDecoration := fun t : Bool => by
    cases t
    exacts [.inl ⟨0, fun _ => rfl⟩, .inl ⟨1, fun _ => rfl⟩]

/-- The same triangulation decorated by a quotient and an inverse. -/
def decoratedData :
    GluingData (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 3 where
  triangulation := figureEight
  isOneCusped := isOneCusped_standard
  meridian := shortLoop
  longitude := longLoop
  isPeripheralCurve_meridian := isPeripheralCurve_shortLoop
  isPeripheralCurve_longitude := isPeripheralCurve_longLoop
  generates := generates_shortLoop_longLoop
  shape := fun z (t : Bool) => if t then (z 2)⁻¹ else z 0 / z 1
  isDecoration := fun t : Bool => by
    cases t
    exacts [.inr (.inr ⟨0, 1, fun _ => rfl⟩), .inr (.inl ⟨2, fun _ => rfl⟩)]

/-- The tetrahedra are `Δ(z)` and `Δ(w)`. -/
theorem shape_figureEightData (z : Fin 2 → ℂ) :
    figureEightData.shape z = fun t : Bool => if t then z 1 else z 0 := by
  funext t
  change Bool at t
  cases t <;> rfl

/-- A decoration prescribes the quotient `z₁ / z₂` and the inverse `1 / z₃`. -/
theorem shape_decoratedData (z : Fin 3 → ℂ) :
    decoratedData.shape z = fun t : Bool => if t then (z 2)⁻¹ else z 0 / z 1 := by
  funext t
  change Bool at t
  cases t <;> rfl

/-- A shape may be the quotient of two variables, and it may be the inverse of one. -/
theorem exists_shape_eq_div_and_inv :
    ∃ (D : GluingData (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 3)
      (s t : D.triangulation.Tet), ∀ z, D.shape z s = z 0 / z 1 ∧ D.shape z t = (z 2)⁻¹ :=
  ⟨decoratedData, false, true, fun _ => ⟨rfl, rfl⟩⟩

/-- Non-example: no shape is the sum of two variables. -/
theorem not_forall_shape_eq_add {M : Type} [TopologicalSpace M] (D : GluingData M 2)
    (t : D.triangulation.Tet) : ¬∀ z, D.shape z t = z 0 + z 1 := fun h => by
  have h1 := h fun _ => 1
  rcases D.isDecoration t with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, l, hk⟩ <;> rw [hk] at h1 <;>
    norm_num at h1

/-- The gluing equations of the figure-eight knot at the shapes `x`, `y`: at the edges the exponents
`(2, 1, 0)`, `(1, 0, 2)` and `(0, 1, 2)`, `(1, 2, 0)`. -/
@[reducible] def FigureEightEdges (x y : ℂ) : Prop :=
  ((x ≠ 0 ∧ x ≠ 1) ∧ (y ≠ 0 ∧ y ≠ 1)) ∧
    (x ^ 2 * (1 / (1 - x)) * (y * (1 - 1 / y) ^ 2) = 1 ∧
      2 * log x + log (1 / (1 - x)) + (log y + 2 * log (1 - 1 / y)) = 2 * π * I) ∧
    1 / (1 - x) * (1 - 1 / x) ^ 2 * (y * (1 / (1 - y)) ^ 2) = 1 ∧
      log (1 / (1 - x)) + 2 * log (1 - 1 / x) + (log y + 2 * log (1 / (1 - y))) = 2 * π * I

/-- The completeness equations of the figure-eight knot at the shapes `x`, `y`, by the exponents
`(-1, 0, 0)`, `(0, 1, 0)` of the meridian and `(2, 2, 0)`, `(-2, 0, -2)` of the longitude. -/
@[reducible] def FigureEightCusps (x y : ℂ) : Prop :=
  ((x ≠ 0 ∧ x ≠ 1) ∧ (y ≠ 0 ∧ y ≠ 1)) ∧
    x⁻¹ * (1 / (1 - y)) = 1 ∧ (x * (1 / (1 - x)) / (y * (1 - 1 / y))) ^ 2 = 1

/-- The equations read off from the triangulation, by edges. -/
theorem edgeEquations_figureEight (f : Bool → ℂ) :
    ((∀ t : Bool, f t ≠ 0 ∧ f t ≠ 1) ∧ ∀ e : figureEight.Edge,
      ∏ t : Bool, ∏ j, edgeParameters (f t) j ^ figureEight.edgeCount e t j = 1 ∧
        ∑ t : Bool, ∑ j, (figureEight.edgeCount e t j : ℂ) * log (edgeParameters (f t) j) =
          2 * π * I) ↔ FigureEightEdges (f false) (f true) := by
  refine and_congr Bool.forall_bool ⟨fun h => ⟨?_, ?_⟩, fun h e => ?_⟩
  · simpa [edgeCount_figureEight, Fin.prod_univ_three, Fin.sum_univ_three, edgeParameters,
      mul_comm, add_comm] using h (figureEight.edge false ⟨{0, 1}, rfl⟩)
  · simpa [edgeCount_figureEight, Fin.prod_univ_three, Fin.sum_univ_three, edgeParameters,
      mul_comm, add_comm] using h (figureEight.edge false ⟨{0, 2}, rfl⟩)
  · rcases edge_cases e with rfl | rfl
    · simpa [edgeCount_figureEight, Fin.prod_univ_three, Fin.sum_univ_three, edgeParameters,
        mul_comm, add_comm] using h.1
    · simpa [edgeCount_figureEight, Fin.prod_univ_three, Fin.sum_univ_three, edgeParameters,
        mul_comm, add_comm] using h.2

/-- The equations read off from the triangulation, along the two curves. -/
theorem cuspEquations_figureEight (f : Bool → ℂ) :
    ((∀ t : Bool, f t ≠ 0 ∧ f t ≠ 1) ∧ shortLoop.holonomy f = 1 ∧ longLoop.holonomy f = 1) ↔
      FigureEightCusps (f false) (f true) := by
  refine and_congr Bool.forall_bool ?_
  have hs : shortLoop.holonomy f = (f false)⁻¹ * (1 / (1 - f true)) := by
    show ∏ t : Bool, ∏ j, edgeParameters (f t) j ^ _ = _
    simp [cornerCount_shortLoop, Fin.prod_univ_three, edgeParameters]
    ring
  have hl : longLoop.holonomy f =
      (f false * (1 / (1 - f false)) / (f true * (1 - 1 / f true))) ^ 2 := by
    trans (edgeParameters (f false) 0 * edgeParameters (f false) 1 /
      (edgeParameters (f true) 0 * edgeParameters (f true) 2)) ^ 2
    · show ∏ t : Bool, ∏ j, edgeParameters (f t) j ^ _ = _
      simp [cornerCount_longLoop, Fin.prod_univ_three, zpow_neg, zpow_ofNat, div_pow, mul_pow]
      ring
    · rfl
  rw [hs, hl]

/-- The equations of `z, w` are the two groups of the source for `Δ(z)` and `Δ(w)`. -/
theorem equations_figureEightData (z : Fin 2 → ℂ) :
    (figureEightData.EdgeEquations z ↔ FigureEightEdges (z 0) (z 1)) ∧
      (figureEightData.CuspEquations z ↔ FigureEightCusps (z 0) (z 1)) := by
  rw [EdgeEquations, CuspEquations, shape_figureEightData]
  exact ⟨edgeEquations_figureEight fun t => if t then z 1 else z 0,
    cuspEquations_figureEight fun t => if t then z 1 else z 0⟩

/-- The equations of a decoration by a quotient and an inverse. -/
theorem equations_decoratedData (z : Fin 3 → ℂ) :
    (decoratedData.EdgeEquations z ↔ FigureEightEdges (z 0 / z 1) (z 2)⁻¹) ∧
      (decoratedData.CuspEquations z ↔ FigureEightCusps (z 0 / z 1) (z 2)⁻¹) := by
  rw [EdgeEquations, CuspEquations, shape_decoratedData]
  exact ⟨edgeEquations_figureEight fun t => if t then (z 2)⁻¹ else z 0 / z 1,
    cuspEquations_figureEight fun t => if t then (z 2)⁻¹ else z 0 / z 1⟩

/-- Both groups hold at the regular shape. -/
theorem figureEight_omega : FigureEightEdges ω ω ∧ FigureEightCusps ω ω := by
  have h1 : 1 / (1 - ω) = ω := (edgeParameters_ω 1).1
  have h2 : 1 - 1 / ω = ω := (edgeParameters_ω 2).1
  have h6 : ω ^ 6 = 1 := by linear_combination (ω ^ 4 + ω ^ 3 - ω - 1) * ω_sq
  have hl := log_ω
  have h0 := ω_ne.1
  simp only [FigureEightEdges, FigureEightCusps, h1, h2, hl]
  refine ⟨⟨⟨⟨h0, ω_ne.2.1⟩, h0, ω_ne.2.1⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨h0, ω_ne.2.1⟩, h0, ω_ne.2.1⟩,
    ?_, ?_⟩
  all_goals first
    | linear_combination h6
    | (push_cast; ring1)
    | exact inv_mul_cancel₀ h0
    | rw [div_self (mul_ne_zero h0 h0), one_pow]

/-- Example. `z = w = exp (π i / 3)`, the complete hyperbolic structure of the figure-eight knot
complement, solves the gluing and the completeness equations. -/
theorem completeShapes :
    figureEightData.EdgeEquations (fun _ => ω) ∧ figureEightData.CuspEquations (fun _ => ω) :=
  ⟨(equations_figureEightData _).1.2 figureEight_omega.1,
    (equations_figureEightData _).2.2 figureEight_omega.2⟩

/-- The same shapes prescribed as `z₁ / z₂` and `1 / z₃` by `(ω², ω, ω⁻¹)`. -/
theorem completeShapes_decorated :
    decoratedData.EdgeEquations ![ω ^ 2, ω, ω⁻¹] ∧
      decoratedData.CuspEquations ![ω ^ 2, ω, ω⁻¹] := by
  have e : ω ^ 2 / ω = ω := by rw [pow_two, mul_div_assoc, div_self ω_ne.1, mul_one]
  exact ⟨(equations_decoratedData _).1.2 (by simpa [e] using figureEight_omega.1),
    (equations_decoratedData _).2.2 (by simpa [e] using figureEight_omega.2)⟩

/-- The regular shapes are the only solution of both groups: their conjugates fail the gluing
equations. -/
theorem equations_iff (z : Fin 2 → ℂ) :
    figureEightData.EdgeEquations z ∧ figureEightData.CuspEquations z ↔ z = fun _ => ω := by
  refine ⟨fun ⟨he, hc⟩ => ?_, fun h => h ▸ completeShapes⟩
  obtain ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, ⟨e, el⟩, -⟩ := (equations_figureEightData z).1.1 he
  obtain ⟨-, hm, -⟩ := (equations_figureEightData z).2.1 hc
  generalize hX : z 0 = x at *
  generalize hY : z 1 = y at *
  have a : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx'.symm
  have b : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy'.symm
  field_simp at hm e
  have hyx : y = 1 - 1 / x := by field_simp; linear_combination hm
  have sq : x ^ 2 = x - 1 := by
    subst hyx
    field_simp at e
    grind
  have yx : y = x := by rw [hyx]; field_simp; linear_combination -sq
  have : (x - ω) * (x - (1 - ω)) = 0 := by linear_combination sq - ω_sq
  rcases mul_eq_zero.1 this with h | h
  · funext i
    fin_cases i
    · exact hX.trans (sub_eq_zero.1 h)
    · exact hY.trans (yx.trans (sub_eq_zero.1 h))
  · exfalso
    have hc' : starRingEnd ℂ ω = 1 - ω := by apply Complex.ext <;> norm_num [ω]
    have hxw : x = starRingEnd ℂ ω := (sub_eq_zero.1 h).trans hc'.symm
    have p1 : 1 / (1 - starRingEnd ℂ ω) = starRingEnd ℂ ω := by
      have := congrArg (starRingEnd ℂ) (edgeParameters_ω 1).1
      simpa [edgeParameters] using this
    have p2 : 1 - 1 / starRingEnd ℂ ω = starRingEnd ℂ ω := by
      have := congrArg (starRingEnd ℂ) (edgeParameters_ω 2).1
      simpa [edgeParameters] using this
    rw [yx, hxw, p1, p2, log_conj _ (by
      rw [← log_im, log_ω]; simp; linarith [Real.pi_pos]), log_ω] at el
    have := congrArg Complex.im el
    simp only [map_mul, conj_ofReal, conj_I, mul_neg, add_im, neg_im, mul_im, mul_re, I_re, I_im,
      ofReal_re, ofReal_im, re_ofNat, im_ofNat] at this
    linarith [Real.pi_pos]

/-- On the example two curves suffice: with the gluing equations they are as strong as trivial
holonomy along every loop of the cusp. -/
theorem equations_iff_isCompleteShape (z : Fin 2 → ℂ) :
    figureEightData.EdgeEquations z ∧ figureEightData.CuspEquations z ↔
      figureEightData.EdgeEquations z ∧ figureEight.IsCompleteShape (figureEightData.shape z) := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, h.1.1, h.2.2.2.2 _, h.2.2.2.2 _⟩⟩
  obtain rfl := (equations_iff z).1 h
  rw [shape_figureEightData]
  convert isCompleteShape_figureEight using 1
  funext t; cases t <;> rfl

/-- For any data, complete shapes of the triangulation solve the completeness equations. -/
theorem cuspEquations_of_isCompleteShape {M : Type*} [TopologicalSpace M] {c : ℕ}
    (D : GluingData M c) {z : Fin c → ℂ} (h : D.triangulation.IsCompleteShape (D.shape z)) :
    D.CuspEquations z :=
  ⟨h.2.1, h.2.2.2 _, h.2.2.2 _⟩

/-- A flat pair: `z = -1` and `w = 2 + √3`. -/
def flatPair : Fin 2 → ℂ := ![((-1 : ℝ) : ℂ), ((2 + √3 : ℝ) : ℂ)]

lemma log_of_neg {x : ℝ} (hx : x < 0) : log (x : ℂ) = Real.log (-x) + π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_ofReal_of_neg hx, abs_of_neg hx]

/-- The flat pair solves the gluing equations and not the completeness equations: flat tetrahedra
are allowed, and the two groups differ. -/
theorem flatShapes :
    figureEightData.EdgeEquations flatPair ∧ ¬figureEightData.CuspEquations flatPair := by
  rw [(equations_figureEightData _).1, (equations_figureEightData _).2]
  simp only [flatPair, Matrix.cons_val_zero, Matrix.cons_val_one]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 + √3 := ⟨_, rfl⟩
  rw [← ha]
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : (2 : ℝ) < a := by rw [ha]; linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  have h2 : (a - 1) ^ 2 = 2 * a := by rw [ha]; nlinarith
  have h2' : ((a : ℂ) - 1) ^ 2 = 2 * a := by exact_mod_cast h2
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have ha1 : (1 : ℂ) - a ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
  have c1 : (1 : ℂ) / (1 - ((-1 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have c2 : (1 : ℂ) - 1 / ((-1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have c3 : (1 : ℂ) / (1 - (a : ℂ)) = ((1 / (1 - a) : ℝ) : ℂ) := by push_cast; ring
  have c4 : (1 : ℂ) - 1 / (a : ℂ) = ((1 - 1 / a : ℝ) : ℂ) := by push_cast; ring
  have e1 : 1 - 1 / a = (a - 1) / a := by field_simp
  have e2 : -(1 / (1 - a)) = (a - 1)⁻¹ := by rw [← neg_sub a 1, one_div, inv_neg, neg_neg]
  have hlog : 2 * Real.log (a - 1) = Real.log 2 + Real.log a := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← h2, Real.log_pow]
    norm_num
  have hnd : (((-1 : ℝ) : ℂ) ≠ 0 ∧ ((-1 : ℝ) : ℂ) ≠ 1) ∧ (a : ℂ) ≠ 0 ∧ (a : ℂ) ≠ 1 :=
    ⟨by norm_num, ha0, fun h => ha1 (by rw [h, sub_self])⟩
  have la : log (a : ℂ) = Real.log a := (ofReal_log (by linarith)).symm
  have lm : log ((-1 : ℝ) : ℂ) = π * I := by
    rw [log_of_neg (by norm_num)]; simp
  have lh : log ((1 / 2 : ℝ) : ℂ) = -(Real.log 2 : ℝ) := by
    rw [← ofReal_log (by norm_num), one_div, Real.log_inv, ofReal_neg]
  have hlog' := congrArg Complex.ofReal hlog
  push_cast at hlog'
  refine ⟨⟨hnd, ⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩
  · rw [c1]; push_cast; field_simp; linear_combination h2'
  · rw [c1, c4, la, lm, lh,
      ← ofReal_log (by rw [e1]; exact div_nonneg (by linarith) (by linarith)),
      e1, Real.log_div (by linarith) (by linarith)]
    push_cast
    linear_combination hlog'
  · rw [c1, c2]; push_cast; field_simp; linear_combination -h2'
  · rw [c1, c2, c3, la, lh, ← ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      log_of_neg (div_neg_of_pos_of_neg one_pos (by linarith) : 1 / (1 - a) < 0), e2, Real.log_inv]
    push_cast
    linear_combination -hlog'
  · have hm := h.2.1
    rw [c3] at hm
    have hm' : (-1 : ℝ)⁻¹ * (1 / (1 - a)) = 1 := by exact_mod_cast hm
    have h0 : 1 - a ≠ 0 := by linarith
    field_simp at hm'
    linarith

/-- The conjugate shapes have every product `1` and the angle sum `-2π`: they solve the
completeness equations and not the gluing equations. -/
theorem not_edgeEquations_conj :
    (∀ e, ∏ t, ∏ j, edgeParameters (figureEightData.shape (fun _ => starRingEnd ℂ ω) t) j ^
        figureEightData.triangulation.edgeCount e t j = 1) ∧
      figureEightData.CuspEquations (fun _ => starRingEnd ℂ ω) ∧
      ¬figureEightData.EdgeEquations (fun _ => starRingEnd ℂ ω) := by
  have h := isCompleteShape_conj figureEight _ isCompleteShape_figureEight
  have hs : figureEightData.shape (fun _ => starRingEnd ℂ ω) =
      fun _ : Bool => starRingEnd ℂ ω := by
    rw [shape_figureEightData]; funext t; cases t <;> rfl
  have hc := cuspEquations_of_isCompleteShape figureEightData (z := fun _ => starRingEnd ℂ ω)
    (by rw [hs]; exact h)
  refine ⟨by rw [hs]; exact h.2.2.1, hc, fun he => ?_⟩
  have := congrArg Complex.im (congrFun ((equations_iff _).1 ⟨he, hc⟩) 0)
  simp [ω] at this
  linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]

/-- The pair `z = w = i` does not solve the gluing equations. -/
theorem not_edgeEquations_I : ¬figureEightData.EdgeEquations (fun _ => I) := fun h => by
  have e := ((equations_figureEightData _).1.1 h).2.1.1
  have := congrArg Complex.im e
  norm_num [pow_two, Complex.inv_im, Complex.inv_re, Complex.normSq] at this

/-- The longitude is needed: `z = -1`, `w = 2` solves the meridian's equation alone. -/
theorem not_cuspEquations_longitude :
    figureEightData.meridian.holonomy (figureEightData.shape ![-1, 2]) = 1 ∧
      ¬figureEightData.CuspEquations ![-1, 2] := by
  refine ⟨?_, fun h => ?_⟩
  · rw [shape_figureEightData]
    show ∏ t : Bool, ∏ j, edgeParameters (if t then (2 : ℂ) else -1) j ^
      shortLoop.cornerCount t j = 1
    simp [cornerCount_shortLoop, Fin.prod_univ_three, edgeParameters]
    norm_num
  · have := ((equations_figureEightData _).2.1 h).2.2
    norm_num at this

/-- The meridian is needed: `z = -1`, `w = 1 / 2` solves the longitude's equation alone. -/
theorem not_cuspEquations_meridian :
    figureEightData.longitude.holonomy (figureEightData.shape ![-1, 1 / 2]) = 1 ∧
      ¬figureEightData.CuspEquations ![-1, 1 / 2] := by
  refine ⟨?_, fun h => ?_⟩
  · rw [shape_figureEightData]
    show ∏ t : Bool, ∏ j, edgeParameters (if t then (1 / 2 : ℂ) else -1) j ^
      longLoop.cornerCount t j = 1
    simp [cornerCount_longLoop, Fin.prod_univ_three, edgeParameters, zpow_neg, zpow_ofNat]
    norm_num
  · have := ((equations_figureEightData _).2.1 h).2.1
    norm_num at this

/-- A shape `0` or `1`, which is no tetrahedron, solves neither group. -/
theorem not_equations_of_degenerate {M : Type*} [TopologicalSpace M] {c : ℕ} (D : GluingData M c)
    {z : Fin c → ℂ} {t : D.triangulation.Tet} (ht : D.shape z t = 0 ∨ D.shape z t = 1) :
    ¬D.EdgeEquations z ∧ ¬D.CuspEquations z :=
  ⟨fun h => ht.elim (h.1 t).1 (h.1 t).2, fun h => ht.elim (h.1 t).1 (h.1 t).2⟩

/-- At every edge the dihedral angles, the arguments of the parameters, add up to `2 π`. -/
theorem sum_arg_eq_two_pi {M : Type*} [TopologicalSpace M] {c : ℕ} {D : GluingData M c}
    {z : Fin c → ℂ} (h : D.EdgeEquations z) (e : D.triangulation.Edge) :
    ∑ t, ∑ j, (D.triangulation.edgeCount e t j : ℝ) * arg (edgeParameters (D.shape z t) j) =
      2 * π := by
  have := congrArg Complex.im (h.2 e).2
  simpa [log_im] using this

/-- Each pair of opposite edges of a tetrahedron is glued to edges of the triangulation twice in
all. -/
theorem sum_edgeCount_eq_two {M : Type*} [TopologicalSpace M] {c : ℕ} (D : GluingData M c)
    (t : D.triangulation.Tet) (j : Fin 3) : ∑ e, D.triangulation.edgeCount e t j = 2 := by
  classical
  calc ∑ e, D.triangulation.edgeCount e t j
      = #{s : TetEdge | s.parameterIndex = j} := by
        rw [card_eq_sum_card_fiberwise (f := D.triangulation.edge t) (t := univ) fun _ _ => by simp]
        exact sum_congr rfl fun e _ => congrArg card (by ext s; simp [and_comm])
    _ = 2 := by revert j; decide +kernel

/-- Non-example: a meridian taken twice is no meridian and longitude, as it does not generate the
homology of the cusp. -/
theorem not_exists_meridian_twice :
    ¬∃ D : GluingData (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 2,
      D.triangulation = figureEight ∧ HEq D.meridian shortLoop ∧ HEq D.longitude shortLoop := by
  rintro ⟨⟨T, h1, μ, lam, hm, hl, hg, _, _⟩, rfl, hμ, hlam⟩
  obtain rfl := eq_of_heq hμ
  obtain rfl := eq_of_heq hlam
  obtain ⟨m, n, h⟩ := hg _ flux_mem_peripheralCycles.2.1
  have h0 := congrArg Prod.snd (IndexExamples.periods_eq_zero_of_mem _ h)
  have e1 := congrArg Prod.snd periods_curves.1
  have e2 := congrArg Prod.snd periods_curves.2.1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero] at h0
  simp only at e1 e2
  have s0 : shortLoop.flux false 3 0 = 0 := by linarith
  rw [s0] at h0
  linarith

/-- Non-example: the double of a tetrahedron, with four cusps, carries no data. -/
theorem triangulation_ne_doubled {c : ℕ} (D : GluingData _ c) : D.triangulation ≠ doubled :=
  fun h => by
    obtain ⟨T, h1, _, _, _, _, _, _, _⟩ := D
    dsimp only at h
    subst h
    have := h1.1.2 ((0 : Fin 4))
    simp at this

/-- Non-example: a gluing with a torus cusp beside finite vertices carries no data, though it has
two simple closed curves generating the homology of the torus. -/
theorem not_exists_conedTorus :
    (∀ φ ∈ ConedTorus.gluing.peripheralCycles, ∃ m n : ℤ,
        φ - (m • ConedTorus.firstLoop.flux + n • ConedTorus.secondLoop.flux) ∈
          ConedTorus.gluing.peripheralBoundaries) ∧
      ¬∃ D : GluingData (GluedSpace ConedTorus.side ConedTorus.perm fun _ a => a = 0) 1,
        D.triangulation = ConedTorus.gluing :=
  ⟨ConedTorus.generates_loops, fun ⟨D, h⟩ => ConedTorus.not_isOneCusped (h ▸ D.isOneCusped)⟩

/-- Non-example: a loop that crosses itself is no meridian, though with the longitude it generates
the homology of the cusp. -/
theorem not_exists_curled_meridian :
    (∀ φ ∈ figureEight.peripheralCycles, ∃ m n : ℤ,
        φ - (m • curlLoop.flux + n • longLoop.flux) ∈ figureEight.peripheralBoundaries) ∧
      ¬∃ D : GluingData (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 2,
        D.triangulation = figureEight ∧ HEq D.meridian curlLoop := by
  refine ⟨generates_curlLoop_longLoop, ?_⟩
  rintro ⟨⟨T, h1, m, l, hm, hl, hg, _, _⟩, rfl, hc⟩
  obtain rfl := eq_of_heq hc
  exact not_isPeripheralCurve_curlLoop hm

/-- Non-example: it is no longitude either. -/
theorem not_exists_curled_longitude :
    ¬∃ D : GluingData (GluedSpace figureEightSide figureEightPerm fun _ _ => True) 2,
      D.triangulation = figureEight ∧ HEq D.longitude curlLoop := by
  rintro ⟨⟨T, h1, m, l, hm, hl, hg, _, _⟩, rfl, hc⟩
  obtain rfl := eq_of_heq hc
  exact not_isPeripheralCurve_curlLoop hl

end GluingData.Sanity

end
