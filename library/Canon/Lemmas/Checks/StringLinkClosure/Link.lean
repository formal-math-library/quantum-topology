/-
The closure of a string link as a smooth link of the 3-sphere.
-/
import Canon.Knot.DiscStringLink.Markov
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.DiscStringLink.Smooth
import Canon.Lemmas.Knot.TubeOrientation
import Canon.Lemmas.LinkHomotopy.Markov.Closure
import Canon.Lemmas.Manifold3.ProjectiveSplitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The closure of a string link as a smooth link

The strings of a string link are vertical near both faces of the cylinder, so their closures in the
3-sphere are smooth curves.

## Main definitions and results

* `Checks.StringLinkClosure.link γ`: the closure of `γ` as a smooth link of the unit sphere of `ℝ⁴`.
* `Checks.StringLinkClosure.link_apply`: its curves are those of `DiscStringLink.closure γ`.
-/

open Set Real DiscStringLink Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.StringLinkClosure

/-! ### Coordinates of the solid torus -/

/-- The coordinates in `ℝ⁴` of the point of the standard solid torus at the height `q.1` over the
point `q.2` of the disc. -/
def coords (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (√(‖q.2‖ ^ 2 + 1))⁻¹ • !₂[q.2.re, q.2.im, cos (2 * π * q.1), sin (2 * π * q.1)]

/-- The point of the unit sphere of `ℝ⁴` over the point `q.1` of the disc at the height `q.2`. -/
def point (q : ℂ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold3.complexSphereHomeomorph (toSphere q.1 q.2)

theorem coe_point (q : ℂ × ℝ) : (point q : EuclideanSpace ℝ (Fin 4)) = coords q.swap := by
  have h0 := (LinkHomotopy.coe_toSphere q.1 q.2).1
  have h1 := (LinkHomotopy.coe_toSphere q.1 q.2).2
  ext i
  fin_cases i
  · show ((toSphere q.1 q.2 : EuclideanSpace ℂ (Fin 2)) 0).re = _
    rw [h0]
    simp [coords]
  · show ((toSphere q.1 q.2 : EuclideanSpace ℂ (Fin 2)) 0).im = _
    rw [h0]
    simp [coords]
  · show ((toSphere q.1 q.2 : EuclideanSpace ℂ (Fin 2)) 1).re = _
    rw [h1, Circle.coe_exp, Complex.smul_re, Complex.exp_ofReal_mul_I_re]
    simp [coords]
  · show ((toSphere q.1 q.2 : EuclideanSpace ℂ (Fin 2)) 1).im = _
    rw [h1, Circle.coe_exp, Complex.smul_im, Complex.exp_ofReal_mul_I_im]
    simp [coords]

/-- Points are equal exactly if they lie over one point of the disc, at heights that differ by an
integer. -/
theorem point_eq_iff {q q' : ℂ × ℝ} : point q = point q' ↔ q.1 = q'.1 ∧ ∃ m : ℤ, q.2 = q'.2 + m :=
  Manifold3.complexSphereHomeomorph.injective.eq_iff.trans LinkHomotopy.toSphere_eq_iff

theorem continuous_point : Continuous point :=
  Manifold3.complexSphereHomeomorph.continuous.comp LinkHomotopy.continuous_toSphere

/-- The solid torus is parametrised smoothly. -/
theorem contDiff_coords : ContDiff ℝ ∞ coords := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => (√(‖q.2‖ ^ 2 + 1))⁻¹ := by
    refine ContDiff.inv (ContDiff.sqrt ((contDiff_snd.norm_sq ℝ).add contDiff_const)
      fun q => by positivity) fun q => by positivity
  refine h.smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · exact ContDiff.cos (contDiff_const.mul contDiff_fst)
  · exact ContDiff.sin (contDiff_const.mul contDiff_fst)

/-- The derivative of the coordinates, up to a multiple of the position. -/
theorem exists_fderiv_coords (q v : ℝ × ℂ) : ∃ c : ℝ, fderiv ℝ coords q v =
    (√(‖q.2‖ ^ 2 + 1))⁻¹ • !₂[v.2.re, v.2.im, -sin (2 * π * q.1) * (2 * π * v.1),
      cos (2 * π * q.1) * (2 * π * v.1)] +
    c • !₂[q.2.re, q.2.im, cos (2 * π * q.1), sin (2 * π * q.1)] := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ × ℂ → ℝ, κ = fun q => (√(‖q.2‖ ^ 2 + 1))⁻¹ := ⟨_, rfl⟩
  have h : HasFDerivAt κ (fderiv ℝ κ q) q := by
    rw [hκ]
    exact ((ContDiff.inv (ContDiff.sqrt ((contDiff_snd.norm_sq ℝ).add contDiff_const)
      fun q => by positivity) fun q => by positivity : ContDiff ℝ ∞ _).differentiable
        (by simp) q).hasFDerivAt
  have hp : ∀ (i : Fin 4) (f : ℝ × ℂ → ℝ) (f' : ℝ × ℂ →L[ℝ] ℝ), (∀ x, coords x i = κ x * f x) →
      HasFDerivAt f f' q → fderiv ℝ coords q v i = κ q * f' v + fderiv ℝ κ q v * f q :=
    fun i f f' hf hf' => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q
        (contDiff_coords.differentiable (by simp) q).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun x => coords x i) q = κ q • f' + f q • fderiv ℝ κ q := by
        rw [funext hf]
        exact (h.mul hf').fderiv
      refine (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L v) (h1.symm.trans h2)).trans ?_
      simp [mul_comm]
  have h2 : HasFDerivAt (fun x : ℝ × ℂ => 2 * π * x.1)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ) q :=
    hasFDerivAt_fst.const_mul (2 * π)
  refine ⟨fderiv ℝ κ q v, ?_⟩
  rw [show (√(‖q.2‖ ^ 2 + 1))⁻¹ = κ q by rw [hκ]]
  ext i
  fin_cases i
  · rw [hp _ (fun x => x.2.re) _ (fun x => by simp [coords, hκ])
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt]
    simp
  · rw [hp _ (fun x => x.2.im) _ (fun x => by simp [coords, hκ])
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt]
    simp
  · rw [hp _ _ _ (fun x => by simp [coords, hκ]) h2.cos]
    simp
  · rw [hp _ _ _ (fun x => by simp [coords, hκ]) h2.sin]
    simp

/-- The coordinates preserve orientation: the position followed by the derivatives upwards and in
two directions of the disc, the second a quarter turn from the first, has positive determinant. -/
theorem det_coords_pos (q : ℝ × ℂ) {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : c ≠ 0) :
    0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) => (![coords q, fderiv ℝ coords q (r, 0),
      fderiv ℝ coords q (0, c), fderiv ℝ coords q (0, c * Complex.I)] a) b).det := by
  obtain ⟨c₁, h₁⟩ := exists_fderiv_coords q (r, 0)
  obtain ⟨c₂, h₂⟩ := exists_fderiv_coords q (0, c)
  obtain ⟨c₃, h₃⟩ := exists_fderiv_coords q (0, c * Complex.I)
  have hκ : 0 < (√(‖q.2‖ ^ 2 + 1))⁻¹ := by positivity
  rw [h₁, h₂, h₃, coords]
  set κ := (√(‖q.2‖ ^ 2 + 1))⁻¹
  have hn : 0 < c.re ^ 2 + c.im ^ 2 := by
    have := Complex.normSq_pos.2 hc
    rw [Complex.normSq_apply] at this
    nlinarith
  have key : 0 < κ ^ 4 * (2 * π * r) * (c.re ^ 2 + c.im ^ 2) := by positivity
  convert key using 1
  have hcs := Real.cos_sq_add_sin_sq (2 * π * q.1)
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination κ ^ 4 * (2 * π * r) * (c.re ^ 2 + c.im ^ 2) * hcs

/-- The derivative of the coordinates is injective. -/
theorem injective_fderiv_coords (q : ℝ × ℂ) : Function.Injective (fderiv ℝ coords q) :=
  Manifold.injective_of_det_ne_zero (coords q) (fderiv ℝ coords q).toLinearMap (by
    simpa using (det_coords_pos q one_pos one_ne_zero).ne')

/-! ### The closed curves -/

/-- Where the values of a function near `1` repeat those near `0`, it may be evaluated at the
difference with an integer instead of the fractional part. -/
theorem comp_fract_eventuallyEq {V : Type*} {f : ℝ → V} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t, |t| < ε → f (t + 1) = f t) (s₀ : ℝ) :
    (fun s => f (Int.fract s)) =ᶠ[𝓝 s₀] fun s => f (s - ⌊s₀⌋) := by
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  filter_upwards [Ioo_mem_nhds (a := (⌊s₀⌋ : ℝ) - min ε 1) (by linarith [Int.floor_le s₀])
    (Int.lt_floor_add_one s₀)] with s hs
  rcases le_or_gt (⌊s₀⌋ : ℝ) s with h1 | h1
  · rw [Int.fract_eq_iff.2 ⟨by linarith, by linarith [hs.2], ⌊s₀⌋, sub_sub_cancel _ _⟩]
  · have h2 : Int.fract s = s - ⌊s₀⌋ + 1 := Int.fract_eq_iff.2
      ⟨by linarith [hs.1, min_le_right ε 1], by linarith, ⌊s₀⌋ - 1, by push_cast; ring⟩
    rw [h2]
    exact h _ (abs_lt.2 ⟨by linarith [hs.1, min_le_left ε 1], by linarith⟩)

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The closure of a string as a curve in `ℝ⁴`. -/
def closedCurve (γ : DiscStringLink p) (i : Fin n) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  coords (γ.curve i (Int.fract (θ / (2 * π)))).swap

/-- Near every parameter the closure is a string with its parameter shifted by an integer. -/
theorem closedCurve_eventuallyEq (γ : DiscStringLink p) (i : Fin n) (θ₀ : ℝ) :
    closedCurve γ i =ᶠ[𝓝 θ₀] fun θ => coords (γ.curve i (θ / (2 * π) - ⌊θ₀ / (2 * π)⌋)).swap := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  have h1 := comp_fract_eventuallyEq (f := fun s => coords (γ.curve i s).swap) hε (fun t ht => by
    obtain ⟨e1, e2⟩ := h i t (Or.inl (abs_lt.1 ht).2.le)
    obtain ⟨e3, e4⟩ := h i (t + 1) (Or.inr (by linarith [(abs_lt.1 ht).1]))
    simp only [DiscStringLink.curve, e1, e2, e3, e4, coords, Prod.swap_prod_mk, mul_add, mul_one,
      cos_add_two_pi, sin_add_two_pi]) (θ₀ / (2 * π))
  exact ((continuous_id.div_const (2 * π)).tendsto θ₀).eventually h1

/-- The closures of the strings are smooth curves. -/
theorem contDiff_closedCurve (γ : DiscStringLink p) (i : Fin n) :
    ContDiff ℝ ∞ (closedCurve γ i) := by
  refine contDiff_iff_contDiffAt.2 fun θ₀ => ?_
  refine ContDiffAt.congr_of_eventuallyEq ?_ (closedCurve_eventuallyEq γ i θ₀)
  have h := (γ.contDiff_curve i).comp
    ((contDiff_id.div_const (2 * π)).sub contDiff_const : ContDiff ℝ ∞ fun θ : ℝ =>
      θ / (2 * π) - ⌊θ₀ / (2 * π)⌋)
  exact (contDiff_coords.comp (h.snd.prodMk h.fst)).contDiffAt

/-- The closures of the strings are immersed. -/
theorem deriv_closedCurve_ne_zero (γ : DiscStringLink p) (i : Fin n) (θ₀ : ℝ) :
    deriv (closedCurve γ i) θ₀ ≠ 0 := by
  rw [(closedCurve_eventuallyEq γ i θ₀).deriv_eq]
  set s := θ₀ / (2 * π) - ⌊θ₀ / (2 * π)⌋
  have h1 : HasDerivAt (fun θ : ℝ => θ / (2 * π) - ⌊θ₀ / (2 * π)⌋) (1 / (2 * π)) θ₀ :=
    ((hasDerivAt_id θ₀).div_const (2 * π)).sub_const _
  have h2 : HasDerivAt (γ.curve i) (deriv (γ.curve i) s) s :=
    ((γ.contDiff_curve i).differentiable (by simp) s).hasDerivAt
  have h3 := (contDiff_coords.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ₀
    ((ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt θ₀ (h2.scomp θ₀ h1))
  rw [show deriv (fun θ => coords (γ.curve i (θ / (2 * π) - ⌊θ₀ / (2 * π)⌋)).swap) θ₀ = _ from
    h3.deriv]
  refine fun e => γ.deriv_curve_ne_zero i s ?_
  have h4 := injective_fderiv_coords _ (e.trans (map_zero _).symm)
  have h5 := (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).injective (h4.trans (map_zero _).symm)
  exact (smul_eq_zero.1 h5).resolve_left (by positivity)

/-- At a parameter in `[0, 1)` the height of a string lies in `[0, 1)`. -/
theorem height_fract_mem (γ : DiscStringLink p) (i : Fin n) (s : ℝ) :
    γ.height i (Int.fract s) ∈ Ico (0 : ℝ) 1 := by
  rcases (Int.fract_nonneg s).eq_or_lt with h | h
  · rw [← h, γ.height_of_nonpos i le_rfl]
    exact ⟨le_rfl, one_pos⟩
  · exact ⟨(γ.height_mem_Ioo i h (Int.fract_lt_one s)).1.le,
      (γ.height_mem_Ioo i h (Int.fract_lt_one s)).2⟩

/-- The closures of the strings are disjoint and have no double points. -/
theorem eq_of_closedCurve_eq (γ : DiscStringLink p) {i j : Fin n} {θ θ' : ℝ}
    (h : closedCurve γ i θ = closedCurve γ j θ') : i = j ∧ ∃ m : ℤ, θ - θ' = m * (2 * π) := by
  obtain ⟨e1, m, e2⟩ := point_eq_iff.1 (Subtype.ext ((coe_point _).trans (h.trans
    (coe_point _).symm)))
  have hi := height_fract_mem γ i (θ / (2 * π))
  have hj := height_fract_mem γ j (θ' / (2 * π))
  have e2' : γ.height i (Int.fract (θ / (2 * π))) = γ.height j (Int.fract (θ' / (2 * π))) + m := e2
  have hm : m = 0 := by
    have h2 : (-1 : ℝ) < m := by linarith [hi.1, hj.2]
    have h3 : (m : ℝ) < 1 := by linarith [hi.2, hj.1]
    have h4 : -1 < m := by exact_mod_cast h2
    have h5 : m < 1 := by exact_mod_cast h3
    omega
  rw [hm, Int.cast_zero, add_zero] at e2'
  obtain ⟨rfl, e3⟩ := γ.eq_of_eq (Subtype.ext e1) e2'
  obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e3
  exact ⟨rfl, k, by field_simp at hk; linarith⟩

/-- The closure of a string link as a smooth link of the unit sphere of `ℝ⁴`. -/
def link (γ : DiscStringLink p) : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  Knot.Link.ofSphereCurve (closedCurve γ) (contDiff_closedCurve γ)
    (fun i θ => by
      rw [closedCurve, ← Prod.swap_swap (γ.curve i _).swap, ← coe_point]
      exact (point _).2)
    (fun i θ => by
      rw [closedCurve, add_div, div_self (by positivity), Int.fract_add_one, closedCurve])
    (deriv_closedCurve_ne_zero γ) fun _ _ _ _ h => eq_of_closedCurve_eq γ h

/-- The points of the link. -/
theorem link_eq_point (γ : DiscStringLink p) (i : Fin n) (θ : ℝ) :
    link γ i θ = point (γ.curve i (Int.fract (θ / (2 * π)))) :=
  Subtype.ext (coe_point _).symm

/-- The components of the link are the curves of the closure. -/
theorem link_apply (γ : DiscStringLink p) (i : Fin n) (θ : ℝ) :
    link γ i θ = Manifold3.complexSphereHomeomorph (γ.closure i θ) :=
  link_eq_point γ i θ

end Checks.StringLinkClosure
