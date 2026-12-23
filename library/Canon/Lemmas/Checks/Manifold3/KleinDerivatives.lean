/-
The derivatives of Klein's invariants of the binary icosahedral group.
-/
import Canon.Lemmas.Checks.Manifold3.KleinForms
import Canon.Lemmas.Manifold3.Brieskorn.LensLinkEmbedding
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The derivatives of Klein's forms

The map `(k T, -H, f)` of `ℝ⁴ = ℂ²` to `ℂ³`, for Klein's forms `f`, `H`, `T` of degrees `12`, `20`
and `30`, is smooth and off the origin an immersion: the Jacobians of `f`, `T` and of `H`, `T` are
`12 H²` and `20 f⁴`, and `f` and `H` have no common zero but the origin.

The derivatives are found from those of the forms `t`, `W`, `X` of the octahedron, of degrees `6`,
`8` and `12`, with the Jacobians `-8 X` of `t`, `W`, `-12 W²` of `t`, `X` and `-1728 t³` of `W`,
`X`.

## Main definitions

* `Checks.Klein.map k`: the map.
* `Checks.Klein.mapD k`: its derivative in complex coordinates.

## Main results

* `Checks.Klein.contDiff_map`: the map is smooth.
* `Checks.Klein.fderiv_map`: its derivative.
* `Checks.Klein.linearIndependent_mapD`: off the origin it is an immersion.
-/

open scoped ContDiff
open Complex Manifold3

noncomputable section

namespace Checks.Klein

/-! ### The derivatives of the forms -/

/-- The derivative of `Checks.Klein.oct6` at `(u, v)` along `(a, b)`. -/
def oct6D (u v a b : ℂ) : ℂ := (5 * u ^ 4 * v - v ^ 5) * a + (u ^ 5 - 5 * u * v ^ 4) * b

/-- The derivative of `Checks.Klein.oct8` at `(u, v)` along `(a, b)`. -/
def oct8D (u v a b : ℂ) : ℂ :=
  (8 * u ^ 7 + 56 * u ^ 3 * v ^ 4) * a + (56 * u ^ 4 * v ^ 3 + 8 * v ^ 7) * b

/-- The derivative of `Checks.Klein.oct12` at `(u, v)` along `(a, b)`. -/
def oct12D (u v a b : ℂ) : ℂ :=
  (12 * u ^ 11 - 264 * u ^ 7 * v ^ 4 - 132 * u ^ 3 * v ^ 8) * a +
    (12 * v ^ 11 - 264 * u ^ 4 * v ^ 7 - 132 * u ^ 8 * v ^ 3) * b

/-- The derivative of `Checks.Klein.form12` at `(u, v)` along `(a, b)`. -/
def form12D (u v a b : ℂ) : ℂ := oct12D u v a b - 44 / 5 * root5 * oct6 u v * oct6D u v a b

/-- The derivative of `Checks.Klein.form20` at `(u, v)` along `(a, b)`. -/
def form20D (u v a b : ℂ) : ℂ :=
  oct8D u v a b * (oct12 u v + 38 / 3 * root5 * oct6 u v ^ 2) +
    oct8 u v * (oct12D u v a b + 76 / 3 * root5 * oct6 u v * oct6D u v a b)

/-- The derivative of `Checks.Klein.form30` at `(u, v)` along `(a, b)`. -/
def form30D (u v a b : ℂ) : ℂ :=
  (oct12 u v ^ 2 + 116 / 15 * root5 * oct12 u v * oct6 u v ^ 2 + 3444 / 5 * oct6 u v ^ 4) *
      oct6D u v a b +
    oct6 u v * (2 * oct12 u v + 116 / 45 * root5 * oct6 u v ^ 2) * oct12D u v a b

/-! ### The Jacobians -/

/-- The Jacobian of the forms of degrees `6` and `8`. -/
theorem jacobian_oct6_oct8 (u v : ℂ) :
    oct6D u v 1 0 * oct8D u v 0 1 - oct6D u v 0 1 * oct8D u v 1 0 = -8 * oct12 u v := by
  simp only [oct6D, oct8D, oct12]
  ring

/-- The Jacobian of the forms of degrees `6` and `12`. -/
theorem jacobian_oct6_oct12 (u v : ℂ) :
    oct6D u v 1 0 * oct12D u v 0 1 - oct6D u v 0 1 * oct12D u v 1 0 = -12 * oct8 u v ^ 2 := by
  simp only [oct6D, oct12D, oct8]
  ring

/-- The Jacobian of the forms of degrees `8` and `12`. -/
theorem jacobian_oct8_oct12 (u v : ℂ) :
    oct8D u v 1 0 * oct12D u v 0 1 - oct8D u v 0 1 * oct12D u v 1 0 = -1728 * oct6 u v ^ 3 := by
  simp only [oct8D, oct12D, oct6]
  ring

/-- The Jacobian of the forms of degrees `12` and `30`. -/
theorem jacobian_form12_form30 (u v : ℂ) :
    form12D u v 1 0 * form30D u v 0 1 - form12D u v 0 1 * form30D u v 1 0 =
      12 * form20 u v ^ 2 := by
  have h := jacobian_oct6_oct12 u v
  have hr := root5_sq
  simp only [form12D, form30D, form20]
  generalize oct6 u v = t at *
  generalize oct8 u v = W at *
  generalize oct12 u v = X at *
  generalize root5 = r at *
  linear_combination
    (-44 / 5 * r * t * (t * (2 * X + 116 / 45 * r * t ^ 2)) -
      (X ^ 2 + 116 / 15 * r * X * t ^ 2 + 3444 / 5 * t ^ 4)) * h -
    30996 * 12 / 225 * W ^ 2 * t ^ 4 * hr

/-- The Jacobian of the forms of degrees `20` and `30`. -/
theorem jacobian_form20_form30 (u v : ℂ) :
    form20D u v 1 0 * form30D u v 0 1 - form20D u v 0 1 * form30D u v 1 0 =
      20 * form12 u v ^ 4 := by
  have h1 := jacobian_oct6_oct8 u v
  have h2 := jacobian_oct6_oct12 u v
  have h3 := jacobian_oct8_oct12 u v
  have h := oct8_pow_three u v
  have hr := root5_sq
  simp only [form12, form20D, form30D]
  generalize oct6 u v = t at *
  generalize oct8 u v = W at *
  generalize oct12 u v = X at *
  generalize root5 = r at *
  linear_combination
    -(X + 38 / 3 * r * t ^ 2) * (X ^ 2 + 116 / 15 * r * X * t ^ 2 + 3444 / 5 * t ^ 4) * h1 +
    W * (76 / 3 * r * t * (t * (2 * X + 116 / 45 * r * t ^ 2)) -
      (X ^ 2 + 116 / 15 * r * X * t ^ 2 + 3444 / 5 * t ^ 4)) * h2 +
    (X + 38 / 3 * r * t ^ 2) * (t * (2 * X + 116 / 45 * r * t ^ 2)) * h3 +
    12 * (X ^ 2 + 116 / 15 * r * X * t ^ 2 + 3444 / 5 * t ^ 4 -
      76 / 3 * r * t * (t * (2 * X + 116 / 45 * r * t ^ 2))) * h +
    (170368 / 25 * X * t ^ 6 * r - 11616 / 5 * X ^ 2 * t ^ 4 - 937024 / 125 * t ^ 8 * r ^ 2 -
      4463424 / 25 * t ^ 8) * hr

/-! ### The derivatives along lines -/

/-- The derivative of the form of degree `6` along a line. -/
theorem hasDerivAt_oct6 (u v a b : ℂ) :
    HasDerivAt (fun s : ℂ => oct6 (u + s * a) (v + s * b)) (oct6D u v a b) 0 := by
  have hu : HasDerivAt (fun s : ℂ => u + s * a) a 0 := (hasDerivAt_mul_const a).const_add u
  have hv : HasDerivAt (fun s : ℂ => v + s * b) b 0 := (hasDerivAt_mul_const b).const_add v
  refine ((hu.mul hv).mul ((hu.pow 4).sub (hv.pow 4))).congr_deriv ?_
  simp [oct6D]
  ring

/-- The derivative of the form of degree `8` along a line. -/
theorem hasDerivAt_oct8 (u v a b : ℂ) :
    HasDerivAt (fun s : ℂ => oct8 (u + s * a) (v + s * b)) (oct8D u v a b) 0 := by
  have hu : HasDerivAt (fun s : ℂ => u + s * a) a 0 := (hasDerivAt_mul_const a).const_add u
  have hv : HasDerivAt (fun s : ℂ => v + s * b) b 0 := (hasDerivAt_mul_const b).const_add v
  refine (((hu.pow 8).add (((hu.pow 4).const_mul 14).mul (hv.pow 4))).add
    (hv.pow 8)).congr_deriv ?_
  simp [oct8D]
  ring

/-- The derivative of the form of degree `12` of the octahedron along a line. -/
theorem hasDerivAt_oct12 (u v a b : ℂ) :
    HasDerivAt (fun s : ℂ => oct12 (u + s * a) (v + s * b)) (oct12D u v a b) 0 := by
  have hu : HasDerivAt (fun s : ℂ => u + s * a) a 0 := (hasDerivAt_mul_const a).const_add u
  have hv : HasDerivAt (fun s : ℂ => v + s * b) b 0 := (hasDerivAt_mul_const b).const_add v
  refine ((((hu.pow 12).sub (((hu.pow 8).const_mul 33).mul (hv.pow 4))).sub
    (((hu.pow 4).const_mul 33).mul (hv.pow 8))).add (hv.pow 12)).congr_deriv ?_
  simp [oct12D]
  ring

/-- The derivative of Klein's form of degree `12` along a line. -/
theorem hasDerivAt_form12 (u v a b : ℂ) :
    HasDerivAt (fun s : ℂ => form12 (u + s * a) (v + s * b)) (form12D u v a b) 0 := by
  refine ((hasDerivAt_oct12 u v a b).sub
    (((hasDerivAt_oct6 u v a b).pow 2).const_mul (22 / 5 * root5))).congr_deriv ?_
  simp [form12D]
  ring

/-- The derivative of Klein's form of degree `20` along a line. -/
theorem hasDerivAt_form20 (u v a b : ℂ) :
    HasDerivAt (fun s : ℂ => form20 (u + s * a) (v + s * b)) (form20D u v a b) 0 := by
  refine ((hasDerivAt_oct8 u v a b).mul ((hasDerivAt_oct12 u v a b).add
    (((hasDerivAt_oct6 u v a b).pow 2).const_mul (38 / 3 * root5)))).congr_deriv ?_
  simp [form20D, -mul_eq_mul_left_iff]
  ring

/-- The derivative of Klein's form of degree `30` along a line. -/
theorem hasDerivAt_form30 (u v a b : ℂ) :
    HasDerivAt (fun s : ℂ => form30 (u + s * a) (v + s * b)) (form30D u v a b) 0 := by
  have h6 := hasDerivAt_oct6 u v a b
  have h12 := hasDerivAt_oct12 u v a b
  refine (h6.mul (((h12.pow 2).add ((h12.const_mul (116 / 45 * root5)).mul (h6.pow 2))).add
    ((h6.pow 4).const_mul (3444 / 25)))).congr_deriv ?_
  simp [form30D]
  ring

/-! ### The map -/

/-- The map `(k T, -H, f)` of `ℝ⁴` to `ℂ³`, in the coordinates `u = x₀ + ix₁`, `v = x₂ - ix₃`. -/
def map (k : ℂ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![k * form30 (lensFst x) (lensSnd x), -form20 (lensFst x) (lensSnd x),
    form12 (lensFst x) (lensSnd x)]

/-- The derivative of `Checks.Klein.map k` at `x` along the vector of coordinates `a` and `b`. -/
def mapD (k : ℂ) (x : EuclideanSpace ℝ (Fin 4)) (a b : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![k * form30D (lensFst x) (lensSnd x) a b,
    -form20D (lensFst x) (lensSnd x) a b, form12D (lensFst x) (lensSnd x) a b]

/-- **The map is smooth.** -/
theorem contDiff_map (k : ℂ) : ContDiff ℝ ∞ (map k) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> simp [map, form12, form20, form30, oct6, oct8, oct12] <;> fun_prop

/-- **The derivative of the map** is complex linear in the two coordinates. -/
theorem fderiv_map (k : ℂ) (x h : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (map k) x h = lensFst h • mapD k x 1 0 + lensSnd h • mapD k x 0 1 := by
  have hd : HasDerivAt (fun s : ℝ => map k (x + s • h)) (fderiv ℝ (map k) x h) 0 :=
    HasFDerivAt.hasLineDerivAt ((contDiff_map k).differentiable (by simp) x).hasFDerivAt h
  have hs : ∀ s : ℝ, map k (x + s • h) = WithLp.toLp 2
      ![k * form30 (lensFst x + s * lensFst h) (lensSnd x + s * lensSnd h),
        -form20 (lensFst x + s * lensFst h) (lensSnd x + s * lensSnd h),
        form12 (lensFst x + s * lensFst h) (lensSnd x + s * lensSnd h)] := fun s => by
    simp [map]
  simp only [hs] at hd
  ext i
  have hi := ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  fin_cases i
  · refine (hi.unique ((hasDerivAt_form30 (lensFst x) (lensSnd x) (lensFst h)
      (lensSnd h)).const_mul k).comp_ofReal).trans ?_
    simp [mapD, form30D, oct6D, oct12D]
    ring
  · refine (hi.unique (hasDerivAt_form20 (lensFst x) (lensSnd x) (lensFst h)
      (lensSnd h)).neg.comp_ofReal).trans ?_
    simp [mapD, form20D, oct6D, oct8D, oct12D]
    ring
  · refine (hi.unique (hasDerivAt_form12 (lensFst x) (lensSnd x) (lensFst h)
      (lensSnd h)).comp_ofReal).trans ?_
    simp [mapD, form12D, oct6D, oct12D]
    ring

/-- **Off the origin the map is an immersion.** -/
theorem linearIndependent_mapD {k : ℂ} (hk : k ≠ 0) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    LinearIndependent ℂ ![mapD k x 1 0, mapD k x 0 1] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 3) => z 2) h
  simp only [mapD, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hJ := jacobian_form12_form30 (lensFst x) (lensSnd x)
  have hK := jacobian_form20_form30 (lensFst x) (lensSnd x)
  have hor : form20 (lensFst x) (lensSnd x) ≠ 0 ∨ form12 (lensFst x) (lensSnd x) ≠ 0 := by
    by_contra! h3
    obtain ⟨hu, hv⟩ := eq_zero_of_forms_eq_zero h3.2 h3.1
    exact hx (eq_of_lensFst_eq_of_lensSnd_eq (by simpa using hu) (by simpa using hv))
  generalize form20 (lensFst x) (lensSnd x) = H at *
  generalize form12 (lensFst x) (lensSnd x) = f at *
  generalize form30D (lensFst x) (lensSnd x) 1 0 = T₁ at *
  generalize form30D (lensFst x) (lensSnd x) 0 1 = T₂ at *
  generalize form20D (lensFst x) (lensSnd x) 1 0 = H₁ at *
  generalize form20D (lensFst x) (lensSnd x) 0 1 = H₂ at *
  generalize form12D (lensFst x) (lensSnd x) 1 0 = f₁ at *
  generalize form12D (lensFst x) (lensSnd x) 0 1 = f₂ at *
  rcases hor with hH | hf
  · have hs : k * s * H ^ 2 = 0 := by
      linear_combination 1 / 12 * (k * T₂ * h2 - f₂ * h0 - k * s * hJ)
    have ht : k * t * H ^ 2 = 0 := by
      linear_combination 1 / 12 * (f₁ * h0 - k * T₁ * h2 - k * t * hJ)
    simpa [hk, hH] using And.intro hs ht
  · have hs : k * s * f ^ 4 = 0 := by
      linear_combination 1 / 20 * (-k * T₂ * h1 - H₂ * h0 - k * s * hK)
    have ht : k * t * f ^ 4 = 0 := by
      linear_combination 1 / 20 * (H₁ * h0 + k * T₁ * h1 - k * t * hK)
    simpa [hk, hf] using And.intro hs ht

end Checks.Klein
