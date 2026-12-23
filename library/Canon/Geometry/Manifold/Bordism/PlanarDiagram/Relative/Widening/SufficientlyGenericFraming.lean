import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Relative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.Ring.Real

open Set
open scoped Manifold

noncomputable section
namespace SufficientlyGenericFramingWidening

/-- The rotation of the plane by the angle `θ`, a point of `SO(2)`.
See more: Pstrągowski, Dualizable objects in bicategories, p. 109, unnumbered.
Catalogue: qt-def-sufficiently-generic-framing-of-a-framed-1-bordism-relative. -/
def rot (θ : ℝ) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by simp [Real.cos_sq_add_sin_sq]⟩

/-- The instance: on `w = ℝ` (model `𝓘(ℝ)`) with `f = id` and no chambering values, the rotation
framing `x ↦ rot (π + x)` is sufficiently generic, and it is not degenerate: it equals `-id` at
`0`, a twist point.
See more: Pstrągowski, Dualizable objects in bicategories, p. 109, unnumbered.
Catalogue: qt-def-sufficiently-generic-framing-of-a-framed-1-bordism-relative. -/
theorem isSufficientlyGenericFraming_real_rot :
    Manifold.IsSufficientlyGenericFraming 𝓘(ℝ) (fun x : ℝ => x) (fun x => rot (Real.pi + x)) ∅ ∧
    ((rot (Real.pi + 0) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have hpi : ((rot (Real.pi + 0) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
  refine ⟨⟨fun x hx => ?_, fun x _ y _ h => h, ?_⟩, hpi⟩
  · have h00 : Real.cos (Real.pi + x) = -1 := by
      have := congrFun (congrFun hx 0) 0
      simpa [rot] using this
    rw [mfderiv_eq_fderiv]
    have hfun : (fun y : ℝ =>
        ((rot (Real.pi + y) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0) = fun y => Real.sin (Real.pi + y) := by
      funext y; simp [rot]
    have hd : HasDerivAt (fun y : ℝ => Real.sin (Real.pi + y)) (Real.cos (Real.pi + x)) x := by
      simpa using ((hasDerivAt_id x).const_add Real.pi).sin
    rw [hfun, hd.hasFDerivAt.fderiv, h00]
    intro h
    change ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) = (0 : ℝ →L[ℝ] ℝ) at h
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
    norm_num at this
  · rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ (⟨y, hy, hyx⟩ | h)
    · apply hy
      rw [mfderiv_eq_fderiv, fderiv_fun_id]
      exact Function.surjective_id
    · exact h

/-- The source's standing assumption fails of the instance: the line `ℝ` is not compact, so it is
no 1-bordism (a bordism is a compact manifold with boundary).
See more: Pstrągowski, Dualizable objects in bicategories, p. 109, unnumbered.
Catalogue: qt-def-sufficiently-generic-framing-of-a-framed-1-bordism-relative. -/
theorem not_compactSpace_real : ¬ CompactSpace ℝ :=
  not_compactSpace_iff.2 inferInstance

/-- A second instance, for the function: on `w = ℝ` with `f x = x³` and no chambering values, the
shifted rotation framing `x ↦ rot (π + (x - 1))` is sufficiently generic, and it is not
degenerate: it equals `-id` at `1`, a twist point.
See more: Pstrągowski, Dualizable objects in bicategories, p. 109, unnumbered.
Catalogue: qt-def-sufficiently-generic-framing-of-a-framed-1-bordism-relative. -/
theorem isSufficientlyGenericFraming_cube_rot :
    Manifold.IsSufficientlyGenericFraming 𝓘(ℝ) (fun x : ℝ => x ^ 3)
      (fun x => rot (Real.pi + (x - 1))) ∅ ∧
    ((rot (Real.pi + (1 - 1)) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have hpi : ((rot (Real.pi + (1 - 1)) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
  have hcos : ∀ x : ℝ, ((rot (Real.pi + (x - 1)) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = -1 → Real.cos (x - 1) = 1 := by
    intro x hx
    have := congrFun (congrFun hx 0) 0
    have h' : Real.cos (Real.pi + (x - 1)) = -1 := by simpa [rot] using this
    rw [add_comm, Real.cos_add_pi] at h'
    linarith
  refine ⟨⟨fun x hx => ?_, fun x _ y _ h => (Odd.strictMono_pow (by decide)).injective h, ?_⟩,
    hpi⟩
  · have h00 : Real.cos (Real.pi + (x - 1)) = -1 := by
      rw [add_comm, Real.cos_add_pi, hcos x hx]
    rw [mfderiv_eq_fderiv]
    have hfun : (fun y : ℝ =>
        ((rot (Real.pi + (y - 1)) : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0) = fun y => Real.sin (Real.pi + (y - 1)) := by
      funext y; simp [rot]
    have hd : HasDerivAt (fun y : ℝ => Real.sin (Real.pi + (y - 1)))
        (Real.cos (Real.pi + (x - 1))) x := by
      simpa using (((hasDerivAt_id x).sub_const 1).const_add Real.pi).sin
    rw [hfun, hd.hasFDerivAt.fderiv, h00]
    intro h
    change ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) = (0 : ℝ →L[ℝ] ℝ) at h
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
    norm_num at this
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ (⟨y, hy, hyx⟩ | h)
    · have hxy : y = x := (Odd.strictMono_pow (by decide)).injective hyx
      subst hxy
      have hy0 : y ≠ 0 := by
        rintro rfl
        have h1 := hcos 0 hx
        rw [zero_sub, Real.cos_neg] at h1
        linarith [Real.cos_one_le]
      apply hy
      show Function.Surjective _
      rw [mfderiv_eq_fderiv, (hasDerivAt_pow 3 y).hasFDerivAt.fderiv]
      intro (z : ℝ)
      refine ⟨(z / (3 * y ^ 2) : ℝ), ?_⟩
      change (z / (3 * y ^ 2)) • (((3 : ℕ) : ℝ) * y ^ (3 - 1)) = z
      rw [smul_eq_mul]
      norm_num
      field_simp
    · exact h

/-- The source's standing assumption fails of `f x = x³`: it is no Morse function, since `0` is a
critical point of it (the derivative vanishes there) at which the second derivative vanishes too.
See more: Pstrągowski, Dualizable objects in bicategories, p. 109, unnumbered.
Catalogue: qt-def-sufficiently-generic-framing-of-a-framed-1-bordism-relative. -/
theorem cube_not_morse :
    deriv (fun x : ℝ => x ^ 3) 0 = 0 ∧ deriv (deriv fun x : ℝ => x ^ 3) 0 = 0 := by
  have h : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
    funext x
    simp
  rw [h]
  simp

end SufficientlyGenericFramingWidening
