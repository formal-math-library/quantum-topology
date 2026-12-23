/-
The linearised Cauchy-Riemann equation for product structures, along curves in one fibre.
-/
import Canon.Lemmas.BareCurves.Tube.Covers
import Canon.Lemmas.BareCurves.Tube.OpenEquation
import Canon.Lemmas.BareCurves.Tube.Structures

/-!
# The linearised equation along curves in one fibre

The slope `ρ` of a product structure depends on `z 0`. In a fibre, where `z 0` is constant, the
functions `re (z k) + i im (z k) / ρ` are holomorphic. In these coordinates the linearised equation
of a curve in the fibre is the usual one, with a term for the derivative of `ρ`.

## Main definition

* `BareCurves.slopeCoordinate ρ`: the coordinate of the plane for the slope `ρ`.

## Main results

* `BareCurves.linearisedEquation_productStructure`: the linearised equation.
* `BareCurves.exists_of_linearisedEquation`: the linearised equation in the coordinates, up to
  vectors tangent to the curve.
* `BareCurves.mem_range_curveDeriv`: tangent vectors of the curve in the coordinates.
-/

open Complex Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ComplexConjugate

noncomputable section

namespace BareCurves

/-- The coordinate of the plane in which the almost complex structure `stretch l` is multiplication
by `i`. -/
def slopeCoordinate (l : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (1 : ℂ) + imCLM.smulRight ((l⁻¹ : ℝ) * I)

theorem slopeCoordinate_apply (l : ℝ) (z : ℂ) : slopeCoordinate l z = ⟨z.re, l⁻¹ * z.im⟩ := by
  apply Complex.ext <;> simp [slopeCoordinate, mul_comm]

theorem slopeCoordinate_stretch {l : ℝ} (hl : l ≠ 0) (z : ℂ) :
    slopeCoordinate l (stretch l z) = I * slopeCoordinate l z := by
  apply Complex.ext <;> simp [slopeCoordinate_apply, stretch_apply, hl]

theorem injective_slopeCoordinate {l : ℝ} (hl : l ≠ 0) :
    Function.Injective (slopeCoordinate l) := fun z w h => by
  rw [slopeCoordinate_apply, slopeCoordinate_apply, Complex.mk.injEq] at h
  exact Complex.ext h.1 (mul_left_cancel₀ (inv_ne_zero hl) h.2)

/-- The derivative of the norm at a positive number. -/
theorem hasFDerivAt_norm_ofReal {x : ℝ} (hx : 0 < x) :
    HasFDerivAt (fun z : ℂ => ‖z‖) reCLM (x : ℂ) := by
  have h1 := (hasStrictFDerivAt_norm_sq (x : ℂ)).hasFDerivAt.sqrt (by simpa using hx.ne')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [Complex.inner, abs_of_pos hx]
  field_simp

theorem turn_single_one : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
  simp [turn]

variable {U : Opens (Fin 3 → ℂ)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → U} {w : S → Fin 3 → ℂ} {p : S} {ρ : ℝ → ℝ}
  {x r : ℝ}

/-- **The linearised equation for a product structure.** -/
theorem linearisedEquation_productStructure (hU : ∀ z ∈ U, z 0 ≠ 0) (hx : 0 < x)
    (hp : (u p).1 0 = x) (hρ : ρ x ≠ 0) (hr : HasDerivAt ρ r x) (v : EuclideanSpace ℝ (Fin 2)) :
    linearisedEquation (productStructure 1 ρ) u w p v = fun j =>
      if j = 0 then curveDeriv (E := Fin 3 → ℂ) w p v 0 +
        I * curveDeriv (E := Fin 3 → ℂ) w p (turn v) 0
      else curveDeriv (E := Fin 3 → ℂ) w p v j +
        stretch (ρ x) (curveDeriv (E := Fin 3 → ℂ) w p (turn v) j) + (r * (w p 0).re : ℝ) *
          ((curveDeriv (E := Fin 3 → ℂ) u p (turn v) j).re * I +
            ((ρ x)⁻¹ ^ 2 * (curveDeriv (E := Fin 3 → ℂ) u p (turn v) j).im : ℝ)) := by
  let A₀ : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
    .pi fun j => if j = 0 then (stretch 1).comp (.proj j) else 0
  let A₁ : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
    .pi fun j => if j = 0 then 0 else (reCLM.smulRight I).comp (.proj j)
  let A₂ : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
    .pi fun j => if j = 0 then 0 else (imCLM.smulRight (1 : ℂ)).comp (.proj j)
  let F : (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ := fun z =>
    A₀ + ρ ‖z 0‖ • A₁ - (ρ ‖z 0‖)⁻¹ • A₂
  have h1 (z : ℂ) : stretch 1 z = I * z := by apply Complex.ext <;> simp [stretch_apply]
  have h2 (l : ℝ) (z : ℂ) : stretch l z = l * (z.re * I) - l⁻¹ * z.im := by
    apply Complex.ext <;> simp [stretch_apply]
  have hA (v : Fin 3 → ℂ) (j : Fin 3) : A₀ v j = (if j = 0 then I * v 0 else 0) ∧
      A₁ v j = (if j = 0 then 0 else (v j).re * I) ∧
        A₂ v j = if j = 0 then 0 else ((v j).im : ℂ) := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [A₀, A₁, A₂, h1]
    · simp [A₀, A₁, A₂, hj]
  have hF (z : U) : structureAt (productStructure 1 ρ) z = F z := by
    refine ContinuousLinearMap.ext fun v => (productStructure_apply 1 ρ z v).trans
      (funext fun j => ?_)
    have h3 : F z v j = A₀ v j + ρ ‖z.1 0‖ * A₁ v j - (ρ ‖z.1 0‖ : ℂ)⁻¹ * A₂ v j := by simp [F]
    rw [h3, (hA v j).1, (hA v j).2.1, (hA v j).2.2, h1, h2, h2]
    fin_cases j
    · have := hU z z.2
      simp
      field
    · simp
    · simp
  have h4 : ‖(u p).1 0‖ = x := by rw [hp, norm_real, Real.norm_of_nonneg hx.le]
  have hF' : HasFDerivAt F ((r • reCLM.comp (.proj 0)).smulRight A₁ +
      ((r / ρ x ^ 2) • reCLM.comp (.proj 0)).smulRight A₂) (u p).1 := by
    have h3 : HasFDerivAt (fun z : Fin 3 → ℂ => ‖z 0‖) (reCLM.comp (.proj 0)) (u p).1 :=
      (hp ▸ hasFDerivAt_norm_ofReal hx).comp (u p).1 (hasFDerivAt_apply 0 (u p).1)
    have h5 := HasDerivAt.comp_hasFDerivAt (u p).1 (h4 ▸ hr) h3
    have h6 := HasDerivAt.comp_hasFDerivAt (u p).1 (h4 ▸ hr.inv hρ) h3
    refine (((h5.smul_const A₁).const_add A₀).sub (h6.smul_const A₂)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun c => funext fun j => ?_
    simp [h4]
    ring
  rw [linearisedEquation_opens hF, hF'.fderiv]
  funext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [F, hA]
  · simp [F, hA, hj, h2, h4]
    ring

theorem partialDeriv_slopeCoordinate (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p) (l : ℝ)
    (j : Fin 3) (k : Fin 2) : partialDeriv (fun q => slopeCoordinate l ((u q).1 j)) k p =
      slopeCoordinate l (curveDeriv (E := Fin 3 → ℂ) u p (EuclideanSpace.single k 1) j) := by
  have h1 : HasFDerivAt (fun z : Fin 3 → ℂ => slopeCoordinate l (z j))
      ((slopeCoordinate l).comp (.proj j)) (u p).1 :=
    (slopeCoordinate l).hasFDerivAt.comp (u p).1 (hasFDerivAt_apply j (u p).1)
  refine (partialDeriv_comp_val h1.differentiableAt hu k).trans ?_
  rw [h1.fderiv]
  rfl

section Fibre

variable (hx : 0 < x) (hρ : ρ x ≠ 0) (hu : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p)
  (hux : ∀ q, (u q).1 0 = x)
  (hJ : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 0 (1 : ℝ)) =
    productStructure 1 ρ (u p)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) u p (EuclideanSpace.single 1 (1 : ℝ))))
include hu hux

theorem curveDeriv_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := Fin 3 → ℂ) u p v 0 = 0 := by
  have h := (hasMFDerivAt_comp_val (hasFDerivAt_apply (𝕜 := ℝ) 0 (u p).1).differentiableAt
    hu).mfderiv
  rw [funext hux, mfderiv_const, (hasFDerivAt_apply (𝕜 := ℝ) 0 (u p).1).fderiv] at h
  exact (DFunLike.congr_fun h v).symm

include hx hρ hJ

/-- The coordinates of a holomorphic curve in a fibre are holomorphic. -/
theorem partialDeriv_slopeCoordinate_zero {j : Fin 3} (hj : j ≠ 0) :
    partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 0 p =
      I * partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 1 p := by
  have h : curveDeriv (E := Fin 3 → ℂ) u p (EuclideanSpace.single 0 1) j =
      stretch (ρ ‖(u p).1 0‖) (curveDeriv (E := Fin 3 → ℂ) u p (EuclideanSpace.single 1 1) j) :=
    (congrFun hJ j).trans (congrArg (fun A : (Fin 3 → ℂ) →L[ℝ] ℂ =>
      A (curveDeriv (E := Fin 3 → ℂ) u p (EuclideanSpace.single 1 1))) (if_neg hj))
  rw [partialDeriv_slopeCoordinate hu, partialDeriv_slopeCoordinate hu, h, hux, norm_real,
    Real.norm_of_nonneg hx.le, slopeCoordinate_stretch hρ]

/-- The coordinates of the tangent vectors. -/
theorem slopeCoordinate_curveDeriv (v : EuclideanSpace ℝ (Fin 2)) {j : Fin 3} (hj : j ≠ 0) :
    slopeCoordinate (ρ x) (curveDeriv (E := Fin 3 → ℂ) u p v j) =
      (v 1 + v 0 * I) * partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 1 p := by
  have h1 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h2 : curveDeriv (E := Fin 3 → ℂ) u p v j =
      v 0 • curveDeriv (E := Fin 3 → ℂ) u p (EuclideanSpace.single 0 1) j +
        v 1 • curveDeriv (E := Fin 3 → ℂ) u p (EuclideanSpace.single 1 1) j := by
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    rfl
  rw [h2, map_add, map_smul, map_smul, ← partialDeriv_slopeCoordinate hu,
    ← partialDeriv_slopeCoordinate hu, partialDeriv_slopeCoordinate_zero hx hρ hu hux hJ hj,
    real_smul, real_smul]
  ring

/-- Vectors tangent to a curve in a fibre. -/
theorem mem_range_curveDeriv {v : Fin 3 → ℂ} (h0 : v 0 = 0) {c : ℂ} (h : ∀ j ≠ 0,
    slopeCoordinate (ρ x) (v j) =
      c * partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 1 p) :
    v ∈ range (curveDeriv (E := Fin 3 → ℂ) u p) := by
  refine ⟨!₂[c.im, c.re], funext fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · rw [h0, curveDeriv_apply_zero hu hux]
  · refine injective_slopeCoordinate hρ ?_
    rw [slopeCoordinate_curveDeriv hx hρ hu hux hJ _ hj, h j hj]
    simp [re_add_im]

/-- **The linearised equation along a curve in a fibre**, in the coordinates and up to vectors
tangent to the curve. -/
theorem exists_of_linearisedEquation (hU : ∀ z ∈ U, z 0 ≠ 0) (hr : HasDerivAt ρ r x)
    (hw : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) w p)
    (h : linearisedEquation (productStructure 1 ρ) u w p (EuclideanSpace.single 1 1) ∈
      range (curveDeriv (E := Fin 3 → ℂ) u p)) :
    partialDeriv (fun q => w q 0) 0 p = I * partialDeriv (fun q => w q 0) 1 p ∧
      ∃ c : ℂ, ∀ j ≠ 0, partialDeriv (fun q => slopeCoordinate (ρ x) (w q j)) 1 p +
        I * partialDeriv (fun q => slopeCoordinate (ρ x) (w q j)) 0 p =
          c * partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 1 p -
            (r / ρ x : ℝ) * (w p 0).re *
              conj (partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 1 p) := by
  have h2 {A : (Fin 3 → ℂ) → ℂ} {A' : (Fin 3 → ℂ) →L[ℝ] ℂ} (hA : HasFDerivAt A A' (w p))
      (k : Fin 2) : partialDeriv (fun q => A (w q)) k p =
        A' (curveDeriv (E := Fin 3 → ℂ) w p (EuclideanSpace.single k 1)) := by
    rw [partialDeriv_comp_fderiv hA.differentiableAt hw, hA.fderiv]
    rfl
  have hη (j : Fin 3) (k : Fin 2) : partialDeriv (fun q => slopeCoordinate (ρ x) (w q j)) k p =
      slopeCoordinate (ρ x) (curveDeriv (E := Fin 3 → ℂ) w p (EuclideanSpace.single k 1) j) :=
    h2 (A := fun z => slopeCoordinate (ρ x) (z j))
      ((slopeCoordinate (ρ x)).hasFDerivAt.comp (w p) (hasFDerivAt_apply j (w p))) k
  have hw0 (k : Fin 2) : partialDeriv (fun q => w q 0) k p =
      curveDeriv (E := Fin 3 → ℂ) w p (EuclideanSpace.single k 1) 0 :=
    h2 (hasFDerivAt_apply 0 (w p)) k
  obtain ⟨v, hv⟩ := h
  rw [linearisedEquation_productStructure hU hx (hux p) hρ hr, turn_single_one] at hv
  rw [hw0, hw0]
  constructor
  · have h3 := (congrFun hv 0).symm
    rw [if_pos rfl, curveDeriv_apply_zero hu hux] at h3
    linear_combination -I * h3 +
      curveDeriv (E := Fin 3 → ℂ) w p (EuclideanSpace.single 0 1) 0 * I_sq
  · refine ⟨v 1 + v 0 * I, fun j hj => ?_⟩
    have h3 := congrArg (slopeCoordinate (ρ x)) (congrFun hv j).symm
    have h5 (c : ℂ) (s : ℝ) : slopeCoordinate (ρ x)
        (s * (c.re * I + ((ρ x)⁻¹ ^ 2 * c.im : ℝ))) =
          (s / ρ x : ℝ) * (I * conj (slopeCoordinate (ρ x) c)) := by
      obtain ⟨m, hm⟩ : ∃ m, m = (ρ x)⁻¹ ^ 2 * c.im := ⟨_, rfl⟩
      rw [← hm]
      apply Complex.ext
      · simp only [slopeCoordinate_apply, conj_im, add_re, mul_re, ofReal_re, ofReal_im, I_re,
          I_im, hm]
        field
      · simp [slopeCoordinate_apply]
        field
    rw [if_neg hj, map_add, map_add, slopeCoordinate_stretch hρ, h5,
      slopeCoordinate_curveDeriv hx hρ hu hux hJ v hj, ← partialDeriv_slopeCoordinate hu,
      partialDeriv_slopeCoordinate_zero hx hρ hu hux hJ hj, map_mul, conj_I] at h3
    rw [hη, hη]
    push_cast at h3 ⊢
    linear_combination h3 + r / ρ x * (w p 0).re *
      conj (partialDeriv (fun q => slopeCoordinate (ρ x) ((u q).1 j)) 1 p) * I_sq

end Fibre

end BareCurves

end
