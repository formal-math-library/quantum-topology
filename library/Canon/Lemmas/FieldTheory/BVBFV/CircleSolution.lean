/-
A solution of the master equation on a planar surface that uses both of its terms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ConjugatePair
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.FieldTheory.BVBFV.PlanarSurface

/-!
# A solution on a planar surface

On a planar surface let `F 𝔹` be the value of the one-form part of `𝔹` on a tangent vector of the boundary.
Then `Ω F` is `iħ` times the derivative `G` of the function part, and `F - (i / ħ) x ξ G` solves
the master equation for a conjugate pair `x`, `ξ`.

## Main results

* `BVBFV.CircleSolution.quantumOperator_solution`
* `BVBFV.CircleSolution.exists_derivAt_ne_zero`
-/

open Module Manifold BVBFV.ConjugatePair
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.CircleSolution

attribute [local instance] PlanarSurface.edgeChartedSpace PlanarSurface.isManifold_edge

/-- The planar surface with its boundary in the `B`-representation. -/
def surface : PolarisedManifold 1 :=
  PlanarSurface.surface ∅ isClopen_empty

/-- A point of the boundary. -/
def top : surface.N :=
  PlanarSurface.point

/-- A tangent vector there. -/
def horizontal : TangentSpace (𝓡 1) top :=
  PlanarSurface.direction

/-- The value on the horizontal vector of a one-form on the boundary. -/
def slope : formsOn surface surface.bPart 1 →ₗ[ℝ] ℝ where
  toFun β := β.1 top ![horizontal]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derivative along the horizontal vector of a function on the boundary. -/
def tilt : formsOn surface surface.bPart 0 →ₗ[ℝ] ℝ :=
  slope ∘ₗ formsOnDeriv surface surface.bPart surface.isClopen_aPart.compl 0

/-- The linear function `F`, at a point of the fields. -/
def slopeAt : (fields surface (pair 0)).Point → ℝ
  | ⟨Sum.inr (Sum.inr 1), β⟩ => slope β
  | _ => 0

/-- The linear function `G`, at a point of the fields. -/
def derivAt : (fields surface (pair 0)).Point → ℝ
  | ⟨Sum.inr (Sum.inr 0), β⟩ => tilt β
  | _ => 0

/-- A linear function as a functional. -/
def linear (φ : (fields surface (pair 0)).Point → ℝ) : List (fields surface (pair 0)).Point → ℂ
  | [x] => φ x
  | _ => 0

/-- The function `G` is a formal functional. -/
theorem derivAt_mem : linear derivAt ∈ formalFunctionals (fields surface (pair 0)) ℂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post i v v'
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [linear]
    rcases i with i | q | _ | q <;> simp [derivAt]
    exact_mod_cast map_add tilt _ _
  · intro pre post i r v
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [linear]
    rcases i with i | q | _ | q <;> simp [derivAt]
    exact_mod_cast map_smul tilt r _
  · intro pre post x y
    rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp [linear]

/-- The function `F` is a formal functional. -/
theorem slopeAt_mem : linear slopeAt ∈ formalFunctionals (fields surface (pair 0)) ℂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre post i v v'
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [linear]
    rcases i with i | q | _ | _ | q <;> simp [slopeAt]
    exact_mod_cast map_add slope _ _
  · intro pre post i r v
    rcases pre with _ | ⟨x, _ | ⟨y, pre⟩⟩ <;> rcases post with _ | ⟨z, post⟩ <;>
      simp [linear]
    rcases i with i | q | _ | _ | q <;> simp [slopeAt]
    exact_mod_cast map_smul slope r _
  · intro pre post x y
    rcases pre with _ | ⟨p, _ | ⟨q, pre⟩⟩ <;> simp [linear]

/-- The derivative of `F` is `G`. -/
theorem derivation_slope :
    derivation (boundaryDerivative surface) (linear slopeAt) = linear derivAt := by
  funext l
  rcases l with _ | ⟨⟨i, v⟩, _ | ⟨y, l⟩⟩
  · rfl
  · rcases i with i | q | _ | q <;>
      simp [derivation, derivationAux, GradedMap.apply, boundaryDerivative, linear, slopeAt,
        derivAt, koszulSign, GradedSpace.listDegree, tilt]; rfl
  · have key : ∀ (l pre : List (fields surface (pair 0)).Point), 2 ≤ pre.length + l.length →
        derivationAux (boundaryDerivative surface) (linear slopeAt) pre l = 0 := by
      intro l
      induction l with
      | nil => intro pre _; rfl
      | cons x l ih =>
        intro pre hlen
        show _ * _ + derivationAux _ _ _ l = 0
        rw [ih _ (by simp at hlen ⊢; omega), add_zero, List.sum_eq_zero fun z hz => ?_, mul_zero]
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
        rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases l with _ | ⟨a, l⟩ <;>
          simp_all [linear]
    exact key _ [] (by simp)

/-- The function `G` is killed by the vector field. -/
theorem derivation_deriv : derivation (boundaryDerivative surface) (linear derivAt) = 0 := by
  have key : ∀ (l pre : List (fields surface (pair 0)).Point),
      derivationAux (boundaryDerivative surface) (linear derivAt) pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih =>
      intro pre
      show _ * _ + derivationAux _ _ _ l = 0
      rw [ih, add_zero, List.sum_eq_zero fun z hz => ?_, mul_zero]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases l with _ | ⟨a, l⟩ <;> simp [linear]
      obtain ⟨i, v⟩ := x
      rcases i with i | q | q <;> simp [GradedMap.apply, boundaryDerivative] at hw
      all_goals subst hw; rfl
  funext l
  exact key l []

/-- The functional `F + c x ξ G`. -/
def combination (c : ℂ) : List (fields surface (pair 0)).Point → ℂ :=
  linear slopeAt + c • mul (dualPair (P := surface) 0 1) (linear derivAt)

/-- The combination is a formal functional. -/
theorem combination_mem (c : ℂ) :
    combination c ∈ formalFunctionals (fields surface (pair 0)) ℂ :=
  Submodule.add_mem _ slopeAt_mem (Submodule.smul_mem _ _ (mul_mem (dualPair_mem 0 1) derivAt_mem))

/-- The vector field takes the combination to `G`. -/
theorem derivation_combination (c : ℂ) :
    derivation (boundaryDerivative surface) (combination c) = linear derivAt := by
  rw [combination, derivation_add, derivation_smul, derivation_mul, derivation_slope,
    derivation_deriv, derivation_of_isResidual (isResidual_dualPair 0 1), zero_mul', mul_zero']
  simp

/-- The product of two conjugate coordinates with `G` on three arguments. -/
theorem mul_dualPair_deriv_apply (a b x : (fields surface (pair 0)).Point)
    (ha : derivAt a = 0) (hb : derivAt b = 0) :
    mul (dualPair (P := surface) 0 1) (linear derivAt) [a, b, x] =
      dualPair (P := surface) 0 1 [a, b] * derivAt x := by
  simp [mul, splits, linear, dualPair, ha, hb, GradedSpace.listDegree, koszulSign]

/-- The Laplacian of the combination is `c G`. -/
theorem laplacian_combination (c : ℂ) :
    laplacian (form 0) (combination c) = c • linear derivAt := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp [laplacian, combination, linear, mul, splits, dualPair]
  · have h : ∀ (g : ℤ) (v : pair 0 g) (w : pair 0 (-1 - g)),
        combination c [leftPoint (boundaryFields surface) w, leftPoint (boundaryFields surface) v, x] =
          dualPair (P := surface) 0 1
            [leftPoint (boundaryFields surface) w, leftPoint (boundaryFields surface) v] *
          (c * derivAt x) := by
      intro g v w
      simp only [combination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_dualPair_deriv_apply _ _ _ rfl rfl]
      simp [linear]
      ring
    have h1 := congrFun (laplacian_dualPair (P := surface) 0 1) []
    simp only [laplacian, h, finsum_eq_sum_of_fintype, ← Finset.sum_mul] at h1 ⊢
    rw [← finsum_mul, ← smul_mul_assoc, h1]
    simp [one, linear]
  · have h : ∀ (a b : (fields surface (pair 0)).Point), combination c (a :: b :: x :: y :: l) = 0 := by
      intro a b
      have hm : mul (dualPair (P := surface) 0 1) (linear derivAt) (a :: b :: x :: y :: l) = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
        have hlen := (length_and_degree_of_mem_splits hs).1
        obtain ⟨s₁, s₂, t⟩ := s
        rcases s₁ with _ | ⟨p, _ | ⟨q, _ | ⟨r, s₁⟩⟩⟩ <;>
          rcases s₂ with _ | ⟨p', _ | ⟨q', s₂⟩⟩ <;> simp [dualPair, linear] at hlen ⊢
      simp [combination, linear, hm]
    simp [laplacian, h, linear]

/-- The quantum operator takes the combination to `(ħ² c + iħ) G`. -/
theorem quantumOperator_combination (ħ : ℝ) (c : ℂ) :
    quantumOperator (form 0) ħ (combination c) =
      (((ħ ^ 2 : ℝ) : ℂ) * c + Complex.I * ħ) • linear derivAt := by
  funext l
  simp [quantumOperator, laplacian_combination,
    abelianBoundaryOperator_eq surface ħ (combination_mem c), derivation_combination,
    Complex.real_smul]
  ring

/-- **The solution `F - (i / ħ) x ξ G`.** -/
theorem quantumOperator_solution {ħ : ℝ} (hħ : ħ ≠ 0) :
    quantumOperator (form 0) ħ (combination (-(Complex.I / ħ))) = 0 := by
  have h : ((ħ ^ 2 : ℝ) : ℂ) * -(Complex.I / ħ) + Complex.I * ħ = 0 := by
    have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    push_cast
    field_simp
    ring
  rw [quantumOperator_combination, h, zero_smul]

/-- A linear function of the plane on the boundary, as a field. -/
def height : formsOn surface surface.bPart 0 :=
  ⟨fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) z) (Fin 0)
      (PlanarSurface.exists_deriv_ne_zero.choose
        (((show PlanarSurface.Edge from z) : Lasagna.PlanarPants.Pants) : ℂ)),
    (isSmoothForm_constOfIsEmpty_iff _).2
      (PlanarSurface.exists_deriv_ne_zero.choose.contDiff.contMDiff.comp
        PlanarSurface.contMDiff_plane),
    fun _ hz => absurd (Set.notMem_empty _) hz⟩

/-- **The function `G` is not zero.** -/
theorem exists_derivAt_ne_zero : linear derivAt [⟨Sum.inr (Sum.inr 0), height⟩] ≠ 0 := by
  show ((tilt height : ℝ) : ℂ) ≠ 0
  rw [Complex.ofReal_ne_zero]
  show Manifold.extDeriv (𝓡 1) height.1 top ![horizontal] ≠ 0
  have hd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (fun z : surface.N =>
      PlanarSurface.exists_deriv_ne_zero.choose
        (((show PlanarSurface.Edge from z) : Lasagna.PlanarPants.Pants) : ℂ)) top :=
    ((PlanarSurface.exists_deriv_ne_zero.choose.contDiff.contMDiff.comp
      PlanarSurface.contMDiff_plane) top).mdifferentiableAt (n := ∞) (by simp)
  exact ne_of_eq_of_ne (extDeriv_constOfIsEmpty_apply _ top hd horizontal)
    PlanarSurface.exists_deriv_ne_zero.choose_spec

end BVBFV.CircleSolution

end
