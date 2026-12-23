/-
Bilinear forms invariant under the adjoint action and the law for brackets.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Checks.PlaneMotionForm
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Invariance under a Lie group and under its Lie algebra

A bilinear form on the Lie algebra of a Lie group that is invariant under the adjoint action
satisfies `B [z, x] y + B x [z, y] = 0`.  For a connected group the converse holds.  It fails for
the motions `z ↦ i ^ r z + b` of the complex plane, whose Lie algebra is abelian: the real part of
the product changes its sign under a quarter turn.

## Main results

* `Checks.form_lie_add_eq_zero`: invariance under the group gives the law for brackets.
* `Checks.isInvariantUnderAdjointAction_iff`: for connected groups the two are equivalent.
* `Checks.not_isInvariantUnderAdjointAction_productForm`: not so for the motions of the plane.
-/

open Set Filter LieGroup
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The inverse of the unit acts on the Lie algebra as the identity. -/
theorem adjoint_inv_one_apply (v : GroupLieAlgebra I G) : adjoint I G (1 : G)⁻¹ v = v := by
  have e : (fun h : G => (1 : G)⁻¹ * h * ((1 : G)⁻¹)⁻¹) = id := by
    funext h
    simp
  show mfderiv I I (fun h : G => (1 : G)⁻¹ * h * ((1 : G)⁻¹)⁻¹) 1 v = v
  rw [e, mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E}

/-- The values of a bilinear form on two vectors moved by the adjoint action have at the identity
the derivative given by the brackets. -/
theorem exists_hasMFDerivAt_form_adjoint (B : LinearMap.BilinForm ℝ E)
    (x y : GroupLieAlgebra I G) :
    ∃ L : E →L[ℝ] ℝ,
      HasMFDerivAt I 𝓘(ℝ, ℝ) (fun g : G => B (adjoint I G g⁻¹ x) (adjoint I G g⁻¹ y)) 1 L ∧
        ∀ z : GroupLieAlgebra I G, L z = -(B (⁅z, x⁆ : GroupLieAlgebra I G) y +
          B x (⁅z, y⁆ : GroupLieAlgebra I G)) := by
  let B' : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)
  have hd : ∀ v : GroupLieAlgebra I G,
      HasMFDerivAt I 𝓘(ℝ, E) (fun g : G => @id E (adjoint I G g⁻¹ v)) 1
        (mfderiv I 𝓘(ℝ, E) (fun g : G => @id E (adjoint I G g⁻¹ v)) 1) := fun v =>
    (((contMDiff_adjoint_apply I).comp
      (contMDiff_id.inv.prodMk contMDiff_const)).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨_, ⟨?_, B'.hasFDerivWithinAt_of_bilinear (hd x).2 (hd y).2⟩, fun z => ?_⟩
  · exact B'.isBoundedBilinearMap.continuous.continuousAt.comp
      (f := fun g : G => (@id E (adjoint I G g⁻¹ x), @id E (adjoint I G g⁻¹ y)))
      ((hd x).1.prodMk (hd y).1)
  · have hv : ∀ v : GroupLieAlgebra I G, writtenInExtChartAt I 𝓘(ℝ, E) (1 : G)
        (fun g : G => @id E (adjoint I G g⁻¹ v)) (extChartAt I (1 : G) 1) = v := fun v => by
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, extChartAt_to_inv]
      exact adjoint_inv_one_apply v
    have hm : ∀ v : GroupLieAlgebra I G,
        (mfderiv I 𝓘(ℝ, E) (fun g : G => @id E (adjoint I G g⁻¹ v)) 1 : E →L[ℝ] E) z =
          -@id E (⁅z, v⁆ : GroupLieAlgebra I G) := fun v => mfderiv_adjoint_inv_apply I z v
    have key : ∀ a b c d : E, B' a (-b) + B' (-c) d = -(B c d + B a b) := fun a b c d => by
      rw [map_neg, map_neg, neg_apply, neg_add, add_comm]
      rfl
    exact (congrArg₂ (· + ·) (congrArg₂ (fun a b => B' a b) (hv x) (hm y))
      (congrArg₂ (fun a b => B' a b) (hm x) (hv y))).trans (key _ _ _ _)

/-- **Invariance under the group gives the law for brackets.** -/
theorem form_lie_add_eq_zero (h : Gauge.IsInvariantUnderAdjointAction I G B)
    (z x y : GroupLieAlgebra I G) :
    B (⁅z, x⁆ : GroupLieAlgebra I G) y + B x (⁅z, y⁆ : GroupLieAlgebra I G) = 0 := by
  obtain ⟨L, hL, hz⟩ := exists_hasMFDerivAt_form_adjoint B x y
  rw [show (fun g : G => B (adjoint I G g⁻¹ x) (adjoint I G g⁻¹ y)) = fun _ => B x y from
    funext fun g => h g⁻¹ x y] at hL
  rw [← neg_eq_zero, ← hz, hL.mfderiv.symm.trans mfderiv_const]
  rfl

/-- For a connected group the law for brackets is equivalent to invariance under the group. -/
theorem isInvariantUnderAdjointAction_iff [PreconnectedSpace G] :
    Gauge.IsInvariantUnderAdjointAction I G B ↔ ∀ z x y : GroupLieAlgebra I G,
      B (⁅z, x⁆ : GroupLieAlgebra I G) y + B x (⁅z, y⁆ : GroupLieAlgebra I G) = 0 := by
  refine ⟨form_lie_add_eq_zero, fun h g x y => ?_⟩
  have hf : ∀ a : G, HasMFDerivAt I 𝓘(ℝ, ℝ)
      (fun g : G => B (adjoint I G g⁻¹ x) (adjoint I G g⁻¹ y)) a (0 : E →L[ℝ] ℝ) := fun a => by
    obtain ⟨L, hL, hz⟩ := exists_hasMFDerivAt_form_adjoint B (adjoint I G a⁻¹ x)
      (adjoint I G a⁻¹ y)
    rw [show L = 0 from ContinuousLinearMap.ext fun z =>
      (hz z).trans ((congrArg (- ·) (h _ _ _)).trans neg_zero), ← inv_mul_cancel a] at hL
    have hm : HasMFDerivAt I I (fun b : G => a⁻¹ * b) a (mfderiv I I (fun b : G => a⁻¹ * b) a) :=
      (contMDiff_mul_left.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have hb : ∀ (b : G) (v : GroupLieAlgebra I G),
        adjoint I G b⁻¹ v = adjoint I G (a⁻¹ * b)⁻¹ (adjoint I G a⁻¹ v) := fun b v => by
      rw [← adjoint_mul_apply, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact ((hL.comp a hm).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
      ).congr_of_eventuallyEq
        (Eventually.of_forall fun b => congrArg₂ (fun v w : E => B v w) (hb b x) (hb b y))
  have hc := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
    (fun a _ => (hf a).mdifferentiableAt) (fun a _ => (hf a).mfderiv) (mem_univ g⁻¹)
    (mem_univ (1 : G))
  simp only [inv_inv] at hc
  exact hc.trans (congrArg₂ (fun v w : E => B v w) (adjoint_inv_one_apply x)
    (adjoint_inv_one_apply y))

end General

/-! ### The motions of the plane -/

open Goldman.ConePoint
open Goldman.FlipGroup (E₀)

/-- **The law for brackets does not give invariance** under a group that is not connected. -/
theorem not_isInvariantUnderAdjointAction_productForm :
    (∀ Z X Y : lieAlgebra, productForm (⁅Z, X⁆ : lieAlgebra) Y +
      productForm X (⁅Z, Y⁆ : lieAlgebra) = 0) ∧
        ¬ Gauge.IsInvariantUnderAdjointAction model Motion productForm := by
  refine ⟨productForm_lie_add_eq_zero, fun h => ?_⟩
  have h1 := h (mk 0 rot) (vector 1) (vector 1)
  rw [productForm_adjoint_rot.1, productForm_adjoint_rot.2] at h1
  norm_num at h1

end Checks
