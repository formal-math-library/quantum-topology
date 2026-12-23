/-
Smooth pairs as functions and forms, and the Hessian in components.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutSpaces

/-!
# The Hessian in components

The fields of smooth pairs are the orthogonal sum of those of functions and those of forms.  In
the two components the Hessian of a perturbed functional is `(γ, b) ↦ (δ b, d γ + P b)` for the
infinitesimal gauge action `d`, its adjoint `δ` and the Hessian on forms `P`, so it is the roll-up
of the deformation complex which is cut along a slab.

## Main definitions

* `FarTopology.InstantonClosed.Casson.splitFields`: the decomposition.

## Main results

* `FarTopology.InstantonClosed.Casson.inner_splitFields`: it keeps the inner product.
* `FarTopology.InstantonClosed.Casson.splitFields_hessianEnd`: the Hessian in components.
-/

open Set Module InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the projection to the functions. -/
theorem toPair_functionProj (u : PairFields e) :
    toPair (functionProj u : PairFields e) = ((toPair u).1, 0) := by
  simp [functionProj, toPair_formPart, Prod.ext_iff]

variable (e) in
/-- **Smooth pairs are functions and forms.** -/
def splitFields : PairFields e ≃ₗ[ℝ] functionFields e × formFields e where
  toLinearMap := functionProj.prod formProj
  invFun p := (p.1 : PairFields e) + (p.2 : PairFields e)
  left_inv u := by simp [functionProj, formProj]
  right_inv p := by
    have h1 := mem_functionFields.1 p.1.2
    have h2 := mem_formFields.1 p.2.2
    refine Prod.ext (Subtype.ext (toPair_injective ?_)) (formFields_ext ?_)
    · simp [toPair_functionProj, Prod.ext_iff, h1, h2]
    · simp [formProj, toPair_formPart, h1]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The components of the decomposition. -/
@[simp]
theorem splitFields_apply (u : PairFields e) :
    splitFields e u = (functionProj u, formProj u) := rfl

/-- Against a function a field pairs by its function part. -/
theorem inner_functionProj (v : PairFields e) (γ : functionFields e) :
    ⟪functionProj v, γ⟫ = ⟪v, (γ : PairFields e)⟫ := by
  rw [Submodule.coe_inner, inner_eq_integral_pairInner, inner_eq_integral_pairInner]
  simp [pairInner, toPair_functionProj, mem_functionFields.1 γ.2]

/-- **The decomposition keeps the inner product.** -/
theorem inner_splitFields (u v : PairFields e) :
    ⟪(splitFields e u).1, (splitFields e v).1⟫ + ⟪(splitFields e u).2, (splitFields e v).2⟫ =
      ⟪u, v⟫ := by
  rw [splitFields_apply, splitFields_apply, inner_functionProj, inner_formProj, ← inner_add_right]
  exact congrArg _ ((splitFields e).symm_apply_apply v)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge action on the function part. -/
theorem gaugeEnd_functionProj {A : Form M} (hA : IsConnection A) (u : PairFields e) :
    (toPair (gaugeEnd hA (functionProj u) : PairFields e)).2 = covDeriv e A (toPair u).1 := by
  rw [toPair_gaugeEnd, toPair_functionProj]

variable (P : PerturbationFamily e) (π : P.Element)

/-- **The Hessian in components.** -/
theorem splitFields_hessianEnd {A : Form M} (hA : IsConnection A) (u : PairFields e) :
    splitFields e (hessianEnd P π hA u) = (gaugeAdjoint hA (formProj u),
      gaugeEnd hA (functionProj u) + formHessian P π hA (formProj u)) := by
  refine Prod.ext (Subtype.ext (toPair_injective (Prod.ext ?_ ?_))) (formFields_ext ?_)
  · rw [splitFields_apply, toPair_functionProj, toPair_gaugeAdjoint, toPair_hessianEnd]
    simp [hessian, extendedHessian, formProj, toPair_formPart]
  · rw [splitFields_apply, toPair_functionProj, mem_functionFields.1 (gaugeAdjoint hA _).2]
  · have hd : ∀ a x, covDeriv e A (0 : M → ℍ[ℝ]) a x = 0 := fun a x => by
      simp [covDeriv, OrientedFrame.deriv, Pi.zero_def, Manifold.frameDeriv_fun_const,
        Ring.lie_def]
    simp only [splitFields_apply, Submodule.coe_add, map_add, Prod.snd_add, gaugeEnd_functionProj,
      toPair_formHessian]
    simp only [formProj, LinearMap.codRestrict_apply, toPair_formPart, toPair_hessianEnd, hessian,
      extendedHessian, Prod.snd_add]
    funext a x
    simp [hd, add_assoc]

end FarTopology.InstantonClosed.Casson

end
