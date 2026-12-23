/-
Sections of the adjoint bundle as forms with values in the functions on the torsor.
-/
import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AssociatedBundle

/-!
# Sections of the adjoint bundle as forms

A function `z` on `P` with values in `Lie G` gives the form `f ↦ (p ↦ z(p)(f))`.  It is a section
of the adjoint bundle exactly when the form at `p` is the form at `p g` composed with conjugation
by `g`.

## Main results

* `ClassicalLanglands.mem_equivariantSections_adjoint_iff`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct AlgebraicGeometry HopfAlgebra

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- The form of an element of `A ⊗ Lie G`. -/
def sectionForm : A ⊗[k] adjointComodule k H →ₗ[k] H →ₗ[k] A :=
  evalTensor k H A ∘ₗ (TensorProduct.comm k A (PointDerivation k H)).toLinearMap

/-- The form of a pure tensor. -/
@[simp]
theorem sectionForm_tmul (a : A) (ξ : adjointComodule k H) (f : H) :
    sectionForm (a ⊗ₜ ξ) f = PointDerivation.toForm k H ξ f • a :=
  rfl

/-- An element is determined by its form. -/
theorem sectionForm_injective : Function.Injective (sectionForm (k := k) (H := H) (A := A)) :=
  evalTensor_injective.comp (TensorProduct.comm k A _).injective

/-- The form is natural in the coefficients. -/
theorem sectionForm_rTensor (g : A →ₗ[k] B) (z : A ⊗[k] adjointComodule k H) :
    sectionForm (g.rTensor _ z) = g ∘ₗ sectionForm z := by
  induction z with
  | zero => simp
  | tmul a ξ => exact LinearMap.ext fun f ↦ by simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]

/-- Scaling the coefficients scales the values. -/
theorem sectionForm_smul {C : Type*} [CommRing C] [Algebra k C] (c : C)
    (w : C ⊗[k] adjointComodule k H) (x : H) :
    sectionForm (c • w) x = c * sectionForm w x := by
  induction w with
  | zero => simp
  | tmul b η => simp [TensorProduct.smul_tmul']
  | add y y' hy hy' => simp only [smul_add, map_add, LinearMap.add_apply, mul_add, hy, hy']

variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)

/-- The bilinear pairing `(x, h) ↦ (p, g) ↦ δ(x)(p g) h(g)`. -/
def actPairing (U : Y.Opens) (δ : H →ₗ[k] totalSections f π U) :
    H ⊗[k] H →ₗ[k] productSections (H := H) f π U :=
  LinearMap.mul' k _ ∘ₗ
    TensorProduct.map ((actMap f π α hα U).toLinearMap ∘ₗ δ) (groupMap f π U).toLinearMap

/-- The form of the translate is the pairing at conjugation. -/
theorem sectionForm_actTwist (U : Y.Opens) (z : totalSections f π U ⊗[k] adjointComodule k H)
    (x : H) :
    sectionForm (actTwist f π α hα (adjointComodule k H) U z) x =
      actPairing f π α hα U (sectionForm z) (conjugationAlgHom k H x) := by
  induction z with
  | zero => simp [actPairing]
  | add y y' hy hy' =>
    simp only [map_add, LinearMap.add_apply, hy, hy', actPairing, LinearMap.comp_add,
      TensorProduct.map_add_left]
  | tmul a ξ =>
    have e' : ∀ w : (adjointComodule k H) ⊗[k] H,
        sectionForm ((TensorProduct.comm k (adjointComodule k H) (productSections (H := H) f π U)).toLinearMap
          ((groupMap f π U).toLinearMap.lTensor (adjointComodule k H) w)) x =
            groupMap f π U (sectionForm (TensorProduct.comm k (adjointComodule k H) H w) x) :=
      fun w ↦ by
      induction w with
      | zero => simp
      | tmul η b => simp
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    have e'' : sectionForm (TensorProduct.comm k (adjointComodule k H) H
        ((adjointComodule k H).coact ξ)) x =
          TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H (conjugationAlgHom k H x)) :=
      (congrArg (fun w ↦ evalTensor k H H w x)
        ((TensorProduct.comm k (PointDerivation k H) H).symm_apply_apply (adjointCoact k H ξ))).trans
          ((LinearMap.congr_fun (evalTensor_adjointCoact ξ) x).trans (conjugatedForm_apply _ _))
    rw [actTwist_tmul, sectionForm_smul]
    refine (congrArg (actMap f π α hα U a * ·) ((e' ((adjointComodule k H).coact ξ)).trans
      (congrArg (groupMap f π U) e''))).trans ?_
    induction conjugationAlgHom k H x with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul y b => simp [actPairing, mul_comm]

/-- A function on `P` with values in the Lie algebra is a section of the adjoint bundle exactly
when its form is unchanged by translation followed by conjugation. -/
theorem mem_equivariantSections_adjoint_iff (U : Y.Opens)
    (z : totalSections f π U ⊗[k] adjointComodule k H) :
    z ∈ equivariantSections f π α hα (adjointComodule k H) U ↔
      ∀ x, projMap (H := H) f π U (sectionForm z x) =
        actPairing f π α hα U (sectionForm z) (conjugationAlgHom k H x) := by
  have h₁ : sectionForm (constTwist f π (adjointComodule k H) U z) =
      (projMap (H := H) f π U).toLinearMap ∘ₗ sectionForm z :=
    sectionForm_rTensor _ z
  refine ⟨fun hz x ↦ ?_, fun hz ↦ sectionForm_injective (h₁.trans (LinearMap.ext fun x ↦ ?_))⟩
  · rw [← sectionForm_actTwist, ← show (constTwist f π (adjointComodule k H) U z) =
      actTwist f π α hα (adjointComodule k H) U z from hz]
    exact (LinearMap.congr_fun h₁ x).symm
  · exact (hz x).trans (sectionForm_actTwist f π α hα U z x).symm

end ClassicalLanglands
