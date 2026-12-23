import Canon.AffineGroup.LieAlgebra
import Canon.Lemmas.CategoryTheory.FibreFunctor.Bialgebra
import Canon.Lemmas.Comodule.CoeffSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Infinitesimal automorphisms of a fibre functor

A natural endomorphism of a monoidal functor to finite-dimensional vector spaces that is a
derivation for tensor products is the action of a unique element of the Lie algebra of the group
of the coend. For the Satake category and the cup product with the Chern class of the determinant
line this is the nilpotent element of the dual Lie algebra.

* `CategoryTheory.FibreFunctor.exists_lieAlgebra_act_eq`: the element.
* `CategoryTheory.FibreFunctor.coend_functional_ext`: a functional is determined by its actions.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorProduct WithConv
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.FibreFunctor

noncomputable section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k)
  [∀ X, Module.Finite k (F.obj X)]

/-- A functional on the coend pairs with a coefficient as its action on the vector. -/
theorem apply_act_comoduleObj (l : CoendCoalgebra F →ₗ[k] k) (X : C)
    (ξ : Module.Dual k (F.obj X)) (v : F.obj X) :
    ξ (FDComod.act l (comoduleObj F X) v) = l (coendMk F X (ξ ⊗ₜ v)) :=
  (FDComod.apply_act (comoduleObj F X) ξ l v).trans
    (congrArg l (lid_rTensor_coendCoact F X ξ v))

/-- A functional on the coend is determined by its actions. -/
theorem coend_functional_ext {l l' : CoendCoalgebra F →ₗ[k] k}
    (h : ∀ (X : C) (v : F.obj X),
      FDComod.act l (comoduleObj F X) v = FDComod.act l' (comoduleObj F X) v) : l = l' :=
  coend_linearMap_ext fun X ξ v => by
    rw [← apply_act_comoduleObj, ← apply_act_comoduleObj, h]

variable [MonoidalCategory C] [BraidedCategory C] [F.Braided]

/-- A natural derivation of a fibre functor is the action of an element of the Lie algebra. -/
theorem exists_lieAlgebra_act_eq (N : ∀ X : C, F.obj X →ₗ[k] F.obj X)
    (hnat : ∀ (X Y : C) (f : X ⟶ Y) (v : F.obj X), (F.map f).hom (N X v) = N Y ((F.map f).hom v))
    (hN : ∀ (X Y : C) (v : F.obj X) (w' : F.obj Y), N (X ⊗ Y) (tensorImage F X Y v w') =
      tensorImage F X Y (N X v) w' + tensorImage F X Y v (N Y w')) :
    ∃ D ∈ AffineGroup.lieAlgebra k (CoendCoalgebra F), ∀ (X : C) (v : F.obj X),
      FDComod.act (WithConv.ofConv D) (comoduleObj F X) v = N X v := by
  let g : ∀ X, Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] k := fun X =>
    (LinearMap.id : Module.Dual k (F.obj X) →ₗ[k] _).compl₂ (N X)
  let l : CoendCoalgebra F →ₗ[k] k := coendLift F g fun X Y f η v => by
    simp [g, hnat]
  have hl : ∀ X ξ v, l (coendMk F X (ξ ⊗ₜ v)) = ξ (N X v) := fun X ξ v =>
    coendLift_coendMk F g _ X ξ v
  refine ⟨toConv l, fun a b => ?_, fun X v => ?_⟩
  · have h : (coendMulMap F).compr₂ l = (LinearMap.mul k k).compl₁₂ (coendCounit F) l +
        (LinearMap.mul k k).compl₁₂ l (coendCounit F) :=
      coend_linearMap_ext fun X ξ v => coend_linearMap_ext fun Y η w' => by
        change l (coendMk F X (ξ ⊗ₜ v) * coendMk F Y (η ⊗ₜ w')) =
          coendCounit F (coendMk F X (ξ ⊗ₜ v)) * l (coendMk F Y (η ⊗ₜ w')) +
            l (coendMk F X (ξ ⊗ₜ v)) * coendCounit F (coendMk F Y (η ⊗ₜ w'))
        rw [coendMk_mul, hl, hl, hl, coendCounit_coendMk, coendCounit_coendMk, hN, map_add,
          dualTensorImage_tensorImage, dualTensorImage_tensorImage, add_comm]
    exact LinearMap.congr_fun (LinearMap.congr_fun h a) b
  · refine Module.eval_apply_injective k (V := F.obj X) (LinearMap.ext fun ξ => ?_)
    exact (apply_act_comoduleObj F l X ξ v).trans (hl X ξ v)

end

end CategoryTheory.FibreFunctor
