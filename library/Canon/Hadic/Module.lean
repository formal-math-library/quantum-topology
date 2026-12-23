/-
Topologically free modules over an h-adic algebra and their tensor product.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct
import Canon.Hadic.FormalSeries
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.FormalSeries
import Canon.Lemmas.FormalHom.Basic

/-!
# Topologically free modules over an `h`-adic algebra

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`.  A module over `A` that is
topologically free over `k⟦X⟧` is, up to isomorphism, a module `V[[h]]` of formal series with
coefficients in a free `k`-module `V`, on which `A` acts by `k⟦X⟧`-linear endomorphisms; these
endomorphisms are the series `∑ aₙ hⁿ` of endomorphisms of `V`.  This file defines these modules
in this form, their category, and the tensor product and the unit attached to a coproduct
`Δ : A → A ⊗̂ A` and a counit `ε : A → k⟦X⟧`.

## Main definitions

* `Hadic.TopologicallyFreeModule k A`: the type of such modules, with its category structure.
* `Hadic.TopologicallyFreeModule.tensorObj Δ X Y`: the tensor product of two modules.
* `Hadic.TopologicallyFreeModule.unit ε`: the unit module.
-/

universe u v

open CategoryTheory PowerSeries
open scoped TensorProduct

namespace Hadic

/-- A module over the `k⟦X⟧`-algebra `A` that is topologically free over `k⟦X⟧`, presented as
the module `V[[h]]` of formal series over a free `k`-module `V`: the data are `V` and an algebra
map `ρ` over `k⟦X⟧` from `A` to the ring of power series over the endomorphism ring of `V`,
which is the ring of `k⟦X⟧`-linear endomorphisms of `V[[h]]` (the series `∑ aₙ hⁿ` sends `v` in
`V` to `∑ aₙ(v) hⁿ`).

Convention: an object is given by its `k`-module `V` of constant terms and stands for the module of formal series over `V`; every topologically free module is isomorphic to one of these.

See more: habiro-le-unified-simple-lie p.15
See more: habiro-le-unified-simple-lie p.12 -/
structure TopologicallyFreeModule (k : Type u) [CommRing k] (A : Type v) [Ring A]
    [Algebra k⟦X⟧ A] where
  /-- The `k`-module of constant terms; the underlying `k⟦X⟧`-module is `V[[h]]`. -/
  V : Type u
  /-- `V` is an additive group. -/
  [addCommGroup : AddCommGroup V]
  /-- `V` is a `k`-module. -/
  [module : Module k V]
  /-- `V` is free over `k`. -/
  [free : Module.Free k V]
  /-- The action of `A` on `V[[h]]`, as series of endomorphisms of `V`. -/
  ρ :
    A →ₐ[k⟦X⟧] FormalSeries (Module.End k V)

section Intertwine

variable {k : Type*} [CommRing k] {V W Z : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

/-- A series `f` of linear maps from `V` to `W` intertwines a series `a` of endomorphisms of
`V` and a series `b` of endomorphisms of `W`: `f ∘ a = b ∘ f` as series. -/
def Intertwines (f : ℕ → (V →ₗ[k] W)) (a : FormalSeries (Module.End k V))
    (b : FormalSeries (Module.End k W)) : Prop :=
  FormalHom.comp f (FormalHom.ofSeries (FormalSeries.toPowerSeries a)) =
    FormalHom.comp (FormalHom.ofSeries (FormalSeries.toPowerSeries b)) f

theorem Intertwines.comp {f : ℕ → (V →ₗ[k] W)} {g : ℕ → (W →ₗ[k] Z)}
    {a : FormalSeries (Module.End k V)} {b : FormalSeries (Module.End k W)}
    {c : FormalSeries (Module.End k Z)} (hf : Intertwines f a b) (hg : Intertwines g b c) :
    Intertwines (FormalHom.comp g f) a c := by
  unfold Intertwines at hf hg ⊢
  rw [FormalHom.comp_assoc, hf, ← FormalHom.comp_assoc, hg, FormalHom.comp_assoc]

theorem intertwines_id (a : FormalSeries (Module.End k V)) :
    Intertwines (FormalHom.const LinearMap.id) a a := by
  unfold Intertwines
  rw [FormalHom.const_id_comp, FormalHom.comp_const_id]

theorem commute_rTensor_lTensor (a : Module.End k V) (b : Module.End k W) :
    Commute (Module.End.rTensorAlgHom k V W a) (Module.End.lTensorAlgHom k W V b) := by
  change Module.End.rTensorAlgHom k V W a * Module.End.lTensorAlgHom k W V b =
    Module.End.lTensorAlgHom k W V b * Module.End.rTensorAlgHom k V W a
  apply TensorProduct.ext'
  intro v w
  change (a.rTensor W) ((b.lTensor V) (v ⊗ₜ[k] w)) = (b.lTensor V) ((a.rTensor W) (v ⊗ₜ[k] w))
  simp

end Intertwine

namespace TopologicallyFreeModule

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]

instance instAddCommGroup (X : TopologicallyFreeModule k A) : AddCommGroup X.V :=
  X.addCommGroup

instance instModule (X : TopologicallyFreeModule k A) : Module k X.V :=
  X.module
instance instFree (X : TopologicallyFreeModule k A) : Module.Free k X.V :=
  X.free

/-- The morphisms of topologically free `A`-modules from `V[[h]]` to `W[[h]]`: the series
`∑ fₙ hⁿ` of `k`-linear maps `fₙ : V → W` that intertwine the actions of every element of
`A`. -/
def Hom (X Y : TopologicallyFreeModule k A) : Type u :=
  {f : ℕ → (X.V →ₗ[k] Y.V) // ∀ a : A, Intertwines f (X.ρ a) (Y.ρ a)}

/-- The category of topologically free `A`-modules: the identity is the constant series of the
identity map and composition is the Cauchy product of series. -/
instance category : Category.{u} (TopologicallyFreeModule k A) where
  Hom X Y := Hom X Y
  id X := ⟨FormalHom.const LinearMap.id, fun a => intertwines_id (X.ρ a)⟩
  comp f f' := ⟨FormalHom.comp f'.1 f.1, fun a => (f.2 a).comp (f'.2 a)⟩
  id_comp f := Subtype.ext (FormalHom.comp_const_id f.1)
  comp_id f := Subtype.ext (FormalHom.const_id_comp f.1)
  assoc f f' f'' := Subtype.ext (FormalHom.comp_assoc f''.1 f'.1 f.1).symm

/-- The action of `A ⊗̂ A` on `(V ⊗ W)[[h]]`: the first factor acts on `V` and the second on
`W`, so that `a ⊗̂ b` acts by the product of `ρ_V(a) ⊗ 1` and `1 ⊗ ρ_W(b)`. -/
noncomputable def tensorAction (X Y : TopologicallyFreeModule k A) :
    completedTensor k A A →ₐ[k⟦X⟧] FormalSeries (Module.End k (X.V ⊗[k] Y.V)) :=
  (FormalSeries.tensorLift (Module.End.rTensorAlgHom k X.V Y.V)
    (Module.End.lTensorAlgHom k Y.V X.V) commute_rTensor_lTensor).comp
      (completedTensorMap k X.ρ Y.ρ)

theorem tensorAction_tmul (X Y : TopologicallyFreeModule k A) (a b : A) :
    tensorAction X Y (tmul k a b) =
      FormalSeries.map (Module.End.rTensorAlgHom k X.V Y.V) (X.ρ a) *
        FormalSeries.map (Module.End.lTensorAlgHom k Y.V X.V) (Y.ρ b) := by
  rw [tensorAction, AlgHom.comp_apply, completedTensorMap_tmul, FormalSeries.tensorLift_tmul]

variable (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- The tensor product of two topologically free `A`-modules `V[[h]]` and `W[[h]]` for a
coproduct `Δ : A → A ⊗̂ A`: the module `(V ⊗ W)[[h]]` on which `a` acts through `Δ a`, the first
tensor factor of `A ⊗̂ A` acting on `V` and the second on `W`.

See more: habiro-le-unified-simple-lie p.15
See more: egno-tensor-categories p.109 -/
noncomputable def tensorObj (X Y : TopologicallyFreeModule k A) : TopologicallyFreeModule k A where
  V := X.V ⊗[k] Y.V
  ρ := (tensorAction X Y).comp Δ

/-- The unit object for a counit `ε : A → k⟦X⟧`: the module `k[[h]]` on which `a` acts by the
scalar `ε a`. -/
noncomputable def unit (ε : A →ₐ[k⟦X⟧] k⟦X⟧) : TopologicallyFreeModule k A where
  V := k
  ρ := (Algebra.ofId k⟦X⟧ (FormalSeries (Module.End k k))).comp ε

end TopologicallyFreeModule

end Hadic
