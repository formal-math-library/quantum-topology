import Canon.Lemmas.ComplementaryLemmas.GroupCoinvariants.RelativeProduct
import Canon.PrTensor.RelativeProduct
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Coinvariants of a group and recovery

The relative tensor product of the vector spaces with themselves over the comodules of a Hopf
algebra `H` is the category of `H`-modules.

* For the group algebra of a group `G` the comodules are the `G`-graded vector spaces and the
  product is the category of representations of `G`. Its trivial representation is not a tensor
  product of two vector spaces, unless `G` is trivial.
* For the coordinate ring of an affine group scheme the comodules are its representations and the
  product is the category of quasi-coherent sheaves on it.
-/

noncomputable section

open CategoryTheory PrTensor TensorProduct

open ComplementaryLemmas.ComoduleAction ComplementaryLemmas.FreeModules

universe u

namespace ComplementaryLemmas.BalancedAction

attribute [local instance] leftAction rightAction

/-- The category of modules over a Hopf algebra `H`, as the relative tensor product of the vector
spaces with themselves over the comodules of `H`. -/
def relativeProduct (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] :
    RelativeDeligneKellyProduct k (ComodCat.{u} k H) (ModuleCat.{u} k) (ModuleCat.{u} k) where
  carrier := ModuleCat.{u} H
  functor := balanced k H
  isUniversal := isRelativeDeligneKellyProduct_balanced k H

variable {k G : Type u} [Field k] [Group G]

/-- The trivial representation of a nontrivial group is not a tensor product of two vector spaces in
the relative product. -/
theorem isEmpty_trivial_iso [Nontrivial G] (V W : ModuleCat.{u} k) :
    IsEmpty (ModuleCat.of (MonoidAlgebra k G) (Representation.trivial k G k).asModule ≅
      ((relativeProduct k (MonoidAlgebra k G)).functor.functor.obj V).obj W) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let f : (Representation.trivial k G k).asModule ≃ₗ[MonoidAlgebra k G]
    MonoidAlgebra k G ⊗[k] (V ⊗[k] W) := e.toLinearEquiv
  rcases subsingleton_or_nontrivial (V ⊗[k] W) with h | h
  · have : Subsingleton k := f.toEquiv.subsingleton
    exact one_ne_zero (Subsingleton.elim (1 : k) 0)
  obtain ⟨u, hu⟩ := exists_ne (0 : V ⊗[k] W)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (V ⊗[k] W), φ u ≠ 0 := by
    by_contra! h
    exact hu ((Module.forall_dual_apply_eq_zero_iff k u).1 h)
  have h₁ : ∀ a : (Representation.trivial k G k).asModule,
      MonoidAlgebra.of k G g • a = a := fun a =>
    (Representation.single_smul _ (1 : k) g a).trans (one_smul k _)
  have h₂ : MonoidAlgebra.of k G g • ((1 : MonoidAlgebra k G) ⊗ₜ[k] u) = 1 ⊗ₜ[k] u := by
    rw [← f.apply_symm_apply (1 ⊗ₜ[k] u), ← map_smul, h₁]
  have h₃ : φ u • (MonoidAlgebra.of k G g * 1) = φ u • 1 :=
    congrArg (fun t => TensorProduct.rid k _ (φ.lTensor (MonoidAlgebra k G) t)) h₂
  refine hg (MonoidAlgebra.of_injective (R := k) ?_)
  rw [map_one, ← mul_one (MonoidAlgebra.of k G g)]
  exact smul_right_injective _ hφ h₃

end ComplementaryLemmas.BalancedAction
