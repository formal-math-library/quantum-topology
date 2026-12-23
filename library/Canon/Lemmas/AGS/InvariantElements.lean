/-
The invariant elements of an algebra on which a bialgebra acts.
-/
import Canon.AGS.ModuliAlgebra
import Canon.RingTheory.Bialgebra.RepresentationCategory

/-!
# Invariant elements under a bialgebra

## Main results

* `AGS.bijOn_invariantElements`: for an algebra `A` on which a bialgebra `G` acts, the
  morphisms out of the unit object are the elements `a` with `ξ a = ε(ξ) a` for all `ξ` in `G`, and
  their product is that of `A`.
-/

universe u v

open CategoryTheory MonoidalCategory MonObj
open scoped TensorProduct

namespace AGS

variable {k : Type u} {G : Type v} [Field k] [Ring G] [Bialgebra k G]

/-- **The algebra of invariant elements.** For an algebra `A` in the category of representations of
a bialgebra `G`, the value at `1` identifies the morphisms `𝟙 ⟶ A` with the elements `a` of `A` with
`ξ a = ε(ξ) a` for all `ξ` in `G`, and it carries `invariantMul` to the product of `A`. -/
theorem bijOn_invariantElements (A : BialgebraRep k G) [MonObj A] :
    Set.BijOn (fun x : 𝟙_ (BialgebraRep k G) ⟶ A => x.toLinearMap (1 : k)) Set.univ
        {a | ∀ ξ : G, A.ρ ξ a = (Coalgebra.counit ξ : k) • a} ∧
      ∀ x y : 𝟙_ (BialgebraRep k G) ⟶ A, (invariantMul x y).toLinearMap (1 : k) =
        μ[A].toLinearMap (x.toLinearMap (1 : k) ⊗ₜ[k] y.toLinearMap (1 : k)) := by
  refine ⟨⟨fun x _ ξ => ?_, fun x _ y _ h => BialgebraRep.Hom.ext (LinearMap.ext_ring h),
    fun a ha => ⟨⟨LinearMap.toSpanSingleton k A a, fun ξ => LinearMap.ext_ring ?_⟩, trivial,
      one_smul k a⟩⟩, fun x y => ?_⟩
  · exact (LinearMap.congr_fun (x.comm ξ) (1 : k)).symm.trans (x.toLinearMap.map_smul _ _)
  · exact ((LinearMap.toSpanSingleton k A a).map_smul _ _).trans ((congrArg _ (one_smul k a)).trans
      ((ha ξ).symm.trans (congrArg _ (one_smul k a).symm)))
  · rfl

end AGS
