import Canon.Bridge.Proofs.InfinityCat.Presheaves.Smallness
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Nerves of locally small categories have few simplices on given vertices

## Main results

* `InfinityCat.hasSmallSimplices_nerve`
-/

universe w

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- The nerve of a locally small category has few simplices with prescribed vertices. -/
theorem hasSmallSimplices_nerve (C : Type (w + 1)) [Category.{w} C] :
    HasSmallSimplices.{w} (nerve C : SSet.{w + 1}) := by
  intro n v
  have ho : ∀ (σ : {σ : (nerve C).obj n //
      ∀ i, (nerve C).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ = v i}) i,
      σ.1.obj i = nerveEquiv (v i) := fun σ i => congrArg nerveEquiv (σ.2 i)
  refine small_of_injective
    (β := ∀ i j : Fin (n.unop.len + 1), i ≤ j → (nerveEquiv (v i) ⟶ nerveEquiv (v j)))
    (f := fun σ i j h => eqToHom (ho σ i).symm ≫ σ.1.map (homOfLE h) ≫ eqToHom (ho σ j))
    fun σ τ h => Subtype.ext (CategoryTheory.Functor.ext
      (fun i => (ho σ i).trans (ho τ i).symm) fun i j g => ?_)
  have hij := congrArg (fun q => eqToHom (ho σ i) ≫ q ≫ eqToHom (ho σ j).symm)
    (congrFun (congrFun (congrFun h i) j) g.le)
  rw [Subsingleton.elim g (homOfLE g.le)]
  simpa using hij

end InfinityCat
