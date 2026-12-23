import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Tensor products of functors exist

In a monoidal infinity-category any two functors to the underlying infinity-category have a tensor
product.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_isBinaryTensor`
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

/-- Two maps from the underlying infinity-category to itself have a tensor product. -/
theorem exists_isBinaryTensor {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1} (hr : IsDeltaMonoidal 1 r)
    (A B : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r) :
    ∃ T, IsBinaryTensor r A B T := by
  obtain ⟨F, hF, -, -, G, -, hG⟩ := hr.segal DeltaN.two
  obtain ⟨T, hT⟩ := hr.isCoCartesianFibration.exists_isAssociatedFunctor NDelta.mulEdge
  let AB : DeltaN.Cell DeltaN.two → ((deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r) :=
    fun c => if c 0 = 0 then A else B
  have key : ∀ c, AreNaturallyEquivalent ((Pi.lift AB ≫ G) ≫ F c) (AB c) := fun c => by
    simpa using (hG.comp_left (Pi.lift AB)).comp_right (Pi.π _ c)
  exact ⟨_, fun i => F fun _ => i, T, Pi.lift AB ≫ G, fun i => hF _, hT, rfl, key fun _ => 0,
    key fun _ => 1⟩

end ComparisonTheorems.CompositeAlgebra
