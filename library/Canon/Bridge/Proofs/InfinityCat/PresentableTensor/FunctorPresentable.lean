import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorDetection
import Canon.Lemmas.InfinityCat.PresentableGenerators.Filtered
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable

/-!
# Functors to a presentable quasicategory form a presentable quasicategory

For a small quasicategory `J` and a presentable `D` the quasicategory `Fun(J, D)` is cocomplete and
locally small, and the extensions from the vertices of `J` of generators of `D` detect invertible
edges, so it is presentable.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.6.

## Main results

* `InfinityCat.isPresentable_functors`: the functor quasicategory is presentable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C J D : SSet.{u}}

/-- **Functors from a small quasicategory to a presentable one form a presentable
quasicategory.** -/
theorem isPresentable_functors [Quasicategory J] [Quasicategory D]
    (hJ : ∀ n, Small.{w} (J.obj n)) (hD : InfinityCat.IsPresentable.{w} D) :
    InfinityCat.IsPresentable.{w} ((ihom J).obj D) := by
  obtain ⟨κ, S, hκ, hS, hSc, hdet⟩ := IsPresentable.exists_detecting hD.sset
  obtain ⟨T, hT, hTc, hTdet⟩ := exists_small_compact_detecting_functors hJ hD.1 S hSc
    fun {_ _} e he => hdet e he
  exact isPresentable_of_detectsInvertible (exists_isColimitCocone_functors hD.1)
    (exists_small_homSpace_functors hJ hD.2.1) hκ T hTc fun _ _ e he => hTdet e he

end InfinityCat
