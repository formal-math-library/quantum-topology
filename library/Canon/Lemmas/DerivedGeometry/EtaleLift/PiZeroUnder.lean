import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZero
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsContractible

/-!
# The functor `π₀` on the algebras over an animated algebra

`π₀` takes an algebra `B` over an animated algebra `A` to the algebra `π₀ B` over `π₀ A`, and a
map of algebras over `A` to the map that it induces.  Here is the proof that only one functor does
this, `DerivedGeometry.animatedAlgebras.piZeroUnder A`.

## Main results

* `DerivedGeometry.animatedAlgebras.eq_piZeroUnder_iff`: `π₀` is the only functor with these values.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- `π₀` is the only functor from the algebras over `A` to the algebras over `π₀ A` that takes an
algebra `B` to `π₀ B` with the structure map `π₀ A ⟶ π₀ B`, and that is `π₀` of the underlying
algebras on underlying sets. -/
theorem eq_piZeroUnder_iff
    (G : algebrasUnder A ⟶ nerve (CommAlgCat.{u} ((piZeroChain A).obj (0 : Fin 1)))) :
    G = piZeroUnder A ↔
      (∀ s, nerveEquiv (G.app _ s) = underToAlgebraObj (Under.mk (underStructure A s))) ∧
        G ≫ nerveMap (forget (CommAlgCat.{u} ((piZeroChain A).obj (0 : Fin 1)))) =
          altSlice.forget _ ≫ piZero k ≫ nerveMap (forget (CommAlgCat.{u} k)) := by
  have h₀ (s) : nerveEquiv ((piZeroUnder A).app _ s) =
      underToAlgebraObj (Under.mk (underStructure A s)) := by
    rw [piZeroUnder, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveLift_app_zero]
    rfl
  have h₁ : piZeroUnder A ≫ nerveMap (forget (CommAlgCat.{u} ((piZeroChain A).obj (0 : Fin 1)))) =
      altSlice.forget _ ≫ piZero k ≫ nerveMap (forget (CommAlgCat.{u} k)) := by
    rw [← Category.assoc, ← nerveLift_comp_forget]
    rfl
  refine ⟨?_, fun ⟨h, h'⟩ => ReducedPoints.nerve_hom_ext_of_faithful (h'.trans h₁.symm)
    fun s => (h s).trans (h₀ s).symm⟩
  rintro rfl
  exact ⟨h₀, h₁⟩

end DerivedGeometry.animatedAlgebras

end
