import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.FunctorialLocalization

/-!
# The derived stacks of schemes, functorially

Stackification by the small object argument is functorial, so schemes have derived stacks with a
natural universal map from their points, strictly functorially.

## Main results

* `DerivedGeometry.exists_stackification`: functorial stackification.
* `DerivedGeometry.exists_schemeStacks`: derived stacks of the schemes of any category over them.
-/

universe v w u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- **Functorial stackification.** -/
theorem exists_stackification :
    ∃ (L : Over (animatedAlgebras k) ⥤ Over (animatedAlgebras k))
      (η : 𝟭 (Over (animatedAlgebras k)) ⟶ L),
      ∀ T, SSet.IsUniversalMapTo IsDerivedStack (η.app T) :=
  SSet.exists_functorial_isUniversalMapTo_of_mono (fun c : DescentCone k => c.inclusion)
    IsDerivedStack (fun _ hW => isDerivedStack_iff hW)

/-- For every functor `G` to schemes over `k` there are a functor to prestacks and natural maps
to it from the points, universal among maps to derived stacks. -/
theorem exists_schemeStacks {C : Type w} [Category.{v} C]
    (G : C ⥤ Over (Spec (CommRingCat.of k))) :
    ∃ (F : C ⥤ Prestack k)
      (η : G ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, SSet.IsUniversalMapTo IsDerivedStack (η.app X) := by
  obtain ⟨L, η, h⟩ := exists_stackification k
  refine ⟨ObjectProperty.lift _ (G ⋙ schemeOrdinaryPoints k ⋙ L) fun X => (h _).1,
    Functor.whiskerLeft (G ⋙ schemeOrdinaryPoints k) η, fun X => h _⟩

end DerivedGeometry

end
