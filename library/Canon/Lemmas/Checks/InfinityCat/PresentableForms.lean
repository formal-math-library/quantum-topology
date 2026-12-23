import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable

/-!
# Two forms of presentability

A cocomplete locally small infinity-category is accessible as soon as every object is the colimit
of some small diagram in a small set of `κ`-compact objects: after adding the colimits of small
diagrams with fewer than `κ` cells, filtered diagrams are enough.

See more: Lurie, *Higher topos theory*, Theorem 5.5.1.1.

## Main results

* `Checks.isPresentable_iff_sset`
-/

universe w u

open CategoryTheory InfinityCat

namespace Checks

/-- **A set of compact objects that generates under colimits generates, after an enlargement,
under filtered colimits.** -/
theorem isPresentable_iff_sset {C : SSet.{u}} [C.Quasicategory] :
    InfinityCat.IsPresentable.{w} C ↔ SSet.IsPresentable.{w} C := by
  refine ⟨fun h => h.sset, fun h => ?_⟩
  obtain ⟨κ, S, hκ, hS, hcpt, hdet⟩ := IsPresentable.exists_detecting h
  exact isPresentableCategory_of_detecting h.2.1 h.2.2.1 hκ S hcpt hdet

end Checks
