import Canon.InfinityCat.CompactGenerator
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation

/-!
# Compact generators from shifts that detect zero objects

A compact object of a presentable stable infinity-category is a compact generator if no object but
zero is orthogonal to all its shifts.

## Main results

* `ComplementaryLemmas.isCompactGenerator_of_detects`
-/

universe w u

open CategoryTheory Limits SSet Simplicial InfinityCat InfinityFoundations FurtherNotions.Generation
open scoped Cardinal

namespace ComplementaryLemmas

variable {C : SSet.{u}} {x : C _⦋0⦌}

/-- An object whose shifts detect zero objects generates. -/
theorem generates_of_detects (hC : IsStableCategory C)
    (hx : ∀ X : hoFunctor.obj C, (∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n x y →
      Subsingleton ((hoObj y : hoFunctor.obj C) ⟶ X)) → IsZero X) : Generates {x} := by
  intro c hc
  have := hC.quasicategory
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  obtain ⟨z, hz⟩ := hC.exists_zero
  have hc0 : IsZero (hoObj c) := hx _ fun n y h => by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact subsingleton_hom_of_isIteratedSuspension hC h (hc x rfl 0 x ⟨Iso.refl _⟩)
    · exact subsingleton_hom_of_contractible (hc x rfl m y h)
  exact isZeroVertex_of_iso ((isZero_hoObj_of_isZeroVertex hz).iso hc0) hz

/-- **A compact object whose shifts detect zero objects is a compact generator.** -/
theorem isCompactGenerator_of_detects [Quasicategory C] (hC : IsStableCategory C)
    (hpr : InfinityCat.IsPresentable.{w} C) (hc : SSet.IsCardinalCompact.{w} ℵ₀ x)
    (hx : ∀ X : hoFunctor.obj C, (∀ (n : ℤ) (y : C _⦋0⦌), IsShift C n x y →
      Subsingleton ((hoObj y : hoFunctor.obj C) ⟶ X)) → IsZero X) : IsCompactGenerator.{w} x :=
  (isCompactGenerator_iff hC hpr.1 hpr.2.1 x).2 ⟨hc, generates_of_detects hC hx⟩

end ComplementaryLemmas
