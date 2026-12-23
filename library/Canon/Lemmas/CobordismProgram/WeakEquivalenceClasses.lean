import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Weak equivalences read on homotopy classes

A map of simplicial sets along which restriction is essentially bijective up to homotopy, for
every Kan complex, is a weak equivalence on homotopy classes.

## Main results

* `CobordismProgram.isWeakEquivalence_of_sSet`
-/

universe u

open CategoryTheory HigherCat

namespace CobordismProgram

/-- A weak equivalence of simplicial sets is one on the classes of homotopic maps. -/
theorem isWeakEquivalence_of_sSet {X Y : SSet.{u}} {f : X ⟶ Y} (h : SSet.IsWeakEquivalence f) :
    HigherCat.IsWeakEquivalence f := fun K _ => by
  obtain ⟨h₁, h₂⟩ := h K
  refine ⟨fun c c' e => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective c'
    exact Quot.eqvGen_sound (h₂ a b (Quot.eqvGen_exact e))
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨l, hl⟩ := h₁ g
    exact ⟨HomotopyClass.mk l, Quot.eqvGen_sound hl⟩

end CobordismProgram
