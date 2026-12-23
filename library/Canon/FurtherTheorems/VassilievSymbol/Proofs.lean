/-
Proof that the symbols of Vassiliev invariants are weight systems.
-/
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.FurtherTheorems.VassilievSymbol.Statements

/-!
# The weight system of a Vassiliev invariant: proof

The symbol map that serves for the fundamental theorem on Vassiliev invariants is defined over
every commutative ring, and the symbol of an invariant has one value at every chord diagram.
-/

namespace FurtherTheorems.VassilievSymbol

open Vassiliev ChordDiagram

/-- **Symbols are weight systems.**

Route: the source's proof (its page 11) first shows that the value of an invariant of type `m` on a
singular knot with `m` double points depends on the chord diagram alone; this is
`Vassiliev.isSymbol_symbolMap`, and every chord diagram has such a singular knot, so that the value
is unique: `Vassiliev.isSymbolAt_unique`.  It then reads the four-term relation and the vanishing
on isolated chords from pictures of singular knots; the values of `Vassiliev.symbolMap` are weight
systems by `Vassiliev.braidSymbol_mem_unframedWeightSystem`, from
`Braid.MarkedWord.mem_weightSystem_of_altSum` and
`Vassiliev.cornerSum_eq_zero_of_isIsolatedChord`.  Departure: singular knots are presented as
closures of marked braid words, by the theorems of Alexander and Markov, and the four-term relation
is read from such words. -/
theorem exists_linearMap_unframedWeightSystem_isSymbol_proved (F : Type*) [CommRing F] (m : ℕ) :
    ∃ W : ↥(invariantsOfOrderLE F 1 m) →ₗ[F] ↥(unframedWeightSystem F m),
      ∀ (V : ↥(invariantsOfOrderLE F 1 m)) (f : {D : OnCircles 1 // D.order = m} → F),
        IsSymbol m V.1 f ↔ f = (W V).1 := by
  refine ⟨symbolMap m, fun V f => ⟨fun hf => funext fun D => ?_, ?_⟩⟩
  · exact isSymbolAt_unique (hf D) (isSymbol_symbolMap V D)
  · rintro rfl
    exact isSymbol_symbolMap V

end FurtherTheorems.VassilievSymbol
