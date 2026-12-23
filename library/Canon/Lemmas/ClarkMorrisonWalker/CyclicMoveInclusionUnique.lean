/-
The minimal surfaces onto the small circle are one morphism up to a unit.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveInclusionTurn
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveRelations
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveUnique

/-!
# The inclusion onto the small circle is unique up to a unit

Seams on the strands from the straight state to the small circle give the inclusion or `ω` times
it, so one morphism modulo two.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Function Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

/-- The strands at the marks between the straight state and the small circle. -/
def inclusionStrand : Fin 12 → Fin 4 := ![0, 0, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3]

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The two minimal surfaces onto the small circle differ by `ω`. -/
theorem inclusionAlt_eq :
    (DisCob.ofSurface inclusionAlt : stateObject R ω frame₀ straight₀ ⟶ _) = (ω : R) • incl := by
  have h := Alt.inclusion_turn (R := R) (ω := ω)
  rw [turn7_eq, Linear.smul_comp] at h
  change (ω : R) • (𝟙 _ ≫ incl) = DisCob.ofSurface inclusionAlt ≫ sad₀ circ₀ circ₀ at h
  rw [sad₀_self, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- **A surface on the strands onto the small circle is the inclusion or `ω` times it.** -/
theorem inclusion_unique_or {mate : HoleMark L₀ L₀ → HoleMark L₀ L₀}
    (hm : IsSeamPairing (stateMate (seams₀₀ mate straight₀ circ₀)))
    (hlab : ∀ m, inclusionStrand (holeMarkNo m) ≠ 3 →
      inclusionStrand (holeMarkNo (mate m)) = inclusionStrand (holeMarkNo m)) :
    (DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₀)) :
        stateObject R ω frame₀ straight₀ ⟶ stateObject R ω frame₀ circ₀) = incl ∨
      (DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₀)) :
        stateObject R ω frame₀ straight₀ ⟶ stateObject R ω frame₀ circ₀) = (ω : R) • incl := by
  rcases seams₀₀_cases hm isSeamPairing_inclusion isSeamPairing_inclusionAlt inclusionStrand
    (inl (⟨crossingNo₀ 0, by decide +kernel⟩, false)) hlab (by decide +kernel) (by decide +kernel)
      with he | he
  · exact .inl (congrArg DisCob.ofSurface (stateSurface_congr he hm isSeamPairing_inclusion _))
  · exact .inr ((congrArg DisCob.ofSurface
      (stateSurface_congr he hm isSeamPairing_inclusionAlt _)).trans inclusionAlt_eq)

/-- **A surface on the strands onto the small circle is the inclusion**, modulo two. -/
theorem inclusion_unique {mate : HoleMark L₀ L₀ → HoleMark L₀ L₀}
    (hm : IsSeamPairing (stateMate (seams₀₀ mate straight₀ circ₀)))
    (hlab : ∀ m, inclusionStrand (holeMarkNo m) ≠ 3 →
      inclusionStrand (holeMarkNo (mate m)) = inclusionStrand (holeMarkNo m)) :
    (DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₀)) : obj₀ straight₀ ⟶ obj₀ circ₀) =
      incl :=
  (inclusion_unique_or hm hlab).elim id fun h => h.trans (one_smul _ _)

end ClarkMorrisonWalker.CyclicClosure

end
