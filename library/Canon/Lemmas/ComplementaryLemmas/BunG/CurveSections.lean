import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Witt
import Canon.AlgebraicGeometry.FarguesFontaine.StructurePresheaf
import Canon.Lemmas.ComplementaryLemmas.BunG.LocusSections

/-!
# The functions on the covering space of the Fargues–Fontaine curve

The ring `CurveFunctions p ϖ`, a completion of `W(O)[1/p, 1/[ϖ]]`, is the ring of global sections of
the structure presheaf of the space `Y_(0,∞)`, the locus `p[ϖ] ≠ 0` of `Spa(W(O), W(O))`.

* `equivSections`: the isomorphism of rings.
* `equivSections_of`: it takes the function of a Witt vector to the section of that vector.
* `isHomeomorph_equivSections`: it is a homeomorphism.
-/

noncomputable section

universe u

open CategoryTheory Opposite FarguesFontaine

namespace ComplementaryLemmas.CurveFunctions

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O)

/-- The ring `𝒪(Y_S)` is the ring of global sections of the structure presheaf of `Y_(0,∞)`. -/
def equivSections : CurveFunctions p ϖ ≃+* (Y.structurePresheaf p ϖ).obj (op ⊤) :=
  let _ := (idealOfDefinition p ϖ).adicTopology
  CoverSections.equivSections (huberPair p ϖ) (π := (p : WittVector p O))
    (t := WittVector.teichmuller p ϖ) rfl (W := Y.toSpa p ϖ '' Set.univ) fun x => by
      rw [Set.image_univ, Y.range_toSpa]
      exact ⟨fun h => h.2, fun h => ⟨fun a ha => absurd ha (Finset.notMem_empty a), h⟩⟩

theorem equivSections_of (a : WittVector p O) :
    let _ := (idealOfDefinition p ϖ).adicTopology
    equivSections p ϖ (of p ϖ a) =
      Spa.toStructureSections (huberPair p ϖ) (Y.toSpa p ϖ '' Set.univ) a :=
  let _ := (idealOfDefinition p ϖ).adicTopology
  CoverSections.equivSections_of (huberPair p ϖ) _ _ a

/-- The isomorphism of `𝒪(Y_S)` with the ring of global sections is a homeomorphism. -/
theorem isHomeomorph_equivSections : IsHomeomorph (equivSections p ϖ) :=
  let _ := (idealOfDefinition p ϖ).adicTopology
  CoverSections.isHomeomorph_equivSections (huberPair p ϖ) _ _

end ComplementaryLemmas.CurveFunctions
