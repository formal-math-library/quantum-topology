/-
The entries of chain maps of diagrams that are read from maps of their codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseEntries

/-!
# The entries of maps read on the diagrams

The entries of a chain map of diagrams read from one of their codes are those of the map of the
codes, and a chain map with these entries is the map read.

## Main results

* `ClarkMorrisonWalker.recordHom_chainEntry_readChainMap`;
* `ClarkMorrisonWalker.eq_readChainMap`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory
open Canon.ClarkMorrisonWalker (dottedMap mapEntry)

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
  {hX' : Canon.ClarkMorrisonWalker.IsSquareZero R ω X.linkCode}
  {hY' : Canon.ClarkMorrisonWalker.IsSquareZero R ω Y.linkCode}

/-- The entries of a chain map that is read. -/
theorem recordHom_chainEntry_readChainMap
    (f : Canon.ClarkMorrisonWalker.disorientedComplex X.linkCode hX' ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex Y.linkCode hY')
    (a : Fin X.numCrossings → Bool) (a' : Fin Y.numCrossings → Bool) :
    recordHom R ω X Y a a' (chainEntry (Diagram.PD.readChainMap f) a a') =
      dottedMap (mapEntry f (X.toCode.1.stateFinset a) (Y.toCode.1.stateFinset a')) := by
  have hiff : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a ↔
      Canon.ClarkMorrisonWalker.stateHeight Y.linkCode (Y.toCode.1.stateFinset a') =
        Canon.ClarkMorrisonWalker.stateHeight X.linkCode (X.toCode.1.stateFinset a) := by
    rw [Diagram.PD.stateHeight_eq_card, Diagram.PD.stateHeight_eq_card]
    exact Iff.rfl
  by_cases hr : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
  · rw [chainEntry, dif_pos hr]
    refine (Diagram.PD.homEquiv_readEntry _ _ _ _ _).trans (congrArg dottedMap ?_)
    exact Canon.ClarkMorrisonWalker.f_apply_eq_mapEntry f _ _ _
  · rw [chainEntry, dif_neg hr, map_zero]
    exact ((congrArg dottedMap (Canon.ClarkMorrisonWalker.mapEntry_eq_zero f
      fun h => hr (hiff.2 h))).trans (Canon.ClarkMorrisonWalker.dottedMap_zero _ _)).symm

/-- **A chain map is read from another** when their entries agree on the codes. -/
theorem eq_readChainMap {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {f : Canon.ClarkMorrisonWalker.disorientedComplex X.linkCode hX' ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex Y.linkCode hY'}
    (h : ∀ a a', recordHom R ω X Y a a' (chainEntry φ a a') =
      dottedMap (mapEntry f (X.toCode.1.stateFinset a) (Y.toCode.1.stateFinset a'))) :
    φ = Diagram.PD.readChainMap f := by
  refine HomologicalComplex.hom_ext _ _ fun r => ?_
  funext p q
  obtain ⟨a, rfl⟩ := p
  obtain ⟨a', hq⟩ := q
  have e : chainEntry φ a a' = chainEntry (Diagram.PD.readChainMap f) a a' :=
    (recordHom R ω X Y a a').injective
      ((h a a').trans (recordHom_chainEntry_readChainMap f a a').symm)
  rw [chainEntry, chainEntry, dif_pos hq, dif_pos hq] at e
  exact e

end ClarkMorrisonWalker
