/-
The interchange cells of the dicategory of conformal nets exist and are determined.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeUnique
import Canon.Lemmas.FurtherTheory.ConformalNets.NetsTransformations

/-!
# The interchange cells of nets exist and are determined

Fusions, vacuum sectors and identity sectors of conformal nets have interchange cells, and they
determine them: both vertical identity expansions are the `1 ⊠ 1` isomorphism, and the switch of
two sectors is the only map that goes through their horizontal fusion.

## Main results

* `AdditionalLemmas.ConformalNets.exists_hasInterchangeCells`: existence.
* `AdditionalLemmas.ConformalNets.heq_expand`: the two expansions.
* `AdditionalLemmas.ConformalNets.heq_switch_iff`: the switch.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConformalNets FurtherTheory.ConformalNets

namespace AdditionalLemmas.ConformalNets

/-- Every choice of operations of conformal nets has interchange cells. -/
theorem exists_hasInterchangeCells (O : FieldTheoryResults.ConformalNets.Operations) :
    ∃ T : Dicategory.Transformations ConcreteTwoCategory.smc.{1, 0}, HasInterchangeCells O T :=
  (exists_isNetsDicategory O).imp fun _ h => h.interchange

variable {O : FieldTheoryResults.ConformalNets.Operations} {K : ConcreteTwoCategory.{1, 0}}
  {T : Dicategory.Transformations K} {A B N : FiniteNet}

/-- Both vertical identity expansions are the `1 ⊠ 1` isomorphism. -/
theorem heq_expand (hT : HasInterchangeCells O T) (Ω : VacuumFusion O) (D : Defect A B)
    (E : Defect B N) {x y} (e) (hx : HEq x (⟨A, B, D⟩ : DefectObj))
    (hy : HEq y (⟨B, N, E⟩ : DefectObj)) :
    HEq (T.expandR x y e).hom (Ω.hom D E) ∧ HEq (T.expandL x y e).hom (Ω.hom D E) := by
  obtain ⟨Ω', hv, -⟩ := hT.vacuumFusion
  obtain rfl := Subsingleton.elim Ω' Ω
  obtain ⟨_, _, hf, hg, rfl, rfl⟩ := hv D E x y e hx hy
  exact ⟨hf, hg⟩

/-- The switch of two sectors is the one switch map through their horizontal fusion. -/
theorem heq_switch_iff (hT : HasInterchangeCells O T) {D D' : Defect A B} {E E' : Defect B N}
    {H : DefectSector D D'} {L : DefectSector E E'} {h k} (e)
    (hh : HEq h (⟨A, B, D, D', H⟩ : SectorObj)) (hk : HEq k (⟨B, N, E, E', L⟩ : SectorObj)) (f) :
    HEq (T.switch h k e).hom f ↔ IsSwitchMap O H L f := by
  obtain ⟨_, -, -, -, hs, -⟩ := hT.vacuumFusion
  obtain ⟨g, hg, hm⟩ := hs H L h k e hh hk
  exact ⟨fun hf => eq_of_heq (hg.symm.trans hf) ▸ hm, fun hf => hg.trans (heq_of_eq (hm.unique hf))⟩

end AdditionalLemmas.ConformalNets
