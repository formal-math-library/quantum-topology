/-
The associator of vertical fusion and the composition of defects, characterised.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Braided
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalAssoc
import Canon.FieldTheoryResults.ConformalNets.CanonicalMaps

/-!
# Conditions with one solution

The canonical maps and functors between conformal nets, defects and sectors are described by
conditions.  For the associator of vertical fusion and for the horizontal composition of defects the
condition has exactly one solution: the associator of Connes fusion and the functor
`FieldTheoryResults.ConformalNets.Operations.compFunctor`.

## Main results

* `FieldTheoryResults.ConformalNets.isFusionAssociatorMap_iff_isAssociatorIso`
* `FieldTheoryResults.ConformalNets.isDefectFusionFunctor_iff_eq_compFunctor`
-/

open CategoryTheory ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {O : Operations}

/-- **A map of sectors is the associator** of vertical fusion exactly when it is an isomorphism and,
as such, the associator of Connes fusion. -/
theorem isFusionAssociatorMap_iff_isAssociatorIso {A B : FiniteNet} {D E F G : Defect A B}
    {H : DefectSector D E} {K : DefectSector E F} {L : DefectSector F G}
    {f : (⟨A, B, D, G, O.vertical (O.vertical H K) L⟩ : SectorObj) ⟶
      ⟨A, B, D, G, O.vertical H (O.vertical K L)⟩} :
    IsFusionAssociatorMap O H K L f ↔ ∃ e, O.IsAssociatorIso H K L e ∧ e.hom = f := by
  refine ⟨fun hf => ?_, fun ⟨_, he, h⟩ => h ▸ he⟩
  obtain ⟨e, he⟩ := O.exists_isAssociatorIso H K L
  have h : SectorHom.toCLM e.hom = SectorHom.toCLM f := Operations.eq_of_triples fun ξ η θ ζ hθ =>
    (O.verticalFusion H (O.vertical K L)).iso.symm.injective
      ((he.2.2.map_tmul ξ η θ ζ hθ).trans (hf.2.2.map_tmul ξ η θ ζ hθ).symm)
  exact ⟨e, he, Operations.sectorHom_eq (he.1.trans hf.1.symm) (he.2.1.trans hf.2.1.symm)
    fun v => congrArg (· v) h⟩

/-- **The horizontal composition of defects** by the chosen fusions is one functor. -/
theorem isDefectFusionFunctor_iff_eq_compFunctor {F : DefectPairs ⥤ DefectObj} :
    IsDefectFusionFunctor O.fusion F ↔ F = O.compFunctor := by
  refine ⟨fun hF => ?_, fun h => h ▸ O.isDefectFusionFunctor_compFunctor⟩
  have hG := O.isDefectFusionFunctor_compFunctor
  have hobj : ∀ X, F.obj X = O.compFunctor.obj X := by
    rintro ⟨⟨A, B, D⟩, ⟨Z, C, E⟩, e⟩
    obtain rfl : B = Z := e
    obtain ⟨-, h, -⟩ := hF.map_eq (𝟙 (⟨A, B, D⟩ : DefectObj)) (.id C.net) (.id E.net)
    exact h
  refine CategoryTheory.Functor.ext hobj ?_
  rintro ⟨⟨A, B, D⟩, ⟨Z, C, E⟩, e⟩ ⟨⟨A', B', D'⟩, ⟨Z', C', E'⟩, e'⟩ ⟨f, ⟨β, γ, ε⟩, w⟩
  obtain rfl : B = Z := e
  obtain rfl : B' = Z' := e'
  obtain rfl : f.tgt = β := (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  obtain ⟨κ, hX, hY, hκ, h⟩ := hF.map_eq f γ ε
  obtain ⟨κ', _, _, hκ', h'⟩ := hG.map_eq f γ ε
  obtain rfl := (existsUnique_fusedIso B.isConformal _ _ f.iso ε).unique hκ hκ'
  have key := ((Category.id_comp _).symm.trans h'.symm).trans (Category.comp_id _)
  exact ((comp_eqToHom_iff hY _ _).1 h).trans ((Category.assoc _ _ _).trans
    (congrArg (eqToHom hX ≫ · ≫ eqToHom hY.symm) key))

end FieldTheoryResults.ConformalNets

end
