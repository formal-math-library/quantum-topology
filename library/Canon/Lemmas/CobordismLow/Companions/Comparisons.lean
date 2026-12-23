import Canon.Lemmas.CobordismLow.Companions.SymmetricCompanions

/-!
# Comparisons of markings by arcs are the comparisons of arcs

Identities, arcs, their composites and their disjoint unions are marked by isomorphisms of
relabelled sheets. So the comparison of two such markings is the comparison of arcs over their
bijection. This identifies each modification of a companion system of framed bordisms with a
comparison of arcs, whatever the bracketing of its two sides.

## Main results

* `CobordismLow.FramedPoints.comparison_eq_arcsComparison`: the comparison of two markings by
  relabelled sheets is the comparison of arcs.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace CobordismLow

open FramedBordism (Relabelling cylinder IsArcsOver isArcsOver_arcs isArcsOver_id)
open FramedTwoCell

variable {X X' Y Y' Z : FramedPoints}

/-- Arcs beside an identity are arcs over the union with the identity bijection. -/
theorem FramedBordism.isArcsOver_arcs_disjUnion_id (φ : X.Bijection Y) (Z : FramedPoints) :
    IsArcsOver (φ.disjUnion (FramedPoints.Bijection.refl Z))
      (FramedPoints.sumHom (arcsHom φ) (𝟙 Z)) :=
  isArcsOver_disjUnion (isArcsOver_arcs φ) (isArcsOver_id Z)

/-- An identity beside arcs is arcs over the union with the identity bijection. -/
theorem FramedBordism.isArcsOver_id_disjUnion_arcs (Z : FramedPoints) (φ : X.Bijection Y) :
    IsArcsOver ((FramedPoints.Bijection.refl Z).disjUnion φ)
      (FramedPoints.sumHom (𝟙 Z) (arcsHom φ)) :=
  isArcsOver_disjUnion (isArcsOver_id Z) (isArcsOver_arcs φ)

namespace FramedPoints

/-- The comparison of two markings by relabelled sheets is the comparison of arcs. -/
theorem comparison_eq_arcsComparison {f g : X ⟶ Y} {mf : companions.Marked f}
    {mg : companions.Marked g} (hf : IsSheetMarked (mf := mf) f)
    (hg : IsSheetMarked (mf := mg) g)
    (h : mf.tight = mg.tight) {φ : X.Bijection Y} (hA : IsArcsOver φ f) (hB : IsArcsOver φ g) :
    companions.comparison f g (mf := mf) (mg := mg) h = arcsComparison hA hB := by
  obtain ⟨α, L, hL, a, rfl⟩ := hf
  obtain ⟨β, L', hL', b, rfl⟩ := hg
  change α = β at h
  subst h
  obtain ⟨K, hK, ⟨a'⟩⟩ := id hA
  obtain ⟨K', hK', ⟨b'⟩⟩ := id hB
  rw [arcsComparison_eq_sheetCell hA hB a' b']
  change sheetCell a (Relabelling.arcs α) ≪≫ eqToIso rfl ≪≫
    (sheetCell b (Relabelling.arcs α)).symm = _
  rw [eqToIso_refl, Iso.refl_trans, sheetCell_symm, sheetCell_trans (a' := a') (c' := b')]

end FramedPoints

end CobordismLow
