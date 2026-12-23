/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart.HoCat
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Dual objects of a full part of a dicategory object

The homotopy category of a full part of a dicategory object in symmetric monoidal categories has
fewer morphisms than that of the dicategory object. So 0-cells that are dual in the dicategory
object are dual in the part only when the evaluation and the coevaluation are in the part.

## Main results

* `FieldTheoryResults.Dicategory.FullPart.exists_exactPairing_of_incl`
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults.ConcreteTwoCategory StatementNotions

namespace FieldTheoryResults.Dicategory.FullPart

open HoCat

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {P : FullPart C.toOperations}

/-- **Dual objects of a full part.** 0-cells that are dual in the dicategory object are dual in the
part when the coevaluation and the evaluation are, up to isomorphisms in the part, 1-cells of the
part. -/
theorem exists_exactPairing_of_incl {X Y U V V' : HoCat P.dicategory}
    (p : ExactPairing ((hoCatIncl P).obj X) ((hoCatIncl P).obj Y))
    (e : 𝟙_ (HoCat P.dicategory) ≅ U) (m : X ⊗ Y ≅ V) (m' : Y ⊗ X ≅ V') {s : U ⟶ V} {r : V' ⟶ U}
    (hs : (hoCatIncl P).map (e.hom ≫ s) = p.coevaluation' ≫ (hoCatIncl P).map m.hom)
    (hr : (hoCatIncl P).map (m'.hom ≫ r) = p.evaluation' ≫ (hoCatIncl P).map e.hom) :
    ∃ q : ExactPairing X Y, Nonempty (Arrow.mk q.coevaluation' ≅ Arrow.mk s) ∧
      Nonempty (Arrow.mk q.evaluation' ≅ Arrow.mk r) := by
  let F := hoCatIncl P
  have hs' : F.map (e.hom ≫ s ≫ m.inv) = p.coevaluation' :=
    (congrArg F.map (Category.assoc _ _ _).symm).trans ((F.map_comp _ _).trans
      ((Iso.comp_inv_eq (F.mapIso m)).2 hs))
  have hr' : F.map (m'.hom ≫ r ≫ e.inv) = p.evaluation' :=
    (congrArg F.map (Category.assoc _ _ _).symm).trans ((F.map_comp _ _).trans
      ((Iso.comp_inv_eq (F.mapIso e)).2 hr))
  obtain ⟨q, hq, hq'⟩ : ∃ q : ExactPairing X Y, q.coevaluation' = e.hom ≫ s ≫ m.inv ∧
      q.evaluation' = m'.hom ≫ r ≫ e.inv :=
    ⟨.ofFaithful F _ _
      (hr'.trans ((Category.id_comp _).trans (Category.comp_id p.evaluation')).symm)
      (hs'.trans ((Category.id_comp _).trans (Category.comp_id p.coevaluation')).symm), rfl, rfl⟩
  exact ⟨q, ⟨Arrow.isoMk' _ _ e m (by simp [hq])⟩, ⟨Arrow.isoMk' _ _ m' e (by simp [hq'])⟩⟩

end FieldTheoryResults.Dicategory.FullPart
