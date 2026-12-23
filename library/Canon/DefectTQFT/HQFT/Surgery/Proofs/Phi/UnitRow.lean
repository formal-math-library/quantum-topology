/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Rows of unit colours

A row all of whose colours are the unit object is the unit object, whatever the group elements of
its labels.  The identity morphism of a coupon between two such rows is the one of a part of a
graph that is not there.

## Main definitions

* `ShortProofs.SurgeryHQFT.rowUnitIso`: the isomorphism of such a row with the unit object.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C)

/-- A row of unit colours is the unit object. -/
def rowUnitIso : ∀ r : List (G × ι), (∀ a ∈ r, V a.2 = 𝟙_ C) → (rowObj S V r ≅ 𝟙_ C)
  | [], _ => Iso.refl _
  | a :: r, h =>
    tensorIso
        ((S.action.F a.1).mapIso (eqToIso (h a List.mem_cons_self)) ≪≫
          (Functor.Monoidal.εIso (S.action.F a.1)).symm)
        (rowUnitIso r fun b hb => h b (List.mem_cons_of_mem a hb)) ≪≫
      λ_ (𝟙_ C)

end ShortProofs.SurgeryHQFT

end
