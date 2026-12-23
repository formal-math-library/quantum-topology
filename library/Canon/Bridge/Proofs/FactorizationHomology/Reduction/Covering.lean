/-
Morphisms of families of marked surfaces that hit every marked point.
-/
import Canon.FactorizationHomology.MarkedPointSurface
import Canon.Bridge.Proofs.FactorizationHomology.Families.Morphisms

/-!
# Morphisms that cover the marked points

Whether a morphism of families of marked surfaces covers the marked points depends only on its
index map, as the marked points of the members sent to a member go injectively to its marked
points.  The covering morphisms are hence closed under composition and under paths.

* `FactorizationHomology.MarkedPointSurface.coversMarks_iff_card`: the criterion by counting.
* `coversMarks_congr`, `coversMarks_comp_of`, `coversMarks_of_joined`: the closure properties.
* `coversMarks_of_comp`: the second factor of a covering composite covers.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology.Bridge

noncomputable section

namespace FactorizationHomology.MarkedPointSurface

variable {X Y Z : Families.{u}}

/-- The marked points of the members that the index map sends to a member. -/
abbrev FibreMarks (α : Fin X.1 → Option (Fin Y.1)) (j : Fin Y.1) : Type u :=
  Σ i : {i : Fin X.1 // α i = some j}, ↥((X.2 i.1).marks)

/-- The images of these points. -/
def fibreMarksMap (F : X ⟶ Y) (j : Fin Y.1) (p : FibreMarks (Fam.Hom.index F) j) :
    ↥((Y.2 j).marks) :=
  ⟨forget.map (slot F p.1.2) p.2.1, ((slot F p.1.2).2 p.2.1).2 p.2.2⟩

theorem injective_fibreMarksMap (F : X ⟶ Y) (j : Fin Y.1) :
    Function.Injective (fibreMarksMap F j) := by
  rintro ⟨⟨i, hi⟩, ⟨p, hp⟩⟩ ⟨⟨i', hi'⟩, ⟨p', hp'⟩⟩ h
  replace h : forget.map (slot F hi) p = forget.map (slot F hi') p' := congrArg Subtype.val h
  obtain rfl : i = i' := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_slot F hne hi hi') ⟨p, rfl⟩ ⟨p', h.symm⟩
  obtain rfl := injective_slot F hi h
  rfl

/-- A morphism covers the marked points exactly when at every member as many marked points go
in as there are. -/
theorem coversMarks_iff_card (F : X ⟶ Y) :
    CoversMarks F ↔
      ∀ j, Nat.card (FibreMarks (Fam.Hom.index F) j) = Nat.card ↥((Y.2 j).marks) := by
  refine ⟨fun h j => Nat.card_eq_of_bijective _ ⟨injective_fibreMarksMap F j, fun q => ?_⟩,
    fun h j q hq => ?_⟩
  · obtain ⟨i, f, hf, x, hx⟩ := h j q.1 q.2
    have hi := Fam.Hom.index_of_eq_inr F hf
    obtain rfl : slot F hi = f := slot_eq F hi hf
    exact ⟨⟨⟨i, hi⟩, ⟨x, ((slot F hi).2 x).1 (hx.symm ▸ q.2)⟩⟩, Subtype.ext hx⟩
  · obtain ⟨p, hp⟩ := ((injective_fibreMarksMap F j).bijective_of_nat_card_le (h j).ge).2 ⟨q, hq⟩
    exact ⟨p.1.1, slot F p.1.2, slot_spec F p.1.2, p.2.1, congrArg Subtype.val hp⟩

/-- Covering depends only on the index map. -/
theorem coversMarks_congr {F G : X ⟶ Y} (h : Fam.Hom.index F = Fam.Hom.index G) :
    CoversMarks F ↔ CoversMarks G := by
  rw [coversMarks_iff_card, coversMarks_iff_card, h]

/-- A composite of covering morphisms covers. -/
theorem coversMarks_comp_of {F : X ⟶ Y} {G : Y ⟶ Z} (hF : CoversMarks F) (hG : CoversMarks G) :
    CoversMarks (F ≫ G) := fun l q hq => by
  obtain ⟨j, g, hg, y, rfl⟩ := hG l q hq
  obtain ⟨i, f, hf, x, rfl⟩ := hF j y ((g.2 y).1 hq)
  exact ⟨i, f ≫ g, (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, hf, hg, rfl⟩, x,
    forget.map_comp_apply f g x⟩

/-- The second factor of a covering composite covers. -/
theorem coversMarks_of_comp {F : X ⟶ Y} {G : Y ⟶ Z} (h : CoversMarks (F ≫ G)) :
    CoversMarks G := fun l q hq => by
  obtain ⟨i, e, he, x, rfl⟩ := h l q hq
  obtain ⟨j, f, g, hf, hg, rfl⟩ := (Fam.compComponent_eq_inr_iff _ _ _ _).1 he
  exact ⟨j, g, hg, forget.map f x, (forget.map_comp_apply f g x).symm⟩

/-- Covering is kept along paths. -/
theorem coversMarks_of_joined {F G : X ⟶ Y} (γ : Path F G) (h : CoversMarks F) :
    CoversMarks G := by
  refine (coversMarks_congr ?_).1 h
  have hc : IsLocallyConstant fun t => Fam.Hom.index (γ t) :=
    (Fam.isLocallyConstant_hom_index X Y).comp_continuous γ.continuous
  have e := hc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ (0 : unitInterval))
    (Set.mem_univ 1)
  simpa using e

end FactorizationHomology.MarkedPointSurface

end
