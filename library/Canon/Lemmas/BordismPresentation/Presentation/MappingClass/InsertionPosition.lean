/-
The place of a torus inserted into a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Insertion
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position

/-!
# The place of an inserted torus

A torus inserted one place further in a row is the torus inserted at the place before, followed
by twists of the tube which joins it to its neighbour and of the loops of the two.

## Main results

* `BordismPresentation.MappingClass.insertAt_succ`: insertions at neighbouring places.
* `BordismPresentation.MappingClass.insertAt_succ_eq`: the same, solved for the later place.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

open Position

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsModular)

/-- **Insertions at neighbouring places** differ by twists of the two tori and of the tube
between them. -/
theorem insertAt_succ : ∀ {g i : ℕ}, i ≤ g →
    insertAt D (g + 1) (i + 1) ≫ (joinAt D (g + 2) (i + 1) (joinTube D h.1)).hom ≫
        (torusAt D (g + 2) (i + 2) (loopTwist h)).hom =
      insertAt D (g + 1) i ≫ (joinAt D (g + 2) (i + 1) (joinTube D h.1)).hom ≫
        (torusAt D (g + 2) (i + 1) (loopTwist h)).hom
  | g, 0, _ => by
    show torus D ◁ ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) ≫
        ((α_ (torus D) (torus D) (tower D g)).inv ≫ (joinTube D h.1).hom ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        torus D ◁ (D.dehnTwistA ▷ tower D g) =
      ((λ_ (torus D ≫ tower D g)).inv ≫ D.epsilonDagger ▷ (torus D ≫ tower D g)) ≫
        ((α_ (torus D) (torus D) (tower D g)).inv ≫ (joinTube D h.1).hom ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        D.dehnTwistA ▷ (torus D ≫ tower D g)
    have e := insert_torus h
    generalize (joinTube D h.1).hom = J at e ⊢
    calc _ = 𝟙 _ ⊗≫ ((ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger ≫ J ≫
          torus D ◁ D.dehnTwistA) ▷ tower D g ⊗≫ 𝟙 (torus D ≫ torus D ≫ tower D g) := by
          bicategory
      _ = _ := by rw [e]; bicategory
  | g + 1, i + 1, hi => by
    show torus D ◁ insertAt D (g + 1) (i + 1) ≫
        torus D ◁ (joinAt D (g + 2) (i + 1) (joinTube D h.1)).hom ≫
          torus D ◁ (torusAt D (g + 2) (i + 2) (loopTwist h)).hom =
      torus D ◁ insertAt D (g + 1) i ≫
        torus D ◁ (joinAt D (g + 2) (i + 1) (joinTube D h.1)).hom ≫
          torus D ◁ (torusAt D (g + 2) (i + 1) (loopTwist h)).hom
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, insertAt_succ (Nat.succ_le_succ_iff.1 hi),
      whiskerLeft_comp, whiskerLeft_comp]

/-- An insertion one place further is the insertion before it followed by an element of the
twists of the row. -/
theorem insertAt_succ_eq {g i : ℕ} (hi : i ≤ g) :
    insertAt D (g + 1) (i + 1) = insertAt D (g + 1) i ≫
      ((joinAt D (g + 2) (i + 1) (joinTube D h.1))⁻¹ *
        (torusAt D (g + 2) (i + 2) (loopTwist h))⁻¹ *
          torusAt D (g + 2) (i + 1) (loopTwist h) *
            joinAt D (g + 2) (i + 1) (joinTube D h.1)).hom := by
  simp only [aut_mul_hom, aut_inv_hom]
  rw [← reassoc_of% insertAt_succ h hi]
  erw [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end BordismPresentation.MappingClass
