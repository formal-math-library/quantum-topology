/-
Data that satisfy the relations of the ribbon and of the modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The relations of the ribbon and of the modular presentation

The generators of the ribbon presentation and of the modular presentation get their values from
data in a symmetric monoidal bicategory.  The relations hold for these values, together with the
second hexagon equation, exactly when the data are a ribbon object or a modular object.

## Main results

* `BordismPresentation.forall_ribbonRel_iff`: the ribbon presentation.
* `BordismPresentation.forall_modularRel_iff`: the modular presentation.
-/

universe w v u₁ u

open CategoryTheory Bicategory

namespace BordismPresentation

open RibbonGen₂ ParagraphCalculus

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- **The relations of the ribbon presentation** hold for the data, and so does the second hexagon
equation, exactly when the data form a ribbon object. -/
theorem forall_ribbonRel_iff :
    ((∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
        (p q : Paragraph RibbonGen₂.{u} f g), ribbonPresentation.{u}.rel p q →
          dataValue D p = dataValue D q) ∧
      BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) ↔
        D.IsRibbon := by
  rw [← forall_relations_iff.{w, v, u₁, u} D, ← dataValue_hexagon'_iff.{w, v, u₁, u} D,
    List.forall_iff_forall_mem]
  refine ⟨fun ⟨h, h'⟩ x hx => ?_, fun h => ⟨fun {a b f g} p q hp => ?_, ?_⟩⟩
  · obtain hx | rfl := (mem_relations_iff x).1 hx
    · exact h _ _ hx
    · exact h'
  · exact h ⟨a, b, f, g, p, q⟩ ((mem_relations_iff _).2 (.inl hp))
  · exact h _ ((mem_relations_iff _).2 (.inr rfl))

/-- **The relations of the modular presentation** hold for the data, and so does the second hexagon
equation, exactly when the data form a modular object. -/
theorem forall_modularRel_iff :
    ((∀ {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
        (p q : Paragraph RibbonGen₂.{u} f g), modularPresentation.{u}.rel p q →
          dataValue D p = dataValue D q) ∧
      BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid) ↔
        D.IsModular := by
  constructor
  · intro ⟨h, h'⟩
    exact ⟨(forall_ribbonRel_iff.{w, v, u₁, u} D).1 ⟨fun p q hp => h p q (.inl hp), h'⟩,
      (dataValue_bubble D _ _).symm.trans (h _ _ (.inr (.inl rfl))),
      (dataValue_bubble D _ _).symm.trans (h _ _ (.inr (.inr rfl)))⟩
  · intro ⟨hR, hM, hM'⟩
    obtain ⟨h, h'⟩ := (forall_ribbonRel_iff.{w, v, u₁, u} D).2 hR
    refine ⟨fun {a b f g} p q hp => ?_, h'⟩
    obtain hp | hp | hp := hp
    · exact h p q hp
    · cases hp
      exact (dataValue_bubble D _ _).trans hM
    · cases hp
      exact (dataValue_bubble D _ _).trans hM'

end BordismPresentation
