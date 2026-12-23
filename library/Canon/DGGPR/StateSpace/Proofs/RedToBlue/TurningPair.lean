import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lyubashenko.RenormalizedInvariant

/-!
# The pair of expressions by which a red cycle turns blue

A red edge beside a blue one is deformed to have a little arc, and the little arc is replaced by a
coupon.

## Main results

* `DGGPR.isotopicB_id_zigzag`: the little arc of a straight edge.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB
open Lyubashenko (bottomRow bottomArcs)

noncomputable section

universe v u

namespace DGGPR

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K] (c V : K)

/-- The end of a strand is joined to a little arc on its right. -/
def joinArc : RibbonDiagramB K (.tensor (.of (c, true)) (bottomRow 1 (fun _ => c) V))
    (.tensor (.of (c, true)) (.of (V, true))) :=
  (struct (α_ (FreeMonoidalCategory.of (c, true)) (.tensor (.of (c, false)) (.of (c, true)))
    (.of (V, true))).inv).comp
  (((struct (α_ (FreeMonoidalCategory.of (c, true)) (.of (c, false)) (.of (c, true))).inv).tensor
    (.id (.of (V, true)))).comp
  ((((nestedCap (.of (c, false))).tensor (.id (.of (c, true)))).tensor (.id (.of (V, true)))).comp
    ((struct (λ_ (FreeMonoidalCategory.of (c, true))).hom).tensor (.id (.of (V, true))))))

/-- **A straight strand has a little arc**, up to isotopy. -/
theorem isotopicB_id_zigzag : IsotopicB (.id (.tensor (.of (c, true)) (.of (V, true))))
    (((RibbonDiagramB.id (.of (c, true))).tensor (bottomArcs 1 (fun _ => c) V)).comp
      (joinArc c V)) := by
  refine Row.isotopic ?_
  let P : Row K := .of (c, true)
  let Q : Row K := .of (c, false)
  let B : Row K := .of (V, true)
  let : ExactPairing Q P := Row.dualRowPairing Q
  have key : 𝟙 (P ⊗ B) = (P ◁ ((λ_ B).inv ≫ (ExactPairing.coevaluation Q P ⊗ₘ 𝟙 B))) ≫
      (α_ P (Q ⊗ P) B).inv ≫ (α_ P Q P).inv ▷ B ≫
        ((ExactPairing.evaluation Q P ⊗ₘ 𝟙 P) ⊗ₘ 𝟙 B) ≫ (λ_ P).hom ▷ B := by
    calc
      _ = 𝟙 _ ⊗≫ (P ◁ ExactPairing.coevaluation Q P ⊗≫
          ExactPairing.evaluation Q P ▷ P) ▷ B ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
      _ = _ := by monoidal
  exact key

end DGGPR

end
