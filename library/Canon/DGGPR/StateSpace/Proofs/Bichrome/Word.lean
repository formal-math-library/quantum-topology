import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.RibbonDiagram.Figure

/-!
# Words of red cycles

A word in elementary graphs draws red cycles next to two vertical strands. For each cycle it has a
little arc beside the first strand and a bichrome coupon; the blue edges from these coupons end on
one blue coupon below a cap on the two strands.

## Main definitions

* `DGGPR.cycleWord`: the words, with any graphs in the places of the little arcs.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two ends of a red cycle. -/
abbrev cyclePair (X : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (X, false)).tensor (.of (X, true))

/-- Two strands with room on their left. -/
abbrev guideRow (L R : FreeMonoidalCategory (C × Bool)) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.unit.tensor L).tensor R

/-- The row `P` followed by the ends of red cycles. -/
def wordRow (c : ℕ → C) : ℕ → FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool)
  | 0, P => P
  | n + 1, P => wordRow c n (P.tensor (cyclePair (c n)))

/-- The row `B` followed by blue strands of colour `F`. -/
def blueRow (F : C) : ℕ → FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool)
  | 0, B => B
  | n + 1, B => blueRow F n (B.tensor (.of (F, true)))

variable [RigidCategory C] {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- A second arc turns the first end of a pair into a blue edge, and the new pair passes to the left
of the blue edges. -/
def turnWord (B : FreeMonoidalCategory (C × Bool)) (X : C) :
    RibbonDiagramB C (B.tensor (cyclePair X))
      ((cyclePair X).tensor (B.tensor (.of (F, true)))) :=
  ((RibbonDiagramB.id B).tensor
    ((((RibbonDiagramB.id (.of (X, false))).tensor
      ((RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (X, true))).inv).comp
        ((RibbonDiagramB.cup X).tensor (RibbonDiagramB.id (.of (X, true)))))).comp
      (RibbonDiagramB.struct (X := (FreeMonoidalCategory.of (X, false)).tensor
          (((FreeMonoidalCategory.of (X, true)).tensor (.of (X, false))).tensor (.of (X, true))))
        (Y := (cyclePair X).tensor (cyclePair X))
        (FreeMonoidalCategory.of (X, false) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv))).comp
      ((RibbonDiagramB.coupon (cyclePair X) (.of (F, true)) (TensorCat.toRightCoendLeg i X)).tensor
        (RibbonDiagramB.id (cyclePair X))))).comp
  ((RibbonDiagramB.struct (α_ B (FreeMonoidalCategory.of (F, true)) (cyclePair X)).inv).comp
    (RibbonDiagramB.crossing (B.tensor (.of (F, true))) (cyclePair X)))

variable (L R : FreeMonoidalCategory (C × Bool))

/-- The part of a word with one cycle: the graph `b` beside the strands `L`, between straight
ribbons, and the turn of its pair. -/
def levelWord (P B : FreeMonoidalCategory (C × Bool)) (X : C)
    (b : RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair X).tensor L)) :
    RibbonDiagramB C ((P.tensor B).tensor (guideRow L R))
      (((P.tensor (cyclePair X)).tensor (B.tensor (.of (F, true)))).tensor (guideRow L R)) :=
  ((RibbonDiagramB.id (P.tensor B)).tensor
    ((((RibbonDiagramB.id _).comp b).comp (RibbonDiagramB.id _)).tensor
      (RibbonDiagramB.id R))).comp
  ((RibbonDiagramB.struct (X := (P.tensor B).tensor (((cyclePair X).tensor L).tensor R))
      (Y := (P.tensor (B.tensor (cyclePair X))).tensor (guideRow L R))
      ((P.tensor B) ◁ (α_ (cyclePair X) L R).hom ≫
        (α_ (P.tensor B) (cyclePair X) (L.tensor R)).inv ≫
        ((α_ P B (cyclePair X)).hom ⊗ₘ ((λ_ L).inv ▷ R : L.tensor R ⟶ guideRow L R)))).comp
    ((((RibbonDiagramB.id P).tensor (turnWord i B X)).tensor (RibbonDiagramB.id _)).comp
      (RibbonDiagramB.struct ((α_ P (cyclePair X) (B.tensor (.of (F, true)))).inv ▷ guideRow L R))))

variable {L R} in
/-- **The words**: the parts of the cycles of the colours `c`, a coupon on the blue strands and the
cap of the two strands. -/
def cycleWord (cap : RibbonDiagramB C (guideRow L R) .unit) {c : ℕ → C}
    (b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair (c j)).tensor L)) :
    (n : ℕ) → (P B : FreeMonoidalCategory (C × Bool)) →
    (x : RibbonDiagramB.obj (blueRow F n B) ⟶ 𝟙_ C) →
    RibbonDiagramB C ((P.tensor B).tensor (guideRow L R)) (wordRow c n P)
  | 0, P, B, x =>
    (((RibbonDiagramB.id P).tensor (RibbonDiagramB.coupon B .unit x)).tensor cap).comp
      (RibbonDiagramB.struct ((ρ_ (P.tensor .unit)).hom ≫ (ρ_ P).hom))
  | n + 1, P, B, x =>
    (levelWord i L R P B (c n) (b n)).comp
      (cycleWord cap b n (P.tensor (cyclePair (c n))) (B.tensor (.of (F, true))) x)

/-- The little arc of a cycle beside a strand. -/
def littleArc (X : C) :
    RibbonDiagramB C (FreeMonoidalCategory.unit.tensor L) ((cyclePair X).tensor L) :=
  (RibbonDiagramB.nestedCup (.of (X, false))).tensor (.id L)

end DGGPR

end
