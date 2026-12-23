/-
The exchange of the rows inside a component is a motion.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.RowSwap
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.JoinSwap.UnitSquares
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Head
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions
import Canon.Lemmas.BordismPresentation.Presentation.SecondHexagon

/-!
# The exchange of rows as a motion

In a model the exchange of the two rows inside one component is a word in
the twists of the component, hence the value of a diffeomorphism of standard surfaces, as is the
exchange of two components.  The standard paragraphs of joins and splits pass these two values.

## Main results

* `BordismPresentation.MappingClass.isMotionCell_rowExchange`.
* `BordismPresentation.StandardPiece.exists_mapValue_exchange`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

universe w v u₁

namespace BordismPresentation.MappingClass

open StandardHandle JoinSwap

/-- Squares of exchanges next to a further 1-cell. -/
theorem whiskered_exchange_squares {B : Type*} [Bicategory B] {a : B} {X Y Z Z' C : a ⟶ a}
    {β : X ≫ Y ⟶ Y ≫ X} {R : Z ⟶ Z'} :
    (∀ {e : X ≫ Y ⟶ Z} {e' : Y ≫ X ⟶ Z'}, β ≫ e' = e ≫ R →
      ((α_ X Y C).inv ≫ (e ▷ C)) ≫ (R ▷ C) =
        ((α_ X Y C).inv ≫ (β ▷ C) ≫ (α_ Y X C).hom) ≫ (α_ Y X C).inv ≫ (e' ▷ C)) ∧
    (∀ {p : Z ⟶ X ≫ Y} {p' : Z' ⟶ Y ≫ X}, p ≫ β = R ≫ p' →
      ((p ▷ C) ≫ (α_ X Y C).hom) ≫ (α_ X Y C).inv ≫ (β ▷ C) ≫ (α_ Y X C).hom =
        (R ▷ C) ≫ (p' ▷ C) ≫ (α_ Y X C).hom) := by
  constructor
  · intro e e' h
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, ← comp_whiskerRight, h]
  · intro p p' h
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- **The rows of a component exchanged** are a product of its twists. -/
theorem surfaceHom_towerSwap_mem (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) (m n : ℕ) :
    surfaceHom D (n + m) (towerSwap h m n) ∈ Push.componentTwists D h (n + m) := by
  refine (Subgroup.closure_le ((Push.componentTwists D h (n + m)).comap
    (surfaceHom D (n + m)))).2 ?_ (towerSwap_mem h hD hH hb m n)
  rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
  · exact Subgroup.subset_closure ⟨k, .inl rfl⟩
  · exact Subgroup.subset_closure ⟨k, .inr (.inr (.inr ⟨b, hb, rfl⟩))⟩
  · exact Subgroup.subset_closure ⟨k, .inr (.inr (.inl rfl))⟩

/-- **The rows of a component exchanged are a motion.** -/
theorem isMotionCell_rowExchange (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA) (m n : ℕ) (hs : List ℕ) :
    Push.IsMotionCell D h ((n + m) :: hs) ((m + n) :: hs)
      (rowExchange h m n ▷ StandardHandle.closed D hs) := by
  have hx := surfaceHom_towerSwap_mem h hD hH hb m n
  have key : ∀ l (e : n + m = l), Push.IsMotionCell D h ((n + m) :: hs) (l :: hs)
      ((D.unit ◁ (((towerSwap h m n).hom ≫ eqToHom (tower_congr D e)) ▷ D.counit)) ▷
        StandardHandle.closed D hs) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    exact Push.IsMotionCell.twist (n + m) hs hx
  have e : (towerSwap h m n).hom ≫ eqToHom (tower_congr D (Nat.add_comm n m)) =
      (towerAdd D m n).inv ≫ (pushTower h m n).hom ≫ (towerAdd D n m).hom := by
    simp [towerSwap]
  simpa only [rowExchange, e] using key _ (Nat.add_comm n m)

end BordismPresentation.MappingClass

namespace BordismPresentation.StandardPiece

open Generation MappingClass StandardHandle JoinSwap
open StandardAction (IsComponentAction componentMod)
open TwoBordism (Class)

attribute [local instance] Canon.Bridge.symMon

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ g, componentMod φ₀ g →* Aut (φ.sentence (closedComponentSentence g))}
  (H : IsComponentAction φ₀ φ ρ)
  {b : Aut (torus (dataOfModel φ))} (hb : b.hom = (dataOfModel φ).dehnTwistA)
  {middle : Aut ((torus (dataOfModel φ) ≫ torus (dataOfModel φ)) ≫ torus (dataOfModel φ))}
  (hT : ∀ g, 1 ≤ g → (torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
    g).toHandleData.IsClosedHandleTwists g)
  (hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ u, HEq (ρ g u).hom
    ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 b middle
      g).toHandleData.chainTwist i).hom)

include hb hT hrow in
/-- A motion is the value of a diffeomorphism. -/
theorem exists_mapValue_of_isMotionCell {A B : List ℕ} {z}
    (hz : Push.IsMotionCell (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 A B z) :
    ∃ f hf, HEq (mapValue H (A := A) (B := B) f hf) z := by
  obtain ⟨m, hm⟩ := exists_moveValue_of_isMotionCell (φ₀ := φ₀) hb hT hrow hz
  obtain ⟨q, hq⟩ := StandardAction.exists_isLifted φ₀ φ ρ H.surjective H.isLift m
  refine ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, (heq_of_eq ?_).trans hm⟩
  refine StandardAction.map_eq_of_isLifted H (diffeoClasses.ofDiffeo _ _) hq
    ((toClass_ofDiffeo _ _).trans (congrArg _ (CollarDiffeo.ext fun z => ?_)))
  show (surfaceEquiv _).symm (surfaceDiffeo q (surfaceEquiv _ z)) = q z
  simp [surfaceDiffeo]

include hb hT hrow in
/-- **Joins and splits pass the exchange of their summands**: the values of two diffeomorphisms
are the exchange of two components and that of their rows once joined, and the standard paragraphs
pass them. -/
theorem exists_mapValue_exchange (m n : ℕ) (hs : List ℕ) :
    ∃ s hs₁ t ht₁,
      HEq (mapValue H (A := m :: n :: hs) (B := n :: m :: hs) s hs₁)
          (Push.swapCell (dataOfModel φ) m n hs) ∧
        HEq (mapValue H (A := (n + m) :: hs) (B := (m + n) :: hs) t ht₁)
          (rowExchange (isAnomalyFree_dataOfModel φ).1.1 m n ▷
            StandardHandle.closed (dataOfModel φ) hs) ∧
        φ.paragraph (joinPara m n hs) ≫ mapValue H t ht₁ =
          mapValue H s hs₁ ≫ φ.paragraph (joinPara n m hs) ∧
        φ.paragraph (splitPara m n hs) ≫ mapValue H s hs₁ =
          mapValue H t ht₁ ≫ φ.paragraph (splitPara n m hs) := by
  obtain ⟨e, u, hu, he⟩ := exists_carries (isAnomalyFree_dataOfModel φ).1.1
  have hj := endUnitBraiding_standardJoin _ hu he m n
  have hs' := standardSplit_endUnitBraiding _ hu he m n
  obtain ⟨s, hs₁, hsv⟩ :=
    exists_mapValue_of_isMotionCell H hb hT hrow (Push.IsMotionCell.swap m n hs)
  obtain ⟨t, ht₁, htv⟩ := exists_mapValue_of_isMotionCell H hb hT hrow
    (isMotionCell_rowExchange _ (isAnomalyFree_dataOfModel φ)
      (hexagonLaw'_dataOfModel φ) hb m n hs)
  have key : ∀ {X X' Y Y' Z Z' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}, X = X' → Y = Y' → Z = Z' →
      HEq f f' → HEq g g' → HEq (f ≫ g) (f' ≫ g') := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hf hg
    rw [eq_of_heq hf, eq_of_heq hg]
  have hpara := fun k l => And.intro
    ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq (dataOfModel φ) k l hs).1)
    ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq (dataOfModel φ) k l hs).2)
  have eC := sentence_closedStandard_model φ
  refine ⟨s, hs₁, t, ht₁, hsv, htv, eq_of_heq ?_, eq_of_heq ?_⟩
  · refine ((key (eC _) (eC _) (eC _) (hpara m n).1 htv).trans (heq_of_eq ?_)).trans
      (key (eC _) (eC _) (eC _) hsv (hpara n m).1).symm
    exact whiskered_exchange_squares.1 hj
  · refine ((key (eC _) (eC _) (eC _) (hpara m n).2 hsv).trans (heq_of_eq ?_)).trans
      (key (eC _) (eC _) (eC _) htv (hpara n m).2).symm
    exact whiskered_exchange_squares.2 hs'

end BordismPresentation.StandardPiece
