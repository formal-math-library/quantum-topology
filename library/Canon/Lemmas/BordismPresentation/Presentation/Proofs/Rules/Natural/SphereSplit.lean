/-
The exchange of two spheres into which a component splits.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SphereExchange
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardExchange
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms

/-!
# The exchange of two spheres into which a component splits

A comultiplication with a right counit which forms a Frobenius pair with a commutative
multiplication is cocommutative.  So a sphere splits into two spheres in either order.

## Main results

* `BordismPresentation.StandardPiece.comp_braiding_of_frobenius`: cocommutativity.
* `BordismPresentation.StandardPiece.split_comp_braiding`: for the standard cells.
* `BordismPresentation.StandardPiece.exchange_split`: the translation of the split to itself which
  exchanges its two spheres, and its value.
-/

open CategoryTheory BordismB

noncomputable section

universe w v u u₁

namespace BordismPresentation.StandardPiece

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

section Algebra

open MonoidalCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [SymmetricCategory E] {S : E}

/-- **A commutative Frobenius pair is cocommutative.** -/
theorem comp_braiding_of_frobenius {e₀ : 𝟙_ E ⟶ S} {k₀ : S ⟶ 𝟙_ E} {m : S ⊗ S ⟶ S}
    {c : S ⟶ S ⊗ S} (h₁ : m ≫ c = c ▷ S ≫ (α_ S S S).hom ≫ S ◁ m)
    (h₂ : m ≫ c = S ◁ c ≫ (α_ S S S).inv ≫ m ▷ S)
    (u₁ : e₀ ▷ S ≫ m = (λ_ S).hom) (u₂ : S ◁ e₀ ≫ m = (ρ_ S).hom)
    (c₂ : c ≫ S ◁ k₀ = (ρ_ S).inv) (hm : (β_ S S).hom ≫ m = m) :
    c ≫ (β_ S S).hom = c := by
  let p : 𝟙_ E ⟶ S ⊗ S := e₀ ≫ c
  let q : S ⊗ S ⟶ 𝟙_ E := m ≫ k₀
  have hq : (β_ S S).hom ≫ q = q := by rw [← Category.assoc, hm]
  have d₁ : c = (λ_ S).inv ≫ p ▷ S ≫ (α_ S S S).hom ≫ S ◁ m := by
    simp only [p, MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← h₁, ← Category.assoc (e₀ ▷ S), u₁, Iso.inv_hom_id_assoc]
  have d₂ : c = (ρ_ S).inv ≫ S ◁ p ≫ (α_ S S S).inv ≫ m ▷ S := by
    simp only [p, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← h₂, ← Category.assoc (S ◁ e₀), u₂, Iso.inv_hom_id_assoc]
  have z : (λ_ S).inv ≫ p ▷ S ≫ (α_ S S S).hom ≫ S ◁ q ≫ (ρ_ S).hom = 𝟙 S := by
    have e := congrArg (fun d => d ≫ S ◁ k₀ ≫ (ρ_ S).hom) d₁
    simp only [reassoc_of% c₂, Iso.inv_hom_id, Category.assoc] at e
    simp only [q, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact e.symm
  -- the mirrored zigzag, for the exchanged copairing
  have z' : (ρ_ S).inv ≫ S ◁ (p ≫ (β_ S S).hom) ≫ (α_ S S S).inv ≫ q ▷ S ≫ (λ_ S).hom = 𝟙 S := by
    calc _ = (ρ_ S).inv ≫ (S ◁ p ≫ (β_ S (S ⊗ S)).hom) ≫ (β_ (S ⊗ S) S).hom ≫
          S ◁ (β_ S S).hom ≫ (α_ S S S).inv ≫ q ▷ S ≫ (λ_ S).hom := by
            rw [Category.assoc (S ◁ p), SymmetricCategory.symmetry_assoc]
            simp
      _ = (λ_ S).inv ≫ p ▷ S ≫ (β_ (S ⊗ S) S).hom ≫
          S ◁ (β_ S S).hom ≫ (α_ S S S).inv ≫ q ▷ S ≫ (λ_ S).hom := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        simp
      _ = (λ_ S).inv ≫ p ▷ S ≫ (α_ S S S).hom ≫ ((β_ S (S ⊗ S)).hom ≫
          ((β_ S S).hom ≫ q) ▷ S) ≫ (λ_ S).hom := by
        simp only [BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom, Category.assoc,
          MonoidalCategory.comp_whiskerRight]
        rw [← reassoc_of% (BraidedCategory.yang_baxter S S S)]
        simp
      _ = (λ_ S).inv ≫ p ▷ S ≫ (α_ S S S).hom ≫ S ◁ q ≫ (ρ_ S).hom := by
        rw [hq, ← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        simp
      _ = _ := z
  have hp : p ≫ (β_ S S).hom = p := by
    set r := p ≫ (β_ S S).hom
    calc r = r ≫ ((λ_ S).inv ≫ p ▷ S ≫ (α_ S S S).hom ≫ S ◁ q ≫ (ρ_ S).hom) ▷ S := by
          rw [z, id_whiskerRight, Category.comp_id]
      _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ r ≫ p ▷ (S ⊗ S)) ⊗≫ S ◁ q ▷ S ⊗≫ 𝟙 _ := by monoidal
      _ = p ≫ S ◁ ((ρ_ S).inv ≫ S ◁ r ≫ (α_ S S S).inv ≫ q ▷ S ≫ (λ_ S).hom) := by
          rw [whisker_exchange]; monoidal
      _ = p := by rw [z', MonoidalCategory.whiskerLeft_id, Category.comp_id]
  calc c ≫ (β_ S S).hom = (ρ_ S).inv ≫ S ◁ p ≫ (α_ S S S).inv ≫
        (β_ (S ⊗ S) S).hom ≫ S ◁ m := by
        conv_lhs => rw [d₂]
        simp only [Category.assoc]
        rw [BraidedCategory.braiding_naturality_left]
    _ = (ρ_ S).inv ≫ S ◁ (p ≫ (β_ S S).hom) ≫ (α_ S S S).inv ≫
        (β_ S S).hom ▷ S ≫ (α_ S S S).hom ≫ S ◁ m := by simp
    _ = (ρ_ S).inv ≫ (S ◁ p ≫ (β_ S (S ⊗ S)).hom) ≫
        (α_ S S S).hom ≫ S ◁ ((β_ S S).hom ≫ m) := by
        rw [hp]
        simp [← MonoidalCategory.whiskerLeft_comp_assoc]
    _ = c := by
        rw [hm, BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        conv_rhs => rw [d₁]
        simp

end Algebra

open Bicategory
open Generation ParagraphCalculus MappingClass

section Data

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- **A sphere splits in either order.** -/
theorem split_comp_braiding (hB : D.BiadjointLaw) :
    StandardHandle.split D 0 0 ≫
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D 0) (surface D 0)).hom =
        StandardHandle.split D 0 0 := by
  refine comp_braiding_of_frobenius (E := N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
    (e₀ := (D.nu ≫ D.unit ◁ (λ_ D.counit).inv : 𝟙 _ ⟶ surface D 0))
    (k₀ := (D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger : surface D 0 ⟶ 𝟙 _))
    (m := StandardHandle.join D 0 0) (c := StandardHandle.split D 0 0)
    ?_ ?_ ?_ ?_ ?_ (braiding_comp_join D hB)
  · exact (congrArg (CategoryStruct.comp (StandardHandle.join D 0 0))
      (Category.id_comp (StandardHandle.split D 0 0))).symm.trans
        (StandardHandle.join_split' D 0 0 0)
  · exact (congrArg (CategoryStruct.comp (StandardHandle.join D 0 0))
      (Category.id_comp (StandardHandle.split D 0 0))).symm.trans
        (StandardHandle.join_split D 0 0 0)
  · show (D.nu ≫ D.unit ◁ (λ_ D.counit).inv) ▷ surface D 0 ≫ StandardHandle.join D 0 0 =
      (λ_ (surface D 0)).hom
    dsimp only [StandardHandle.join, StandardHandle.surfaceAdd, StandardHandle.towerAdd, surface,
      tower, Nat.add_zero]
    calc _ = 𝟙 _ ⊗≫ leftZigzag D.nu D.mu ▷ (𝟙 D.obj ≫ D.counit) ⊗≫ 𝟙 _ := by
          dsimp only [leftZigzag]
          bicategory
      _ = _ := by rw [hB.2.1.1]; bicategory
  · show surface D 0 ◁ (D.nu ≫ D.unit ◁ (λ_ D.counit).inv) ≫ StandardHandle.join D 0 0 =
      (ρ_ (surface D 0)).hom
    dsimp only [StandardHandle.join, StandardHandle.surfaceAdd, StandardHandle.towerAdd, surface,
      tower, Nat.add_zero]
    calc _ = 𝟙 _ ⊗≫ (D.unit ≫ 𝟙 D.obj) ◁ rightZigzag D.nu D.mu ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]
          bicategory
      _ = _ := by rw [hB.2.1.2]; bicategory
  · show StandardHandle.split D 0 0 ≫ surface D 0 ◁ (D.unit ◁ (λ_ D.counit).hom ≫ D.nuDagger) =
      (ρ_ (surface D 0)).inv
    dsimp only [StandardHandle.split, StandardHandle.towerAdd, surface, tower, Nat.add_zero]
    calc _ = 𝟙 _ ⊗≫ (D.unit ≫ 𝟙 D.obj) ◁ leftZigzag D.muDagger D.nuDagger ⊗≫ 𝟙 _ := by
          dsimp only [leftZigzag]
          bicategory
      _ = _ := by rw [hB.2.2.2.1]; bicategory

/-- A sphere of a standard composite splits in either order. -/
theorem splitFirst_comp_braiding (hB : D.BiadjointLaw) (hs : List ℕ) :
    StandardHandle.splitFirst D 0 0 hs ≫ (α_ _ _ _).inv ≫
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding (surface D 0) (surface D 0)).hom ▷
          StandardHandle.closed D hs ≫ (α_ _ _ _).hom =
      StandardHandle.splitFirst D 0 0 hs :=
  (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _) (Iso.hom_inv_id_assoc _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (CategoryStruct.comp · (α_ _ _ _).hom)
      ((comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ StandardHandle.closed D hs) (split_comp_braiding D hB))))))

end Data

section Models

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

/-- **In every model a sphere splits in either order.** -/
theorem paragraph_splitPara_comp_braiding (hs : List ℕ) :
    φ.paragraph (splitPara 0 0 hs) ≫ (α_ _ _ _).inv ≫
      (Canon.SymmetricMonoidalBicategory.endUnitBraiding
        (φ.sentence (closedComponentSentence 0)) (φ.sentence (closedComponentSentence 0))).hom ▷
          φ.sentence (closedStandard hs) ≫ (α_ _ _ _).hom =
      φ.paragraph (splitPara 0 0 hs) := by
  have h : ∀ (S S' C C' T T' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
      (P : T ⟶ S ≫ S ≫ C) (P' : T' ⟶ S' ≫ S' ≫ C'), S = S' → C = C' → T = T' → HEq P P' →
      P' ≫ (α_ _ _ _).inv ≫ (Canon.SymmetricMonoidalBicategory.endUnitBraiding S' S').hom ▷ C' ≫
          (α_ _ _ _).hom = P' →
        P ≫ (α_ _ _ _).inv ≫ (Canon.SymmetricMonoidalBicategory.endUnitBraiding S S).hom ▷ C ≫
          (α_ _ _ _).hom = P := by
    rintro S _ C _ T _ P P' rfl rfl rfl hP e
    obtain rfl := eq_of_heq hP
    exact e
  let D := dataOfModel φ
  exact h _ _ _ _ _ _ _ _ ((Push.sentence_eq_value _).trans (sentence_closedComponent D 0))
    ((Push.sentence_eq_value _).trans (value_closedStandard D hs))
    ((Push.sentence_eq_value _).trans (value_closedStandard D ((0 + 0) :: hs)))
    ((paragraph_heq_dataValue φ _).trans (dataValue_joinPara_heq D 0 0 hs).2)
    (splitFirst_comp_braiding D (biadjointLaw_of_isRibbon (isAnomalyFree_dataOfModel φ).1.1) hs)

end Models

section Exchange

open StandardAction Componentwise
open TwoBordism (Class)
open scoped Manifold ContDiff

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}

/-- **The exchange of two spheres into which a sphere splits** translates the reversed split to
itself with the identity after it, moves a foot and passes its value. -/
theorem exchange_split (H : IsComponentAction φ₀ φ ρ) {hs : List ℕ}
    {γ : C(Circle, (standardSurface φ₀ (Cell.split 0 0 hs).src).carrier)}
    (hp : Surgery.IsBelt (Hom.reverse (Cell.cls φ₀ (.split 0 0 hs)) :
      standardSurface φ₀ (Cell.split 0 0 hs).tgt ⟶ standardSurface φ₀ (Cell.split 0 0 hs).src) γ)
    {W : BordismB (standardSurface φ₀ (Cell.split 0 0 hs).tgt)
      (standardSurface φ₀ (Cell.split 0 0 hs).src)}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → (standardSurface φ₀ (Cell.split 0 0 hs).tgt).carrier}
    (hxW : (Hom.reverse (Cell.cls φ₀ (.split 0 0 hs)) :
      standardSurface φ₀ (Cell.split 0 0 hs).tgt ⟶ standardSurface φ₀ (Cell.split 0 0 hs).src) =
        Hom.mk W)
    (hW : Handle.IsBeltAt W d γ) :
    ∃ s hs' t ht, (Surgery.Piece.one γ hp).IsTranslate s hs' t ht (Surgery.Piece.one γ hp) ∧
      (t.toHomeomorph : C((standardSurface φ₀ (Cell.split 0 0 hs).src).carrier,
        (standardSurface φ₀ (Cell.split 0 0 hs).src).carrier)).Homotopic (ContinuousMap.id _) ∧
      (∃ b, s (d b 0) ∉ connectedComponent (d b 0)) ∧
      CategoryStruct.comp (φ.paragraph (splitPara 0 0 hs))
          (map H (A := 0 :: 0 :: hs) (B := 0 :: 0 :: hs) _ (diffeoClasses.ofDiffeo s hs')) =
        φ.paragraph (splitPara 0 0 hs) := by
  obtain ⟨q, hq, hval⟩ := exists_map_swapHead H 0 0 hs
  have hsplit : CategoryStruct.comp (φ.paragraph (splitPara 0 0 hs))
      (map H (A := 0 :: 0 :: hs) (B := 0 :: 0 :: hs) _
        (diffeoClasses.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q))) =
      φ.paragraph (splitPara 0 0 hs) := by
    rw [hval]
    exact paragraph_splitPara_comp_braiding φ hs
  obtain ⟨p, hp₁, hp₂⟩ := isLifted_map_ofDiffeo H (A := 0 :: 0 :: hs) (B := 0 :: 0 :: hs)
    (surfaceDiffeo q) (preserves_surfaceDiffeo q)
  have hcomm : CategoryStruct.comp (Cell.cls φ₀ (.split 0 0 hs))
        (Hom.ofDiffeo (surfaceDiffeo q) (preserves_surfaceDiffeo q)) =
      CategoryStruct.comp (X := standardSurface φ₀ (Cell.split 0 0 hs).src)
        (Hom.ofDiffeo (Diffeomorph.refl _ (standardSurface φ₀ (Cell.split 0 0 hs).src).carrier ∞)
          (Manifold.Orientation.Preserves.id _))
        (Cell.cls φ₀ (.split 0 0 hs)) := by
    refine Eq.trans (toClass_injective ?_)
      ((Category.id_comp _).symm.trans
        (congrArg (fun z => CategoryStruct.comp z (Cell.cls φ₀ (.split 0 0 hs)))
          (Hom.ofDiffeo_refl _).symm))
    refine (toClass_comp _ _).trans (Eq.trans ?_ (Cell.toClass_cls φ₀ (.split 0 0 hs)).symm)
    refine (congrArg₂ Class.vcomp (Cell.toClass_cls φ₀ (.split 0 0 hs))
      ((toClass_ofDiffeo _ _).trans hp₂.symm)).trans ?_
    refine (evalParagraph_seq _ _ _ _ _ _ _ _).symm.trans
      (H.le (seq (splitPara 0 0 hs) p) (splitPara 0 0 hs) ?_)
    exact (evalParagraph_seq _ _ _ _ _ _ _ _).trans
      ((congrArg (CategoryStruct.comp _) hp₁).trans hsplit)
  have h₂ : (Surgery.Piece.two γ hp).IsTranslate _ (Manifold.Orientation.Preserves.id _)
      (surfaceDiffeo q) (preserves_surfaceDiffeo q) (Surgery.Piece.two γ hp) :=
    ⟨hcomm, rfl, .some (.refl _), .none⟩
  have h₁ := Surgery.Piece.IsTranslate.isTranslate_reverse.1 h₂
  exact ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, _, _, h₁, .refl _,
    exists_foot_moved hxW hW h₁.comm (.refl _)
      (not_homotopic_id_surfaceDiffeo (H.isOfType 0) fun v => ⟨_, (hq v).symm⟩), hsplit⟩

end Exchange

end BordismPresentation.StandardPiece
