import Canon.HigherFusion.Ribbon.FreeRibbon
import Canon.Lemmas.HigherFusion.Ribbon.FreeTangles
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory

/-!
# Tests of free ribbon categories

The category of framed tangles is free on a strand of either direction and is not free on the
empty word.  The twist of the generator of a free category is not trivial.  Two copies of it, on the pair of the generators, receive a functor for every object
but are not free: the two projections agree on the pair and are not isomorphic.  Free categories
on an object are equivalent by ribbon functors.
-/

namespace HigherFusion.FreeRibbon.Sanity

open CategoryTheory MonoidalCategory TangleB

universe v u w₁ w₂

noncomputable section

/-- Framed tangles are free on a strand of either direction. -/
theorem isFreeRibbonOn_strand (s : Bool) :
    IsFreeRibbonOn.{v, u} FT.twist (FT.of [s]) := by
  cases s
  exacts [isFreeRibbonOn_strand_false, isFreeRibbonOn_strand_true]

/-- No word of one letter is isomorphic to the empty word. -/
theorem isEmpty_strand_iso_unit : IsEmpty (FT.of [true] ≅ 𝟙_ FT) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, c, T, hf⟩ := FramedHom.exists_isClassOf (v := [true]) (w := []) e.hom
  have h := T.toTangleB.length_topWord_add_length_botWord
  obtain ⟨hb, ht⟩ := hf.1
  rw [hb, ht] at h
  simp at h
  omega

/-- Framed tangles are not free on the empty word. -/
theorem not_isFreeRibbonOn_unit : ¬ IsFreeRibbonOn.{0, 0} FT.twist (𝟙_ FT) := by
  intro h
  obtain ⟨F, _, -, ⟨e⟩⟩ := (h.2 FT FT.twist FT.isRibbon_twist).1 (FT.of [true])
  exact isEmpty_strand_iso_unit.false (e.symm ≪≫ (Functor.Monoidal.εIso F).symm)

/-- The twist of the generator of a free ribbon category is not the identity. -/
theorem twist_app_ne_id {C : Type} [SmallCategory C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {P : C} (h : IsFreeRibbonOn.{0, 0} θ P) :
    θ.hom.app P ≠ 𝟙 P := by
  intro hP
  obtain ⟨F, _, hF, ⟨e⟩⟩ := (h.2 FT FT.twist FT.isRibbon_twist).1 (FT.of [true])
  have h1 : FT.twist.hom.app (F.obj P) = 𝟙 _ :=
    (hF.2.2 P).symm.trans ((congrArg F.map hP).trans (F.map_id P))
  have h2 : e.hom ≫ FT.twist.hom.app (FT.of [true]) = FT.twist.hom.app (F.obj P) ≫ e.hom :=
    FT.twist.hom.naturality e.hom
  rw [h1, Category.id_comp] at h2
  exact FramedHom.twist_ne_strands ((FT.twistHom_singleton true).symm.trans
    ((cancel_epi e.hom).1 (h2.trans (Category.comp_id _).symm)))

/-- The universal property alone makes the twist a ribbon structure. -/
theorem isRibbon_of_exists {C : Type w₂} [Category.{w₁} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (P : C)
    (h : ∀ X : FT, ∃ (F : C ⥤ FT) (_ : F.Braided),
      TensorCat.IsRibbonFunctor F θ FT.twist ∧ Nonempty (F.obj P ≅ X)) :
    TensorCat.IsRibbon θ := by
  obtain ⟨F, _, hF, -⟩ := h (𝟙_ FT)
  exact hF.1

/-- Two copies of the category of framed tangles. -/
abbrev Pair : Type := Discrete Bool ⥤ FT

/-- The pair of the generators. -/
def generators : Pair := (Functor.const _).obj (FT.of [false])

/-- The twist in each copy. -/
def pairTwist : 𝟭 Pair ≅ 𝟭 Pair :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents (fun b => FT.twist.app (F.obj b))
      fun f => FT.twist.hom.naturality (F.map f))
    fun α => NatTrans.ext (funext fun b => FT.twist.hom.naturality (α.app b))

/-- The projection to a copy. -/
abbrev proj (b : Bool) : Pair ⥤ FT := (evaluation _ _).obj ⟨b⟩

/-- A projection is monoidal. -/
instance (b : Bool) : (proj b).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun _ _ _ => by
        dsimp
        simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      left_unitality := fun _ => by
        dsimp
        simp only [id_whiskerRight, Category.id_comp]
      right_unitality := fun _ => by
        dsimp
        simp only [whiskerLeft_id, Category.id_comp] }

/-- A projection is braided. -/
instance (b : Bool) : (proj b).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The twist of the two copies is a ribbon structure. -/
theorem isRibbon_pairTwist : TensorCat.IsRibbon pairTwist := by
  refine ⟨fun F G => ?_, fun F => ?_⟩
  · ext b
    exact FT.isRibbon_twist.1 (F.obj b) (G.obj b)
  · ext b
    exact FT.isRibbon_twist.2 (F.obj b)

/-- A projection is a ribbon functor. -/
theorem isRibbonFunctor_proj (b : Bool) :
    TensorCat.IsRibbonFunctor (proj b) pairTwist FT.twist :=
  ⟨isRibbon_pairTwist, FT.isRibbon_twist, fun _ => rfl⟩

/-- Every object of a ribbon category is the value at the pair of a ribbon functor. -/
theorem exists_isRibbonFunctor_pair {E : Type u} [Category.{v} E] [MonoidalCategory E]
    [BraidedCategory E] [RigidCategory E] (θE : 𝟭 E ≅ 𝟭 E) (hθE : TensorCat.IsRibbon θE) (X : E) :
    ∃ (F : Pair ⥤ E) (_ : F.Braided),
      TensorCat.IsRibbonFunctor F pairTwist θE ∧ Nonempty (F.obj generators ≅ X) := by
  obtain ⟨F, hF, h, e⟩ := ((isFreeRibbonOn_strand.{v, u} false).2 E θE hθE).1 X
  exact ⟨proj true ⋙ F, inferInstance,
    ⟨isRibbon_pairTwist, hθE, fun Y => h.2.2 (Y.obj ⟨true⟩)⟩, e⟩

/-- The two copies are not free on the pair: functors are not determined by their values there. -/
theorem not_isFreeRibbonOn_pair : ¬ IsFreeRibbonOn.{0, 0} pairTwist generators := by
  intro h
  obtain ⟨α, -, -⟩ := (h.2 FT FT.twist FT.isRibbon_twist).2 (proj true) (proj false)
    (isRibbonFunctor_proj true) (isRibbonFunctor_proj false) (Iso.refl _)
  exact isEmpty_strand_iso_unit.false
    (α.app (Discrete.functor fun b => if b then FT.of [true] else 𝟙_ FT))

/-- Values of functors at every object do not make a ribbon category free: functors must also be
determined by their values. -/
theorem exists_surjective_not_free :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C)
      (_ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) (P : C),
      (TensorCat.IsRibbon θ ∧ ∀ (E : Type) [Category.{0} E] [MonoidalCategory E]
        [BraidedCategory E] [RigidCategory E] (θE : 𝟭 E ≅ 𝟭 E), TensorCat.IsRibbon θE →
          ∀ X : E, ∃ (F : C ⥤ E) (_ : F.Braided),
            TensorCat.IsRibbonFunctor F θ θE ∧ Nonempty (F.obj P ≅ X)) ∧
      ¬ IsFreeRibbonOn.{0, 0} θ P :=
  ⟨Pair, inferInstance, inferInstance, inferInstance, inferInstance, pairTwist, generators,
    ⟨isRibbon_pairTwist, fun _ _ _ _ _ θE hθE => exists_isRibbonFunctor_pair θE hθE⟩,
    not_isFreeRibbonOn_pair⟩

/-- Free ribbon categories on an object are equivalent by ribbon functors that match the
objects. -/
theorem exists_equivalence {C D : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RigidCategory C] [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] [RigidCategory D] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {P : C} {Q : D}
    (hC : IsFreeRibbonOn.{v, u} θ P) (hD : IsFreeRibbonOn.{v, u} θ' Q) :
    ∃ (F : C ⥤ D) (_ : F.Braided), F.IsEquivalence ∧ Nonempty (F.obj P ≅ Q) := by
  obtain ⟨F, _, hF, ⟨e⟩⟩ := (hC.2 D θ' hD.1).1 Q
  obtain ⟨G, _, hG, ⟨e'⟩⟩ := (hD.2 C θ hC.1).1 P
  have hFG : TensorCat.IsRibbonFunctor (F ⋙ G) θ θ :=
    ⟨hC.1, hC.1, fun X => (congrArg G.map (hF.2.2 X)).trans (hG.2.2 _)⟩
  have hGF : TensorCat.IsRibbonFunctor (G ⋙ F) θ' θ' :=
    ⟨hD.1, hD.1, fun X => (congrArg F.map (hG.2.2 X)).trans (hF.2.2 _)⟩
  obtain ⟨η, -, -⟩ := (hC.2 C θ hC.1).2 (𝟭 C) (F ⋙ G) ⟨hC.1, hC.1, fun _ => rfl⟩ hFG
    (e'.symm ≪≫ G.mapIso e.symm)
  obtain ⟨ε, -, -⟩ := (hD.2 D θ' hD.1).2 (G ⋙ F) (𝟭 D) hGF ⟨hD.1, hD.1, fun _ => rfl⟩
    (F.mapIso e' ≪≫ e)
  exact ⟨F, inferInstance, (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor, ⟨e⟩⟩

end

end HigherFusion.FreeRibbon.Sanity
