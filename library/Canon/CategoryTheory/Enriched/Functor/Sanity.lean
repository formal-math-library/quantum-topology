import Canon.CategoryTheory.Enriched.Functor
import Canon.CategoryTheory.Enriched.Diagram
import Mathlib.CategoryTheory.Bicategory.CatEnriched
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.SingleObj

universe w v u u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory

section VNatTrans

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

private lemma naturality_point {P A B A' B' E : V} (Fm : P ⟶ A) (Gm : P ⟶ B') (aX : 𝟙_ V ⟶ A')
    (aY : 𝟙_ V ⟶ B) (c : A ⊗ B ⟶ E) (c' : A' ⊗ B' ⟶ E)
    (h : ((λ_ P).hom ≫ (ρ_ P).inv) ≫ (Fm ⊗ₘ aY) ≫ c = (aX ⊗ₘ Gm) ≫ c') (f : 𝟙_ V ⟶ P) :
    (λ_ (𝟙_ V)).inv ≫ ((f ≫ Fm) ⊗ₘ aY) ≫ c = (λ_ (𝟙_ V)).inv ≫ (aX ⊗ₘ (f ≫ Gm)) ≫ c' := by
  have h' : (ρ_ P).inv ≫ (Fm ⊗ₘ aY) ≫ c = (λ_ P).inv ≫ (aX ⊗ₘ Gm) ≫ c' := by
    rw [← h]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have e1 : (f ≫ Fm) ⊗ₘ aY = (f ⊗ₘ 𝟙 _) ≫ (Fm ⊗ₘ aY) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : aX ⊗ₘ (f ≫ Gm) = (𝟙 _ ⊗ₘ f) ≫ (aX ⊗ₘ Gm) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [e1, e2, tensorHom_id, id_tensorHom, Category.assoc, Category.assoc,
    ← leftUnitor_inv_naturality_assoc, ← h', unitors_inv_equal, rightUnitor_inv_naturality_assoc]

theorem VNatTrans.naturality_underlying {F G : EnrichedFunctor V C D} (α : VNatTrans F G)
    {X Y : C} (f : 𝟙_ V ⟶ (X ⟶[V] Y)) :
    F.forget.map (ForgetEnrichment.homOf V f) ≫ ForgetEnrichment.homOf V (α.app Y) =
      ForgetEnrichment.homOf V (α.app X) ≫ G.forget.map (ForgetEnrichment.homOf V f) := by
  have h := α.naturality X Y
  rw [Center.tensorUnit_β] at h
  simp only [Iso.trans_hom, Iso.symm_hom] at h
  have key := naturality_point (F.map X Y) (G.map X Y) (α.app X) (α.app Y) _ _ h f
  apply_fun ForgetEnrichment.homTo V using fun _ _ hab => hab
  exact (Category.assoc _ _ _).trans (key.trans (Category.assoc _ _ _).symm)

private lemma eId_naturality {P : V} {a b : D} (Fm Gm : P ⟶ (a ⟶[V] b)) (hFG : Fm = Gm) :
    ((λ_ P).hom ≫ (ρ_ P).inv) ≫ (Fm ⊗ₘ eId V b) ≫ eComp V a b b =
      (eId V a ⊗ₘ Gm) ≫ eComp V a a b := by
  subst hFG
  rw [Category.assoc, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
    Category.comp_id, tensorHom_def', id_whiskerLeft]
  simp only [Category.assoc, e_id_comp, Category.comp_id]

theorem VNatTrans.nonempty_id (F : EnrichedFunctor V C D) : Nonempty (VNatTrans F F) :=
  ⟨{ app X := eId V (F.obj X)
     naturality X Y := eId_naturality (F.map X Y) (F.map X Y) rfl }⟩

theorem EnrichedAdjunction.nonempty_id :
    Nonempty (EnrichedAdjunction (EnrichedFunctor.id V C) (EnrichedFunctor.id V C)) :=
  ⟨{ unit :=
      { app X := eId V X
        naturality X Y := eId_naturality ((EnrichedFunctor.id V C).map X Y)
          (((EnrichedFunctor.id V C).comp V (EnrichedFunctor.id V C)).map X Y)
          (Category.comp_id _).symm }
     counit :=
      { app X := eId V X
        naturality X Y := eId_naturality
          (((EnrichedFunctor.id V C).comp V (EnrichedFunctor.id V C)).map X Y)
          ((EnrichedFunctor.id V C).map X Y) (Category.comp_id _) }
     left_triangle c := by
       change (λ_ (𝟙_ V)).inv ≫ ((eId V c ≫ 𝟙 _) ⊗ₘ eId V c) ≫ eComp V c c c = eId V c
       rw [Category.comp_id, tensorHom_def', id_whiskerLeft]
       simp only [Category.assoc, Iso.inv_hom_id_assoc, e_id_comp, Category.comp_id]
     right_triangle d := by
       change (λ_ (𝟙_ V)).inv ≫ (eId V d ⊗ₘ (eId V d ≫ 𝟙 _)) ≫ eComp V d d d = eId V d
       rw [Category.comp_id, tensorHom_def', id_whiskerLeft]
       simp only [Category.assoc, Iso.inv_hom_id_assoc, e_id_comp, Category.comp_id] }⟩

private def VNatTrans.toForget {F G : EnrichedFunctor V C D} (α : VNatTrans F G) :
    F.forget ⟶ G.forget where
  app X := ForgetEnrichment.homOf V (α.app (ForgetEnrichment.to V X))
  naturality _ _ f := α.naturality_underlying (ForgetEnrichment.homTo V f)

set_option backward.isDefEq.respectTransparency.types false in
def EnrichedAdjunction.forget {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (adj : EnrichedAdjunction F G) : F.forget ⊣ G.forget :=
  Adjunction.mkOfUnitCounit
    { unit := (EnrichedFunctor.forgetId V C).inv ≫ VNatTrans.toForget adj.unit ≫
        (EnrichedFunctor.forgetComp F G).hom
      counit := (EnrichedFunctor.forgetComp G F).inv ≫ VNatTrans.toForget adj.counit ≫
        (EnrichedFunctor.forgetId V D).hom
      left_triangle := by
        ext c
        change F.forget.map (𝟙 _ ≫ ForgetEnrichment.homOf V (adj.unit.app _) ≫ 𝟙 _) ≫
          (𝟙 _ ≫ 𝟙 _ ≫ ForgetEnrichment.homOf V (adj.counit.app _) ≫ 𝟙 _) = 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        refine Eq.trans ?_ (ForgetEnrichment.homOf_eId V _)
        apply_fun ForgetEnrichment.homTo V using fun _ _ hab => hab
        exact (Category.assoc _ _ _).trans (adj.left_triangle _)
      right_triangle := by
        ext d
        change (𝟙 _ ≫ ForgetEnrichment.homOf V (adj.unit.app _) ≫ 𝟙 _) ≫ 𝟙 _ ≫
          G.forget.map (𝟙 _ ≫ ForgetEnrichment.homOf V (adj.counit.app _) ≫ 𝟙 _) = 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        refine Eq.trans ?_ (ForgetEnrichment.homOf_eId V _)
        apply_fun ForgetEnrichment.homTo V using fun _ _ hab => hab
        exact (Category.assoc _ _ _).trans (adj.right_triangle _) }

end VNatTrans

section TwoCategory

theorem Cat.enrichedHom_eq (C D : Type u) [Category.{u} C] [Category.{u} D] :
    EnrichedCategory.Hom (V := Cat.{u, u}) (self := MonoidalClosed.enrichedCategorySelf Cat.{u, u})
      (Cat.of C) (Cat.of D) = Cat.of (C ⥤ D) :=
  rfl

theorem Cat.ihom_hom_eq (C D : Type u) [Category.{u} C] [Category.{u} D] (F G : C ⥤ D) :
    ((F : ((ihom (Cat.of C)).obj (Cat.of D) : Type u)) ⟶ G) = (F ⟶ G) :=
  rfl

variable {C : Type u₁} [EnrichedCategory Cat.{v, w} C] {D : Type u₂}
  [EnrichedCategory Cat.{v, w} D]

theorem TwoFunctor.exists_id :
    ∃ F : TwoFunctor C C, ∀ X Y, F.obj X = X ∧ HEq (F.map X Y) (𝟙 (X ⟶[Cat.{v, w}] Y)) :=
  ⟨EnrichedFunctor.id _ C, fun _ _ => ⟨rfl, HEq.rfl⟩⟩

private lemma TwoFunctor.map_hComp (F : TwoFunctor C D) {X Y Z : CatEnriched C} {f f' : X ⟶ Y}
    {g g' : Y ⟶ Z} (α : f ⟶ f') (β : g ⟶ g') :
    (F.map X Z).toFunctor.map (CatEnriched.hComp α β) =
      eqToHom (congrArg (·.toFunctor.obj (f, g)) (F.map_comp X Y Z)) ≫
        CatEnriched.hComp (C := D) (a := F.obj X) (b := F.obj Y) (c := F.obj Z)
          ((F.map X Y).toFunctor.map α) ((F.map Y Z).toFunctor.map β) ≫
        eqToHom (congrArg (·.toFunctor.obj (f', g')) (F.map_comp X Y Z)).symm :=
  Functor.congr_hom (congrArg Cat.Hom.toFunctor (F.map_comp X Y Z))
    (X := ((f, g) : ↑(X ⟶[Cat.{v, w}] Y) × ↑(Y ⟶[Cat.{v, w}] Z))) (Y := (f', g')) (α, β)

def TwoFunctor.toStrictPseudofunctor (F : TwoFunctor C D) :
    StrictPseudofunctor (CatEnriched C) (CatEnriched D) :=
  StrictPseudofunctor.mk''
    { obj := F.obj
      map {X Y} f := (F.map X Y).toFunctor.obj f
      map₂ {X Y _ _} η := (F.map X Y).toFunctor.map η
      map₂_id := by intros; exact Functor.map_id _ _
      map₂_comp := by intros; exact Functor.map_comp _ _ _
      map_id X := congrArg (·.toFunctor.obj ⟨⟨()⟩⟩) (F.map_id X)
      map_comp {X Y Z} f g := congrArg (·.toFunctor.obj (f, g)) (F.map_comp X Y Z)
      map₂_whisker_left f _ _ η := by
        refine (F.map_hComp (𝟙 f) η).trans ?_
        erw [Functor.map_id]
        rfl
      map₂_whisker_right η g := by
        refine (F.map_hComp η (𝟙 g)).trans ?_
        erw [Functor.map_id]
        rfl }

end TwoCategory

section Top

variable {C : Type u₁} [EnrichedCategory TopCat.{v} C] {D : Type u₂}
  [EnrichedCategory TopCat.{v} D]

theorem TopEnrichedFunctor.forget_map_const (F : TopEnrichedFunctor C D) {X Y : C}
    (x : ↑(X ⟶[TopCat.{v}] Y)) :
    F.forget.map (ForgetEnrichment.homOf TopCat.{v} (TopCat.ofHom (ContinuousMap.const _ x))) =
      ForgetEnrichment.homOf TopCat.{v} (TopCat.ofHom (ContinuousMap.const _ (F.map X Y x))) ∧
    ∀ {Z : C} (y : ↑(Y ⟶[TopCat.{v}] Z)), F.map X Z (eComp TopCat.{v} X Y Z (x, y)) =
      eComp TopCat.{v} (F.obj X) (F.obj Y) (F.obj Z) (F.map X Y x, F.map Y Z y) :=
  ⟨rfl, fun y => congrArg (fun f => ForgetEnrichment.homTo TopCat.{v} f PUnit.unit)
    (F.forget.map_comp
      (ForgetEnrichment.homOf TopCat.{v} (TopCat.ofHom (ContinuousMap.const _ x)))
      (ForgetEnrichment.homOf TopCat.{v} (TopCat.ofHom (ContinuousMap.const _ y))))⟩

theorem TopEnrichedFunctor.exists_precomp (F : TopEnrichedFunctor C D) (X : TopEnrichedDiagram D) :
    ∃ Y : TopEnrichedDiagram C, ∀ i, Y.obj i = X.obj (F.obj i) :=
  ⟨{ obj i := X.obj (F.obj i)
     act i j := (F.map i j ▷ X.obj (F.obj i)) ≫ X.act (F.obj i) (F.obj j)
     act_id i := by
       rw [← comp_whiskerRight_assoc, F.map_id, X.act_id]
     act_comp i j k := by
       rw [← comp_whiskerRight_assoc, F.map_comp, comp_whiskerRight_assoc, X.act_comp,
         ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality, comp_whiskerRight_assoc]
       simp only [tensorHom_def, comp_whiskerRight, Category.assoc,
         associator_naturality_left_assoc, associator_naturality_middle_assoc,
         MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc] }, fun _ => rfl⟩

end Top

theorem EnrichedAdjunction.singleObj_int_unit_eq_counit :
    (letI := enrichedCategoryTypeOfCategory (SingleObj ℤ)
     ∀ adj : EnrichedAdjunction (EnrichedFunctor.id (Type) (SingleObj ℤ))
        (EnrichedFunctor.id (Type) (SingleObj ℤ)),
      @Eq ℤ (adj.unit.app (SingleObj.star ℤ) PUnit.unit)
          (adj.counit.app (SingleObj.star ℤ) PUnit.unit) ∧
        (@Eq ℤ (adj.unit.app (SingleObj.star ℤ) PUnit.unit) 1 ∨
          @Eq ℤ (adj.unit.app (SingleObj.star ℤ) PUnit.unit) (-1))) := by
  let _inst := enrichedCategoryTypeOfCategory (SingleObj ℤ)
  intro adj
  have h := ConcreteCategory.congr_hom (adj.left_triangle (SingleObj.star ℤ)) PUnit.unit
  change @HMul.hMul ℤ ℤ ℤ _ (adj.counit.app (SingleObj.star ℤ) PUnit.unit)
      (adj.unit.app (SingleObj.star ℤ) PUnit.unit) = 1 at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2.trans h1.symm, Or.inl h2⟩
  · exact ⟨h2.trans h1.symm, Or.inr h2⟩

theorem EnrichedAdjunction.singleObj_int_exists_unit_neg_one :
    (letI := enrichedCategoryTypeOfCategory (SingleObj ℤ)
     ∃ adj : EnrichedAdjunction (EnrichedFunctor.id (Type) (SingleObj ℤ))
        (EnrichedFunctor.id (Type) (SingleObj ℤ)),
      @Eq ℤ (adj.unit.app (SingleObj.star ℤ) PUnit.unit) (-1) ∧
        @Eq ℤ (adj.counit.app (SingleObj.star ℤ) PUnit.unit) (-1)) := by
  let _inst := enrichedCategoryTypeOfCategory (SingleObj ℤ)
  refine ⟨{ unit := { app _ := TypeCat.ofHom fun _ => (-1 : ℤ), naturality := ?_ },
            counit := { app _ := TypeCat.ofHom fun _ => (-1 : ℤ), naturality := ?_ },
            left_triangle := ?_, right_triangle := ?_ }, rfl, rfl⟩
  · intro _ _
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change @HMul.hMul ℤ ℤ ℤ _ (-1) x.2 = @HMul.hMul ℤ ℤ ℤ _ x.2 (-1)
    exact Int.mul_comm _ _
  · intro _ _
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change @HMul.hMul ℤ ℤ ℤ _ (-1) x.2 = @HMul.hMul ℤ ℤ ℤ _ x.2 (-1)
    exact Int.mul_comm _ _
  · intro _
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    change @HMul.hMul ℤ ℤ ℤ _ (-1) (-1) = 1
    rfl
  · intro _
    refine ConcreteCategory.hom_ext _ _ fun _ => ?_
    change @HMul.hMul ℤ ℤ ℤ _ (-1) (-1) = 1
    rfl

theorem TopEnrichedFunctor.indiscrete_bool_map_eq_true :
    (let _ : EnrichedCategory TopCat.{0} PUnit.{1} :=
       { Hom _ _ := @TopCat.of Bool ⊤
         id _ := @TopCat.ofHom PUnit Bool _ ⊤ (@ContinuousMap.const PUnit Bool _ ⊤ true)
         comp _ _ _ := @TopCat.ofHom (Bool × Bool) Bool (@instTopologicalSpaceProd _ _ ⊤ ⊤) ⊤
           (@ContinuousMap.mk (Bool × Bool) Bool (@instTopologicalSpaceProd _ _ ⊤ ⊤) ⊤
             (fun p => p.1 && p.2) continuous_top)
         id_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.true_and _
         comp_id _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.and_true _
         assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Bool.and_assoc x.1
           (@_root_.Prod.fst Bool Bool x.2) (@_root_.Prod.snd Bool Bool x.2) }
     let _ : EnrichedCategory TopCat.{0} PUnit.{2} :=
       { Hom _ _ := TopCat.of Bool
         id _ := TopCat.ofHom (ContinuousMap.const PUnit true)
         comp _ _ _ := TopCat.ofHom (X := Bool × Bool) (Y := Bool)
           ⟨fun p => p.1 && p.2, continuous_of_discreteTopology⟩
         id_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.true_and _
         comp_id _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.and_true _
         assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Bool.and_assoc x.1
           (@_root_.Prod.fst Bool Bool x.2) (@_root_.Prod.snd Bool Bool x.2) }
     ∀ F : TopEnrichedFunctor PUnit.{1} PUnit.{2}, ∀ b : Bool,
       @Eq Bool (F.map PUnit.unit PUnit.unit b) true) := by
  intro _ _ F b
  have hid := ConcreteCategory.congr_hom (F.map_id PUnit.unit) PUnit.unit
  change @Eq Bool (F.map PUnit.unit PUnit.unit true) true at hid
  have hS := (F.map PUnit.unit PUnit.unit).hom.continuous.isOpen_preimage
    {F.map PUnit.unit PUnit.unit b} (isOpen_discrete (α := Bool) _)
  rcases (TopologicalSpace.isOpen_top_iff _).1 hS with h | h
  · have hb : b ∈ (F.map PUnit.unit PUnit.unit) ⁻¹' {F.map PUnit.unit PUnit.unit b} := rfl
    rw [h] at hb
    exact absurd hb (Set.notMem_empty _)
  · have ht : true ∈ (F.map PUnit.unit PUnit.unit) ⁻¹' {F.map PUnit.unit PUnit.unit b} :=
      h ▸ Set.mem_univ _
    exact (Set.mem_singleton_iff.1 ht).symm.trans hid

theorem TopEnrichedFunctor.discrete_bool_exists_map_false :
    (let _ : EnrichedCategory TopCat.{0} PUnit.{1} :=
       { Hom _ _ := @TopCat.of Bool ⊤
         id _ := @TopCat.ofHom PUnit Bool _ ⊤ (@ContinuousMap.const PUnit Bool _ ⊤ true)
         comp _ _ _ := @TopCat.ofHom (Bool × Bool) Bool (@instTopologicalSpaceProd _ _ ⊤ ⊤) ⊤
           (@ContinuousMap.mk (Bool × Bool) Bool (@instTopologicalSpaceProd _ _ ⊤ ⊤) ⊤
             (fun p => p.1 && p.2) continuous_top)
         id_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.true_and _
         comp_id _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.and_true _
         assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Bool.and_assoc x.1
           (@_root_.Prod.fst Bool Bool x.2) (@_root_.Prod.snd Bool Bool x.2) }
     let _ : EnrichedCategory TopCat.{0} PUnit.{2} :=
       { Hom _ _ := TopCat.of Bool
         id _ := TopCat.ofHom (ContinuousMap.const PUnit true)
         comp _ _ _ := TopCat.ofHom (X := Bool × Bool) (Y := Bool)
           ⟨fun p => p.1 && p.2, continuous_of_discreteTopology⟩
         id_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.true_and _
         comp_id _ _ := ConcreteCategory.hom_ext _ _ fun _ => Bool.and_true _
         assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun x => Bool.and_assoc x.1
           (@_root_.Prod.fst Bool Bool x.2) (@_root_.Prod.snd Bool Bool x.2) }
     ∃ F : TopEnrichedFunctor PUnit.{2} PUnit.{1},
       @Eq Bool (F.map PUnit.unit PUnit.unit false) false) := by
  intro _ _
  refine ⟨{ obj _ := PUnit.unit
            map _ _ := @TopCat.ofHom Bool Bool _ ⊤
              (@ContinuousMap.mk Bool Bool _ ⊤ id continuous_top)
            map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
            map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl }, rfl⟩

theorem VNatTrans.types_app_swap :
    (letI := enrichedCategoryTypeOfCategory (Type);
      (∃ α : VNatTrans (EnrichedFunctor.id (Type) (Type)) (EnrichedFunctor.id (Type) (Type)),
        α.app (Fin 3) = homOfElement (𝟙 (Fin 3))) ∧
      ¬ ∃ α : VNatTrans (EnrichedFunctor.id (Type) (Type)) (EnrichedFunctor.id (Type) (Type)),
        α.app (Fin 3) = homOfElement (TypeCat.ofHom ⇑(Equiv.swap (0 : Fin 3) 1))) := by
  let := enrichedCategoryTypeOfCategory (Type)
  refine ⟨⟨{ app X := homOfElement (𝟙 X)
             naturality _ _ := ?_ }, rfl⟩, ?_⟩
  · ext ⟨⟨⟩, f⟩
    exact (Category.comp_id (obj := Type) f).trans (Category.id_comp (obj := Type) f).symm
  · rintro ⟨α, hα⟩
    have h := ConcreteCategory.congr_hom (α.naturality (Fin 3) (Fin 3))
      (⟨⟨⟩, TypeCat.ofHom ⇑(Equiv.swap (1 : Fin 3) 2)⟩ : PUnit × (Fin 3 ⟶ Fin 3))
    rw [hα] at h
    have h' : (TypeCat.ofHom ⇑(Equiv.swap (1 : Fin 3) 2) ≫
        TypeCat.ofHom ⇑(Equiv.swap (0 : Fin 3) 1) : Fin 3 ⟶ Fin 3) =
          TypeCat.ofHom ⇑(Equiv.swap (0 : Fin 3) 1) ≫
          TypeCat.ofHom ⇑(Equiv.swap (1 : Fin 3) 2) := h
    exact absurd (congrArg (fun p : Fin 3 ⟶ Fin 3 => p 0) h') (by decide)

theorem TwoFunctor.eq_of_obj_eq_punit :
    (let _ : EnrichedCategory Cat.{0, 0} PUnit.{1} :=
      { Hom _ _ := 𝟙_ Cat.{0, 0}
        id _ := 𝟙 _
        comp _ _ _ := (λ_ _).hom
        id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
        comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
        assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _ };
      let _ := MonoidalClosed.enrichedCategorySelf Cat.{0, 0};
      ∀ F G : TwoFunctor PUnit.{1} Cat.{0, 0}, F.obj PUnit.unit = G.obj PUnit.unit → F = G) := by
  intro _ _ F G h
  have key : ∀ (a b : Cat.{0, 0}) (e : a = b)
      (p : EnrichedCategory.Hom (V := Cat.{0, 0}) a a = EnrichedCategory.Hom (V := Cat.{0, 0}) b b),
      eId Cat.{0, 0} a ≫ eqToHom p = eId Cat.{0, 0} b := by
    rintro a _ rfl p
    rw [eqToHom_refl, Category.comp_id]
  refine EnrichedFunctor.ext (h_obj := fun _ => h) (h_map := fun _ _ => ?_)
  rw [← Category.id_comp (F.map _ _), ← Category.id_comp (G.map _ _)]
  exact (congrArg (· ≫ eqToHom _) (F.map_id PUnit.unit)).trans
    ((key _ _ h _).trans (G.map_id PUnit.unit).symm)

end CategoryTheory

theorem CategoryTheory.EnrichedFunctor.not_exists_map_eq_zero :
    (letI : EnrichedCategory (Type) (SingleObj ℕ) := enrichedCategoryTypeOfCategory (SingleObj ℕ);
    ¬ ∃ F : EnrichedFunctor (Type) (SingleObj ℕ) (SingleObj ℕ),
      ∀ f : ℕ, F.map (SingleObj.star ℕ) (SingleObj.star ℕ) f = (0 : ℕ)) := by
  let _ : EnrichedCategory (Type) (SingleObj ℕ) := enrichedCategoryTypeOfCategory (SingleObj ℕ)
  rintro ⟨F, hF⟩
  have h : F.map (SingleObj.star ℕ) (SingleObj.star ℕ) (1 : ℕ) = (1 : ℕ) :=
    ConcreteCategory.congr_hom (F.map_id (SingleObj.star ℕ)) PUnit.unit
  rw [hF] at h
  exact Nat.zero_ne_one h

theorem CategoryTheory.EnrichedFunctor.not_exists_map_eq_ite :
    (letI : EnrichedCategory (Type) (SingleObj ℕ) := enrichedCategoryTypeOfCategory (SingleObj ℕ);
    ¬ ∃ F : EnrichedFunctor (Type) (SingleObj ℕ) (SingleObj ℕ),
      ∀ f : ℕ, F.map (SingleObj.star ℕ) (SingleObj.star ℕ) f =
        (if f = 1 then 1 else f + 1 : ℕ)) := by
  let _ : EnrichedCategory (Type) (SingleObj ℕ) := enrichedCategoryTypeOfCategory (SingleObj ℕ)
  rintro ⟨F, hF⟩
  have h : @Eq ℕ (F.map (SingleObj.star ℕ) (SingleObj.star ℕ) ((2 : ℕ) * 2))
      (Nat.mul (F.map (SingleObj.star ℕ) (SingleObj.star ℕ) (2 : ℕ))
        (F.map (SingleObj.star ℕ) (SingleObj.star ℕ) (2 : ℕ))) :=
    ConcreteCategory.congr_hom
      (F.map_comp (SingleObj.star ℕ) (SingleObj.star ℕ) (SingleObj.star ℕ))
      (((2 : ℕ), (2 : ℕ)) : ℕ × ℕ)
  rw [hF, hF] at h
  exact absurd h (by decide)

theorem CategoryTheory.EnrichedCategory.cat_eComp_eId_obj {C : Type u₁}
    [EnrichedCategory Cat.{v, w} C] {X Y : C} (f : ↑(X ⟶[Cat.{v, w}] Y)) :
    (eComp Cat.{v, w} X X Y).toFunctor.obj
        (((eId Cat.{v, w} X).toFunctor.obj ⟨⟨⟨⟩⟩⟩, f) :
          ↑(X ⟶[Cat.{v, w}] X) × ↑(X ⟶[Cat.{v, w}] Y)) =
      f ∧
    (eComp Cat.{v, w} X Y Y).toFunctor.obj
        ((f, (eId Cat.{v, w} Y).toFunctor.obj ⟨⟨⟨⟩⟩⟩) :
          ↑(X ⟶[Cat.{v, w}] Y) × ↑(Y ⟶[Cat.{v, w}] Y)) =
      f :=
  ⟨congrArg (fun G => G.toFunctor.obj f) (e_id_comp Cat.{v, w} X Y),
    congrArg (fun G => G.toFunctor.obj f) (e_comp_id Cat.{v, w} X Y)⟩

theorem CategoryTheory.EnrichedCategory.not_exists_cat_eComp_eq_add_add_one :
    ¬ ∃ _ : EnrichedCategory Cat.{0, 0} Unit, ∃ e : ↑((() : Unit) ⟶[Cat.{0, 0}] ()) ≃ ℕ,
      ∀ m n : ℕ, e ((eComp Cat.{0, 0} () () ()).toFunctor.obj
        ((e.symm m, e.symm n) :
          ↑((() : Unit) ⟶[Cat.{0, 0}] ()) × ↑((() : Unit) ⟶[Cat.{0, 0}] ()))) =
        m + n + 1 := by
  rintro ⟨_, e, he⟩
  have h1 := (CategoryTheory.EnrichedCategory.cat_eComp_eId_obj (e.symm 0)).1
  have h2 := he (e ((eId Cat.{0, 0} ()).toFunctor.obj ⟨⟨⟨⟩⟩⟩)) 0
  rw [Equiv.symm_apply_apply, h1, Equiv.apply_symm_apply] at h2
  omega

namespace CategoryTheory

namespace TwoFunctorSanity

open MonoidalCategory

/-- Addition as a functor on the product of the poset category `ℕ` with itself. -/
def addFunctor : @Functor (ℕ × ℕ) (CategoryTheory.prod' ℕ ℕ) ℕ _ :=
  letI := CategoryTheory.prod' ℕ ℕ
  { obj := fun p => p.1 + p.2
    map := fun {p q} f => homOfLE (add_le_add (leOfHom f.1) (leOfHom f.2)) }

/-- The one object of the 2-category of the monoidal poset `(ℕ, +, ≤)`. -/
def NatPoset : Type := Unit

/-- The one-object 2-category of the monoidal poset `(ℕ, +, ≤)`: the 1-cells are the natural
numbers, composed by addition, with identity `0`, and there is one 2-cell from `m` to `n` when
`m ≤ n` and none otherwise. -/
instance : EnrichedCategory Cat.{0, 0} NatPoset where
  Hom _ _ := Cat.of ℕ
  id _ := ((Functor.const (𝟙_ Cat.{0, 0})).obj (0 : ℕ)).toCatHom
  comp _ _ _ := addFunctor.toCatHom
  id_comp _ _ := Cat.Hom.ext (Functor.ext (fun n => Nat.zero_add n)
    fun _ _ _ => Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _)
  comp_id _ _ := Cat.Hom.ext (Functor.ext (fun n => Nat.add_zero n)
    fun _ _ _ => Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _)
  assoc _ _ _ _ := Cat.Hom.ext (Functor.ext (fun n => (Nat.add_assoc n.1 n.2.1 n.2.2 :))
    fun _ _ _ => Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _)

/-- The empty 2-category. -/
def EmptyTwoCat : Type := PEmpty

instance : EnrichedCategory Cat.{0, 0} EmptyTwoCat where
  Hom x _ := PEmpty.elim x
  id x := PEmpty.elim x
  comp x _ _ := PEmpty.elim x
  id_comp x _ := PEmpty.elim x
  comp_id x _ := PEmpty.elim x
  assoc x _ _ _ := PEmpty.elim x

/-- The function on 1-cells of a 2-functor from the 2-category of `(ℕ, +, ≤)` to itself. -/
def oneCells (F : TwoFunctor NatPoset NatPoset) (n : ℕ) : ℕ :=
  (F.map () ()).toFunctor.obj n

/-- Multiplication by `k` as an endofunctor of the poset category `ℕ`. -/
def mulFunctor (k : ℕ) : ℕ ⥤ ℕ where
  obj n := k * n
  map f := homOfLE (Nat.mul_le_mul_left k (leOfHom f))

/-- Multiplication by `k` is a 2-functor from the 2-category of `(ℕ, +, ≤)` to itself. -/
theorem exists_oneCells_eq_mul (k : ℕ) :
    ∃ F : TwoFunctor NatPoset NatPoset, ∀ n, oneCells F n = k * n :=
  ⟨{ obj := id
     map := fun _ _ => (mulFunctor k).toCatHom
     map_id := fun _ => Cat.Hom.ext (Functor.ext (fun _ => Nat.mul_zero k)
       fun _ _ _ => Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _)
     map_comp := fun _ _ _ => Cat.Hom.ext (Functor.ext
       (fun n => (Nat.mul_add k n.1 n.2 :))
       fun _ _ _ => Subsingleton.elim (α := (_ : ℕ) ⟶ _) _ _) }, fun _ => rfl⟩

/-- A 2-functor from the 2-category of `(ℕ, +, ≤)` to itself preserves the identity 1-cell. -/
theorem oneCells_zero (F : TwoFunctor NatPoset NatPoset) : oneCells F 0 = 0 :=
  congrArg (fun G => (G.toFunctor.obj ⟨⟨⟨⟩⟩⟩ : ℕ)) (F.map_id ())

/-- A 2-functor from the 2-category of `(ℕ, +, ≤)` to itself preserves the composition of
1-cells. -/
theorem oneCells_add (F : TwoFunctor NatPoset NatPoset) (m n : ℕ) :
    oneCells F (m + n) = oneCells F m + oneCells F n :=
  congrArg (fun G => (G.toFunctor.obj ((m, n) : ℕ × ℕ) : ℕ)) (F.map_comp () () ())

/-- A 2-functor from the 2-category of `(ℕ, +, ≤)` to itself carries 2-cells to 2-cells. -/
theorem oneCells_mono (F : TwoFunctor NatPoset NatPoset) {m n : ℕ} (h : m ≤ n) :
    oneCells F m ≤ oneCells F n :=
  leOfHom (x := oneCells F m) (y := oneCells F n)
    ((F.map () ()).toFunctor.map (X := (m : ℕ)) (Y := n) (homOfLE h : (m : ℕ) ⟶ n))

/-- The 2-functors from the 2-category of `(ℕ, +, ≤)` to itself are the multiplications by a
natural number. -/
theorem oneCells_eq_mul (F : TwoFunctor NatPoset NatPoset) (n : ℕ) :
    oneCells F n = oneCells F 1 * n := by
  induction n with
  | zero => rw [oneCells_zero, Nat.mul_zero]
  | succ n ih => rw [oneCells_add, ih, Nat.mul_succ]

/-- The shift `n ↦ n + 1` of the 1-cells does not extend to a 2-functor: it moves the identity
1-cell. -/
theorem not_exists_oneCells_eq_succ :
    ¬ ∃ F : TwoFunctor NatPoset NatPoset, ∀ n, oneCells F n = n + 1 := by
  rintro ⟨F, hF⟩
  have h := oneCells_zero F
  rw [hF] at h
  exact Nat.succ_ne_zero 0 h

/-- There is a 2-functor from the empty 2-category to the 2-category of `(ℕ, +, ≤)`, and none in
the other direction: a 2-functor has a source and a target. -/
theorem nonempty_of_empty_and_isEmpty_to_empty :
    Nonempty (TwoFunctor EmptyTwoCat NatPoset) ∧ IsEmpty (TwoFunctor NatPoset EmptyTwoCat) :=
  ⟨⟨{ obj := fun x => PEmpty.elim x
      map := fun x _ => PEmpty.elim x
      map_id := fun x => PEmpty.elim x
      map_comp := fun x _ _ => PEmpty.elim x }⟩, ⟨fun F => PEmpty.elim (F.obj ())⟩⟩

end TwoFunctorSanity

end CategoryTheory
