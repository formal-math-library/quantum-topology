/-
Module functors between categories of right modules are tensor products with bimodules.
-/
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Regular

/-!
# Eilenberg–Watts for right modules over a separable algebra

* `DefectTQFT.Walls.ModuleMorita.rightModules_mapFunctor_isEquivalence`: between algebras `A` and
  `B` with `A` separable, `P ↦ - ⊗_A P` is an equivalence from bimodules to linear module
  functors and their module transformations.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
  Functor.LaxLeftLinear Functor.OplaxLeftLinear
open DefectTQFT.RightModules
open TensorCat (RightMod IsSeparableAlgebra)

namespace DefectTQFT.Walls.ModuleMorita

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {A B : AlgebraBicat C}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The left action, as a map out of the tensor product with the regular module. -/
noncomputable def regularDesc (P : A ⟶ B) : (tensorObj P (regular A)).X ⟶ P.X :=
  Bimod.tensorDesc (asBimod (regular A)) P P.actLeft P.left_assoc

/-- The map out of the tensor product with the regular module on the projection. -/
@[reassoc]
theorem projection_regularDesc (P : A ⟶ B) :
    projection P (regular A) ≫ regularDesc P = P.actLeft :=
  Bimod.tensorπ_tensorDesc (asBimod (regular A)) P _ _

/-- The unit, as a map into the tensor product with the regular module. -/
noncomputable def regularUnit (P : A ⟶ B) : P.X ⟶ (tensorObj P (regular A)).X :=
  (λ_ P.X).inv ≫ η[A.toMon.X] ▷ P.X ≫ projection P (regular A)

theorem regularUnit_regularDesc (P : A ⟶ B) : regularUnit P ≫ regularDesc P = 𝟙 P.X := by
  rw [regularUnit, Category.assoc, Category.assoc, projection_regularDesc]
  exact (congrArg ((λ_ P.X).inv ≫ ·) P.one_actLeft).trans (Iso.inv_hom_id _)

theorem regularDesc_regularUnit (P : A ⟶ B) : regularDesc P ≫ regularUnit P = 𝟙 _ := by
  have h : μ[A.toMon.X] ▷ P.X ≫ projection P (regular A) =
      ((α_ _ _ _).hom ≫ A.toMon.X ◁ P.actLeft) ≫ projection P (regular A) :=
    projection_condition P (regular A)
  rw [← cancel_epi (projection P (regular A)), projection_regularDesc_assoc, Category.comp_id,
    regularUnit, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← (Iso.inv_comp_eq (α_ _ _ _)).2 (h.trans (Category.assoc _ _ _)),
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, MonObj.one_mul]
  simp

/-- The morphism `N ⊗ (A ⊗_A P) ⟶ N ⊗_A P` restricts to the projection along the unit. -/
theorem whiskerLeft_regularUnit_ewProj (P : A ⟶ B) (N : RightMod A.toMon.X) :
    N.X ◁ regularUnit P ≫ (ewProj (tensor P) N).1 = projection P N := by
  change N.X ◁ regularUnit P ≫ lineator P N.X (regular A) ≫ (tensorMap P (actHom N)).1 = _
  rw [regularUnit, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, projection_lineator_assoc, projection_map,
    associator_inv_naturality_middle_assoc]
  change N.X ◁ (λ_ P.X).inv ≫ (α_ N.X (𝟙_ C) P.X).inv ≫ (N.X ◁ η[A.toMon.X]) ▷ P.X ≫
    N.act ▷ P.X ≫ projection P N = _
  rw [← comp_whiskerRight_assoc, N.act_one]
  simp

/-- The bimodule of tensoring with a bimodule is that bimodule. -/
noncomputable def ofTensorIso (P : A ⟶ B) : ofModuleFunctor (tensor P) ≅ P :=
  Bimod.isoOfIso
    ⟨regularDesc P, regularUnit P, regularDesc_regularUnit P, regularUnit_regularDesc P⟩
    (by
      have h := whiskerLeft_regularUnit_ewProj P (regular A)
      have h' : A.toMon.X ◁ regularDesc P ≫ A.toMon.X ◁ regularUnit P ≫
          (ewProj (tensor P) (regular A)).1 = (ewProj (tensor P) (regular A)).1 := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, regularDesc_regularUnit,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      change (ewProj (tensor P) (regular A)).1 ≫ regularDesc P =
        A.toMon.X ◁ regularDesc P ≫ P.actLeft
      rw [← h', Category.assoc, Category.assoc, reassoc_of% h, projection_regularDesc])
    (by
      have : Epi (projection P (regular A) ▷ B.toMon.X) :=
        Bimod.epi_tensorπ_whiskerRight (asBimod (regular A)) P _
      refine (cancel_epi (projection P (regular A) ▷ B.toMon.X)).1 ?_
      change projection P (regular A) ▷ B.toMon.X ≫ (tensorObj P (regular A)).act ≫ regularDesc P =
        projection P (regular A) ▷ B.toMon.X ≫ regularDesc P ▷ B.toMon.X ≫ P.actRight
      rw [projection_act_assoc, projection_regularDesc, ← comp_whiskerRight_assoc,
        projection_regularDesc]
      exact P.middle_assoc.symm)

variable (k : Type w) [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
  [MonoidalLinear k C]

/-- The transformation of a map of bimodules on the projection. -/
theorem projection_transformation {P Q : A ⟶ B} (g : P ⟶ Q) (N : RightMod A.toMon.X) :
    projection P N ≫ ((transformation k g).1.app N).1 = N.X ◁ g.hom ≫ projection Q N :=
  Bimod.tensorπ_whiskerLeft_hom (asBimod N) g

/-- A map of bimodules is determined by its transformation. -/
theorem transformation_injective {P Q : A ⟶ B} {g g' : P ⟶ Q}
    (h : transformation k g = transformation k g') : g = g' := by
  have key (g : P ⟶ Q) :
      g.hom = regularUnit P ≫ ((transformation k g).1.app (regular A)).1 ≫ regularDesc Q := by
    let t : (tensorObj P (regular A)).X ⟶ (tensorObj Q (regular A)).X :=
      ((transformation k g).1.app (regular A)).1
    have h : projection P (regular A) ≫ t = A.toMon.X ◁ g.hom ≫ projection Q (regular A) :=
      projection_transformation k g (regular A)
    change g.hom = regularUnit P ≫ t ≫ regularDesc Q
    rw [regularUnit, Category.assoc, Category.assoc, reassoc_of% h]
    rw [projection_regularDesc, ← g.left_act_hom]
    exact ((congrArg ((λ_ P.X).inv ≫ ·) (P.one_actLeft_assoc g.hom)).trans
      (Iso.inv_hom_id_assoc _ _)).symm
  refine Bimod.hom_ext _ _ ?_
  rw [key g, key g', h]

/-- Every module transformation is that of a map of bimodules. -/
theorem exists_transformation_eq {P Q : A ⟶ B} (τ : functor k P ⟶ functor k Q) :
    ∃ g : P ⟶ Q, transformation k g = τ := by
  refine ⟨(ofTensorIso P).inv ≫ ofTransformation (G := tensor P) (G' := tensor Q) τ.1 τ.2 ≫
      (ofTensorIso Q).hom,
    LinearModuleCat.Hom.ext_app fun N => RightMod.hom_ext ?_⟩
  refine (cancel_epi (projection P N)).1 ?_
  refine (projection_transformation k _ N).trans ?_
  let t : (tensorObj P (regular A)).X ⟶ (tensorObj Q (regular A)).X :=
    (τ.1.app (regular A)).1
  let u : (tensorObj P N).X ⟶ (tensorObj Q N).X := (τ.1.app N).1
  have h : N.X ◁ t ≫ (ewProj (tensor Q) N).1 = (ewProj (tensor P) N).1 ≫ u :=
    congrArg Subtype.val (ewProj_app (G := tensor P) (G' := tensor Q) τ.1 τ.2 N)
  have key {W Z W' Z' : C} (e : N.X ⊗ W ⟶ Z) (e' : N.X ⊗ W' ⟶ Z') (v : Z ⟶ Z')
      (a : P.X ⟶ W) (w : W ⟶ W') (b : W' ⟶ Q.X) (b' : Q.X ⟶ W') (hb : b ≫ b' = 𝟙 W')
      (he : N.X ◁ w ≫ e' = e ≫ v) :
      N.X ◁ (a ≫ w ≫ b) ≫ N.X ◁ b' ≫ e' = (N.X ◁ a ≫ e) ≫ v := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc, hb,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp, Category.assoc, he, Category.assoc]
  change N.X ◁ (regularUnit P ≫ t ≫ regularDesc Q) ≫ projection Q N = projection P N ≫ u
  rw [← whiskerLeft_regularUnit_ewProj Q N, ← whiskerLeft_regularUnit_ewProj P N]
  exact key _ _ _ _ _ _ _ (regularDesc_regularUnit Q) h

section EilenbergWatts

variable {k} (G : RightMod A.toMon.X ⥤ RightMod B.toMon.X) [G.LeftLinear C]

/-- The comparison `N ⊗_A G A ⟶ G N`. -/
noncomputable def ewHom (N : RightMod A.toMon.X) :
    tensorObj (ofModuleFunctor G : A ⟶ B) N ⟶ G.obj N :=
  ⟨Bimod.tensorDesc (asBimod N) (ofModuleFunctor G) (ewProj G N).1
      ((ewProj_balanced G N).trans (Category.assoc _ _ _)), by
    let P : A ⟶ B := ofModuleFunctor G
    have : Epi (projection P N ▷ B.toMon.X) :=
      Bimod.epi_tensorπ_whiskerRight (asBimod N) P _
    have hdesc : projection P N ≫ Bimod.tensorDesc (asBimod N) P (ewProj G N).1
        ((ewProj_balanced G N).trans (Category.assoc _ _ _)) = (ewProj G N).1 :=
      Bimod.tensorπ_tensorDesc _ _ _ _
    refine (cancel_epi (projection P N ▷ B.toMon.X)).1 ?_
    rw [← comp_whiskerRight_assoc, hdesc]
    refine (projection_act_assoc P N _).trans ?_
    rw [hdesc]
    exact ((Category.assoc _ _ _).symm.trans (ewProj G N).2)⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The comparison on the projection. -/
theorem projection_ewHom (N : RightMod A.toMon.X) :
    projection (ofModuleFunctor G : A ⟶ B) N ≫ (ewHom G N).1 = (ewProj G N).1 :=
  Bimod.tensorπ_tensorDesc (asBimod N) (ofModuleFunctor G) (ewProj G N).1
    ((ewProj_balanced G N).trans (Category.assoc _ _ _))

variable {G}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The comparison is an isomorphism when the action of the module has a section. -/
theorem isIso_ewHom {N : RightMod A.toMon.X} (σ : N ⟶ N.X ⊙ₗ regular A)
    (hσ : σ ≫ actHom N = 𝟙 N) : IsIso (ewHom G N) := by
  let P : A ⟶ B := ofModuleFunctor G
  have hN : G.map σ ≫ δₗ G N.X (regular A) ≫ ewProj G N = 𝟙 (G.obj N) := by
    rw [ewProj, Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← G.map_comp, hσ, G.map_id]
  have h1 : σ.1 ▷ P.X ≫ (α_ N.X A.toMon.X P.X).hom ≫
      N.X ◁ (ewProj G (regular A)).1 =
        (ewProj G N).1 ≫ (G.map σ).1 ≫ (δₗ G N.X (regular A)).1 := by
    have h : σ.1 ⊵ₗ G.obj (regular A) ≫
        (αₗ N.X A.toMon.X (G.obj (regular A))).hom ≫ N.X ⊴ₗ ewProj G (regular A) =
          ewProj G N ≫ G.map σ ≫ δₗ G N.X (regular A) := by
      rw [← reassoc_of% (ewProj_naturality G σ)]
      exact congrArg (σ.1 ⊵ₗ G.obj (regular A) ≫ ·) (ewProj_δₗ G N.X (regular A)).symm
    exact congrArg Subtype.val h
  let inv : (G.obj N).X ⟶ (tensorObj P N).X :=
    (G.map σ).1 ≫ (δₗ G N.X (regular A)).1 ≫ projection P N
  have hinv : (ewHom G N).1 ≫ inv = 𝟙 _ ∧ inv ≫ (ewHom G N).1 = 𝟙 _ := by
    refine ⟨(cancel_epi (projection P N)).1 ?_, ?_⟩
    · have hc : (α_ N.X A.toMon.X P.X).hom ≫ N.X ◁ P.actLeft ≫ projection P N =
          N.act ▷ P.X ≫ projection P N :=
        ((projection_condition P N).trans (Category.assoc _ _ _)).symm
      have hs : σ.1 ≫ N.act = 𝟙 N.X := congrArg Subtype.val hσ
      have key {W Z Y : C} (p : N.X ⊗ P.X ⟶ W) (e : W ⟶ Z) (q : N.X ⊗ P.X ⟶ Z)
          (b : Z ⟶ Y) (d : Y ⟶ N.X ⊗ P.X) (r : N.X ⊗ P.X ⟶ N.X ⊗ P.X) (hq : p ≫ e = q)
          (hr : r = q ≫ b ≫ d) (hp : r ≫ p = p) : p ≫ e ≫ b ≫ d ≫ p = p ≫ 𝟙 W := by
        rw [reassoc_of% hq, Category.comp_id]
        rw [hr, Category.assoc, Category.assoc] at hp
        exact hp
      exact key _ _ _ (G.map σ).1 (δₗ G N.X (regular A)).1
        (σ.1 ▷ P.X ≫ (α_ N.X A.toMon.X P.X).hom ≫ N.X ◁ P.actLeft) (projection_ewHom G N) h1
        (by rw [Category.assoc, Category.assoc, hc, ← comp_whiskerRight_assoc, hs,
          id_whiskerRight, Category.id_comp])
    · have key {W Z Y : C} (p : Y ⟶ W) (e : W ⟶ Z) (q : Y ⟶ Z)
          {X : C} (b : Z ⟶ X) (d : X ⟶ Y)
          (hq : p ≫ e = q) (hp : b ≫ d ≫ q = 𝟙 Z) : (b ≫ d ≫ p) ≫ e = 𝟙 Z := by
        rw [Category.assoc, Category.assoc, hq, hp]
      exact key _ _ _ (G.map σ).1 (δₗ G N.X (regular A)).1 (projection_ewHom G N)
        (congrArg Subtype.val hN)
  have : IsIso ((RightMod.forget B.toMon.X).map (ewHom G N)) := ⟨inv, hinv.1, hinv.2⟩
  refine ⟨⟨inv, ?_⟩, RightMod.hom_ext hinv.1, RightMod.hom_ext hinv.2⟩
  have : IsIso (ewHom G N).1 := this
  rw [← cancel_epi ((ewHom G N).1 ▷ B.toMon.X), ← Category.assoc, ← (ewHom G N).2,
    Category.assoc, hinv.1, ← comp_whiskerRight_assoc, hinv.1, id_whiskerRight]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A linear module functor out of modules over a separable algebra is tensoring with its
bimodule. -/
theorem nonempty_functor_iso (hA : IsSeparableAlgebra A.toMon.X)
    (G : RightMod A.toMon.X ⥤ RightMod B.toMon.X) [G.LeftLinear C] [G.Additive] [G.Linear k] :
    Nonempty (functor k (ofModuleFunctor G : A ⟶ B) ≅
      ({ functor := G } : LinearModuleCat.Hom (RightModules.category k A)
        (RightModules.category k B))) := by
  let P : A ⟶ B := ofModuleFunctor G
  have hi (N : RightMod A.toMon.X) : IsIso (ewHom G N) := by
    obtain ⟨σ, hσ⟩ := exists_section_actHom hA N
    exact isIso_ewHom σ hσ
  refine ⟨LinearModuleCat.Hom.isoMk
    (NatIso.ofComponents (fun N => @asIso _ _ _ _ (ewHom G N) (hi N))
      fun {N N'} f => RightMod.hom_ext ?_) fun c N => RightMod.hom_ext ?_⟩
  · refine (cancel_epi (projection P N)).1 ?_
    change projection P N ≫ (tensorMap P f).1 ≫ (ewHom G N').1 =
      projection P N ≫ (ewHom G N).1 ≫ (G.map f).1
    rw [projection_map_assoc, projection_ewHom, reassoc_of% (projection_ewHom G N)]
    exact congrArg Subtype.val (ewProj_naturality G f)
  · refine (cancel_epi (projection P (c ⊙ₗ N))).1 ?_
    change projection P (c ⊙ₗ N) ≫ lineatorInv P c N ≫ c ◁ (ewHom G N).1 =
      projection P (c ⊙ₗ N) ≫ (ewHom G (c ⊙ₗ N)).1 ≫ (δₗ G c N).1
    rw [projection_lineatorInv_assoc, ← MonoidalCategory.whiskerLeft_comp, projection_ewHom,
      reassoc_of% (projection_ewHom G (c ⊙ₗ N))]
    exact (congrArg Subtype.val (ewProj_δₗ G c N)).symm

end EilenbergWatts

/-- From a separable algebra, bimodules are linear module functors between the categories of
right modules. -/
theorem rightModules_mapFunctor_isEquivalence (hA : IsSeparableAlgebra A.toMon.X) :
    ((rightModules (k := k) (C := C)).mapFunctor A B).IsEquivalence where
  faithful := ⟨fun h => transformation_injective k h⟩
  full := ⟨fun τ => exists_transformation_eq k τ⟩
  essSurj := ⟨fun G => by
    obtain @⟨G, l, a, li⟩ := G
    exact ⟨@ofModuleFunctor _ _ _ A B G l,
        @nonempty_functor_iso _ _ _ A B _ _ _ _ _ _ _ _ _ hA G l a li⟩⟩

end DefectTQFT.Walls.ModuleMorita
