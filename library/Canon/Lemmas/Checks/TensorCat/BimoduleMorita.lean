/-
Algebras are Morita equivalent by bimodules exactly when their module categories are equivalent.
-/
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.DefectTQFT.BimodStructure
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.HomEquivalence
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.ModuleEquivalence
import Canon.Lemmas.TensorCat.FRS.Bridge

/-!
# Morita equivalence by bimodules and by module categories

Two algebras of a monoidal category `C` are Morita equivalent when their categories of right modules
are equivalent as module categories over `C`, or when there are bimodules inverse to each other.  In
a linear monoidal category with coequalisers, which the tensor product preserves, this is the same.

The algebras need not be separable.  Every module is a coequaliser of free ones, so a module functor
that preserves coequalisers is determined by the image of the algebra, a bimodule.

## Main results

* `isColimit_presentation`: a right module as a coequaliser of free modules.
* `nonempty_functor_iso`: a module functor that preserves coequalisers is the tensor product with a
  bimodule.
* `isBimoduleMoritaEquivalent_iff`: the two forms of Morita equivalence agree.
* `isBimoduleMoritaEquivalent_iff_of_isMultitensor`: in particular in a multitensor category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj
  Functor.LaxLeftLinear Functor.OplaxLeftLinear
open DefectTQFT DefectTQFT.RightModules DefectTQFT.Walls.ModuleMorita
open TensorCat (RightMod)

namespace Checks.BimoduleMorita

section Presentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {A B : AlgebraBicat C}

/-- The action of a module coequalises the two maps between free modules. -/
theorem presentation_condition (N : RightMod A.toMon.X) :
    N.act ⊵ₗ regular A ≫ actHom N = actHom (N.X ⊙ₗ regular A) ≫ actHom N :=
  actHom_naturality (actHom N)

/-- **Every right module is a coequaliser of free modules.** -/
theorem isColimit_presentation (N : RightMod A.toMon.X) :
    Nonempty (IsColimit (Cofork.ofπ (actHom N) (presentation_condition N))) := by
  have h1 : ((ρ_ N.X).inv ≫ N.X ◁ η[A.toMon.X]) ≫ N.act = 𝟙 N.X := by
    rw [Category.assoc, N.act_one, Iso.inv_hom_id]
  have key (s : Cofork (N.act ⊵ₗ regular A) (actHom (N.X ⊙ₗ regular A))) :
      N.act ≫ (ρ_ N.X).inv ≫ N.X ◁ η[A.toMon.X] ≫ s.π.1 = s.π.1 := by
    have h : N.act ▷ A.toMon.X ≫ s.π.1 =
        ((α_ N.X A.toMon.X A.toMon.X).hom ≫ N.X ◁ μ[A.toMon.X]) ≫ s.π.1 :=
      congrArg Subtype.val s.condition
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h, Category.assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      MonObj.mul_one]
    simp
  refine ⟨Cofork.IsColimit.mk _
    (fun s => ⟨(ρ_ N.X).inv ≫ N.X ◁ η[A.toMon.X] ≫ s.π.1, ?_⟩)
    (fun s => RightMod.hom_ext (key s)) fun s m hm => RightMod.hom_ext ?_⟩
  · exact (key s).trans (congrArg Subtype.val (eq_whiskerRight_actHom s.π))
  · have h : N.act ≫ m.1 = s.π.1 := congrArg Subtype.val hm
    change m.1 = (ρ_ N.X).inv ≫ N.X ◁ η[A.toMon.X] ≫ s.π.1
    rw [← h, ← Category.assoc, ← Category.assoc, h1, Category.id_comp]

end Presentation

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {A B : AlgebraBicat C}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (G : RightMod A.toMon.X ⥤ RightMod B.toMon.X) [G.LeftLinear C]

/-- The projection of `N ⊗ G A` onto the tensor product over `A`, as a map of right modules. -/
noncomputable def projectionHom (N : RightMod A.toMon.X) :
    N.X ⊙ₗ G.obj (regular A) ⟶ tensorObj (ofModuleFunctor G : A ⟶ B) N :=
  ⟨projection (ofModuleFunctor G : A ⟶ B) N,
    (Category.assoc _ _ _).trans (projection_act (ofModuleFunctor G : A ⟶ B) N).symm⟩

/-- The comparison of the tensor product with the functor, on the projection. -/
theorem projectionHom_ewHom (N : RightMod A.toMon.X) :
    projectionHom G N ≫ ewHom G N = ewProj G N :=
  RightMod.hom_ext (projection_ewHom G N)

/-- The projection identifies the images of the two maps between free modules. -/
theorem projectionHom_condition (N : RightMod A.toMon.X) :
    G.map (N.act ⊵ₗ regular A) ≫ δₗ G N.X (regular A) ≫ projectionHom G N =
      G.map (actHom (N.X ⊙ₗ regular A)) ≫ δₗ G N.X (regular A) ≫ projectionHom G N := by
  have h1 : N.act ⊵ₗ G.obj (regular A) ≫ projectionHom G N =
      (αₗ N.X A.toMon.X (G.obj (regular A))).hom ≫ N.X ⊴ₗ ewProj G (regular A) ≫
        projectionHom G N :=
    RightMod.hom_ext ((projection_condition (ofModuleFunctor G : A ⟶ B) N).trans
      (Category.assoc _ _ _))
  have h2 : G.map (actHom (N.X ⊙ₗ regular A)) =
      δₗ G (N.X ⊗ A.toMon.X) (regular A) ≫ ewProj G (N.X ⊙ₗ regular A) := by
    rw [ewProj]
    exact (Functor.LeftLinear.δₗ_comp_μₗ_assoc G (N.X ⊗ A.toMon.X) (regular A) _).symm
  rw [δₗ_naturality_left_assoc, h1, h2, Category.assoc, reassoc_of% (ewProj_δₗ G N.X (regular A))]

/-- Where `G` preserves the presentation of a module by free ones, the value of `G` is the tensor
product over `A`. -/
theorem isIso_ewHom_of_preservesColimit [PreservesColimitsOfShape WalkingParallelPair G]
    (N : RightMod A.toMon.X) : IsIso (ewHom G N) := by
  obtain ⟨hN⟩ := isColimit_presentation N
  have hG := isColimitCoforkMapOfIsColimit G _ hN
  let inv : G.obj N ⟶ tensorObj (ofModuleFunctor G : A ⟶ B) N :=
    Cofork.IsColimit.desc hG (δₗ G N.X (regular A) ≫ projectionHom G N)
      (projectionHom_condition G N)
  have hinv : G.map (actHom N) ≫ inv = δₗ G N.X (regular A) ≫ projectionHom G N :=
    Cofork.IsColimit.π_desc' hG _ _
  refine ⟨inv, RightMod.hom_ext ?_, Cofork.IsColimit.hom_ext hG ?_⟩
  · refine (cancel_epi (projection (ofModuleFunctor G : A ⟶ B) N)).1 ?_
    have h : projectionHom G N ≫ ewHom G N ≫ inv = projectionHom G N := by
      rw [reassoc_of% (projectionHom_ewHom G N), ewProj, Category.assoc, hinv,
        Functor.LeftLinear.μₗ_comp_δₗ_assoc]
    exact (congrArg Subtype.val h).trans (Category.comp_id _).symm
  · change G.map (actHom N) ≫ inv ≫ ewHom G N = G.map (actHom N) ≫ 𝟙 _
    rw [reassoc_of% hinv, projectionHom_ewHom, ewProj, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
      Category.comp_id]

end Functor

section Morita

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory.{v} C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Functor

variable {A B : AlgebraBicat C}

/-- **Eilenberg and Watts.** A linear module functor between categories of right modules which
preserves coequalisers is the tensor product with a bimodule. -/
theorem nonempty_functor_iso (G : RightMod A.toMon.X ⥤ RightMod B.toMon.X) [G.LeftLinear C]
    [G.Additive] [G.Linear k] [PreservesColimitsOfShape WalkingParallelPair G] :
    Nonempty (functor k (ofModuleFunctor G : A ⟶ B) ≅
      ({ functor := G } : LinearModuleCat.Hom (RightModules.category k A)
        (RightModules.category k B))) := by
  let P : A ⟶ B := ofModuleFunctor G
  have hi (N : RightMod A.toMon.X) : IsIso (ewHom G N) := isIso_ewHom_of_preservesColimit G N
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

/-- Maps of bimodules are the module transformations between the functors of tensoring. -/
theorem full_faithful_mapFunctor (A B : AlgebraBicat C) :
    ((rightModules (k := k) (C := C)).mapFunctor A B).Full ∧
      ((rightModules (k := k) (C := C)).mapFunctor A B).Faithful :=
  ⟨⟨fun τ => exists_transformation_eq k τ⟩, ⟨fun h => transformation_injective k h⟩⟩

/-- Algebras are equivalent in the bicategory of algebras and bimodules exactly when their
categories of right modules are equivalent module categories. -/
theorem nonempty_equivalence_iff : Nonempty (Bicategory.Equivalence A B) ↔
    TensorCat.IsModuleEquivalent k C (RightMod A.toMon.X) (RightMod B.toMon.X) := by
  let F := rightModules (k := k) (C := C)
  have h := Walls.nonempty_equivalence_iff_isModuleEquivalent (F.obj A) (F.obj B)
  refine Iff.trans ⟨?_, ?_⟩ h
  · rintro ⟨e⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ((F.mapId A).symm ≪≫ F.map₂Iso e.unit ≪≫ F.mapComp e.hom e.inv)
      ((F.mapComp e.inv e.hom).symm ≪≫ F.map₂Iso e.counit ≪≫ F.mapId B)⟩
  · rintro ⟨e⟩
    -- module functors inverse to each other preserve coequalisers
    let G : RightMod A.toMon.X ⥤ RightMod B.toMon.X := e.hom.functor
    let G' : RightMod B.toMon.X ⥤ RightMod A.toMon.X := e.inv.functor
    let E : RightMod A.toMon.X ≌ RightMod B.toMon.X := CategoryTheory.Equivalence.mk G G'
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }
    have : G.IsEquivalence := E.isEquivalence_functor
    have : G'.IsEquivalence := E.isEquivalence_inverse
    let _ : G.LeftLinear C := e.hom.leftLinear
    let _ : G'.LeftLinear C := e.inv.leftLinear
    have : G.Additive := e.hom.additive
    have : G'.Additive := e.inv.additive
    have : G.Linear k := e.hom.linear
    have : G'.Linear k := e.inv.linear
    let p : A ⟶ B := ofModuleFunctor G
    let q : B ⟶ A := ofModuleFunctor G'
    obtain ⟨i⟩ : Nonempty (F.map p ≅ e.hom) := nonempty_functor_iso k G
    obtain ⟨j⟩ : Nonempty (F.map q ≅ e.inv) := nonempty_functor_iso k G'
    obtain ⟨_, _⟩ := full_faithful_mapFunctor k A A
    obtain ⟨_, _⟩ := full_faithful_mapFunctor k B B
    let u : F.map (𝟙 A) ≅ F.map (p ≫ q) :=
      F.mapId A ≪≫ e.unit ≪≫ Bicategory.whiskerRightIso i.symm _ ≪≫
        Bicategory.whiskerLeftIso _ j.symm ≪≫ (F.mapComp p q).symm
    let v : F.map (q ≫ p) ≅ F.map (𝟙 B) :=
      F.mapComp q p ≪≫ Bicategory.whiskerRightIso j _ ≪≫ Bicategory.whiskerLeftIso _ i ≪≫
        e.counit ≪≫ (F.mapId B).symm
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      ((F.mapFunctor A A).preimageIso u) ((F.mapFunctor B B).preimageIso v)⟩

end Functor

variable {A B : C} [MonObj A] [MonObj B]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Bimodules inverse to each other are an equivalence in the bicategory of algebras. -/
theorem isBimoduleMoritaEquivalent_iff_equivalence :
    TensorCat.IsBimoduleMoritaEquivalent A B ↔
      Nonempty (Bicategory.Equivalence (AlgebraBicat.of A) (AlgebraBicat.of B)) := by
  constructor
  · rintro ⟨M, N, P, Q, ⟨π, hπ⟩, π', hπ'⟩
    obtain ⟨e⟩ := BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver hπ
    obtain ⟨e'⟩ := BimoduleStructure.nonempty_tensorBimod_iso_of_isTensorOver hπ'
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (a := AlgebraBicat.of A)
      (b := AlgebraBicat.of B) (f := P.toBimodObj) (g := Q.toBimodObj) e.symm e'⟩
  · rintro ⟨e⟩
    exact ⟨_, _, BimodStructure.of e.hom, BimodStructure.of e.inv,
      ⟨_, BimodStructure.isTensorOver_self _ _ e.unit.symm⟩,
      ⟨_, BimodStructure.isTensorOver_self _ _ e.counit⟩⟩

/-- **The two forms of Morita equivalence agree**: there are bimodules `M` and `N` with
`M ⊗_B N ≅ A` and `N ⊗_A M ≅ B` exactly when the categories of right modules over `A` and over `B`
are equivalent as module categories. -/
theorem isBimoduleMoritaEquivalent_iff : TensorCat.IsBimoduleMoritaEquivalent A B ↔
    TensorCat.IsModuleEquivalent k C (RightMod A) (RightMod B) :=
  isBimoduleMoritaEquivalent_iff_equivalence.trans
    (nonempty_equivalence_iff k (A := AlgebraBicat.of A) (B := AlgebraBicat.of B))

end Morita

/-- In a multitensor category the two forms of Morita equivalence agree. -/
theorem isBimoduleMoritaEquivalent_iff_of_isMultitensor (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory.{v} C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [TensorCat.IsMultitensor k C] (A B : C) [MonObj A] [MonObj B] :
    TensorCat.IsBimoduleMoritaEquivalent A B ↔
      TensorCat.IsModuleEquivalent k C (RightMod A) (RightMod B) :=
  have := TensorCat.IsMultitensor.hasCoequalizers k C
  have (X : C) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    TensorCat.IsMultitensor.preservesColimits_tensorLeft k X
  have (X : C) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    TensorCat.IsMultitensor.preservesColimits_tensorRight k X
  isBimoduleMoritaEquivalent_iff k

end Checks.BimoduleMorita
