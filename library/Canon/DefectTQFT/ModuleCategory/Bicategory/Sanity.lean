/-
Tests for the bicategories of module categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.DefectTQFT.ModuleCategory.Bicategory
import Canon.Lemmas.DefectTQFT.DualNumberNotSemisimple
import Canon.Lemmas.DefectTQFT.ForgetfulModuleCategory
import Canon.Lemmas.DefectTQFT.ZeroModuleCategory
import Canon.Lemmas.DefectTQFT.Walls.FrobeniusTrace
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.FurtherTheory.DefectTQFT.SignActionModels
import Canon.Lemmas.FurtherTheory.DefectTQFT.TraceUniqueness
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.RightForm
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.DomainWallTrivial
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.ModuleCategoryNonExact
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.RightModule.LeftAction
import Canon.TensorCat.SymmetricFrobenius.Sanity
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Category.Cat

/-!
# Tests for the bicategories of module categories

* An action in which zero acts as the identity is no linear one.
* Tensoring from the right is a module functor, invertible or not; a constant functor at a nonzero
  object is none.  Module functors preserve direct sums.
* Module functors compose as functors, with composite structure isomorphisms; transformations
  compose and whisker componentwise.
* Module categories form a strict 2-category, and forgetting the action is a strict
  pseudofunctor to categories.
* Right multiplications compose to right multiplication by the product, in the same order.
* Acting on an object is a module functor out of the regular module category, every such module
  functor is one, and the transformations between two are the morphisms between the objects.
* The finite semisimple module categories are those of
  `CategoryTheory.MonoidalCategory.MonoidalLeftAction.IsFiniteSemisimple`; over a semisimple finite
  tensor category they are those of `TensorCat.SemisimpleModuleCat` and, over the monoidal opposite,
  those of `CategoryTheory.SemisimpleModuleCat`.
* A scalar is a module transformation of an identity, the sign of an object is none.
* Vector spaces over themselves are finite semisimple, the modules over the dual
  numbers and the signs over themselves are not.
* A finite semisimple module category is abelian, so its idempotents split; the vector spaces of
  even dimension are none.
* The modules over a Δ-separable symmetric Frobenius algebra are traced by the left trace, those
  over the pairs of rationals with value two at the regular one.
* Two traces on the regular module category are proportional; module functors between traced
  module categories need not respect the traces.
* The modules over the field have a module trace; vector spaces over the signs, forgetting the
  labels, are finite semisimple and have none; a trace vanishes at no nonzero object.
* Acting on an object followed by a module functor is acting on its image, by the structure
  isomorphisms of the functor.  The parity twist of vector spaces over the signs is not isomorphic
  to the identity and its square has trivial structure isomorphisms.
* A trace is invariant under conjugation; two traces differ by a unique automorphism of the
  identity 1-morphism, a scalar for an indecomposable module category, which makes them
  proportional.
* Between any two traced module categories there is the zero module functor.
* Every module functor, and every module transformation, is one of the full sub-bicategories; a
  zero category is an object of both, and rescaling a trace gives an equivalent object.
-/

namespace DefectTQFT.ModuleCategorySanity

universe w v u v' u'

open CategoryTheory Bicategory MonoidalCategory Limits MonoidalLeftAction MonObj
  Functor.OplaxLeftLinear TensorCat ModuleTraceModels DomainWallModels

attribute [local instance] PointCategory.unique PointCategory.preadditive
  PointCategory.rightRigid PointCategory.pivotal ZeroModuleCategory.linear

section General

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M N P : LinearModuleCat.{w, v, u} k C}

/-- A category acting on itself by the tensor product. -/
noncomputable abbrev selfModule (k : Type w) [Field k] (C : Type u') [Category.{v'} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] : LinearModuleCat.{w, v', u'} k C where
  carrier := C

/-- A composite of module functors is the composite functor with the composite structure. -/
theorem comp_values (F : M ⟶ N) (G : N ⟶ P) :
    (F ≫ G).functor = F.functor ⋙ G.functor ∧
      ∀ (c : C) (m : M.carrier), δₗ (F ≫ G).functor c m =
        G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c (F.functor.obj m) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- An identity module functor is the identity functor with identity structure. -/
theorem id_values (M : LinearModuleCat.{w, v, u} k C) :
    (𝟙 M : M ⟶ M).functor = 𝟭 M.carrier ∧
      ∀ (c : C) (m : M.carrier), δₗ (𝟙 M : M ⟶ M).functor c m = 𝟙 _ :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Transformations are whiskered componentwise. -/
theorem whisker_values {F F' : M ⟶ N} {G G' : N ⟶ P} (τ : F ⟶ F') (σ : G ⟶ G') (m : M.carrier) :
    (Bicategory.whiskerLeft F σ).1.app m = σ.1.app (F.functor.obj m) ∧
      (Bicategory.whiskerRight τ G).1.app m = G.functor.map (τ.1.app m) :=
  ⟨rfl, rfl⟩

/-- A scalar is a module transformation of an identity. -/
theorem exists_scalar_transformation (r : k) (M : LinearModuleCat.{w, v, u} k C) :
    ∃ τ : (𝟙 M : M ⟶ M) ⟶ 𝟙 M, ∀ m, τ.1.app m = r • 𝟙 m :=
  ⟨⟨{ app := fun m => r • 𝟙 m
      naturality := fun m m' f => by
        change f ≫ (r • 𝟙 m') = (r • 𝟙 m) ≫ f
        simp },
    fun c m => by
      change 𝟙 (c ⊙ₗ m) ≫ c ⊴ₗ (r • 𝟙 m) = (r • 𝟙 (c ⊙ₗ m)) ≫ 𝟙 _
      rw [ActionLinear.actionHomRight_smul, actionHomRight_id, Category.id_comp,
        Category.comp_id]⟩, fun _ => rfl⟩

/-- All module functors between finite semisimple module categories are 1-morphisms, none
twice. -/
theorem semisimple_all_functors (M N : ModuleCategoryBicat.{w, v, u} k C) :
    Function.Bijective fun F : M ⟶ N => (InducedBicategory.forget
      (F := (SemisimpleModuleCategory.toLinearModuleCat :
        SemisimpleModuleCategory.{w, v, u} k C →
          LinearModuleCat.{w, v, u} k C))).toPseudofunctor.map F :=
  ⟨fun _ _ h => InducedBicategory.hom_ext h, fun F => ⟨InducedBicategory.mkHom F, rfl⟩⟩

/-- All module functors between traced module categories are 1-morphisms, none twice: nothing is
asked of their relation to the traces. -/
theorem traced_all_functors [RightRigidCategory C] [PivotalCategoryB C]
    (M N : TracedModuleCategoryBicat.{w, v, u} k C) :
    Function.Bijective fun F : M ⟶ N => (InducedBicategory.forget
      (F := (fun M : TracedModuleCategory.{w, v, u} k C =>
        M.toLinearModuleCat))).toPseudofunctor.map F :=
  ⟨fun _ _ h => InducedBicategory.hom_ext h, fun F => ⟨InducedBicategory.mkHom F, rfl⟩⟩

/-- All module transformations between the module functors of finite semisimple module categories
are 2-morphisms, none twice. -/
theorem semisimple_all_transformations {M N : ModuleCategoryBicat.{w, v, u} k C} (F G : M ⟶ N) :
    Function.Bijective fun (α : F ⟶ G) => (InducedBicategory.forget
      (F := (SemisimpleModuleCategory.toLinearModuleCat :
        SemisimpleModuleCategory.{w, v, u} k C →
          LinearModuleCat.{w, v, u} k C))).toPseudofunctor.map₂ α :=
  ⟨fun _ _ h => InducedBicategory.hom₂_ext h, fun τ => ⟨⟨τ⟩, rfl⟩⟩

/-- All module transformations between the module functors of traced module categories are
2-morphisms, none twice. -/
theorem traced_all_transformations [RightRigidCategory C] [PivotalCategoryB C]
    {M N : TracedModuleCategoryBicat.{w, v, u} k C} (F G : M ⟶ N) :
    Function.Bijective fun (α : F ⟶ G) => (InducedBicategory.forget
      (F := (fun M : TracedModuleCategory.{w, v, u} k C =>
        M.toLinearModuleCat))).toPseudofunctor.map₂ α :=
  ⟨fun _ _ h => InducedBicategory.hom₂_ext h, fun τ => ⟨⟨τ⟩, rfl⟩⟩

/-- Any two parallel module functors between traced module categories have a transformation
between them, namely zero: the 2-morphisms need not be invertible. -/
theorem exists_transformation [RightRigidCategory C] [PivotalCategoryB C]
    {T S : TracedModuleCategoryBicat.{w, v, u} k C} (F G : T ⟶ S) : Nonempty (F ⟶ G) :=
  ⟨⟨⟨{ app := fun _ => 0
       naturality := fun _ _ _ => by simp },
    fun c m => by
      have h : c ⊴ₗ (0 : F.hom.functor.obj m ⟶ G.hom.functor.obj m) = 0 := by
        simpa using ActionLinear.actionHomRight_smul (k := k) 0 c
          (0 : F.hom.functor.obj m ⟶ G.hom.functor.obj m)
      simp [h]⟩⟩⟩

/-- The trace of a traced module category vanishes at no nonzero object. -/
theorem exists_tr_ne_zero [RightRigidCategory C] [PivotalCategoryB C]
    (T : TracedModuleCategory.{w, v, u} k C) {m : T.toLinearModuleCat.carrier} (hm : ¬ IsZero m) :
    ∃ f : m ⟶ m, T.moduleTrace.tr m f ≠ 0 := by
  by_contra h
  push Not at h
  exact hm ((IsZero.iff_id_eq_zero m).2 (T.moduleTrace.nondegenerate _ fun g => h _))

/-- An action of an endomorphism `0` as the identity of a nonzero object is not linear. -/
theorem not_zero_acts_as_id :
    ¬ ∃ (M : LinearModuleCat.{w, v, u} k C) (m : M.carrier),
      ¬ IsZero m ∧ (0 : 𝟙_ C ⟶ 𝟙_ C) ⊵ₗ m = 𝟙 _ := by
  rintro ⟨M, m, hm, h⟩
  have h0 := ActionLinear.smul_actionHomLeft (k := k) (M := M.carrier) (0 : k)
    (0 : 𝟙_ C ⟶ 𝟙_ C) m
  simp only [zero_smul] at h0
  exact hm (((IsZero.iff_id_eq_zero _).2 (h.symm.trans h0)).of_iso (actionUnitIso m).symm)

/-- A scalar of the unit object of `C` acts on every object as that scalar, and scalar multiples
of morphisms act as the multiples. -/
theorem scalar_acts (M : LinearModuleCat.{w, v, u} k C) (r : k) (c : C) (m : M.carrier)
    (f : m ⟶ m) :
    (r • 𝟙 (𝟙_ C)) ⊵ₗ m = r • 𝟙 (𝟙_ C ⊙ₗ m) ∧ c ⊴ₗ (r • f) = r • c ⊴ₗ f :=
  ⟨by rw [ActionLinear.smul_actionHomLeft, id_actionHomLeft],
    ActionLinear.actionHomRight_smul r c f⟩

/-- Tensoring from the right with any object is a module functor. -/
theorem exists_tensorRight [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) :
    ∃ F : selfModule k C ⟶ selfModule k C, F.functor = tensorRight X :=
  letI : (tensorRight X).LeftLinear C := tensorRightLeftLinear X
  ⟨{ functor := tensorRight X }, rfl⟩

/-- Right multiplications compose to right multiplication by the product, in the same order. -/
theorem comp_tensorRight [MonoidalPreadditive C] [MonoidalLinear k C] {X Y : C}
    (F G : selfModule k C ⟶ selfModule k C) (hF : F.functor = tensorRight X)
    (hG : G.functor = tensorRight Y) :
    Nonempty ((F ≫ G).functor.obj (𝟙_ C) ≅ X ⊗ Y) :=
  ⟨eqToIso (show G.functor.obj (F.functor.obj (𝟙_ C)) = ((𝟙_ C ⊗ X) ⊗ Y : C) by rw [hF, hG]; rfl)
    ≪≫ whiskerRightIso (λ_ X) Y⟩

/-- A module functor is not constant at a nonzero object. -/
theorem not_constant [HasZeroObject C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : ¬ IsZero (𝟙_ C)) :
    ¬ ∃ F : selfModule k C ⟶ selfModule k C, ∀ m, Nonempty (F.functor.obj m ≅ 𝟙_ C) := by
  rintro ⟨F, hF⟩
  obtain ⟨z, hz⟩ := (inferInstance : HasZeroObject C)
  have : F.functor.PreservesZeroMorphisms :=
    @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ F.functor F.additive
  exact h ((F.functor.map_isZero (X := (z : (selfModule k C).carrier)) hz).of_iso (hF z).some.symm)

/-- A module functor preserves direct sums. -/
theorem obj_biprod (F : M ⟶ N) (m n : M.carrier) [HasBinaryBiproduct m n]
    [HasBinaryBiproduct (F.functor.obj m) (F.functor.obj n)] :
    Nonempty (F.functor.obj (m ⊞ n) ≅ F.functor.obj m ⊞ F.functor.obj n) :=
  have : F.functor.Additive := F.additive
  have := preservesBinaryBiproduct_of_preservesBiproduct F.functor m n
  ⟨F.functor.mapBiprod m n⟩

/-- A zero category is a finite semisimple module category. -/
theorem nonempty_semisimple : Nonempty (ModuleCategoryBicat.{w, 0, 0} k C) :=
  let _ := ZeroModuleCategory.trivialAction C (Discrete PUnit.{1})
  have : ActionLinear k C (Discrete PUnit.{1}) := ZeroModuleCategory.actionLinear k C
  ⟨({ toLinearModuleCat := { carrier := Discrete PUnit.{1} }
      isFiniteAbelian := ZeroModuleCategory.isFiniteAbelian k
      isSemisimple := ZeroModuleCategory.isSemisimple } : SemisimpleModuleCategory k C)⟩

/-- A zero category is a traced module category. -/
theorem nonempty_traced [RightRigidCategory C] [PivotalCategoryB C] :
    Nonempty (TracedModuleCategoryBicat.{w, 0, 0} k C) :=
  let _ := ZeroModuleCategory.trivialAction C (Discrete PUnit.{1})
  have : ActionLinear k C (Discrete PUnit.{1}) := ZeroModuleCategory.actionLinear k C
  ⟨({ toLinearModuleCat := { carrier := Discrete PUnit.{1} }
      isFiniteAbelian := ZeroModuleCategory.isFiniteAbelian k
      isSemisimple := ZeroModuleCategory.isSemisimple
      moduleTrace :=
        { tr := fun _ => 0
          tr_comm := fun _ _ => rfl
          nondegenerate := fun {m _} f _ => (PointCategory.isZero m).eq_of_src f 0
          tr_action := fun _ _ _ => rfl } } : TracedModuleCategory k C)⟩

/-- A multiple of a trace by a nonzero scalar is a trace. -/
theorem exists_scaled_trace [RightRigidCategory C] [PivotalCategoryB C]
    (T : TracedModuleCategory.{w, v, u} k C) {r : k} (hr : r ≠ 0) :
    ∃ τ : ModuleTrace k C T.toLinearModuleCat.carrier,
      ∀ m f, τ.tr m f = r * T.moduleTrace.tr m f :=
  ⟨{ tr := fun m => r • T.moduleTrace.tr m
     tr_comm := fun f g => congrArg (r • ·) (T.moduleTrace.tr_comm f g)
     nondegenerate := fun f hf => T.moduleTrace.nondegenerate f fun g =>
       (mul_eq_zero.1 (hf g)).resolve_left hr
     tr_action := fun X m f => congrArg (r • ·) (T.moduleTrace.tr_action X m f) },
    fun _ _ => rfl⟩

/-- The same module category with another trace is an equivalent object. -/
theorem traces_equivalent [RightRigidCategory C] [PivotalCategoryB C]
    (T : TracedModuleCategory.{w, v, u} k C) (τ : ModuleTrace k C T.toLinearModuleCat.carrier) :
    Nonempty (Bicategory.Equivalence (B := TracedModuleCategoryBicat.{w, v, u} k C) T
      { T with moduleTrace := τ }) :=
  let B := TracedModuleCategoryBicat.{w, v, u} k C
  let i : @Quiver.Hom B _ T { T with moduleTrace := τ } :=
    InducedBicategory.mkHom (𝟙 T.toLinearModuleCat)
  let j : @Quiver.Hom B _ { T with moduleTrace := τ } T :=
    InducedBicategory.mkHom (𝟙 T.toLinearModuleCat)
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := i) (g := j)
    (InducedBicategory.isoMk (Bicategory.rightUnitor _).symm)
    (InducedBicategory.isoMk (Bicategory.rightUnitor _))⟩

/-- Unit laws and associativity of module functors have identity components. -/
theorem unitor_values {Q : LinearModuleCat.{w, v, u} k C} (F : M ⟶ N) (G : N ⟶ P) (H : P ⟶ Q)
    (m : M.carrier) :
    (Bicategory.leftUnitor F).hom.1.app m = 𝟙 (F.functor.obj m) ∧
      (Bicategory.rightUnitor F).hom.1.app m = 𝟙 (F.functor.obj m) ∧
      (Bicategory.associator F G H).hom.1.app m = 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj m))) :=
  ⟨rfl, rfl, rfl⟩

/-- A trace is invariant under conjugation by an isomorphism. -/
theorem tr_conj [RightRigidCategory C] [PivotalCategoryB C]
    (T : TracedModuleCategory.{w, v, u} k C) {m n : T.toLinearModuleCat.carrier} (e : m ≅ n)
    (f : m ⟶ m) : T.moduleTrace.tr n (e.inv ≫ f ≫ e.hom) = T.moduleTrace.tr m f := by
  rw [T.moduleTrace.tr_comm, Category.assoc, e.hom_inv_id, Category.comp_id]

open Functor.LaxLeftLinear in
/-- Between two traced module categories there is a 1-morphism sending every object to zero. -/
theorem exists_zero_functor [RightRigidCategory C] [PivotalCategoryB C]
    (T S : TracedModuleCategoryBicat.{w, v, u} k C) :
    ∃ F : T ⟶ S, ∀ m, IsZero (F.hom.functor.obj m) := by
  obtain ⟨a, -⟩ := S.isFiniteAbelian.abelian
  have : HasZeroObject S.toLinearModuleCat.carrier := @Abelian.hasZeroObject _ _ a
  obtain ⟨z, hz⟩ := this
  have hcz : ∀ c : C, IsZero (c ⊙ₗ z) := fun c => (IsZero.iff_id_eq_zero _).2 (by
    rw [← actionHomRight_id, (IsZero.iff_id_eq_zero z).1 hz]
    simpa using ActionLinear.actionHomRight_smul (k := k) 0 c (0 : z ⟶ z))
  let F : T.toLinearModuleCat.carrier ⥤ S.toLinearModuleCat.carrier :=
    (Functor.const _).obj z
  let : F.LeftLinear C :=
    { μₗ := fun c _ => (hcz c).to_ z
      δₗ := fun c _ => hz.to_ (c ⊙ₗ z)
      μₗ_naturality_left := fun _ _ => hz.eq_of_tgt _ _
      μₗ_naturality_right := fun _ _ _ _ => hz.eq_of_tgt _ _
      μₗ_associativity := fun _ _ _ => hz.eq_of_tgt _ _
      μₗ_unitality := fun _ => hz.eq_of_tgt _ _
      δₗ_naturality_left := fun _ _ => hz.eq_of_src _ _
      δₗ_naturality_right := fun _ _ _ _ => hz.eq_of_src _ _
      δₗ_associativity := fun _ _ _ => hz.eq_of_src _ _
      δₗ_unitality_inv := fun _ => hz.eq_of_src _ _
      μₗ_comp_δₗ := fun c _ => (hcz c).eq_of_src _ _
      δₗ_comp_μₗ := fun _ _ => hz.eq_of_src _ _ }
  have : F.Additive := ⟨fun {_ _ _ _} => hz.eq_of_src _ _⟩
  have : F.Linear k := ⟨fun {_ _} _ _ => hz.eq_of_src _ _⟩
  exact ⟨InducedBicategory.mkHom { functor := F }, fun _ => hz⟩

/-- Two traces differ by one automorphism of the identity 1-morphism. -/
theorem exists_trace_ratio [RightRigidCategory C] [PivotalCategoryB C]
    (T : TracedModuleCategory.{w, v, u} k C) (τ : ModuleTrace k C T.toLinearModuleCat.carrier) :
    ∃ σ : 𝟙 T.toLinearModuleCat ≅ 𝟙 T.toLinearModuleCat,
      (∀ (m : T.toLinearModuleCat.carrier) (f : m ⟶ m),
        τ.tr m f = T.moduleTrace.tr m ((show m ⟶ m from σ.hom.1.app m) ≫ f)) ∧
      ∀ σ' : 𝟙 T.toLinearModuleCat ≅ 𝟙 T.toLinearModuleCat,
        (∀ (m : T.toLinearModuleCat.carrier) (f : m ⟶ m),
          τ.tr m f = T.moduleTrace.tr m ((show m ⟶ m from σ'.hom.1.app m) ≫ f)) → σ' = σ := by
  have hfin : ∀ m n : T.toLinearModuleCat.carrier, Module.Finite k (m ⟶ n) :=
    T.isFiniteAbelian.finite_hom
  obtain ⟨z, hnat, hact, hz⟩ :=
    FurtherTheory.ModuleTraceUnique.exists_ratio (fun m => hfin m m) T.moduleTrace τ
  refine ⟨LinearModuleCat.Hom.isoMk (NatIso.ofComponents z fun f => hnat f) fun c m => ?_,
    hz, fun σ' h => Iso.ext (LinearModuleCat.Hom.ext_app fun m =>
      FurtherTheory.ModuleTraceUnique.eq_of_tr_comp_eq T.moduleTrace fun r =>
        (h m r).symm.trans (hz m r))⟩
  change 𝟙 _ ≫ c ⊴ₗ (z m).hom = (z (c ⊙ₗ m)).hom ≫ 𝟙 _
  rw [hact, Category.id_comp, Category.comp_id]

/-- On an indecomposable module category over an algebraically closed field any two traces are
proportional, with a nonzero factor. -/
theorem indecomposable_trace_proportional [IsAlgClosed k] [RightRigidCategory C]
    [PivotalCategoryB C] (T : TracedModuleCategory.{w, v, u} k C)
    (h : IsIndecomposableModuleCategory C T.toLinearModuleCat.carrier)
    (τ : ModuleTrace k C T.toLinearModuleCat.carrier) :
    ∃ r : k, r ≠ 0 ∧ ∀ (m : T.toLinearModuleCat.carrier) (f : m ⟶ m),
      τ.tr m f = r * T.moduleTrace.tr m f :=
  have : IsLocallyFinite k T.toLinearModuleCat.carrier := T.isFiniteAbelian.toIsLocallyFinite
  have : TensorCat.IsSemisimple T.toLinearModuleCat.carrier := T.isSemisimple
  FurtherTheory.ModuleTraceUnique.exists_eq_mul h T.moduleTrace τ

/-- The category of a finite semisimple module category is abelian with its preadditive
structure, in particular its idempotents split. -/
theorem semisimple_carrier (S : SemisimpleModuleCategory.{w, v, u} k C) :
    (∃ a : Abelian S.toLinearModuleCat.carrier,
        a.toPreadditive = S.toLinearModuleCat.preadditive) ∧
      IsIdempotentComplete S.toLinearModuleCat.carrier := by
  obtain ⟨a, ha⟩ := S.isFiniteAbelian.abelian
  refine ⟨⟨a, ha⟩, ?_⟩
  let _ := a
  infer_instance

/-- A traced module category has another trace and a module functor to it that respects neither
trace. -/
theorem exists_not_isometric [RightRigidCategory C] [PivotalCategoryB C]
    (T : TracedModuleCategory.{w, v, u} k C) {r : k} (hr : r ≠ 0) (h1 : r ≠ 1)
    {m : T.toLinearModuleCat.carrier} (hm : ¬ IsZero m) :
    ∃ (τ : ModuleTrace k C T.toLinearModuleCat.carrier)
      (F : @Quiver.Hom (TracedModuleCategoryBicat.{w, v, u} k C) _ T { T with moduleTrace := τ })
      (f : m ⟶ m),
      τ.tr _ (F.hom.functor.map f) ≠ T.moduleTrace.tr m f := by
  obtain ⟨τ, hτ⟩ := exists_scaled_trace T hr
  obtain ⟨f, hf⟩ := exists_tr_ne_zero T hm
  refine ⟨τ, InducedBicategory.mkHom (𝟙 T.toLinearModuleCat), f, ?_⟩
  change τ.tr m f ≠ _
  rw [hτ]
  exact fun h => h1 (mul_right_cancel₀ hf (h.trans (_root_.one_mul _).symm))

end General

section Strict

open Functor.LaxLeftLinear (μₗ)

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M N P Q : LinearModuleCat.{w, v, u} k C}

/-- Forgetting the action is a strict pseudofunctor to categories, functors and natural
transformations, the identity on all three. -/
theorem exists_forget :
    ∃ U : StrictPseudofunctor (LinearModuleCat.{w, v, u} k C) Cat.{v, u},
      ∀ {M N : LinearModuleCat.{w, v, u} k C} {F G : M ⟶ N} (τ : F ⟶ G),
        U.obj M = Cat.of M.carrier ∧ HEq (U.map F) F.functor.toCatHom ∧
          HEq (U.map₂ τ) (NatTrans.toCatHom₂ τ.1) :=
  ⟨StrictPseudofunctor.mk'
    { obj := fun M => Cat.of M.carrier
      map := fun F => F.functor.toCatHom
      map₂ := fun τ => NatTrans.toCatHom₂ τ.1
      map₂_whisker_left := fun _ _ _ _ => Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      map₂_whisker_right := fun _ _ => Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
      map₂_left_unitor := fun _ => Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        (Category.id_comp _).symm))
      map₂_right_unitor := fun _ => Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        (Category.id_comp _).symm))
      map₂_associator := fun _ _ _ => Cat.Hom₂.ext (NatTrans.ext (funext fun _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm)) },
    fun _ => ⟨rfl, HEq.rfl, HEq.rfl⟩⟩

/-- Two module functors with one functor and the same structure morphisms are equal. -/
theorem hom_eq {M N : LinearModuleCat.{w, v, u} k C} {F : M.carrier ⥤ N.carrier}
    [F.Additive] [F.Linear k] (a b : F.LeftLinear C)
    (h : ∀ (c : C) (m : M.carrier), (letI := a; μₗ F c m) = (letI := b; μₗ F c m))
    (h' : ∀ (c : C) (m : M.carrier), (letI := a; δₗ F c m) = (letI := b; δₗ F c m)) :
    ({ functor := F, leftLinear := a } : M ⟶ N) = { functor := F, leftLinear := b } := by
  obtain ⟨⟩ := a
  rename_i x y _ _
  obtain ⟨⟩ := b
  rename_i x' y' _ _
  obtain ⟨⟩ := x; obtain ⟨⟩ := y; obtain ⟨⟩ := x'; obtain ⟨⟩ := y'
  obtain rfl := funext fun c => funext (h c)
  obtain rfl := funext fun c => funext (h' c)
  rfl

/-- The components of a 2-morphism from an equality are those morphisms. -/
theorem eqToHom_app {F G : M ⟶ N} (h : F = G) (m : M.carrier) :
    (eqToHom h).1.app m = eqToHom (by rw [h]) := by
  subst h; rfl

/-- The identity is strictly neutral on the left. -/
theorem id_comp_eq (F : M ⟶ N) : 𝟙 M ≫ F = F :=
  hom_eq (F := F.functor) ((LinearModuleCat.Hom.id _).comp F).leftLinear F.leftLinear
    (fun c m => by change μₗ F.functor c m ≫ F.functor.map (𝟙 _) = μₗ F.functor c m; simp)
    (fun c m => by change F.functor.map (𝟙 _) ≫ δₗ F.functor c m = δₗ F.functor c m; simp)

/-- The identity is strictly neutral on the right. -/
theorem comp_id_eq (F : M ⟶ N) : F ≫ 𝟙 N = F :=
  hom_eq (F := F.functor) (F.comp (LinearModuleCat.Hom.id _)).leftLinear F.leftLinear
    (fun c m => by change 𝟙 _ ≫ μₗ F.functor c m = μₗ F.functor c m; simp)
    (fun c m => by change δₗ F.functor c m ≫ 𝟙 _ = δₗ F.functor c m; simp)

/-- Composition of module functors is strictly associative. -/
theorem assoc_eq (F : M ⟶ N) (G : N ⟶ P) (H : P ⟶ Q) : (F ≫ G) ≫ H = F ≫ G ≫ H :=
  hom_eq (F := (F.comp G).functor ⋙ H.functor) ((F.comp G).comp H).leftLinear
    (F.comp (G.comp H)).leftLinear
    (fun c m => by
      change μₗ H.functor c _ ≫
          H.functor.map (μₗ G.functor c _ ≫ G.functor.map (μₗ F.functor c m)) =
        (μₗ H.functor c _ ≫ H.functor.map (μₗ G.functor c _)) ≫
          H.functor.map (G.functor.map (μₗ F.functor c m))
      simp)
    (fun c m => by
      change H.functor.map (G.functor.map (δₗ F.functor c m) ≫ δₗ G.functor c _) ≫
          δₗ H.functor c _ =
        H.functor.map (G.functor.map (δₗ F.functor c m)) ≫
          H.functor.map (δₗ G.functor c _) ≫ δₗ H.functor c _
      simp)

/-- Module categories form a strict 2-category: composition of module functors is strictly
associative and unital and the structure 2-morphisms are those of these equalities. -/
theorem bicategory_strict : Bicategory.Strict (LinearModuleCat.{w, v, u} k C) where
  id_comp := id_comp_eq
  comp_id := comp_id_eq
  assoc := assoc_eq
  leftUnitor_eqToIso F := Iso.ext (LinearModuleCat.Hom.ext_app fun m =>
    Eq.trans rfl (eqToHom_app (id_comp_eq F) m).symm)
  rightUnitor_eqToIso F := Iso.ext (LinearModuleCat.Hom.ext_app fun m =>
    Eq.trans rfl (eqToHom_app (comp_id_eq F) m).symm)
  associator_eqToIso F G H := Iso.ext (LinearModuleCat.Hom.ext_app fun m =>
    Eq.trans rfl (eqToHom_app (assoc_eq F G H) m).symm)

end Strict

section Regular

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : LinearModuleCat.{w, v', u'} k C}

/-- Acting on an object, `c ↦ c ⊙ₗ m`, as a module functor. -/
noncomputable abbrev actedOn (m : M.carrier) : selfModule k C ⟶ M :=
  letI : (actionRight C m).LeftLinear C := actionRightLinear C m
  haveI : (actionRight C m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  haveI : (actionRight C m).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f m⟩
  { functor := actionRight C m }

/-- Every module functor out of the regular module category is acting on the image of the
unit. -/
theorem iso_actedOn (F : selfModule k C ⟶ M) (c : C) :
    Nonempty (F.functor.obj c ≅ c ⊙ₗ F.functor.obj (𝟙_ C)) :=
  letI : F.functor.LeftLinear C := F.leftLinear
  ⟨F.functor.mapIso (ρ_ c).symm ≪≫
    { hom := δₗ F.functor c (𝟙_ C)
      inv := Functor.LaxLeftLinear.μₗ F.functor c (𝟙_ C)
      hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ F.functor c (𝟙_ C)
      inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ F.functor c (𝟙_ C) }⟩

/-- The transformations between acting on `m` and acting on `n` are the `c ⊴ₗ f` for a morphism
`f : m ⟶ n`, none twice. -/
theorem transformations_actedOn (m n : M.carrier) :
    (∀ f : m ⟶ n, ∃ τ : actedOn m ⟶ actedOn n, ∀ c, τ.1.app c = c ⊴ₗ f) ∧
      (∀ τ : actedOn m ⟶ actedOn n, ∃ f : m ⟶ n, ∀ c, τ.1.app c = c ⊴ₗ f) ∧
      ∀ f g : m ⟶ n, (∀ c : C, c ⊴ₗ f = c ⊴ₗ g) → f = g := by
  refine ⟨fun f => ⟨⟨{ app := fun c => c ⊴ₗ f
                       naturality := fun c c' h => (action_exchange h f).symm },
    fun c d => ?_⟩, fun _ => rfl⟩, fun τ => ?_, fun f g h => ?_⟩
  · change (αₗ c d m).hom ≫ c ⊴ₗ d ⊴ₗ f = (c ⊗ d) ⊴ₗ f ≫ (αₗ c d n).hom
    simp
  · refine ⟨(λₗ m).inv ≫ τ.1.app (𝟙_ C) ≫ (λₗ n).hom, fun c => ?_⟩
    have h : (αₗ c (𝟙_ C) m).hom ≫ c ⊴ₗ τ.1.app (𝟙_ C) =
        τ.1.app (c ⊗ 𝟙_ C) ≫ (αₗ c (𝟙_ C) n).hom := τ.2 c (𝟙_ C)
    have hn : (ρ_ c).inv ⊵ₗ m ≫ τ.1.app (c ⊗ 𝟙_ C) = τ.1.app c ≫ (ρ_ c).inv ⊵ₗ n :=
      τ.1.naturality (ρ_ c).inv
    let f₁ : 𝟙_ C ⊙ₗ m ⟶ 𝟙_ C ⊙ₗ n := τ.1.app (𝟙_ C)
    let fc : c ⊙ₗ m ⟶ c ⊙ₗ n := τ.1.app c
    let fc1 : (c ⊗ 𝟙_ C) ⊙ₗ m ⟶ (c ⊗ 𝟙_ C) ⊙ₗ n := τ.1.app (c ⊗ 𝟙_ C)
    change fc = c ⊴ₗ ((λₗ m).inv ≫ f₁ ≫ (λₗ n).hom)
    replace h : (αₗ c (𝟙_ C) m).hom ≫ c ⊴ₗ f₁ = fc1 ≫ (αₗ c (𝟙_ C) n).hom := h
    replace hn : (ρ_ c).inv ⊵ₗ m ≫ fc1 = fc ≫ (ρ_ c).inv ⊵ₗ n := hn
    rw [← cancel_mono ((ρ_ c).inv ⊵ₗ n ≫ (αₗ c (𝟙_ C) n).hom), ← Category.assoc, ← hn,
      Category.assoc, ← h]
    simp only [actionHomRight_comp, Category.assoc]
    have key : ∀ x : M.carrier,
        (ρ_ c).inv ⊵ₗ x ≫ (αₗ c (𝟙_ C) x).hom = c ⊴ₗ (λₗ x).inv := fun x => by
      rw [← cancel_mono (c ⊴ₗ (λₗ x).hom), ← actionHomRight_comp, Iso.inv_hom_id, Category.assoc]
      simp [← rightUnitor_actionHom]
    rw [reassoc_of% (key m), key n]
    simp
  · have := h (𝟙_ C)
    simpa using congrArg (fun t => (λₗ m).inv ≫ t ≫ (λₗ n).hom) this

/-- Acting on an object and then applying a module functor is acting on the image of the object,
by the structure isomorphisms of the functor. -/
theorem actedOn_comp {N : LinearModuleCat.{w, v', u'} k C} (m : M.carrier) (G : M ⟶ N) :
    ∃ e : actedOn m ≫ G ≅ actedOn (G.functor.obj m),
      ∀ c : C, e.hom.1.app c = δₗ G.functor c m := by
  let e₀ : (actedOn m ≫ G).functor ≅ (actedOn (G.functor.obj m)).functor :=
    NatIso.ofComponents
      (fun c =>
        { hom := δₗ G.functor c m
          inv := Functor.LaxLeftLinear.μₗ G.functor c m
          hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ G.functor c m
          inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ G.functor c m })
      fun f => δₗ_naturality_left G.functor f m
  refine ⟨LinearModuleCat.Hom.isoMk e₀ fun c d => ?_, fun _ => rfl⟩
  change (G.functor.map (αₗ c d m).hom ≫ δₗ G.functor c (d ⊙ₗ m)) ≫ c ⊴ₗ δₗ G.functor d m =
    δₗ G.functor (c ⊗ d) m ≫ (αₗ c d (G.functor.obj m)).hom
  rw [δₗ_associativity, Category.assoc]

end Regular

section Link

variable (k : Type w) [Field k] (C : Type u') [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u) [Category.{v} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A category with a bilinear action is the category of a finite semisimple module category
exactly when it is a finite semisimple module category in the sense of
`MonoidalLeftAction.IsFiniteSemisimple`. -/
theorem semisimple_iff_isFiniteSemisimple [ActionLinear k C M] :
    (∃ S : SemisimpleModuleCategory.{w, v, u} k C, S.toLinearModuleCat = { carrier := M }) ↔
      MonoidalLeftAction.IsFiniteSemisimple k C M := by
  constructor
  · rintro ⟨S, hS⟩
    have hf := S.isFiniteAbelian
    have hs := S.isSemisimple
    rw [hS] at hf hs
    have : IsLocallyFinite k M := hf.toIsLocallyFinite
    have : TensorCat.IsSemisimple M := hs
    exact
      { finiteDimensional_hom := fun m n => IsLocallyFinite.finite_hom (k := k) m n
        exists_iso_biproduct_simple := fun m => by
          obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k m
          exact ⟨n, T, hT, ⟨e ≪≫ biproduct.uniqueUpToIso T hb⟩⟩
        exists_simple_representatives := by
          obtain ⟨n, T, -, hT⟩ := hf.finite_simples
          exact ⟨n, T, hT⟩
        linear_left := fun X =>
          ⟨⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) X f g⟩,
            ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r X f⟩⟩
        linear_right := fun m =>
          ⟨⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩,
            ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f m⟩⟩ }
  · intro h
    have hss : TensorCat.IsSemisimple M := ⟨fun m => by
      obtain ⟨n, T, hT, ⟨e⟩⟩ := h.exists_iso_biproduct_simple m
      exact IsSemisimpleObject.of_bicone
        ⟨n, T, biproduct.bicone T, hT, ⟨biproduct.isBilimit T⟩, ⟨e⟩⟩⟩
    have hlf : IsLocallyFinite k M :=
      { abelian := ⟨inferInstance, rfl⟩
        finite_hom := h.finiteDimensional_hom
        hasFiniteLength := fun m => (hss.isSemisimpleObject m).hasFiniteLength }
    have hfa : TensorCat.IsFiniteAbelian k M :=
      { hlf with
        enoughProjectives := ⟨fun X => ⟨{
          p := X
          projective := Semisimple.projective_of_isSemisimple (fun Y => hss.isSemisimpleObject Y) X
          f := 𝟙 X }⟩⟩
        finite_simples := by
          classical
          obtain ⟨n, T, hT⟩ := h.exists_simple_representatives
          let e := Fintype.equivFin {i : Fin n // Simple (T i)}
          refine ⟨_, fun j => T (e.symm j).1, fun j => (e.symm j).2, fun m hm => ?_⟩
          obtain ⟨i, ⟨a⟩⟩ := hT m hm
          exact ⟨e ⟨i, Simple.of_iso a.symm⟩,
            ⟨a ≪≫ eqToIso (by simp only [Equiv.symm_apply_apply])⟩⟩ }
    exact ⟨⟨{ carrier := M }, hfa, hss⟩, rfl⟩

/-- A finite semisimple module category over a semisimple finite tensor category `D` is one of
`TensorCat.SemisimpleModuleCat`, right exactness of the action being automatic. -/
def equivSemisimpleModuleCat (D : FinTensorCat.{w, v, u} k) [IsSemisimple D.carrier] :
    SemisimpleModuleCategory.{w, v, u} k D.carrier ≃ TensorCat.SemisimpleModuleCat k D where
  toFun S :=
    { carrier := S.toLinearModuleCat.carrier
      isFiniteAbelian := S.isFiniteAbelian
      isSemisimple := S.isSemisimple
      leftAction_bilinear :=
        have := S.isFiniteAbelian
        have := S.isSemisimple
        TensorCat.SemisimpleModuleCat.isRightExactBilinear_of_actionLinear
          S.toLinearModuleCat.carrier }
  invFun M :=
    { toLinearModuleCat := { carrier := M.carrier, actionLinear := M.actionLinear }
      isFiniteAbelian := M.isFiniteAbelian
      isSemisimple := M.isSemisimple }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Over a semisimple finite tensor category the finite semisimple module categories are those of
`TensorCat.SemisimpleModuleCat`, with the same category and action. -/
theorem exists_equiv_semisimpleModuleCat (D : FinTensorCat.{w, v, u} k) [IsSemisimple D.carrier] :
    ∃ e : SemisimpleModuleCategory.{w, v, u} k D.carrier ≃
        TensorCat.SemisimpleModuleCat k D,
      ∀ S : SemisimpleModuleCategory.{w, v, u} k D.carrier, S.toLinearModuleCat =
        { carrier := (e S).carrier, actionLinear := (e S).actionLinear } :=
  ⟨equivSemisimpleModuleCat k D, fun _ => rfl⟩

/-- They are the right module categories of `CategoryTheory.SemisimpleModuleCat` over the monoidal
opposite, with `m ⊙ᵣ x = x ⊙ₗ m`. -/
theorem exists_equiv_rightModuleCat (D : FinTensorCat.{w, v, u} k) [IsSemisimple D.carrier] :
    ∃ e : SemisimpleModuleCategory.{w, v, u} k D.carrier ≃
        CategoryTheory.SemisimpleModuleCat.{v, u} k D.mop.carrier,
      ∀ S : SemisimpleModuleCategory.{w, v, u} k D.carrier,
        ∃ E : (e S).carrier ≌ S.toLinearModuleCat.carrier,
          ∀ (m : (e S).carrier) (x : D.carrier),
            E.functor.obj (MonoidalRightAction.actionObj (C := D.mop.carrier) m (.mop x)) =
              x ⊙ₗ E.functor.obj m :=
  ⟨(equivSemisimpleModuleCat k D).trans TensorCat.SemisimpleModuleCat.equivRight,
    fun _ => ⟨CategoryTheory.Equivalence.refl, fun _ _ => rfl⟩⟩

end Link

/-- The sign of an object is no module transformation of the identity of the signs. -/
theorem sign_not_transformation :
    ¬ ∃ τ : (𝟙 (selfModule ℚ Signs) : selfModule ℚ Signs ⟶ selfModule ℚ Signs) ⟶ 𝟙 _,
      ∀ m, τ.1.app m = signTransformation.app m := by
  rintro ⟨τ, hτ⟩
  have h := τ.2 odd (𝟙_ Signs)
  rw [hτ, hτ] at h
  exact signTransformation_not_linear h

/-- The signs over themselves are none, as their category has no zero object. -/
theorem signs_not_semisimple :
    ¬ ∃ S : SemisimpleModuleCategory.{0, 0, 0} ℚ Signs,
      S.toLinearModuleCat = selfModule ℚ Signs := by
  rintro ⟨S, hS⟩
  have h := S.isFiniteAbelian
  rw [hS] at h
  obtain ⟨a, -⟩ := h.abelian
  obtain ⟨z, hz⟩ := (inferInstance : HasZeroObject Signs)
  exact PointedSkel.not_isZero z hz

/-- Vector spaces over themselves are finite semisimple. -/
theorem exists_semisimple_self :
    ∃ S : SemisimpleModuleCategory.{0, 0, 1} ℚ (FGModuleCat.{0} ℚ),
      S.toLinearModuleCat = selfModule ℚ (FGModuleCat.{0} ℚ) :=
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  ⟨{ toLinearModuleCat := selfModule ℚ (FGModuleCat.{0} ℚ)
     isFiniteAbelian := fgModuleCat_isFiniteAbelian
     isSemisimple := fgModuleCat_isSemisimple }, rfl⟩

/-- The modules over the dual numbers are a linear module category and no finite semisimple
one. -/
theorem dualNumbers_not_semisimple :
    letI := DualNumbers.monObj
    ¬ ∃ S : SemisimpleModuleCategory.{0, 0, 1} ℚ (FGModuleCat.{0} ℚ),
      S.toLinearModuleCat =
        { carrier := RightMod DualNumbers.algebra
          actionLinear := RightMod.actionLinear ℚ DualNumbers.algebra } := by
  rintro ⟨S, hS⟩
  have h := S.isSemisimple
  rw [hS] at h
  exact DualNumbers.rightMod_not_isSemisimple h

/-- Finite-dimensional modules over the dual numbers, acted on by vector spaces, are finite and
not semisimple. -/
theorem dualNumberAction_not_semisimple :
    letI := vecAction ℚ
    ¬ ∃ S : SemisimpleModuleCategory.{0, 0, 1} ℚ (FGModuleCat.{0} ℚ),
      S.toLinearModuleCat =
        { carrier := FGModuleCat.{0} (DualNumber ℚ), actionLinear := actionLinear_vecAction ℚ } :=
      by
  rintro ⟨S, hS⟩
  have h := S.isSemisimple
  rw [hS] at h
  exact FiniteModules.not_isSemisimple_dualNumber ℚ h

section Parity

open FurtherTheory.SignActionModels

attribute [local instance] ForgetfulModuleCategory.action
attribute [local instance 2000] plainPivotal

/-- Vector spaces over the signs, forgetting the labels. -/
noncomputable abbrev forgetfulModule : LinearModuleCat.{0, 0, 1} ℚ Signs where
  carrier := FGModuleCat.{0} ℚ
  actionLinear := ForgetfulModuleCategory.actionLinear

/-- The identity functor with the signs as structure isomorphisms. -/
noncomputable abbrev parityFunctor : forgetfulModule ⟶ forgetfulModule where
  functor := 𝟭 (FGModuleCat.{0} ℚ)
  leftLinear := parityLinear

/-- The square of the parity twist has trivial structure isomorphism at the odd object. -/
theorem parity_sq_value :
    letI := (parityFunctor ≫ parityFunctor).leftLinear
    δₗ (parityFunctor ≫ parityFunctor).functor odd
      (𝟙_ (FGModuleCat.{0} ℚ) : forgetfulModule.carrier) = 𝟙 _ := by
  change signScalar odd (𝟙_ (FGModuleCat.{0} ℚ)) ≫ signScalar odd _ = 𝟙 _
  simp [signScalar, signChar]

/-- The square of the parity twist is isomorphic to the identity. -/
theorem parity_sq_iso : Nonempty (parityFunctor ≫ parityFunctor ≅ 𝟙 forgetfulModule) := by
  refine ⟨LinearModuleCat.Hom.isoMk (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) fun c m => ?_⟩
  change (signScalar c m ≫ signScalar c m) ≫ 𝟙 m = 𝟙 m ≫ 𝟙 m
  rcases Int.units_eq_one_or c.as with h | h <;> simp [signScalar, h, signChar]

/-- The parity twist is not isomorphic to the identity: such an isomorphism would be its own
negative at every space. -/
theorem parity_not_id : ¬ Nonempty (parityFunctor ≅ 𝟙 forgetfulModule) := by
  rintro ⟨e⟩
  let t : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ 𝟙_ (FGModuleCat.{0} ℚ) :=
    e.hom.1.app (𝟙_ (FGModuleCat.{0} ℚ))
  have h : signScalar odd _ ≫ t = t ≫ 𝟙 _ := e.hom.2 odd (𝟙_ (FGModuleCat.{0} ℚ))
  have hi : t ≫ e.inv.1.app (𝟙_ (FGModuleCat.{0} ℚ)) = 𝟙 _ :=
    congrArg (fun τ => τ.1.app (𝟙_ (FGModuleCat.{0} ℚ))) e.hom_inv_id
  have h0 : t = 0 := by
    have h1 : (-1 : ℚ) • t = t := by simpa [signScalar, signChar] using h
    have h2 : (-2 : ℚ) • t = 0 := by
      rw [show (-2 : ℚ) = -1 - 1 by norm_num, sub_smul, h1, one_smul, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  rw [h0] at hi
  have h3 : (0 : ℚ) = 1 := congrArg (fun f => f.hom.hom (1 : ℚ)) (zero_comp.symm.trans hi)
  norm_num at h3

/-- Vector spaces over the signs, for the pivotal structure of the trivial character, are traced
by the trace of matrices, with value the dimension at the identity. -/
theorem exists_traced_forgetful :
    ∃ T : TracedModuleCategory.{0, 0, 1} ℚ Signs, ∃ Θ : ModuleTrace ℚ Signs (FGModuleCat.{0} ℚ),
      T.toLinearModuleCat = forgetfulModule ∧ HEq T.moduleTrace Θ ∧
        Θ.tr (FGModuleCat.of ℚ (Fin 3 → ℚ)) (𝟙 _) = 3 := by
  obtain ⟨Θ, hΘ⟩ := FurtherTheory.SignActionModels.exists_moduleTrace
  refine ⟨{ toLinearModuleCat := forgetfulModule
            isFiniteAbelian := fgModuleCat_isFiniteAbelian
            isSemisimple := fgModuleCat_isSemisimple
            moduleTrace := Θ }, Θ, rfl, HEq.rfl, ?_⟩
  rw [hΘ]
  exact (LinearMap.trace_one ℚ _).trans (by simp)

/-- As 1-morphisms of the bicategory of traced module categories, parity is not the identity. -/
theorem traced_parity_not_id (Θ : ModuleTrace ℚ Signs (FGModuleCat.{0} ℚ)) :
    let T : TracedModuleCategoryBicat.{0, 0, 1} ℚ Signs :=
      ({ toLinearModuleCat := forgetfulModule
         isFiniteAbelian := fgModuleCat_isFiniteAbelian
         isSemisimple := fgModuleCat_isSemisimple
         moduleTrace := Θ } : TracedModuleCategory ℚ Signs)
    ¬ Nonempty ((InducedBicategory.mkHom parityFunctor : T ⟶ T) ≅ 𝟙 T) := by
  rintro T ⟨e⟩
  exact parity_not_id ⟨InducedBicategory.forget.toPseudofunctor.map₂Iso e⟩

end Parity

section Trace

attribute [local instance] DomainWallTrivial.rigid DomainWallTrivial.pivotal

/-- The modules over the field are a traced module category. -/
theorem exists_traced :
    ∃ T : TracedModuleCategory.{0, 0, 1} ℂ DomainWallTrivial.V, T.toLinearModuleCat =
      { carrier := RightMod (𝟙_ DomainWallTrivial.V)
        actionLinear := RightMod.actionLinear ℂ (𝟙_ DomainWallTrivial.V) } := by
  let _ := unitFrobenius DomainWallTrivial.V
  have hs : IsSphericalFusion ℂ DomainWallTrivial.V := DomainWallTrivial.isSphericalFusion
  have : IsFusion ℂ DomainWallTrivial.V := fgModuleCat_isFusion
  have hA : IsDeltaSeparableSymmetric (𝟙_ DomainWallTrivial.V) :=
    (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
      isRibbon_refl_of_symmetric _).2 (unitFrobenius_comul_mul_symmetric _)
  have hsep : IsSeparableAlgebra (𝟙_ DomainWallTrivial.V) :=
    Walls.isSeparableAlgebra_of_comul_mul hA.comul_mul
  obtain ⟨Θ, -⟩ := Walls.exists_moduleTrace_rightMod ℂ hA
  exact ⟨{ toLinearModuleCat :=
             { carrier := RightMod (𝟙_ DomainWallTrivial.V)
               actionLinear := RightMod.actionLinear ℂ (𝟙_ DomainWallTrivial.V) }
           isFiniteAbelian := RightMod.isFiniteAbelian_of_isSeparableAlgebra ℂ hsep
           isSemisimple := RightMod.isSemisimple_of_isSeparableAlgebra ℂ hsep
           moduleTrace := Θ }, rfl⟩

/-- Vector spaces over the signs, forgetting the labels, are no object of `C-Mod^tr`. -/
theorem forgetful_not_traced :
    letI := ForgetfulModuleCategory.action
    ¬ ∃ T : TracedModuleCategoryBicat.{0, 0, 1} ℚ Signs,
      InducedBicategory.forget.toPseudofunctor.obj T =
        { carrier := FGModuleCat.{0} ℚ,
          actionLinear := ForgetfulModuleCategory.actionLinear } := by
  let _ := ForgetfulModuleCategory.action
  rintro ⟨T, hT⟩
  change T.toLinearModuleCat = _ at hT
  have Θ := T.moduleTrace
  rw [hT] at Θ
  exact ForgetfulModuleCategory.isEmpty_moduleTrace.false Θ

/-- They are a finite semisimple module category. -/
theorem exists_semisimple_forgetful :
    letI := ForgetfulModuleCategory.action
    ∃ S : SemisimpleModuleCategory.{0, 0, 1} ℚ Signs, S.toLinearModuleCat =
      { carrier := FGModuleCat.{0} ℚ,
        actionLinear := ForgetfulModuleCategory.actionLinear } :=
  let _ := ForgetfulModuleCategory.action
  ⟨{ toLinearModuleCat :=
       { carrier := FGModuleCat.{0} ℚ, actionLinear := ForgetfulModuleCategory.actionLinear }
     isFiniteAbelian := fgModuleCat_isFiniteAbelian
     isSemisimple := fgModuleCat_isSemisimple }, rfl⟩

end Trace

section Algebra

attribute [local instance 2000] RightRigidCategory.rightDual

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The right modules of a Δ-separable symmetric Frobenius algebra, traced by the left trace of
the underlying morphism, are a traced module category. -/
theorem exists_traced_rightMod [IsSphericalFusion k C] {A : C} [FrobeniusObj A]
    (hA : IsDeltaSeparableSymmetric A) :
    ∃ (Θ : ModuleTrace k C (RightMod A)) (T : TracedModuleCategory k C),
      T = { toLinearModuleCat :=
              { carrier := RightMod A, actionLinear := RightMod.actionLinear k A }
            isFiniteAbelian := RightMod.isFiniteAbelian_of_isSeparableAlgebra k
              (Walls.isSeparableAlgebra_of_comul_mul hA.comul_mul)
            isSemisimple := RightMod.isSemisimple_of_isSeparableAlgebra k
              (Walls.isSeparableAlgebra_of_comul_mul hA.comul_mul)
            moduleTrace := Θ } ∧
        ∀ (N : RightMod A) (f : N ⟶ N),
          Θ.tr N f • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace f.1 := by
  obtain ⟨Θ, hΘ⟩ := Walls.exists_moduleTrace_rightMod k hA
  exact ⟨Θ, _, rfl, hΘ⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On the regular module category, with scalar endomorphisms of the unit, two traces are
proportional. -/
theorem regular_trace_proportional
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) (h0 : 𝟙 (𝟙_ C) ≠ 0)
    (Θ Θ' : ModuleTrace k C C) :
    ∃ z : k, ∀ (X : C) (f : X ⟶ X), Θ'.tr X f = z * Θ.tr X f := by
  have hs : ∀ g : 𝟙_ C ⟶ 𝟙_ C, ∃ s : k, s • 𝟙 (𝟙_ C) = g := fun g => by
    obtain ⟨s, hs⟩ := hu.2 g
    exact ⟨s, by rw [← hs]; rfl⟩
  have hne : Θ.tr (𝟙_ C) (𝟙 _) ≠ 0 := fun h => h0 (Θ.nondegenerate _ fun g => by
    obtain ⟨s, rfl⟩ := hs g
    rw [Category.id_comp, map_smul, h, smul_zero])
  refine ⟨Θ'.tr (𝟙_ C) (𝟙 _) / Θ.tr (𝟙_ C) (𝟙 _), fun X f => ?_⟩
  have key : ∀ Φ : ModuleTrace k C C, Φ.tr X f =
      Φ.tr (𝟙_ C) (actionPartialTrace (C := C) (M := C) (X := X) (m := 𝟙_ C)
        ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv)) := fun Φ => by
    rw [← Φ.tr_action X (𝟙_ C)]
    change _ = Φ.tr (X ⊗ 𝟙_ C) ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv)
    rw [Φ.tr_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨s, hs⟩ := hs (actionPartialTrace (C := C) (M := C) (X := X) (m := 𝟙_ C)
    ((ρ_ X).hom ≫ f ≫ (ρ_ X).inv))
  rw [key Θ', key Θ, ← hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp

end Algebra

section Pairs

attribute [local instance] SymmetricFrobeniusSanity.vecPivotal

/-- The modules over the pairs of rationals are traced, the regular one with trace two. -/
theorem exists_traced_pairs :
    letI := SymmetricFrobeniusModels.pairs
    ∃ T : TracedModuleCategory.{0, 0, 1} ℚ (FGModuleCat.{0} ℚ), ∃ Θ : ModuleTrace ℚ
        (FGModuleCat.{0} ℚ) (RightMod (FGModuleCat.of ℚ (Fin 2 → ℚ))),
      T.toLinearModuleCat = { carrier := RightMod (FGModuleCat.of ℚ (Fin 2 → ℚ))
                              actionLinear := RightMod.actionLinear ℚ _ } ∧
        HEq T.moduleTrace Θ ∧
        Θ.tr (RightMod.regular (FGModuleCat.of ℚ (Fin 2 → ℚ))) (𝟙 _) = 2 := by
  let _ := SymmetricFrobeniusModels.pairs
  have hr := isRibbon_refl_of_symmetric (C := FGModuleCat.{0} ℚ)
  have : IsSpherical (FGModuleCat.{0} ℚ) := isSpherical_twistPivotal hr
  have hf : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  have : IsSphericalFusion ℚ (FGModuleCat.{0} ℚ) := { hf, ‹IsSpherical (FGModuleCat.{0} ℚ)› with }
  obtain ⟨Θ, T, hT, hv⟩ := exists_traced_rightMod (k := ℚ)
    SymmetricFrobeniusSanity.pairs_isDeltaSeparableSymmetric
  refine ⟨T, Θ, by rw [hT], by rw [hT], ?_⟩
  have h := congrArg (endScalar ℚ) (hv (RightMod.regular _) (𝟙 _))
  rw [TensorCat.endScalar_smul_id (k := ℚ) (fgModuleCat_id_tensorUnit_ne_zero ℚ)] at h
  rw [h]
  refine (congrArg (endScalar ℚ) (hr.ribbonTrace_eq_leftTrace_twistPivotal (𝟙 _)).symm).trans ?_
  exact (fgModuleCat_endScalar_ribbonDim_refl ℚ _).trans (by simp)

end Pairs

section Even

/-- The finite-dimensional spaces of even dimension. -/
abbrev EvenSpaces : ObjectProperty (FGModuleCat.{0} ℚ) := fun V => Even (Module.finrank ℚ V)

/-- The spaces of even dimension, in which projections to a line do not split, are none, with
any bilinear action. -/
theorem evenSpaces_not_semisimple {C : Type u'} [Category.{v'} C] [Preadditive C] [Linear ℚ C]
    [MonoidalCategory C] :
    ¬ ∃ (_ : MonoidalLeftAction C EvenSpaces.FullSubcategory)
      (_ : ActionLinear ℚ C EvenSpaces.FullSubcategory)
      (S : SemisimpleModuleCategory.{0, 0, 1} ℚ C),
      S.toLinearModuleCat = { carrier := EvenSpaces.FullSubcategory } := by
  rintro ⟨_, _, S, hS⟩
  have h := (semisimple_carrier S).2
  rw [hS] at h
  let P : EvenSpaces.FullSubcategory := ⟨FGModuleCat.of ℚ (Fin 2 → ℚ), by simp [EvenSpaces]⟩
  let q : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    (LinearMap.single ℚ (fun _ => ℚ) (0 : Fin 2)).comp (LinearMap.proj 0)
  let p : P ⟶ P := ObjectProperty.homMk (FGModuleCat.ofHom q)
  have hp : p ≫ p = p := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      change q (q x) = q x
      simp [q])))
  obtain ⟨Y, i, e, hie, hei⟩ := h.idempotents_split P p hp
  let i' : Y.obj →ₗ[ℚ] (Fin 2 → ℚ) := i.hom.hom.hom
  let e' : (Fin 2 → ℚ) →ₗ[ℚ] Y.obj := e.hom.hom.hom
  have h1 : e'.comp i' = LinearMap.id := congrArg (fun f => f.hom.hom.hom) hie
  have h2 : i'.comp e' = q := congrArg (fun f => f.hom.hom.hom) hei
  have hinj : Function.Injective i' := Function.LeftInverse.injective (LinearMap.congr_fun h1)
  have hsurj : Function.Surjective e' := Function.RightInverse.surjective (LinearMap.congr_fun h1)
  have hr : Module.finrank ℚ Y.obj = Module.finrank ℚ (LinearMap.range q) := by
    rw [← h2, LinearMap.range_comp, LinearMap.range_eq_top.2 hsurj, Submodule.map_top,
      LinearMap.finrank_range_of_inj hinj]
  have hq : Module.finrank ℚ (LinearMap.range q) = 1 := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 (LinearMap.proj_surjective 0),
      Submodule.map_top, LinearMap.finrank_range_of_inj
        (show Function.Injective (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0) from
          Pi.single_injective (M := fun _ : Fin 2 => ℚ) 0)]
    exact Module.finrank_self ℚ
  have := Y.property
  simp only [EvenSpaces, hr, hq] at this
  exact Nat.not_even_one this

/-- Forgetting labels, the spaces of even dimension form a linear module category. -/
theorem exists_evenSpaces :
    ∃ (_ : MonoidalLeftAction Signs EvenSpaces.FullSubcategory),
      ActionLinear ℚ Signs EvenSpaces.FullSubcategory :=
  ⟨ForgetfulModuleCategory.scalarAction _, ForgetfulModuleCategory.scalarAction_linear _⟩

end Even

end DefectTQFT.ModuleCategorySanity
