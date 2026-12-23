import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

universe w v u v₂ u₂ u₃

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MonoidalCategory

section Action

variable (k : Type w) [Field k] (G : Type u₃) [Group G] (C : Type u) [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The identity action of `G` on `C`, `T_g = 𝟭 C`, tensorators `λ_ (𝟭 C)`. -/
def TensorAction.identityAction : TensorAction k G C where
  action := (Functor.const _).obj (𝟙_ _)
  actionMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ _)
      μIso_hom_natural_left := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, unitors_equal, Category.comp_id]
      μIso_hom_natural_right := by
        intros
        simp only [Functor.const_obj_obj, Functor.const_obj_map, whiskerLeft_id, unitors_equal,
          Category.id_comp, Category.comp_id]
      associativity := by
        intros
        simp only [Functor.const_obj_map, Functor.const_obj_obj, Category.comp_id,
          leftUnitor_whiskerRight, Category.assoc, MonoidalCategory.leftUnitor_naturality]
      left_unitality := by
        intros
        simp only [Functor.const_obj_obj, unitors_equal, Iso.refl_hom, whiskerRight_id,
          Category.id_comp, Iso.hom_inv_id, Discrete.monoidal_leftUnitor, eqToIso.hom,
          Functor.const_obj_map, Category.comp_id]
      right_unitality := by
        intros
        simp only [Functor.const_obj_obj, Iso.refl_hom, whiskerLeft_id, unitors_equal,
          Discrete.monoidal_rightUnitor, eqToIso.hom, Functor.const_obj_map, Category.comp_id,
          Category.id_comp] }
  isStrong _ := (LaxMonoidalFunctor.isStrong C).prop_unit
  isLinear _ := (LaxMonoidalFunctor.isLinear k C).prop_unit

variable {k G C}

end Action

end MonoidalCategory

namespace BraidedCategory.Deequivariantization

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type u₃} [Group G] [Finite G]
  {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {F : FunctionAlgebra ι A} {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D] [Linear ℂ D]

/-- The trivial component of the Tannakian grading is the local (dyslectic) modules,
`(C_G)_1 = C_G^0`. Catches a grading whose components are not fixed by the monodromy with `A`
(any grading of the model), or fixed only by an inclusion `D_g ⊆ {i_M = g}`.
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
theorem TannakianGrading.component_one_iff (γ : TannakianGrading F D) (X : D) :
    γ.component 1 X ↔ (γ.equivalence.functor.obj X).IsLocal := by
  rw [γ.component_iff, Deequivariantization.component, Mod.IsLocal, map_one]
  change _ = 𝟙 A ▷ _ ≫ _ ↔ _
  rw [id_whiskerRight, Category.id_comp]

/-- The Tannakian grading is determined by the model: two such gradings over the same
`e : D ≌ C_G` have the same components. Catches a definition that records an arbitrary grading
compatible with the monodromy in one direction only.
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
theorem TannakianGrading.component_iff_of_equivalence_eq (γ γ' : TannakianGrading F D)
    (h : γ.equivalence = γ'.equivalence) (g : G) (X : D) :
    γ.component g X ↔ γ'.component g X := by
  rw [γ.component_iff, γ'.component_iff, h]

/-- Naturality of `e(X ⊗ Y) ≅ e(X) ⊗_A e(Y)` in the first variable: `e(f ▷ Y)` is induced by
`e(f) ▷ e(Y)` through `M ⊗ N ⟶ M ⊗_A N`. Catches a model whose tensorator is chosen object by
object (no naturality law), so that `e` is not a functor on the monoidal structure.
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
theorem TannakianGrading.tensorIso_whiskerRight (γ : TannakianGrading F D) {X X' : D}
    (f : X ⟶ X') (Y : D) :
    tensorπ F.toIsFunctionAlgebra _ _ ≫ ((γ.tensorIso X Y).inv ≫
        γ.equivalence.functor.map (f ▷ Y) ≫ (γ.tensorIso X' Y).hom).hom =
      (γ.equivalence.functor.map f).hom ▷ (γ.equivalence.functor.obj Y).X ≫
        tensorπ F.toIsFunctionAlgebra _ _ := by
  have h := γ.tensorIso_natural f (𝟙 Y)
  rwa [tensorHom_id, Functor.map_id, Mod.id_hom', tensorHom_id] at h

/-- Naturality of `e(X ⊗ Y) ≅ e(X) ⊗_A e(Y)` in the second variable: `e(X ◁ g)` is induced by
`e(X) ◁ e(g)` through `M ⊗ N ⟶ M ⊗_A N`. Catches a tensorator natural in one variable only.
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
theorem TannakianGrading.tensorIso_whiskerLeft (γ : TannakianGrading F D) (X : D) {Y Y' : D}
    (g : Y ⟶ Y') :
    tensorπ F.toIsFunctionAlgebra _ _ ≫ ((γ.tensorIso X Y).inv ≫
        γ.equivalence.functor.map (X ◁ g) ≫ (γ.tensorIso X Y').hom).hom =
      (γ.equivalence.functor.obj X).X ◁ (γ.equivalence.functor.map g).hom ≫
        tensorπ F.toIsFunctionAlgebra _ _ := by
  have h := γ.tensorIso_natural (𝟙 X) g
  rwa [id_tensorHom, Functor.map_id, Mod.id_hom', id_tensorHom] at h

/-- The two unit laws agree on `e(𝟙_ D) ≅ A`: since `λ_𝟙 = ρ_𝟙`, the left action of `A` on
`e(𝟙_ D)` and its right action `γ ∘ c_{M,A}` coincide after `e(𝟙_ D) ≅ A`. Catches a right unit
law through the mirror braiding `c⁻¹_{A,M}`, or unit laws that are missing (an objectwise
`e(𝟙_ D) ≅ A` only).
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
theorem TannakianGrading.unitIso_smul_eq (γ : TannakianGrading F D) :
    γ.unitIso.hom.hom ▷ (γ.equivalence.functor.obj (𝟙_ D)).X ≫
        ModObj.smul (M := A) (X := (γ.equivalence.functor.obj (𝟙_ D)).X) =
      (γ.equivalence.functor.obj (𝟙_ D)).X ◁ γ.unitIso.hom.hom ≫
        (β_ (γ.equivalence.functor.obj (𝟙_ D)).X A).hom ≫
          ModObj.smul (M := A) (X := (γ.equivalence.functor.obj (𝟙_ D)).X) := by
  rw [← γ.tensorIso_leftUnitor, ← γ.tensorIso_rightUnitor, unitors_equal]

/-- `M ⊗ N ⟶ M ⊗_A N` is `A`-linear for the left actions (`γ_M ▷ N` on `M ⊗ N`). -/
@[reassoc]
theorem tensorπ_smul (M N : Mod C A) :
    (α_ A M.X N.X).inv ≫ ModObj.smul (M := A) (X := M.X) ▷ N.X ≫
        tensorπ F.toIsFunctionAlgebra M N =
      A ◁ tensorπ F.toIsFunctionAlgebra M N ≫
        ModObj.smul (M := A) (X := (tensorObj F.toIsFunctionAlgebra M N).X) :=
  (Bimod.TensorBimod.whiskerLeft_π_actLeft (toBimod F.toIsFunctionAlgebra M)
    (toBimod F.toIsFunctionAlgebra N)).symm

omit [BraidedCategory C] [BalancedCategory C] [Preadditive C] [Linear ℂ C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- An `A`-linear map `f : A ⊗ Y ⟶ N` out of the free module is recovered from its
restriction `Y ⟶ N` to the generators `1 ⊗ Y` by acting with `A`. -/
theorem freeModule_generators_smul (N : Mod C A) (Y : C) (f : A ⊗ Y ⟶ N.X)
    (hf : ((α_ A A Y).inv ≫ MonObj.mul ▷ Y) ≫ f = A ◁ f ≫ ModObj.smul (M := A) (X := N.X)) :
    A ◁ ((λ_ Y).inv ≫ MonObj.one ▷ Y ≫ f) ≫ ModObj.smul (M := A) (X := N.X) = f := by
  have hu : A ◁ (λ_ Y).inv ≫ (α_ A (𝟙_ C) Y).inv ≫ (ρ_ A).hom ▷ Y = 𝟙 _ := by monoidal
  rw [whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, ← hf, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, MonObj.mul_one,
    reassoc_of% hu]

/-- For an `A`-linear `f : A ⊗ Y ⟶ N`, the projection `M ⊗ N ⟶ M ⊗_A N` on
`M ⊗ (A ⊗ Y)` factors through the generators: `m ⊗ (a ⊗ y) ↦ (m · a) ⊗ (1 ⊗ y)`, with the right
action `γ_M ∘ c_{M,A}` of `toBimod`. -/
theorem whiskerLeft_tensorπ_freeModule (M N : Mod C A) (Y : C) (f : A ⊗ Y ⟶ N.X)
    (hf : ((α_ A A Y).inv ≫ MonObj.mul ▷ Y) ≫ f = A ◁ f ≫ ModObj.smul (M := A) (X := N.X)) :
    M.X ◁ f ≫ tensorπ F.toIsFunctionAlgebra M N =
      (α_ M.X A Y).inv ≫ ((β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X)) ▷ Y ≫
        M.X ◁ ((λ_ Y).inv ≫ MonObj.one ▷ Y ≫ f) ≫ tensorπ F.toIsFunctionAlgebra M N := by
  have hc := coequalizer.condition
    ((toBimod F.toIsFunctionAlgebra M).actRight ▷ N.X)
    ((α_ _ _ _).hom ≫ M.X ◁ (toBimod F.toIsFunctionAlgebra N).actLeft)
  change ((β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X)) ▷ N.X ≫
      tensorπ F.toIsFunctionAlgebra M N =
    ((α_ _ _ _).hom ≫ M.X ◁ ModObj.smul (M := A) (X := N.X)) ≫
      tensorπ F.toIsFunctionAlgebra M N at hc
  rw [← whisker_exchange_assoc, hc]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    freeModule_generators_smul N Y f hf]

end BraidedCategory.Deequivariantization

namespace BraidedCategory.Deequivariantization

section Degenerate

/-- The identity twist of the symmetric category `ModuleCat ℂ`. -/
local instance moduleCatBalanced : BalancedCategory (ModuleCat.{0} ℂ) where
  twist X := Iso.refl X
  twist_naturality f := by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  twist_tensor X Y := by
    simp only [Iso.refl_hom, tensorHom_id, id_whiskerRight, Category.comp_id,
      SymmetricCategory.symmetry]

/-- `X ⊗ -` on `ModuleCat ℂ` is a left adjoint, so preserves colimits. -/
local instance moduleCatTensorLeftPreserves (X : ModuleCat.{0} ℂ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- `- ⊗ X` on `ModuleCat ℂ` preserves colimits (it is `X ⊗ -` via the braiding). -/
local instance moduleCatTensorRightPreserves (X : ModuleCat.{0} ℂ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The forgetful functor `Rep(1) ⥤ Vect`. -/
abbrev unitRepForget : FDRep ℂ Unit ⥤ ModuleCat.{0} ℂ :=
  Action.forget (FGModuleCat ℂ) Unit ⋙ ObjectProperty.ι (ModuleCat.isFG.{0} ℂ)

/-- The forgetful functor `Rep(1) ⥤ Vect` is full (every map is `1`-equivariant). -/
local instance unitRepForget_full : unitRepForget.Full where
  map_surjective {V W} f :=
    ⟨⟨ObjectProperty.homMk f, fun g => by
      obtain rfl : g = 1 := rfl
      simp only [map_one, End.one_def, Category.id_comp, Category.comp_id]⟩, rfl⟩

theorem unitRepForget_isFunctionAlgebra :
    IsFunctionAlgebra unitRepForget (𝟙_ (ModuleCat.{0} ℂ)) where
  full := inferInstance
  faithful := inferInstance
  linear := ⟨inferInstance, inferInstance⟩
  twist_eq _ := rfl
  mem := ⟨𝟙_ _, ⟨(Functor.Monoidal.εIso unitRepForget).symm⟩⟩
  mul_comm := by
    change (β_ _ _).hom ≫ (λ_ _).hom = (λ_ _).hom
    rw [braiding_leftUnitor, unitors_equal]
  finrank_simple V _ := by
    have : Module.Finite ℂ (unitRepForget.obj V) := (inferInstance : Module.Finite ℂ V)
    rw [(ModuleCat.homLinearEquiv (S := ℂ)).finrank_eq]
    exact Module.finrank_linearMap_self ℂ ℂ _
  separable := ⟨(λ_ _).inv, by
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [MonObj.mul]; monoidal_coherence)⟩

/-- `Fun(1) = 𝟙_` in `Vect`, with the trivial translation action. -/
def unitFunctionAlgebra : FunctionAlgebra unitRepForget (𝟙_ (ModuleCat.{0} ℂ)) where
  toIsFunctionAlgebra := unitRepForget_isFunctionAlgebra
  σ := 1
  isMonHom _ := by
    change IsMonHom (𝟙 _)
    infer_instance
  injective _ _ _ := rfl

/-- `C ≌ Mod_C(𝟙_)`, `X ↦ (X, λ_X)`. -/
abbrev unitModEquivalence : ModuleCat.{0} ℂ ≌ Mod (ModuleCat.{0} ℂ) (𝟙_ (ModuleCat.{0} ℂ)) where
  functor :=
    { obj X := ⟨X⟩
      map f := Mod.Hom.mk' f }
  inverse := Mod.forget _
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun M =>
    have h : M.mod.smul = (λ_ M.X).hom := by
      have h0 := M.mod.one_smul
      erw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp] at h0
      exact h0
    { hom := Mod.Hom.mk' (𝟙 M.X) (by
        erw [MonoidalLeftAction.actionHomRight_id, Category.comp_id, Category.id_comp]
        exact h.symm)
      inv := Mod.Hom.mk' (𝟙 M.X) (by
        erw [MonoidalLeftAction.actionHomRight_id, Category.comp_id, Category.id_comp]
        exact h)
      hom_inv_id := Mod.hom_ext _ _ (Category.id_comp _)
      inv_hom_id := Mod.hom_ext _ _ (Category.id_comp _) })
    (fun f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The one-component grading of a category by the trivial group. -/
def unitGrading : MonoidalCategory.GroupGrading Unit (ModuleCat.{0} ℂ) where
  component _ := ⊤
  isClosedUnderIsomorphisms _ := inferInstance
  containsZero _ := inferInstance
  hom_eq_zero h := absurd rfl h
  exists_iso_biproduct X :=
    letI : Unique (Finset.univ : Finset Unit) :=
      ⟨⟨⟨(), Finset.mem_univ _⟩⟩, fun _ => Subtype.ext rfl⟩
    ⟨Finset.univ, fun _ => X, fun _ => trivial,
      ⟨(biproductUniqueIso fun _ : (Finset.univ : Finset Unit) => X).symm⟩⟩
  tensor_mem _ _ := trivial

/-- Over `A = 𝟙_` the two actions on `M ⊗ 𝟙_ ⊗ N` agree, so `M ⊗ N ⟶ M ⊗_𝟙 N` is
invertible. -/
theorem unit_isIso_tensorπ (X Y : ModuleCat.{0} ℂ) :
    IsIso (tensorπ unitFunctionAlgebra.toIsFunctionAlgebra
      (unitModEquivalence.functor.obj X) (unitModEquivalence.functor.obj Y)) :=
  coequalizer.π_of_eq (by
    change ((β_ X (𝟙_ _)).hom ≫ (λ_ X).hom) ▷ Y = (α_ _ _ _).hom ≫ X ◁ (λ_ Y).hom
    rw [braiding_leftUnitor, triangle])

/-- The inverse of an equivariant isomorphism is equivariant. -/
theorem smul_inv_aux {C : Type*} [Category C] [MonoidalCategory C] {M a b : C}
    (sa : M ⊗ a ⟶ a) (sb : M ⊗ b ⟶ b) (p : a ⟶ b) (d : b ⟶ a) (h1 : sa ≫ p = M ◁ p ≫ sb)
    (h2 : p ≫ d = 𝟙 a) (h3 : d ≫ p = 𝟙 b) : sb ≫ d = M ◁ d ≫ sa :=
  calc sb ≫ d = M ◁ (d ≫ p) ≫ sb ≫ d := by rw [h3, whiskerLeft_id, Category.id_comp]
    _ = M ◁ d ≫ (M ◁ p ≫ sb) ≫ d := by simp only [whiskerLeft_comp, Category.assoc]
    _ = M ◁ d ≫ sa ≫ p ≫ d := by rw [← h1, Category.assoc]
    _ = M ◁ d ≫ sa := by rw [h2, Category.comp_id]

/-- `M ⊗ N ⟶ M ⊗_𝟙 N` is `𝟙_`-linear. -/
@[reassoc]
theorem unit_tensorπ_smul (X Y : ModuleCat.{0} ℂ) :
    (unitModEquivalence.functor.obj (X ⊗ Y)).mod.smul ≫ tensorπ
      unitFunctionAlgebra.toIsFunctionAlgebra (unitModEquivalence.functor.obj X)
        (unitModEquivalence.functor.obj Y) =
    (𝟙_ (ModuleCat.{0} ℂ)) ◁ tensorπ unitFunctionAlgebra.toIsFunctionAlgebra
        (unitModEquivalence.functor.obj X) (unitModEquivalence.functor.obj Y) ≫
      (tensorObj unitFunctionAlgebra.toIsFunctionAlgebra (unitModEquivalence.functor.obj X)
        (unitModEquivalence.functor.obj Y)).mod.smul := by
  have h := Bimod.TensorBimod.whiskerLeft_π_actLeft
    (toBimod unitFunctionAlgebra.toIsFunctionAlgebra (unitModEquivalence.functor.obj X))
    (toBimod unitFunctionAlgebra.toIsFunctionAlgebra (unitModEquivalence.functor.obj Y))
  refine Eq.trans ?_ h.symm
  change (λ_ (X ⊗ Y)).hom ≫ _ = (α_ _ _ _).inv ≫ (λ_ X).hom ▷ Y ≫ _
  rw [leftUnitor_tensor_hom, Category.assoc]
  rfl

/-- `e(X ⊗ Y) ≅ e(X) ⊗_𝟙 e(Y)`, the projection onto the coequalizer. -/
noncomputable def unitTensorIso (X Y : ModuleCat.{0} ℂ) :
    unitModEquivalence.functor.obj (X ⊗ Y) ≅
      tensorObj unitFunctionAlgebra.toIsFunctionAlgebra (unitModEquivalence.functor.obj X)
        (unitModEquivalence.functor.obj Y) := by
  have hI := unit_isIso_tensorπ X Y
  refine { hom := Mod.Hom.mk' (tensorπ unitFunctionAlgebra.toIsFunctionAlgebra
      (unitModEquivalence.functor.obj X) (unitModEquivalence.functor.obj Y)) ?_
           inv := Mod.Hom.mk' (inv (tensorπ unitFunctionAlgebra.toIsFunctionAlgebra
      (unitModEquivalence.functor.obj X) (unitModEquivalence.functor.obj Y)) (I := hI)) ?_
           hom_inv_id := Mod.hom_ext _ _ (IsIso.hom_inv_id (I := hI) _)
           inv_hom_id := Mod.hom_ext _ _ (IsIso.inv_hom_id (I := hI) _) }
  · exact unit_tensorπ_smul X Y
  · exact smul_inv_aux _ _ _ _ (unit_tensorπ_smul X Y) (IsIso.hom_inv_id (I := hI) _)
      (IsIso.inv_hom_id (I := hI) _)

/-- `M ⊗ N ⟶ M ⊗_𝟙 N` followed by `e(M ⊗ N) ≅ M ⊗_𝟙 N` inverted is the identity. -/
@[reassoc]
theorem unit_tensorπ_inv (X Y : ModuleCat.{0} ℂ) :
    tensorπ unitFunctionAlgebra.toIsFunctionAlgebra (unitModEquivalence.functor.obj X)
        (unitModEquivalence.functor.obj Y) ≫ (unitTensorIso X Y).inv.hom = 𝟙 _ := by
  change (unitTensorIso X Y).hom.hom ≫ _ = _
  rw [← Mod.comp_hom', Iso.hom_inv_id, Mod.id_hom']

/-- Degenerate (trivial group `G = 1`): the Tannakian grading of `Vect_1 = Mod_{Vect}(𝟙_)` on
the model `Vect`, one component; the model `Vect ≌ Mod_{Vect}(𝟙_)` is monoidal, with tensorator
the projection `M ⊗ N ⟶ M ⊗_𝟙 N`. -/
noncomputable def unitTannakianGrading :
    TannakianGrading unitFunctionAlgebra (ModuleCat.{0} ℂ) where
  toGroupGrading := unitGrading
  equivalence := unitModEquivalence
  map_add _ _ := rfl
  map_smul _ _ := rfl
  tensorIso := unitTensorIso
  unitIso := Iso.refl _
  tensorIso_natural {X X' Y Y'} f g := by
    rw [Mod.comp_hom', Mod.comp_hom', unit_tensorπ_inv_assoc]
    rfl
  tensorIso_assoc X Y Z := by
    rw [unit_tensorπ_inv, id_whiskerRight, Category.id_comp, Mod.comp_hom',
      unit_tensorπ_inv_assoc, unit_tensorπ_inv, whiskerLeft_id, Category.id_comp,
      unit_tensorπ_inv]
    exact (Category.comp_id _).symm
  tensorIso_leftUnitor X := by
    rw [Mod.comp_hom', unit_tensorπ_inv_assoc]
    change (λ_ X).hom = 𝟙 _ ▷ X ≫ (λ_ X).hom
    rw [id_whiskerRight, Category.id_comp]
  tensorIso_rightUnitor X := by
    rw [Mod.comp_hom', unit_tensorπ_inv_assoc]
    change (ρ_ X).hom = X ◁ 𝟙 _ ≫ (β_ X _).hom ≫ (λ_ X).hom
    rw [whiskerLeft_id, Category.id_comp, braiding_leftUnitor]
  component_iff g X := ⟨fun _ => by
    change (β_ _ X).hom ≫ (β_ X _).hom ≫ (λ_ X).hom = 𝟙 _ ▷ X ≫ (λ_ X).hom
    rw [SymmetricCategory.symmetry_assoc, id_whiskerRight, Category.id_comp],
    fun _ => trivial⟩

section IdentityAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {G : Type u₃} [Group G]

/-- The unit lax monoidal endofunctor has identity tensorator. -/
@[simp]
theorem unitLax_μ (Y Z : ModuleCat.{0} ℂ) :
    μ (𝟙_ (LaxMonoidalFunctor (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ))).toFunctor Y Z = 𝟙 _ :=
  rfl

/-- The unit lax monoidal endofunctor is the identity on morphisms. -/
@[simp]
theorem unitLax_map {Y Z : ModuleCat.{0} ℂ} (f : Y ⟶ Z) :
    (𝟙_ (LaxMonoidalFunctor (ModuleCat.{0} ℂ) (ModuleCat.{0} ℂ))).map f = f :=
  rfl

/-- The tensorator of the identity action has identity components. -/
@[simp]
theorem identityAction_μ_app (g h : G) (X : ModuleCat.{0} ℂ) :
    (μ (MonoidalCategory.TensorAction.identityAction ℂ G (ModuleCat.{0} ℂ)).action ⟨g⟩
      ⟨h⟩).hom.app X = 𝟙 _ :=
  rfl

/-- The inverse tensorator of the identity action has identity components. -/
@[simp]
theorem identityAction_δ_app (g h : G) (X : ModuleCat.{0} ℂ) :
    (δ (MonoidalCategory.TensorAction.identityAction ℂ G (ModuleCat.{0} ℂ)).action ⟨g⟩
      ⟨h⟩).hom.app X = 𝟙 _ :=
  rfl

/-- Each `T_g` of the identity action has identity tensorator. -/
@[simp]
theorem identityAction_obj_μ (g : G) (Y Z : ModuleCat.{0} ℂ) :
    μ ((MonoidalCategory.TensorAction.identityAction ℂ G (ModuleCat.{0} ℂ)).action.obj
      ⟨g⟩).toFunctor Y Z = 𝟙 _ :=
  rfl

/-- Each `T_g` of the identity action is the identity on morphisms. -/
@[simp]
theorem identityAction_obj_map (g : G) {Y Z : ModuleCat.{0} ℂ} (f : Y ⟶ Z) :
    ((MonoidalCategory.TensorAction.identityAction ℂ G (ModuleCat.{0} ℂ)).action.obj
      ⟨g⟩).map f = f :=
  rfl

/-- The identity action sends every morphism of `G` to the identity. -/
@[simp]
theorem identityAction_map_app {g h : Discrete G} (f : g ⟶ h) (X : ModuleCat.{0} ℂ) :
    ((MonoidalCategory.TensorAction.identityAction ℂ G (ModuleCat.{0} ℂ)).action.map
      f).hom.app X = 𝟙 _ :=
  rfl

end IdentityAction

end Degenerate

end BraidedCategory.Deequivariantization

end CategoryTheory
