import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.Fusion.Integral
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

section

universe u v

open CategoryTheory Limits MonoidalCategory

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace CategoryTheory.FusionExamplesSanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- `X ⊗ Y` is zero when `X` or `Y` is. -/
theorem isZero_tensor {X Y : C} (h : IsZero X ∨ IsZero Y) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero]
  rcases h with h | h
  · rw [← id_whiskerRight, h.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
  · rw [← MonoidalCategory.whiskerLeft_id, h.eq_of_src (𝟙 Y) 0,
      MonoidalPreadditive.whiskerLeft_zero]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- An object isomorphic to a biproduct over a one-element index is isomorphic to its
single summand. -/
theorem nonempty_iso_of_card_eq_one {J : Type} [Fintype J] {f : J → C} {_ : HasBiproduct f}
    {X : C} (e : X ≅ ⨁ f) (j : J) (hJ : Fintype.card J = 1) : Nonempty (X ≅ f j) := by
  have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp hJ.le
  let : Unique J := { default := j, uniq := fun _ => Subsingleton.elim _ _ }
  exact ⟨e ≪≫ biproductUniqueIso f⟩

end CategoryTheory.FusionExamplesSanity

open CategoryTheory.FusionExamplesSanity

namespace CategoryTheory

/-- In `Vec_G`, `V_g ⊗ V_h` is concentrated in degree `gh`: its component in every other degree is
zero (so `V_g ⊗ V_h ≅ V_{gh}`, not `V_{hg}`).
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.isZero_tensor_simple_apply (k : Type u) [Field k] {G : Type} [Group G]
    [Finite G] [DecidableEq G] (g h x : G) (hx : x ≠ g * h) :
    IsZero ((GrFGModuleCat.simple k g ⊗ GrFGModuleCat.simple k h) (Additive.ofMul x)) := by
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.Monoidal.tensorObj_ext (X₁ := GrFGModuleCat.simple k g)
    (X₂ := GrFGModuleCat.simple k h) _ _ (fun i₁ i₂ hi => IsZero.eq_of_src (isZero_tensor ?_) _ _)
  by_cases h₁ : i₁ = Additive.ofMul g
  · right
    have h₂ : i₂ ≠ Additive.ofMul h := by
      intro h₂
      rw [h₁, h₂, ← ofMul_mul] at hi
      exact hx (Additive.ofMul.injective hi).symm
    exact (GradedObject.isInitialSingleObjApply _ _ _ h₂).isZero
  · left
    exact (GradedObject.isInitialSingleObjApply _ _ _ h₁).isZero

open GradedObject.Monoidal in
/-- Test (`G` trivial): evaluation at the unique degree is a monoidal equivalence
`GrFGModuleCat k Unit ≌ FGModuleCat k` (`Vec_G = Vec_k`).
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.unit_test (k : Type u) [Field k] :
    (GradedObject.eval (0 : Additive Unit) : GrFGModuleCat k Unit ⥤ FGModuleCat k).IsEquivalence ∧
      Nonempty (GradedObject.eval (0 : Additive Unit) :
        GrFGModuleCat k Unit ⥤ FGModuleCat k).Monoidal := by
  have hF :
    (GradedObject.eval (0 : Additive Unit) : GrFGModuleCat k Unit ⥤ FGModuleCat k).Faithful :=
    ⟨fun {_ _ _ _} h => GradedObject.hom_ext _ _ fun _ => h⟩
  have hFu : (GradedObject.eval (0 : Additive Unit) : GrFGModuleCat k Unit ⥤ FGModuleCat k).Full :=
    ⟨fun {_ _} f => ⟨fun _ => f, rfl⟩⟩
  have hE :
    (GradedObject.eval (0 : Additive Unit) : GrFGModuleCat k Unit ⥤ FGModuleCat k).EssSurj :=
    ⟨fun A => ⟨fun _ => A, ⟨Iso.refl _⟩⟩⟩
  refine ⟨{ }, ⟨Functor.CoreMonoidal.toMonoidal
      { εIso := eqToIso (if_pos rfl).symm
        μIso := fun X Y =>
          { hom := ιTensorObj X Y 0 0 0 (add_zero 0)
            inv := tensorObjDesc fun _ _ _ => 𝟙 (X 0 ⊗ Y 0)
            hom_inv_id := ι_tensorObjDesc _ _ _ _
            inv_hom_id := tensorObj_ext _ _ fun _ _ _ => by
              erw [ι_tensorObjDesc_assoc, Category.id_comp] }
        μIso_hom_natural_left := fun f X' => by
          erw [ι_tensorHom, tensorHom_id]; rfl
        μIso_hom_natural_right := fun X' f => by
          erw [ι_tensorHom, id_tensorHom]; rfl
        associativity := fun X Y Z => by
          erw [← ιTensorObj₃'_eq_assoc X Y Z 0 0 0 0 (by rfl) 0 (add_zero 0),
            ιTensorObj₃'_associator_hom, ιTensorObj₃_eq X Y Z 0 0 0 0 (by rfl) 0 (add_zero 0)]
          rfl
        left_unitality := fun X => by
          have e₀ : (λ_ X).inv 0 ≫ (λ_ X).hom 0 = 𝟙 _ := congrFun (λ_ X).inv_hom_id 0
          refine (((Iso.inv_comp_eq _).mp ?_).trans (Category.comp_id _)).symm
          exact e₀
        right_unitality := fun X => by
          have e₀ : (ρ_ X).inv 0 ≫ (ρ_ X).hom 0 = 𝟙 _ := congrFun (ρ_ X).inv_hom_id 0
          refine (((Iso.inv_comp_eq _).mp ?_).trans (Category.comp_id _)).symm
          exact e₀ }⟩⟩

/-- Simplicity check: `V_g` is nonzero in degree `g` (its component there is the line `k`).
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.not_isZero_simple_apply (k : Type u) [Field k] {G : Type} [DecidableEq G]
    (g : G) : ¬ IsZero (GrFGModuleCat.simple k g (Additive.ofMul g)) := fun h => by
  have h₁ : IsZero (𝟙_ (FGModuleCat k)) := h.of_iso (GradedObject.singleObjApplyIso _ _).symm
  have h₂ := ((ModuleCat.isFG k).ι.map_isZero h₁)
  rw [ModuleCat.isZero_iff_subsingleton] at h₂
  exact not_subsingleton k h₂

open Polynomial in
/-- Non-instance: the regular bimodule of `k[X]` (infinite-dimensional, though finitely generated
over `k[X]`) is not finite-dimensional.
Catalogue: qt-con-category-of-bimodules-over-a-semisimple-algebra. -/
theorem _root_.AlgCat.Bimodules.not_isFiniteDimensional_polynomial (k : Type u) [Field k] :
    ¬ AlgCat.Bimodules.isFiniteDimensional k k[X] (𝟙_ (AlgCat.Bimodules k k[X])) :=
  fun h => Polynomial.not_finite (R := k) h

open scoped TensorProduct in
/-- `dim_k (M ⊗_A N) ≤ dim_k M · dim_k N` for finite-dimensional bimodules (`⊗_A` is a quotient of
`⊗_k`).
Catalogue: qt-con-category-of-bimodules-over-a-semisimple-algebra. -/
theorem _root_.AlgCat.FDBimodules.finrank_tensor_le (k : Type u) [Field k] (A : Type u) [Ring A]
    [Algebra k A] [FiniteDimensional k A] (M N : AlgCat.FDBimodules k A) :
    Module.finrank k (M ⊗ N).obj.X ≤ Module.finrank k M.obj.X * Module.finrank k N.obj.X := by
  have : Module.Finite k M.obj.X := M.property
  have : Module.Finite k N.obj.X := N.property
  have e : Function.Surjective (coequalizer.π (M.obj.actRight ▷ N.obj.X)
      ((α_ _ _ _).hom ≫ M.obj.X ◁ N.obj.actLeft)).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact (LinearMap.finrank_le_finrank_of_surjective (M := M.obj.X ⊗[k] N.obj.X) e).trans
    Module.finrank_tensorProduct.le

open scoped TensorProduct in
/-- On a `k`-`k`-bimodule the left action of `c : k` is scalar multiplication by `c`. -/
theorem _root_.AlgCat.Bimodules.actLeft_apply_self (k : Type u) [Field k] (M : AlgCat.Bimodules k k)
    (c : k) (x : M.X) : M.actLeft.hom (c ⊗ₜ x) = c • x := by
  have h := congrArg (fun f => f.hom (c ⊗ₜ x)) M.one_actLeft
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply] at h
  exact h

open scoped TensorProduct in
/-- On a `k`-`k`-bimodule the right action of `c : k` is scalar multiplication by `c`. -/
theorem _root_.AlgCat.Bimodules.actRight_apply_self (k : Type u) [Field k]
    (M : AlgCat.Bimodules k k)
    (c : k) (x : M.X) : M.actRight.hom (x ⊗ₜ c) = c • x := by
  have h := congrArg (fun f => f.hom (x ⊗ₜ c)) M.actRight_one
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply] at h
  exact h

/-- A `k`-module as a `k`-`k`-bimodule, both actions scalar multiplication. -/
noncomputable def _root_.AlgCat.Bimodules.ofModuleSelf (k : Type u) [Field k]
    (V : ModuleCat.{u} k) :
    AlgCat.Bimodules k k :=
  show Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (_root_.AlgCat.of k k)) _ from
  { X := V
    actLeft := (λ_ V).hom
    one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
    left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : k) (x : V) =>
      show (a * b) • x = a • b • x from mul_smul _ _ _
    actRight := (ρ_ V).hom
    actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
    right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (x : V) (a b : k) =>
      show (a * b) • x = b • a • x by rw [mul_comm, mul_smul]
    middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : k) (x : V) (b : k) =>
      show b • a • x = a • b • x from smul_comm _ _ _ }

/-- The underlying vector space of a finite-dimensional `k`-`k`-bimodule. -/
noncomputable def _root_.AlgCat.FDBimodules.forgetSelf (k : Type u) [Field k] :
    AlgCat.FDBimodules k k ⥤ FGModuleCat.{u} k :=
  (ModuleCat.isFG k).lift ((AlgCat.Bimodules.isFiniteDimensional k k).ι ⋙ Bimod.forget _)
    fun M => M.property

/-- `AlgCat.FDBimodules.forgetSelf` is faithful. -/
instance (k : Type u) [Field k] : (AlgCat.FDBimodules.forgetSelf k).Faithful where
  map_injective h := ObjectProperty.hom_ext _ <| Bimod.Hom.ext <| congrArg (fun φ => φ.hom) h

open scoped TensorProduct in
/-- `AlgCat.FDBimodules.forgetSelf` is full (every linear map commutes with the actions,
which are scalar multiplication). -/
instance (k : Type u) [Field k] : (AlgCat.FDBimodules.forgetSelf k).Full where
  map_surjective {M N} f := ⟨ObjectProperty.homMk
    { hom := f.hom
      left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun (c : k) x =>
        (congrArg f.hom.hom (AlgCat.Bimodules.actLeft_apply_self k M.obj c x)).trans
          ((map_smul f.hom.hom c x).trans (AlgCat.Bimodules.actLeft_apply_self k N.obj c _).symm)
      right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun x (c : k) =>
        (congrArg f.hom.hom (AlgCat.Bimodules.actRight_apply_self k M.obj c x)).trans
          ((map_smul f.hom.hom c x).trans
            (AlgCat.Bimodules.actRight_apply_self k N.obj c _).symm) }, rfl⟩

/-- `AlgCat.FDBimodules.forgetSelf` is essentially surjective. -/
instance (k : Type u) [Field k] : (AlgCat.FDBimodules.forgetSelf k).EssSurj where
  mem_essImage V := ⟨⟨AlgCat.Bimodules.ofModuleSelf k V.obj, V.property⟩, ⟨Iso.refl _⟩⟩

/-- Test (a single simple block, `A = k`): finite-dimensional `k`-`k`-bimodules are
finite-dimensional vector spaces, `AlgCat.FDBimodules k k ≌ FGModuleCat k` (by the forgetful
functor; both actions are forced to be scalar multiplication).
Catalogue: qt-con-category-of-bimodules-over-a-semisimple-algebra. -/
theorem _root_.AlgCat.FDBimodules.nonempty_equivalence_self (k : Type u) [Field k] :
    Nonempty (AlgCat.FDBimodules k k ≌ FGModuleCat.{u} k) :=
  have : (AlgCat.FDBimodules.forgetSelf k).IsEquivalence := { }
  ⟨(AlgCat.FDBimodules.forgetSelf k).asEquivalence⟩

/-- In the groupoid category, `δ_a ⊗ δ_b` is concentrated in degree `a ∘ b = b ≫ a`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem Groupoid.isZero_convolution_single_apply (k : Type u) [Field k] {G : Type}
    [Groupoid.{0} G] [Finite G] [∀ x y : G, Finite (x ⟶ y)] [DecidableEq (Groupoid.Arrows G)]
    {x y z : G} (a : y ⟶ z) (b : x ⟶ y) (f : Groupoid.Arrows G) (hf : f ≠ ⟨x, z, b ≫ a⟩) :
    IsZero (Groupoid.convolution ((GradedObject.single ⟨y, z, a⟩).obj (𝟙_ (FGModuleCat k)))
      ((GradedObject.single ⟨x, y, b⟩).obj (𝟙_ (FGModuleCat k))) f) := by
  obtain ⟨x', z', f'⟩ := f
  rw [IsZero.iff_id_eq_zero]
  refine Sigma.hom_ext _ _ (fun ⟨⟨y', g₁, g₂⟩, hp⟩ => IsZero.eq_of_src (isZero_tensor ?_) _ _)
  by_cases h₁ : (⟨y', z', g₂⟩ : Groupoid.Arrows G) = ⟨y, z, a⟩
  · by_cases h₂ : (⟨x', y', g₁⟩ : Groupoid.Arrows G) = ⟨x, y, b⟩
    · cases h₁
      cases h₂
      exact (hf (congrArg (fun g => (⟨x, z, g⟩ : Groupoid.Arrows G)) hp).symm).elim
    · exact Or.inr (GradedObject.isInitialSingleObjApply _ _ _ h₂).isZero
  · exact Or.inl (GradedObject.isInitialSingleObjApply _ _ _ h₁).isZero

open Classical in
/-- Left unit law away from degree `a`: `𝟙 ⊗ δ_a` vanishes in every degree `f ≠ a` (a unit that
is nonzero off the identities would put `δ_{g ∘ a}` there).
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem Groupoid.isZero_convolution_convolutionUnit_single_apply (k : Type u) [Field k] {G : Type}
    [Groupoid.{0} G] [Finite G] [∀ x y : G, Finite (x ⟶ y)] {x y : G} (a : x ⟶ y)
    (f : Groupoid.Arrows G) (hf : f ≠ ⟨x, y, a⟩) :
    IsZero (Groupoid.convolution Groupoid.convolutionUnit
      ((GradedObject.single ⟨x, y, a⟩).obj (𝟙_ (FGModuleCat k))) f) := by
  obtain ⟨x', z', f'⟩ := f
  rw [IsZero.iff_id_eq_zero]
  refine Sigma.hom_ext _ _ (fun ⟨⟨y', g₁, g₂⟩, hp⟩ => IsZero.eq_of_src (isZero_tensor ?_) _ _)
  by_cases h₂ : (⟨x', y', g₁⟩ : Groupoid.Arrows G) = ⟨x, y, a⟩
  · left
    simp only [Groupoid.convolutionUnit]
    rw [if_neg]
    · exact initialIsInitial.isZero
    · rintro ⟨w, hw⟩
      cases hw
      simp only [Category.comp_id] at hp
      rw [← hp] at hf
      exact hf h₂
  · exact Or.inr (GradedObject.isInitialSingleObjApply _ _ _ h₂).isZero

/-- Degenerate case: for the empty groupoid every object of the category is zero.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem Groupoid.isZero_of_isEmpty (k : Type u) [Field k] {G : Type} [Groupoid.{0} G]
    [IsEmpty G] (V : Groupoid.GradedVec k G) : IsZero V :=
  ⟨fun _ => ⟨⟨⟨fun f => isEmptyElim f.1⟩, fun _ => GradedObject.hom_ext _ _ fun f =>
      isEmptyElim f.1⟩⟩, fun _ => ⟨⟨⟨fun f => isEmptyElim f.1⟩, fun _ =>
      GradedObject.hom_ext _ _ fun f => isEmptyElim f.1⟩⟩⟩

/-- The arrows of the one-object groupoid `SingleObj H` are the elements of `H`
(`Additive H` being the degree type of `GrFGModuleCat k H`). -/
def Groupoid.singleObjArrowsEquiv (H : Type) [Group H] :
    Groupoid.Arrows (SingleObj H) ≃ Additive H where
  toFun f := Additive.ofMul f.2.2
  invFun a := ⟨SingleObj.star H, SingleObj.star H, Additive.toMul a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `SingleObj H` has one object. -/
instance (H : Type) : Finite (SingleObj H) := inferInstanceAs (Finite Unit)

/-- The hom-sets of `SingleObj H` are `H`. -/
instance (H : Type) [Monoid H] [Finite H] (x y : SingleObj H) : Finite (x ⟶ y) :=
  inferInstanceAs (Finite H)

open GradedObject.Monoidal Classical in
/-- Test (one-object groupoid): reindexing along `Arrows (SingleObj H) ≃ H` is an equivalence
`Groupoid.GradedVec k (SingleObj H) ≌ GrFGModuleCat k H` that carries the convolution to the
tensor product of `Vec_H`, the convolution unit to `𝟙`, and `δ_a` to
`V_a = GrFGModuleCat.simple k a` (object level: the groupoid category has no monoidal structure
here).
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem Groupoid.singleObj_test (k : Type u) [Field k] (H : Type) [Group H] [Finite H] :
    ∃ E : Groupoid.GradedVec k (SingleObj H) ≌ CategoryTheory.GrFGModuleCat k H,
      (∀ V W : Groupoid.GradedVec k (SingleObj H), Nonempty
        (E.functor.obj (Groupoid.convolution V W) ≅ E.functor.obj V ⊗ E.functor.obj W)) ∧
      Nonempty (E.functor.obj (Groupoid.convolutionUnit (k := k) (G := SingleObj H)) ≅
        𝟙_ (CategoryTheory.GrFGModuleCat k H)) ∧
      ∀ a : H, Nonempty (E.functor.obj ((GradedObject.single
        (⟨SingleObj.star H, SingleObj.star H, a⟩ : Groupoid.Arrows (SingleObj H))).obj (𝟙_ _)) ≅
          GrFGModuleCat.simple k a) := by
  refine ⟨GradedObject.comapEquiv (FGModuleCat.{u} k) (Groupoid.singleObjArrowsEquiv H),
    fun V W => ?_, ?_, fun a => ?_⟩
  · let V' : CategoryTheory.GrFGModuleCat k H := fun a =>
      V ((Groupoid.singleObjArrowsEquiv H).symm a)
    let W' : CategoryTheory.GrFGModuleCat k H := fun a =>
      W ((Groupoid.singleObjArrowsEquiv H).symm a)
    refine ⟨GradedObject.isoMk _ _ fun a =>
      { hom := Sigma.desc fun p => ιTensorObj V' W'
          (Additive.ofMul p.1.2.2) (Additive.ofMul p.1.2.1) a ?_
        inv := tensorObjDesc fun i j h => Sigma.ι (fun p : {p : Σ y : SingleObj H,
            (SingleObj.star H ⟶ y) × (y ⟶ SingleObj.star H) //
              p.2.1 ≫ p.2.2 = Additive.toMul a} =>
            V ⟨_, _, p.1.2.2⟩ ⊗ W ⟨_, _, p.1.2.1⟩)
          ⟨⟨SingleObj.star H, Additive.toMul j, Additive.toMul i⟩, ?_⟩
        hom_inv_id := Sigma.hom_ext _ _ fun _ => by
          erw [Sigma.ι_desc_assoc, ι_tensorObjDesc, Category.comp_id]
          rfl
        inv_hom_id := tensorObj_ext _ _ fun _ _ _ => by
          erw [ι_tensorObjDesc_assoc, Sigma.ι_desc, Category.comp_id]
          rfl }⟩
    · obtain ⟨⟨_, f, g⟩, hp⟩ := p
      exact (ofMul_mul g f).symm.trans
        (congrArg Additive.ofMul ((SingleObj.comp_as_mul H f g).symm.trans hp))
    · rw [SingleObj.comp_as_mul, ← toMul_add, h]
  · refine ⟨GradedObject.isoMk _ _ fun a => ?_⟩
    change @ite _ (_ ∈ Set.range _) (Classical.propDecidable _) (𝟙_ _) (⊥_ _) ≅ _
    by_cases ha : a = 0
    · subst ha
      rw [if_pos ⟨SingleObj.star H, rfl⟩]
      exact tensorUnit₀.symm
    · rw [if_neg]
      · exact initialIsInitial.uniqueUpToIso (isInitialTensorUnitApply a ha)
      · rintro ⟨_, hx⟩
        exact ha (congrArg (Groupoid.singleObjArrowsEquiv H) hx).symm
  · refine ⟨GradedObject.isoMk _ _ fun i => ?_⟩
    by_cases hi : i = Additive.ofMul a
    · subst hi
      exact GradedObject.singleObjApplyIsoOfEq _ _ _ rfl ≪≫
        (GradedObject.singleObjApplyIsoOfEq _ _ _ rfl).symm
    · exact (GradedObject.isInitialSingleObjApply _ _ _
        fun h : (Groupoid.singleObjArrowsEquiv H).symm i =
            ⟨SingleObj.star H, SingleObj.star H, a⟩ =>
          hi (congrArg (Groupoid.singleObjArrowsEquiv H) h)).uniqueUpToIso
          (GradedObject.isInitialSingleObjApply _ _ _ hi)

section FiniteDirectSums

/-- Finite direct sums are found on `Vec_G`, for every field and every index type.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.hasFiniteBiproducts (k : Type u) [Field k] (G : Type) :
    HasFiniteBiproducts (GrFGModuleCat k G) :=
  inferInstance

/-- The case `ℤ/2` over `ℚ`.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.hasFiniteBiproducts_zmod_two :
    HasFiniteBiproducts (GrFGModuleCat ℚ (Multiplicative (ZMod 2))) :=
  inferInstance

/-- The type of a `G`-grading of `Vec_G` (`MonoidalCategory.Grading`, which asks for finite
direct sums in its binders) elaborates with nothing supplied explicitly.
Catalogue: rt-def-g-graded-tensor-category. -/
def GrFGModuleCat.GradingType (k : Type u) [Field k] (G : Type) [Group G] [Finite G] :
    Type (u + 1) :=
  MonoidalCategory.Grading (GrFGModuleCat k G) G

/-- The direct sum `⊕_{g ∈ G} V_g` of the simple objects of `Vec_G` (the regular object) exists
and is not a zero object: the direct sums registered are those of the category, not of a
degenerate one.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.not_isZero_biproduct_simple (k : Type u) [Field k] (G : Type) [Group G]
    [Finite G] [DecidableEq G] : ¬ IsZero (⨁ fun g : G => GrFGModuleCat.simple k g) := by
  intro h
  have hg : IsZero (GrFGModuleCat.simple k (1 : G)) := by
    rw [IsZero.iff_id_eq_zero]
    have e := biproduct.ι_π_self (fun g : G => GrFGModuleCat.simple k g) 1
    refine e.symm.trans ?_
    rw [h.eq_of_tgt (biproduct.ι (fun g : G => GrFGModuleCat.simple k g) 1) 0, zero_comp]
  refine GrFGModuleCat.not_isZero_simple_apply k (1 : G) ?_
  rw [IsZero.iff_id_eq_zero]
  exact congrFun ((IsZero.iff_id_eq_zero _).1 hg) (Additive.ofMul 1)

end FiniteDirectSums

end CategoryTheory

namespace AffineSl2

/-- Test (`l = 1`): `V_1 ⊗ V_1 ≅ V_0` and `V_0 ⊗ V_1 ≅ V_1`.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem VerlindeCategory.level_one (S : VerlindeCategory.{u} 1) :
    Nonempty (S.V 1 ⊗ S.V 1 ≅ S.V 0) ∧ Nonempty (S.V 0 ⊗ S.V 1 ≅ S.V 1) :=
  ⟨nonempty_iso_of_card_eq_one (S.fusion 1 1) ⟨0, ⟨0, by decide⟩⟩
      (by rw [Fintype.card_sigma]; decide),
    nonempty_iso_of_card_eq_one (S.fusion 0 1) ⟨1, ⟨0, by decide⟩⟩
      (by rw [Fintype.card_sigma]; decide)⟩

/-- At level `2` the top simple `V_2` is a simple current: `V_2 ⊗ V_2 ≅ V_0` (the truncation
`m ≤ l − |i + j − l|`).
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem VerlindeCategory.level_two_top (S : VerlindeCategory.{u} 2) :
    Nonempty (S.V 2 ⊗ S.V 2 ≅ S.V 0) :=
  nonempty_iso_of_card_eq_one (S.fusion 2 2) ⟨0, ⟨0, by decide⟩⟩
    (by rw [Fintype.card_sigma]; decide)

/-- Parity: at level `2`, `V_1 ⊗ V_1 = V_0 ⊕ V_2` has no `V_1` summand and one `V_2` summand.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem fusionCoeff_two_one_one : fusionCoeff 2 1 1 1 = 0 ∧ fusionCoeff 2 1 1 2 = 1 := by
  decide

/-- Degenerate case `l = 0`: every simple object is the unit.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem VerlindeCategory.level_zero (S : VerlindeCategory.{u} 0) (X : S.C) [Simple X] :
    Nonempty (X ≅ 𝟙_ S.C) := by
  obtain ⟨i, ⟨e⟩⟩ := S.exists_iso X inferInstance
  obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  exact ⟨e ≪≫ S.unitIso⟩

/-- Pinning at `l = 1`: `θ_{V_1}² = −1` (`θ_1 = q^{3/2} = i` at `q = e^{πi/3}`), which fails in
`Vec_{ℤ/2}` with trivial associator, where every ribbon twist of `V_1` is `±1`.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem VerlindeCategory.twist_V_one_sq (S : VerlindeCategory.{u} 1) :
    (BalancedCategory.twist (S.V 1)).hom ≫ (BalancedCategory.twist (S.V 1)).hom = -𝟙 (S.V 1) := by
  rw [S.twist_eq, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    ← neg_one_smul ℂ (𝟙 (S.V 1))]
  congr 1
  rw [QuantumSl2.qPow, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
  congr 1
  have h₁ : ((1 : Fin 2) : ℕ) = 1 := rfl
  simp only [h₁, Nat.cast_one]
  ring

end AffineSl2

namespace CategoryTheory.FusionExamplesSanity.SemionPrep

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Case analysis on `ZMod 2`. -/
theorem zmod_two_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) (x : ZMod 2) : P x := by
  fin_cases x
  exacts [h0, h1]

/-- `i^k` for `k ∈ ℤ/4`. -/
noncomputable def ipow (k : ZMod 4) : ℂ := Complex.I ^ k.val

theorem ipow_add (a b : ZMod 4) : ipow (a + b) = ipow a * ipow b := by
  rw [ipow, ipow, ipow, ← pow_add, ZMod.val_add,
    ← pow_eq_pow_mod (a.val + b.val) Complex.I_pow_four]

theorem ipow_zero : ipow 0 = 1 := by
  simp [ipow]

/-- Complex matrices between finite label sets: `Vec_ℂ` with chosen bases. -/
structure HMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [instance] HMat.fintype HMat.decEq

namespace HMat

instance : Category HMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : HMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : HMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : HMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

instance (X Y : HMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι ℂ))

instance (X Y : HMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (Matrix X.ι Y.ι ℂ))

@[simp] theorem add_apply {X Y : HMat} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
@[simp] theorem zero_apply {X Y : HMat} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem smul_apply {X Y : HMat} (c : ℂ) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl

instance : Preadditive HMat where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : Linear ℂ HMat where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : HMat) : HMat := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : HMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : HMat}

/-- The Kronecker product of matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

@[simp] theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

theorem kron_id (X Y : HMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The signed permutation matrix `e_a ↦ i^{s a} e_{e a}`. -/
def sperm (e : X.ι → Y.ι) (s : X.ι → ZMod 4) : X ⟶ Y :=
  fun a b => if e a = b then ipow (s a) else 0

theorem sperm_comp_apply (e : X.ι → Y.ι) (s : X.ι → ZMod 4) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (sperm e s ≫ f) a c = ipow (s a) * f (e a) c := by
  rw [comp_apply]
  simp [sperm]

theorem comp_sperm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (s : Y.ι → ZMod 4) (a : X.ι) (c : Z.ι) :
    (f ≫ sperm e s) a c = f a (e' c) * ipow (s (e' c)) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [sperm, mul_ite, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sperm_comp_sperm (e : X.ι → Y.ι) (s : X.ι → ZMod 4) (e' : Y.ι → Z.ι)
    (s' : Y.ι → ZMod 4) : sperm e s ≫ sperm e' s' = sperm (e' ∘ e) (fun a => s a + s' (e a)) := by
  ext a c
  rw [sperm_comp_apply]
  simp only [sperm, Function.comp, ipow_add]
  split_ifs <;> simp

theorem kron_sperm (e : X.ι → Y.ι) (s : X.ι → ZMod 4) (e' : X'.ι → Y'.ι) (s' : X'.ι → ZMod 4) :
    kron (sperm e s) (sperm e' s') =
      sperm (Prod.map e e') (fun p : X.ι × X'.ι => s p.1 + s' p.2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, sperm, Prod.map, Prod.mk.injEq, ipow_add]
  split_ifs <;> simp_all

theorem id_eq_sperm (X : HMat) : 𝟙 X = sperm id (fun _ => 0) := by
  ext a b
  rw [id_apply]
  simp [sperm, ipow_zero]

theorem sperm_eq {e e' : X.ι → Y.ι} {s s' : X.ι → ZMod 4} (he : ∀ a, e a = e' a)
    (hs : ∀ a, s a = s' a) : sperm e s = sperm e' s' := by
  rw [funext he, funext hs]

/-- The linear map `v ↦ v ᵥ* f` of a matrix. -/
def lin {X Y : HMat} (f : X ⟶ Y) : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ) :=
  Matrix.toLin' (Matrix.transpose (show Matrix X.ι Y.ι ℂ from f))

/-- `HMat ⥤ FGModuleCat ℂ`, `X ↦ ℂ^X.ι`. -/
def toFG : HMat ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ (X.ι → ℂ)
  map f := FGModuleCat.ofHom (lin f)
  map_id X := by
    ext1
    change lin (1 : Matrix X.ι X.ι ℂ) = LinearMap.id
    rw [lin, Matrix.transpose_one, Matrix.toLin'_one]
  map_comp {X Y Z} f g := by
    ext1
    change Matrix.toLin' (Matrix.transpose
      ((show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g))) = lin g ∘ₗ lin f
    rw [lin, lin, Matrix.transpose_mul, Matrix.toLin'_mul]

/-- `toFG` is fully faithful. -/
def toFGFullyFaithful : toFG.FullyFaithful where
  preimage {X Y} φ := show Matrix X.ι Y.ι ℂ from
    Matrix.transpose (LinearMap.toMatrix' (φ.hom.hom : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ)))
  map_preimage {X Y} φ := by
    ext1
    exact (congrArg Matrix.toLin' (Matrix.transpose_transpose _)).trans
      (Matrix.toLin'_toMatrix' _)
  preimage_map {X Y} f := by
    change Matrix.transpose (LinearMap.toMatrix' (lin f)) = f
    rw [lin, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]

instance : toFG.Full := toFGFullyFaithful.full

instance : toFG.Faithful := toFGFullyFaithful.faithful

instance : toFG.EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank ℂ V)⟩,
    ⟨((Module.finBasis ℂ V).equivFun.toFGModuleCatIso).symm⟩⟩

instance : toFG.IsEquivalence where

instance : HasFiniteProducts HMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toFG⟩

instance : Abelian HMat := abelianOfEquivalence toFG

/-- The permutation matrix of a map of labels. -/
def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) : perm e ≫ perm e' = perm (e' ∘ e) := by
  ext a c
  rw [comp_apply, Finset.sum_eq_single (e a)]
  · simp [perm]
  · intro b _ hb
    simp [perm, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem perm_id (X : HMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

/-- The isomorphism given by a bijection of labels. -/
def permIso' (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : X ≅ Y where
  hom := perm e
  inv := perm e'
  hom_inv_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₁)
  inv_hom_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₂)

theorem sum_unit (φ : unitObj.ι → ℂ) : ∑ x, φ x = φ PUnit.unit :=
  Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
    (fun h => absurd (Finset.mem_univ _) h)

theorem hom_sum_apply {J : Type*} {X Y : HMat} (s : Finset J) (g : J → (X ⟶ Y)) (a : X.ι)
    (b : Y.ι) : (∑ j ∈ s, g j) a b = ∑ j ∈ s, g j a b :=
  Matrix.sum_apply a b s g

end HMat

/-- An object of the semion category: basis labels with a degree in `ℤ/2`. -/
structure SMat where
  /-- The underlying labelled space. -/
  X : HMat
  /-- The degree of each basis vector. -/
  deg : X.ι → ZMod 2

namespace SMat

open HMat

/-- The degree-preserving matrices. -/
def graded (X Y : SMat) : Submodule ℂ (X.X ⟶ Y.X) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [HMat.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [HMat.smul_apply, hf a b h, mul_zero]

instance : Category.{1} SMat where
  Hom X Y := ULift.{1} (graded X Y)
  id X := ⟨⟨𝟙 X.X, fun a b h => by
    rw [HMat.id_apply, if_neg fun e => h (congrArg X.deg e)]⟩⟩
  comp {X Y Z} f g := ⟨⟨f.down.1 ≫ g.down.1, fun a c h => by
    rw [HMat.comp_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : X.deg a = Y.deg b
    · rw [g.down.2 b c fun e => h (hb.trans e), mul_zero]
    · rw [f.down.2 a b hb, zero_mul]⟩⟩
  id_comp f := ULift.ext _ _ (Subtype.ext (Category.id_comp f.down.1))
  comp_id f := ULift.ext _ _ (Subtype.ext (Category.comp_id f.down.1))
  assoc f g h := ULift.ext _ _ (Subtype.ext (Category.assoc f.down.1 g.down.1 h.down.1))

variable {X Y Z : SMat}

/-- The matrix of a morphism. -/
def v (f : X ⟶ Y) : X.X ⟶ Y.X := f.down.1

/-- A degree-preserving matrix as a morphism. -/
def mk' (m : X.X.ι → Y.X.ι → ℂ) (hm : ∀ a b, X.deg a ≠ Y.deg b → m a b = 0) : X ⟶ Y := ⟨⟨m, hm⟩⟩

@[simp] theorem v_mk'_apply (m : X.X.ι → Y.X.ι → ℂ) (hm : ∀ a b, X.deg a ≠ Y.deg b → m a b = 0)
    (a : X.X.ι) (b : Y.X.ι) : v (mk' m hm) a b = m a b := rfl

theorem hom_ext' {f g : X ⟶ Y} (h : v f = v g) : f = g := ULift.ext _ _ (Subtype.ext h)

theorem hom_zero (f : X ⟶ Y) {a : X.X.ι} {b : Y.X.ι} (h : X.deg a ≠ Y.deg b) : v f a b = 0 :=
  f.down.2 a b h

@[simp] theorem comp_v (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f ≫ v g := rfl
@[simp] theorem id_v (X : SMat) : v (𝟙 X) = 𝟙 X.X := rfl

instance (X Y : SMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (ULift (graded X Y)))

instance (X Y : SMat) : Module ℂ (X ⟶ Y) := inferInstanceAs (Module ℂ (ULift (graded X Y)))

@[simp] theorem add_v (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
@[simp] theorem smul_v (c : ℂ) (f : X ⟶ Y) : v (c • f) = c • v f := rfl
@[simp] theorem zero_v : v (0 : X ⟶ Y) = 0 := rfl

instance : Preadditive SMat where
  add_comp _ _ _ f f' g := hom_ext' (by
    rw [comp_v, add_v, add_v, comp_v, comp_v]
    exact Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g g' := hom_ext' (by
    rw [comp_v, add_v, add_v, comp_v, comp_v]
    exact Preadditive.comp_add _ _ _ _ _ _)

instance : Linear ℂ SMat where
  smul_comp _ _ _ c f g := hom_ext' (by
    rw [comp_v, smul_v, smul_v, comp_v]
    exact Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ f c g := hom_ext' (by
    rw [comp_v, smul_v, smul_v, comp_v]
    exact Linear.comp_smul _ _ _ _ _ _)

theorem sum_v {J : Type*} (s : Finset J) (g : J → (X ⟶ Y)) :
    v (∑ j ∈ s, g j) = ∑ j ∈ s, v (g j) :=
  map_sum ((graded X Y).subtype.comp (ULift.moduleEquiv (R := ℂ)).toLinearMap) g s

/-- The semion `3`-cocycle, as an exponent of `i`: `ω(1,1,1) = i² = −1`, else `1`. -/
def omega (x y z : ZMod 2) : ZMod 4 := if x = 1 ∧ y = 1 ∧ z = 1 then 2 else 0

/-- The semion braiding, as an exponent of `i`: `c(1,1) = i`, else `1`. -/
def braid (x y : ZMod 2) : ZMod 4 := if x = 1 ∧ y = 1 then 1 else 0

/-- The semion twist, as an exponent of `i`: `θ_1 = i`, `θ_0 = 1`. -/
def tw (x : ZMod 2) : ZMod 4 := if x = 1 then 1 else 0

/-- The tensor product, degrees adding. -/
abbrev tensorObj (X Y : SMat) : SMat := ⟨HMat.tensorObj X.X Y.X, fun p => X.deg p.1 + Y.deg p.2⟩

/-- The unit, in degree `0`. -/
abbrev unitObj : SMat := ⟨HMat.unitObj, fun _ => 0⟩

theorem sperm_mem (e : X.X.ι → Y.X.ι) (s : X.X.ι → ZMod 4) (he : ∀ a, Y.deg (e a) = X.deg a) :
    ∀ a b, X.deg a ≠ Y.deg b → sperm e s a b = 0 := fun a b h => by
  simp only [sperm]
  rw [if_neg]
  rintro rfl
  exact h (he a).symm

/-- The isomorphism of a degree-preserving signed bijection of labels. -/
def spermIso (e : X.X.ι → Y.X.ι) (e' : Y.X.ι → X.X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (he : ∀ a, Y.deg (e a) = X.deg a) (s : X.X.ι → ZMod 4)
    (s' : Y.X.ι → ZMod 4) (hs : ∀ a, s a + s' (e a) = 0) (hs' : ∀ b, s' b + s (e' b) = 0) :
    X ≅ Y where
  hom := mk' (sperm e s) (sperm_mem e s he)
  inv := mk' (sperm e' s') (sperm_mem e' s' fun b => by
    have := he (e' b)
    rw [h₂] at this
    exact this.symm)
  hom_inv_id := hom_ext' (by
    change sperm e s ≫ sperm e' s' = 𝟙 X.X
    rw [sperm_comp_sperm, id_eq_sperm]
    exact sperm_eq h₁ hs)
  inv_hom_id := hom_ext' (by
    change sperm e' s' ≫ sperm e s = 𝟙 Y.X
    rw [sperm_comp_sperm, id_eq_sperm]
    exact sperm_eq h₂ hs')

theorem kron_mem {X Y X' Y' : SMat} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ∀ p q, (tensorObj X X').deg p ≠ (tensorObj Y Y').deg q → HMat.kron (v f) (v g) p q = 0 :=
  fun p q h => by
  rw [HMat.kron_apply]
  by_cases h₁ : X.deg p.1 = Y.deg q.1
  · rw [hom_zero g fun h₂ => h (by
      change X.deg p.1 + X'.deg p.2 = Y.deg q.1 + Y'.deg q.2
      rw [h₁, h₂]), mul_zero]
  · rw [hom_zero f h₁, zero_mul]

theorem omega_add_self (x y z : ZMod 2) : omega x y z + omega x y z = 0 := by
  induction x using zmod_two_cases <;> induction y using zmod_two_cases <;>
    induction z using zmod_two_cases <;> rfl

instance : MonoidalCategoryStruct SMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := mk' (HMat.kron (𝟙 X.X) (v g)) (kron_mem (𝟙 X) g)
  whiskerRight f Y := mk' (HMat.kron (v f) (𝟙 Y.X)) (kron_mem f (𝟙 Y))
  tensorHom f g := mk' (HMat.kron (v f) (v g)) (kron_mem f g)
  tensorUnit := unitObj
  associator X Y Z := spermIso (X := tensorObj (tensorObj X Y) Z)
    (Y := tensorObj X (tensorObj Y Z))
    (fun p => (p.1.1, (p.1.2, p.2))) (fun p => ((p.1, p.2.1), p.2.2))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (add_assoc _ _ _).symm)
    (fun p => omega (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2))
    (fun p => omega (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2))
    (fun _ => omega_add_self _ _ _) (fun _ => omega_add_self _ _ _)
  leftUnitor X := spermIso (fun p : PUnit.{1} × X.X.ι => p.2) (fun a => (PUnit.unit, a))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (zero_add _).symm) (fun _ => 0) (fun _ => 0)
    (fun _ => add_zero 0) (fun _ => add_zero 0)
  rightUnitor X := spermIso (fun p : X.X.ι × PUnit.{1} => p.1) (fun a => (a, PUnit.unit))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (add_zero _).symm) (fun _ => 0) (fun _ => 0)
    (fun _ => add_zero 0) (fun _ => add_zero 0)

theorem whiskerLeft_v (X : SMat) (g : Y ⟶ Z) : v (X ◁ g) = HMat.kron (𝟙 X.X) (v g) := rfl
theorem whiskerRight_v (f : Y ⟶ Z) (X : SMat) : v (f ▷ X) = HMat.kron (v f) (𝟙 X.X) := rfl
theorem tensorHom_v {X Y X' Y' : SMat} (f : X ⟶ Y) (g : X' ⟶ Y') :
    v (f ⊗ₘ g) = HMat.kron (v f) (v g) := rfl
theorem associator_hom_v (X Y Z : SMat) : v (α_ X Y Z).hom =
    sperm (X := HMat.tensorObj (HMat.tensorObj X.X Y.X) Z.X)
      (Y := HMat.tensorObj X.X (HMat.tensorObj Y.X Z.X)) (fun p => (p.1.1, (p.1.2, p.2)))
      (fun p => omega (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2)) := rfl
theorem associator_inv_v (X Y Z : SMat) : v (α_ X Y Z).inv =
    sperm (X := HMat.tensorObj X.X (HMat.tensorObj Y.X Z.X))
      (Y := HMat.tensorObj (HMat.tensorObj X.X Y.X) Z.X) (fun p => ((p.1, p.2.1), p.2.2))
      (fun p => omega (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2)) := rfl
theorem leftUnitor_hom_v (X : SMat) : v (λ_ X).hom =
    sperm (X := HMat.tensorObj HMat.unitObj X.X) (fun p => p.2) (fun _ => 0) := rfl
theorem leftUnitor_inv_v (X : SMat) : v (λ_ X).inv =
    sperm (Y := HMat.tensorObj HMat.unitObj X.X) (fun a => (PUnit.unit, a)) (fun _ => 0) := rfl
theorem rightUnitor_hom_v (X : SMat) : v (ρ_ X).hom =
    sperm (X := HMat.tensorObj X.X HMat.unitObj) (fun p => p.1) (fun _ => 0) := rfl
theorem rightUnitor_inv_v (X : SMat) : v (ρ_ X).inv =
    sperm (Y := HMat.tensorObj X.X HMat.unitObj) (fun a => (a, PUnit.unit)) (fun _ => 0) := rfl

theorem unit_id_apply : (𝟙 (𝟙_ SMat).X : (𝟙_ SMat).X ⟶ _) PUnit.unit PUnit.unit = 1 := rfl

@[simp] theorem tensor_deg (X Y : SMat) (p : X.X.ι × Y.X.ι) :
    (X ⊗ Y).deg p = X.deg p.1 + Y.deg p.2 := rfl

theorem sum_tensor (X Y : SMat) (f : (X ⊗ Y).X.ι → ℂ) : ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

@[simp] theorem unit_deg (u : PUnit.{1}) : (𝟙_ SMat).deg u = 0 := rfl

instance : MonoidalCategory SMat where
  tensorHom_def f g := hom_ext' (by
    rw [comp_v, tensorHom_v, whiskerRight_v, whiskerLeft_v, kron_comp_kron, Category.comp_id,
      Category.id_comp])
  id_tensorHom_id X Y := hom_ext' (kron_id X.X Y.X)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext' (kron_comp_kron _ _ _ _)
  whiskerLeft_id X Y := hom_ext' (kron_id X.X Y.X)
  id_whiskerRight X Y := hom_ext' (kron_id X.X Y.X)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext' (by
    rw [comp_v, comp_v, tensorHom_v, tensorHom_v, tensorHom_v, tensorHom_v, associator_hom_v,
      associator_hom_v]
    ext ⟨⟨a, b⟩, c⟩ ⟨x, y, z⟩
    rw [comp_sperm_apply _ _ (fun p : Y₁.X.ι × (Y₂.X.ι × Y₃.X.ι) => ((p.1, p.2.1), p.2.2))
      (fun _ => rfl) (fun _ => rfl),
      sperm_comp_apply]
    simp only [kron_apply]
    by_cases h₁ : X₁.deg a = Y₁.deg x
    · by_cases h₂ : X₂.deg b = Y₂.deg y
      · by_cases h₃ : X₃.deg c = Y₃.deg z
        · rw [h₁, h₂, h₃]; ring
        · simp [hom_zero f₃ h₃]
      · simp [hom_zero f₂ h₂]
    · simp [hom_zero f₁ h₁])
  leftUnitor_naturality {X Y} f := hom_ext' (by
    rw [comp_v, comp_v, whiskerLeft_v, leftUnitor_hom_v, leftUnitor_hom_v]
    ext ⟨⟨⟩, a⟩ b
    rw [comp_sperm_apply _ _ (fun b => (PUnit.unit, b)) (fun _ => rfl) (fun _ => rfl),
      sperm_comp_apply]
    simp [unit_id_apply, ipow_zero])
  rightUnitor_naturality {X Y} f := hom_ext' (by
    rw [comp_v, comp_v, whiskerRight_v, rightUnitor_hom_v, rightUnitor_hom_v]
    ext ⟨a, ⟨⟩⟩ b
    rw [comp_sperm_apply _ _ (fun b => (b, PUnit.unit)) (fun _ => rfl) (fun _ => rfl),
      sperm_comp_apply]
    simp [unit_id_apply, ipow_zero])
  pentagon W X Y Z := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, id_eq_sperm,
      kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, unit_deg]
    generalize W.deg a = w
    generalize X.deg b = x
    generalize Y.deg c = y
    generalize Z.deg d = z
    induction w using zmod_two_cases <;> induction x using zmod_two_cases <;>
      induction y using zmod_two_cases <;> induction z using zmod_two_cases <;> rfl)
  triangle X Y := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, leftUnitor_hom_v,
      rightUnitor_hom_v, id_eq_sperm, kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨⟨a, u⟩, b⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, unit_deg]
    generalize X.deg a = x
    generalize Y.deg b = y
    induction x using zmod_two_cases <;> induction y using zmod_two_cases <;> rfl)

instance : MonoidalPreadditive SMat where
  whiskerLeft_zero := hom_ext' (by ext; simp [whiskerLeft_v])
  zero_whiskerRight := hom_ext' (by ext; simp [whiskerRight_v])
  whiskerLeft_add _ _ := hom_ext' (by ext; simp [whiskerLeft_v, mul_add])
  add_whiskerRight _ _ := hom_ext' (by ext; simp [whiskerRight_v, add_mul])

instance : MonoidalLinear ℂ SMat where
  whiskerLeft_smul _ _ _ _ _ := hom_ext' (by ext; simp [whiskerLeft_v]; ring)
  smul_whiskerRight _ _ _ _ _ := hom_ext' (by ext; simp [whiskerRight_v]; ring)

theorem two_deg (x : ZMod 2) : x + x = 0 := by
  induction x using zmod_two_cases <;> rfl

@[simp] theorem ipow_omega_mul_self (x y z : ZMod 2) :
    ipow (omega x y z) * ipow (omega x y z) = 1 := by
  rw [← ipow_add, omega_add_self, ipow_zero]

/-- The braiding `c_{X,Y}`, `e_a ⊗ e_b ↦ i^{deg a · deg b} e_b ⊗ e_a`. -/
def braidIso (X Y : SMat) : X ⊗ Y ≅ Y ⊗ X :=
  spermIso (X := tensorObj X Y) (Y := tensorObj Y X) _root_.Prod.swap _root_.Prod.swap
    (fun _ => rfl) (fun _ => rfl) (fun _ => add_comm _ _)
    (fun p => braid (X.deg p.1) (Y.deg p.2)) (fun p => -braid (X.deg p.2) (Y.deg p.1))
    (fun _ => add_neg_cancel _) (fun _ => neg_add_cancel _)

theorem braidIso_hom_v (X Y : SMat) : v (braidIso X Y).hom =
    sperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) _root_.Prod.swap
      (fun p => braid (X.deg p.1) (Y.deg p.2)) := rfl

theorem braidIso_inv_v (X Y : SMat) : v (braidIso X Y).inv =
    sperm (X := HMat.tensorObj Y.X X.X) (Y := HMat.tensorObj X.X Y.X) _root_.Prod.swap
      (fun p => -braid (X.deg p.2) (Y.deg p.1)) := rfl

instance : BraidedCategory SMat where
  braiding := braidIso
  braiding_naturality_right X {Y Z} f := hom_ext' (by
    rw [comp_v, comp_v, whiskerLeft_v, whiskerRight_v, braidIso_hom_v, braidIso_hom_v]
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [comp_sperm_apply _ _ _root_.Prod.swap (fun _ => rfl) (fun _ => rfl), sperm_comp_apply]
    simp only [kron_apply, _root_.Prod.swap, HMat.id_apply]
    by_cases h : Y.deg b = Z.deg c
    · rw [h]
      by_cases had : a = d
      · subst had; simp; ring
      · simp [had, Ne.symm had]
    · simp [hom_zero f h])
  braiding_naturality_left {X Y} f Z := hom_ext' (by
    rw [comp_v, comp_v, whiskerLeft_v, whiskerRight_v, braidIso_hom_v, braidIso_hom_v]
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [comp_sperm_apply _ _ _root_.Prod.swap (fun _ => rfl) (fun _ => rfl), sperm_comp_apply]
    simp only [kron_apply, _root_.Prod.swap, HMat.id_apply]
    by_cases h : X.deg a = Y.deg d
    · rw [h]
      by_cases hbc : b = c
      · subst hbc; simp; ring
      · simp [hbc, Ne.symm hbc]
    · simp [hom_zero f h])
  hexagon_forward X Y Z := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, braidIso_hom_v,
      id_eq_sperm, kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨⟨a, b⟩, c⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, _root_.Prod.swap]
    generalize X.deg a = x
    generalize Y.deg b = y
    generalize Z.deg c = z
    induction x using zmod_two_cases <;> induction y using zmod_two_cases <;>
      induction z using zmod_two_cases <;> rfl)
  hexagon_reverse X Y Z := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v, braidIso_hom_v,
      id_eq_sperm, kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨a, ⟨b, c⟩⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, _root_.Prod.swap]
    generalize X.deg a = x
    generalize Y.deg b = y
    generalize Z.deg c = z
    induction x using zmod_two_cases <;> induction y using zmod_two_cases <;>
      induction z using zmod_two_cases <;> rfl)

theorem braiding_hom_v (X Y : SMat) : v (β_ X Y).hom =
    sperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) _root_.Prod.swap
      (fun p => braid (X.deg p.1) (Y.deg p.2)) := rfl

/-- The coevaluation `1 ↦ Σ_a e_a ⊗ e_a`. -/
def cup (X : SMat) : 𝟙_ SMat ⟶ X ⊗ X :=
  mk' (fun _ p => if p.1 = p.2 then 1 else 0) fun _ p h => by
    rw [if_neg]
    intro e
    apply h
    change (0 : ZMod 2) = X.deg p.1 + X.deg p.2
    rw [e, two_deg]

/-- The evaluation `e_a ⊗ e_b ↦ δ_{ab} ω(a,a,a)`. -/
def cap (X : SMat) : X ⊗ X ⟶ 𝟙_ SMat :=
  mk' (fun p _ => if p.1 = p.2 then ipow (omega (X.deg p.1) (X.deg p.1) (X.deg p.1)) else 0)
    fun p _ h => by
    rw [if_neg]
    intro e
    apply h
    change X.deg p.1 + X.deg p.2 = (0 : ZMod 2)
    rw [e, two_deg]

theorem cup_apply (X : SMat) (u : PUnit.{1}) (p : X.X.ι × X.X.ι) :
    v (cup X) u p = if p.1 = p.2 then 1 else 0 := rfl

theorem cap_apply (X : SMat) (p : X.X.ι × X.X.ι) (u : PUnit.{1}) :
    v (cap X) p u = if p.1 = p.2 then ipow (omega (X.deg p.1) (X.deg p.1) (X.deg p.1)) else 0 :=
  rfl

instance exactPairing (X : SMat) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v, rightUnitor_hom_v,
      leftUnitor_inv_v, sperm_comp_sperm]
    ext ⟨b, ⟨⟩⟩ ⟨⟨⟩, b'⟩
    simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [sum_tensor, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, ipow_zero, Function.comp_apply]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', ipow_zero]
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl, if_pos rfl, ipow_omega_mul_self]
    · rw [if_neg h, if_neg fun e => h (congrArg _root_.Prod.snd e)])
  evaluation_coevaluation' := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, rightUnitor_inv_v,
      leftUnitor_hom_v, sperm_comp_sperm]
    ext ⟨⟨⟩, b⟩ ⟨b', ⟨⟩⟩
    simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [sum_tensor, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, ipow_zero, Function.comp_apply]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', ipow_zero]
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg fun e => h (congrArg _root_.Prod.fst e)])

instance : RigidCategory SMat where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

theorem coev_v (X : SMat) : v (η_ X Xᘁ) = v (cup X) := rfl
theorem ev_v (X : SMat) : v (ε_ X Xᘁ) = v (cap X) := rfl
@[simp] theorem card_unit : Fintype.card (𝟙_ SMat).X.ι = 1 := rfl
@[simp] theorem dual_deg (X : SMat) (a : X.X.ι) : (Xᘁ).deg a = X.deg a := rfl

/-- The twist `θ_X`, `e_a ↦ i^{deg a} e_a`. -/
def twistIso (X : SMat) : X ≅ X :=
  spermIso (X := X) (Y := X) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => tw (X.deg a)) (fun a => -tw (X.deg a)) (fun _ => add_neg_cancel _)
    (fun _ => neg_add_cancel _)

theorem twistIso_hom_v (X : SMat) :
    v (twistIso X).hom = sperm (X := X.X) id (fun a => tw (X.deg a)) := rfl

instance : BalancedCategory SMat where
  twist := twistIso
  twist_naturality {X Y} f := hom_ext' (by
    rw [comp_v, comp_v, twistIso_hom_v, twistIso_hom_v]
    ext a b
    rw [comp_sperm_apply _ _root_.id _root_.id (fun _ => rfl) (fun _ => rfl), sperm_comp_apply]
    simp only [id_eq]
    by_cases h : X.deg a = Y.deg b
    · rw [h]; ring
    · simp [hom_zero f h])
  twist_tensor X Y := hom_ext' (by
    simp only [comp_v, tensorHom_v, twistIso_hom_v, braiding_hom_v, kron_sperm,
      sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨a, b⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, _root_.Prod.swap]
    generalize X.deg a = x
    generalize Y.deg b = y
    induction x using zmod_two_cases <;> induction y using zmod_two_cases <;> rfl)

theorem twist_hom_v (X : SMat) :
    v (BalancedCategory.twist X).hom = sperm (X := X.X) id (fun a => tw (X.deg a)) := rfl

instance : RibbonCategory SMat where
  twist_rightDual X := hom_ext' (by
    simp only [rightAdjointMate, comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v,
      rightUnitor_inv_v, leftUnitor_hom_v, coev_v, ev_v, twist_hom_v]
    ext b a
    simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
      sum_tensor, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ipow_zero]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
    by_cases h : b = a
    · subst h
      simp
    · simp [h])

/-- The one-dimensional object in degree `g`. -/
abbrev simpleObj (g : ZMod 2) : SMat := ⟨HMat.unitObj, fun _ => g⟩

theorem dim_simpleObj (g : ZMod 2) :
    v (RibbonCategory.dim (simpleObj g)) PUnit.unit PUnit.unit = 1 := by
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, comp_v, whiskerLeft_v,
    whiskerRight_v, associator_inv_v, rightUnitor_inv_v, leftUnitor_hom_v, coev_v, ev_v,
    twist_hom_v, braiding_hom_v]
  simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
    sum_tensor, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ipow_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
  simp only [← ipow_add]
  convert ipow_zero using 2
  induction g using zmod_two_cases <;> rfl

/-- The degree-`g` part of `X`. -/
abbrev part (X : SMat) (g : ZMod 2) : HMat := ⟨{a // X.deg a = g}⟩

theorem sum_part (f : X ⟶ Y) (h : Y ⟶ Z) {g : ZMod 2} (a : (part X g).ι) (c : Z.X.ι) :
    ∑ b, v f a.1 b * v h b c = ∑ b : (part Y g).ι, v f a.1 b.1 * v h b.1 c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => Y.deg b = g)
    (fun b => v f a.1 b * v h b c), add_eq_left]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hom_zero f fun e => b.2 (e.symm.trans a.2), zero_mul]

/-- `X ↦ (X_g)_{g ∈ ℤ/2}`. -/
def toPieces : SMat ⥤ (Discrete (ZMod 2) ⥤ HMat) where
  obj X := Discrete.functor (part X)
  map {X Y} f := Discrete.natTrans fun g =>
    (show Matrix (part X g.as).ι (part Y g.as).ι ℂ from fun a b => v f a.1 b.1)
  map_id X := by
    ext g a b
    change (𝟙 X.X : X.X ⟶ X.X) a.1 b.1 = (𝟙 (part X g.as) : _ ⟶ _) a b
    rw [HMat.id_apply, HMat.id_apply]
    simp only [Subtype.ext_iff]
  map_comp {X Y Z} f h := by
    ext g a c
    change (v f ≫ v h) a.1 c.1 = ∑ b : (part Y g.as).ι, v f a.1 b.1 * v h b.1 c.1
    rw [HMat.comp_apply, sum_part]

/-- `toPieces` is fully faithful. -/
def toPiecesFullyFaithful : toPieces.FullyFaithful where
  preimage {X Y} η := mk' (fun a b => if h : Y.deg b = X.deg a then
      η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, h⟩ else 0) fun _ _ h => dif_neg (Ne.symm h)
  map_preimage {X Y} η := by
    ext g a b
    obtain ⟨g⟩ := g
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have key : ∀ (g' : ZMod 2) (ha : X.deg a = g') (hb : Y.deg b = g'),
        η.app ⟨g'⟩ ⟨a, ha⟩ ⟨b, hb⟩ = η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, hb.trans ha.symm⟩ := by
      rintro g' rfl hb
      rfl
    exact (dif_pos (hb.trans ha.symm)).trans (key g ha hb).symm
  preimage_map {X Y} f := by
    refine hom_ext' (HMat.hom_ext fun a b => ?_)
    change (if h : Y.deg b = X.deg a then v f a b else 0) = v f a b
    split_ifs with h
    · rfl
    · exact (hom_zero f (Ne.symm h)).symm

instance : toPieces.Full := toPiecesFullyFaithful.full

instance : toPieces.Faithful := toPiecesFullyFaithful.faithful

instance : toPieces.EssSurj where
  mem_essImage F := ⟨⟨⟨Σ g : ZMod 2, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩, ⟨Discrete.natIso fun g =>
    HMat.permIso' (X := part ⟨⟨Σ g : ZMod 2, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩ g.as) (Y := F.obj g)
      (fun p => cast (congrArg (fun g' : ZMod 2 => (F.obj ⟨g'⟩).ι) p.2 :) p.1.2)
      (fun x => ⟨⟨g.as, x⟩, rfl⟩)
      (fun p => Subtype.ext (Sigma.ext p.2.symm (cast_heq _ _)))
      (fun _ => rfl)⟩⟩

instance : toPieces.IsEquivalence where

instance : HasFiniteProducts SMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toPieces⟩

instance : Abelian SMat := abelianOfEquivalence toPieces

@[simp] theorem simpleObj_deg (g : ZMod 2) (u : PUnit.{1}) : (simpleObj g).deg u = g := rfl

/-- The basis vector `e_y : ℂ_{deg y} ⟶ Y`. -/
def basisVec (Y : SMat) (y : Y.X.ι) : simpleObj (Y.deg y) ⟶ Y :=
  mk' (fun _ z => if z = y then 1 else 0) fun _ _ h => if_neg fun e => h (congrArg Y.deg e).symm

theorem basisVec_comp_apply {Y W : SMat} (y : Y.X.ι) (f : Y ⟶ W) (u : PUnit.{1})
    (w : W.X.ι) : v (basisVec Y y ≫ f) u w = v f y w := by
  rw [comp_v, HMat.comp_apply]
  simp [basisVec]

instance mono_basisVec (Y : SMat) (y : Y.X.ι) : Mono (basisVec Y y) :=
  ⟨fun h k hhk => hom_ext' (HMat.hom_ext fun a u => by
    cases u
    have := congrFun (congrFun (congrArg v hhk) a) y
    rw [comp_v, comp_v, HMat.comp_apply, HMat.comp_apply] at this
    simpa [basisVec, HMat.sum_unit] using this)⟩

theorem basisVec_ne_zero (Y : SMat) (y : Y.X.ι) : basisVec Y y ≠ 0 := fun h => by
  have h' := congrFun (congrFun (congrArg v h) PUnit.unit) y
  change (if y = y then (1 : ℂ) else 0) = 0 at h'
  simp at h'

theorem one_ne_zero_end (g : ZMod 2) : 𝟙 (simpleObj g) ≠ 0 := fun h => by
  have : (1 : ℂ) = 0 := congrFun (congrFun (congrArg v h) PUnit.unit) PUnit.unit
  exact one_ne_zero this

instance simple_simpleObj (g : ZMod 2) : Simple (simpleObj g) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      exact one_ne_zero_end g (by
        rw [← IsIso.inv_hom_id f]
        simp [h0])
    · intro hf
      have hrow : ∀ y, v f y PUnit.unit ≠ 0 := fun y hy => by
        have h0 : basisVec Y y ≫ f = 0 ≫ f := by
          rw [Limits.zero_comp]
          refine hom_ext' (HMat.hom_ext fun u w => ?_)
          cases w
          rw [basisVec_comp_apply]
          exact hy
        exact basisVec_ne_zero Y y ((cancel_mono f).1 h0)
      have hdeg : ∀ y, Y.deg y = g := fun y => by
        by_contra h
        exact hrow y (hom_zero f h)
      obtain ⟨y⟩ : Nonempty Y.X.ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hf (hom_ext' (HMat.hom_ext fun a => isEmptyElim a))
      have hY : ∀ y', y' = y := fun y' => by
        by_contra hne
        let t : simpleObj g ⟶ Y := mk' (fun _ z =>
          (if z = y then v f y' PUnit.unit else 0) - (if z = y' then v f y PUnit.unit else 0))
          fun _ z h => by
            have hz : z ≠ y ∧ z ≠ y' := ⟨fun e => h ((congrArg Y.deg e).trans (hdeg y)).symm,
              fun e => h ((congrArg Y.deg e).trans (hdeg y')).symm⟩
            simp only [if_neg hz.1, if_neg hz.2, sub_zero]
        have ht : t ≫ f = 0 ≫ f := by
          rw [Limits.zero_comp]
          refine hom_ext' (HMat.hom_ext fun a b => ?_)
          cases b
          change ∑ z, v t a z * v f z PUnit.unit = 0
          simp only [t, v_mk'_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        have h0 := congrFun (congrFun (congrArg v ((cancel_mono f).1 ht)) PUnit.unit) y'
        change (if y' = y then v f y' PUnit.unit else 0) -
          (if y' = y' then v f y PUnit.unit else 0) = 0 at h0
        rw [if_neg hne, if_pos rfl, zero_sub, neg_eq_zero] at h0
        exact hrow y h0
      refine ⟨⟨mk' (fun _ z => if z = y then (v f y PUnit.unit)⁻¹ else 0) fun _ z h => by
        exact if_neg fun _ => h (hdeg z).symm, ?_, ?_⟩⟩
      · refine hom_ext' (HMat.hom_ext fun a b => ?_)
        rw [comp_v, HMat.comp_apply, hY a, hY b, id_v, HMat.id_apply]
        simp [hrow y]
      · refine hom_ext' (HMat.hom_ext fun a b => ?_)
        rw [comp_v, HMat.comp_apply, id_v, HMat.id_apply]
        cases a; cases b
        simp [hrow y, Finset.sum_ite_eq']

instance : Simple (𝟙_ SMat) := simple_simpleObj 0

/-- Every simple object is `ℂ₀` or `ℂ₁`. -/
theorem exists_iso_simpleObj (X : SMat) [Simple X] :
    ∃ i : Fin 2, Nonempty (X ≅ simpleObj i) := by
  obtain ⟨x⟩ : Nonempty X.X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (hom_ext' (HMat.hom_ext fun a => isEmptyElim a))
  have : IsIso (basisVec X x) := (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero X x)
  exact ⟨X.deg x, ⟨(asIso (basisVec X x)).symm⟩⟩

/-- `ℂ_g` and `ℂ_h` are not isomorphic for `g ≠ h`. -/
theorem not_iso_simpleObj {g h : ZMod 2} (hgh : g ≠ h) : IsEmpty (simpleObj g ≅ simpleObj h) :=
  ⟨fun e => by
  have h0 : e.hom = 0 := hom_ext' (HMat.hom_ext fun _ _ => hom_zero e.hom hgh)
  exact one_ne_zero_end g (by rw [← e.hom_inv_id, h0, Limits.zero_comp])⟩

/-- The bicone exhibiting `X` as `⨁_a ℂ_{deg a}`. -/
def bicone (X : SMat) :
    Bicone fun i : Fin (Fintype.card X.X.ι) => simpleObj (X.deg ((Fintype.equivFin _).symm i))
    where
  pt := X
  π i := mk' (fun a _ => if Fintype.equivFin X.X.ι a = i then 1 else 0) fun a _ h => if_neg
    fun e => h (by rw [← e, Equiv.symm_apply_apply])
  ι i := mk' (fun _ a => if Fintype.equivFin X.X.ι a = i then 1 else 0) fun _ a h => if_neg
    fun e => h (by rw [← e, Equiv.symm_apply_apply])
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      refine hom_ext' (HMat.hom_ext fun u w => ?_)
      cases u; cases w
      change ∑ a, (if Fintype.equivFin X.X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.X.ι a = i then 1 else 0) = 1
      refine ((Fintype.equivFin X.X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = i then 1 else 0))).trans ?_
      simp
    · refine hom_ext' (HMat.hom_ext fun u w => ?_)
      cases u; cases w
      change ∑ a, (if Fintype.equivFin X.X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.X.ι a = j then 1 else 0) = 0
      refine ((Fintype.equivFin X.X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0))).trans ?_
      simp [Ne.symm h]

theorem isBilimit_bicone (X : SMat) : Nonempty (bicone X).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    refine hom_ext' (HMat.hom_ext fun a b => ?_)
    rw [sum_v, HMat.hom_sum_apply]
    change ∑ j, ∑ _u : PUnit.{1}, (if Fintype.equivFin X.X.ι a = j then (1 : ℂ) else 0) *
      (if Fintype.equivFin X.X.ι b = j then 1 else 0) = if a = b then 1 else 0
    simp only [Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((Fintype.equivFin X.X.ι).injective h₁).symm h₂
    · exact absurd (congrArg _ h₂.symm) h₁
    · rfl)⟩

instance isFusionCategory : IsFusionCategory ℂ SMat where
  finiteDimensional_hom X Y := by
    have : FiniteDimensional ℂ (X.X ⟶ Y.X) :=
      inferInstanceAs (FiniteDimensional ℂ (Matrix X.X.ι Y.X.ι ℂ))
    exact Module.Finite.equiv (ULift.moduleEquiv (R := ℂ) (M := graded X Y)).symm
  exists_iso_biproduct_simple X := ⟨Fintype.card X.X.ι, _, fun _ => inferInstance,
    ⟨biproduct.uniqueUpToIso _ (isBilimit_bicone X).some⟩⟩
  exists_simple_representatives := ⟨2, fun i => simpleObj i, fun X _ => exists_iso_simpleObj X⟩
  finrank_end_tensorUnit := by
    have htop : graded (𝟙_ SMat) (𝟙_ SMat) = ⊤ :=
      Submodule.eq_top_iff'.2 fun _ _ _ h => absurd rfl h
    rw [show Module.finrank ℂ (𝟙_ SMat ⟶ 𝟙_ SMat) =
      Module.finrank ℂ (graded (𝟙_ SMat) (𝟙_ SMat)) from
        (ULift.moduleEquiv (R := ℂ)).finrank_eq, htop, finrank_top]
    change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
    simp [Module.finrank_matrix]

instance : IsAbsolutelySimple ℂ (𝟙_ SMat) where
  surjective_algebraMap f := ⟨v f PUnit.unit PUnit.unit, by
    refine hom_ext' (HMat.hom_ext fun a b => ?_)
    rw [Algebra.algebraMap_eq_smul_one]
    cases a; cases b
    change v f PUnit.unit PUnit.unit * 1 = _
    rw [mul_one]⟩

/-- The scalar of an endomorphism of the unit is its one entry. -/
theorem scalar_eq (g : 𝟙_ SMat ⟶ 𝟙_ SMat) :
    IsAbsolutelySimple.scalar ℂ g = v g PUnit.unit PUnit.unit := by
  have h : algebraMap ℂ (End (𝟙_ SMat)) (IsAbsolutelySimple.scalar ℂ g) = g :=
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ SMat) g)
  have := congrFun (congrFun (congrArg v h) PUnit.unit) PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one] at this
  change IsAbsolutelySimple.scalar ℂ g * 1 = _ at this
  rwa [mul_one] at this

theorem qdim_simpleObj (g : ZMod 2) : RibbonCategory.qdim ℂ (simpleObj g) = 1 := by
  rw [RibbonCategory.qdim, scalar_eq]
  exact dim_simpleObj g

/-- `ℂ_g ⊗ ℂ_h ≅ ℂ_{g+h}`. -/
def tensorSimpleIso (g h : ZMod 2) : simpleObj g ⊗ simpleObj h ≅ simpleObj (g + h) :=
  spermIso (X := tensorObj (simpleObj g) (simpleObj h)) (Y := simpleObj (g + h))
    (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => 0) (fun _ => 0) (fun _ => add_zero 0) (fun _ => add_zero 0)

end SMat

end

end CategoryTheory.FusionExamplesSanity.SemionPrep

namespace CategoryTheory.FusionExamplesSanity.Level1Prep

open CategoryTheory.FusionExamplesSanity.SemionPrep
open CategoryTheory.FusionExamplesSanity.SemionPrep.SMat

/-- At level `1` the fusion coefficient `N_{ij}^{i+j}` is positive.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem fusionCoeff_one_pos (i j : Fin 2) :
    0 < AffineSl2.fusionCoeff 1 i j ((i + j : Fin 2) : ℕ) := by
  revert i j
  decide

/-- At level `1` the fusion coefficient `N_{ij}^m` vanishes unless `m = i + j` in `ℤ/2`.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem fusionCoeff_one_eq_add (i j m : Fin 2) (h : 0 < AffineSl2.fusionCoeff 1 i j m) :
    m = i + j := by
  revert i j m
  decide

/-- At level `1` every fusion coefficient is at most `1`.
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
theorem fusionCoeff_one_le_one (i j m : Fin 2) : AffineSl2.fusionCoeff 1 i j m ≤ 1 := by
  revert i j m
  decide

/-- The one sigma-summand of the level-`1` fusion rule `V_i ⊗ V_j ≅ V_{i+j}`. -/
@[instance_reducible]
def uniqueFusion1 (i j : Fin 2) : Unique (Σ m : Fin 2, Fin (AffineSl2.fusionCoeff 1 i j m)) where
  default := ⟨i + j, ⟨0, fusionCoeff_one_pos i j⟩⟩
  uniq := by
    rintro ⟨m, t⟩
    have hm := fusionCoeff_one_eq_add i j m (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
    subst hm
    have ht := fusionCoeff_one_le_one i j (i + j)
    have ht' := t.isLt
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    show (t : ℕ) = 0
    omega

theorem balancedInt_one (v : ℂˣ) : balancedInt v (((0 : ℕ) : ℤ) + 1) = 1 := by
  simp [balancedInt]

/-- `[2] = q + q⁻¹ = 2 cos(π/3) = 1` at `q = e^{πi/3}`. -/
theorem balancedInt_two_three :
    balancedInt (QuantumSl2.qRootUnit (1 + 2)) (((1 : ℕ) : ℤ) + 1) = 1 := by
  have h2 : (((1 : ℕ) : ℤ) + 1) = 2 := rfl
  rw [h2, balancedInt, show (2 : ℤ).sign = 1 from rfl, show (2 : ℤ).natAbs = 2 from rfl]
  simp only [Int.cast_one, Nat.cast_ofNat, Int.reduceSub, Units.val_zpow_eq_zpow_val,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero,
    sub_zero, zpow_ofNat, pow_one, Nat.cast_one, mul_one, zpow_neg, one_mul]
  rw [QuantumSl2.qRootUnit, Units.val_mk0, QuantumSl2.qPow, ← Complex.exp_neg]
  have e1 : (Real.pi : ℂ) * Complex.I * 1 / ((1 + 2 : ℕ) : ℂ) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h := Complex.two_cos ((Real.pi / 3 : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, Real.cos_pi_div_three, neg_mul] at h
  rw [e1, ← h]
  push_cast
  ring

/-- `θ_1 = q^{3/2} = e^{πi/2} = i` at `q = e^{πi/3}`. -/
theorem qPow_three_half : QuantumSl2.qPow (1 + 2) ((1 : ℂ) * (1 + 2) / 2) = Complex.I := by
  rw [QuantumSl2.qPow]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

theorem twist_simpleObj (g : ZMod 2) (c : ℂ) (h : ipow (tw g) = c) :
    (BalancedCategory.twist (simpleObj g)).hom = c • 𝟙 (simpleObj g) :=
  hom_ext' (HMat.hom_ext fun a b => by
    cases a; cases b
    rw [twist_hom_v, smul_v, id_v, HMat.smul_apply, HMat.id_apply]
    simp [HMat.sperm, h])

theorem twist_eq_one (j : Fin (1 + 1)) :
    (BalancedCategory.twist (simpleObj j)).hom =
      QuantumSl2.qPow (1 + 2) ((j : ℕ) * ((j : ℕ) + 2) / 2 : ℂ) • 𝟙 (simpleObj j) := by
  refine twist_simpleObj _ _ ?_
  fin_cases j
  · rw [show tw ((⟨0, by omega⟩ : Fin (1 + 1)) : ZMod 2) = 0 from rfl, ipow_zero]
    simp [QuantumSl2.qPow]
  · rw [show tw ((⟨1, by omega⟩ : Fin (1 + 1)) : ZMod 2) = 1 from rfl]
    simp only [Fin.mk_one, Fin.val_one, Nat.cast_one]
    rw [qPow_three_half]
    exact pow_one _

theorem qdim_eq_one (j : Fin (1 + 1)) : RibbonCategory.qdim ℂ (simpleObj j) =
    balancedInt (QuantumSl2.qRootUnit (1 + 2)) ((j : ℕ) + 1 : ℤ) := by
  refine (qdim_simpleObj (j : ZMod 2)).trans ?_
  fin_cases j
  · exact (balancedInt_one _).symm
  · exact balancedInt_two_three.symm

end CategoryTheory.FusionExamplesSanity.Level1Prep

namespace AffineSl2

open CategoryTheory.FusionExamplesSanity.SemionPrep
open CategoryTheory.FusionExamplesSanity.SemionPrep.SMat
open CategoryTheory.FusionExamplesSanity.Level1Prep

/-- Instance of `AffineSl2.VerlindeCategory` at level `l = 1`: the semion category
`Vec_{ℤ/2}^ω` (`SMat`), with `ω(1,1,1) = −1`, braiding `c(1,1) = i`, twist `θ_1 = i`,
`V_0 = ℂ₀ = 𝟙`, `V_1 = ℂ₁`, `V_1 ⊗ V_1 ≅ V_0`, `dim V_1 = [2] = 1` at `q = e^{πi/3}`. This is
`C(sl₂, 1)`, the level-`1` category of Kirillov–Ostrik, Example 5.1 (pdf p. 26).
Catalogue: qt-con-verlinde-fusion-category-for-affine-sl2-at-level-l. -/
noncomputable def ver1_prepWitness : VerlindeCategory.{1} 1 where
  C := SMat
  V i := simpleObj i
  simple _ := simple_simpleObj _
  eq_of_iso i j h := by
    by_contra hij
    exact (not_iso_simpleObj hij).false h.some
  exists_iso X hX := by
    have := hX
    exact exists_iso_simpleObj X
  unitIso := Iso.refl _
  fusion i j :=
    letI := uniqueFusion1 i j
    tensorSimpleIso i j ≪≫ (biproductUniqueIso
      (fun p : Σ m : Fin 2, Fin (fusionCoeff 1 i j m) => simpleObj p.1)).symm
  qdim_eq j := qdim_eq_one j
  twist_eq j := twist_eq_one j

end AffineSl2

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Examples

/-- The equivalence `Vec_ℂ ≌ AsSmall Vec_ℂ`. -/
abbrev smallEquiv : FGModuleCat.{0} ℂ ≌ AsSmall.{0} (FGModuleCat.{0} ℂ) := AsSmall.equiv

/-- `Vec_ℂ` as a small category (objects and morphisms in `Type 1`). -/
abbrev SmallVec : Type 1 := Monoidal.Transported smallEquiv

instance : Abelian SmallVec := inferInstanceAs (Abelian (AsSmall.{0} (FGModuleCat.{0} ℂ)))

/-- The forgetful functor `SmallVec ⥤ Vec_ℂ`. -/
abbrev dn : SmallVec ⥤ FGModuleCat.{0} ℂ := smallEquiv.inverse

/-- The `ℂ`-module structure on morphisms of `SmallVec`, through `dn`. -/
noncomputable instance homModule (X Y : SmallVec) : Module ℂ (X ⟶ Y) :=
  (smallEquiv.fullyFaithfulInverse.homEquiv (X := X) (Y := Y)).module ℂ

theorem dn_map_smul {X Y : SmallVec} (c : ℂ) (f : X ⟶ Y) : dn.map (c • f) = c • dn.map f :=
  smallEquiv.fullyFaithfulInverse.map_preimage _

theorem dn_map_injective {X Y : SmallVec} {f g : X ⟶ Y} (h : dn.map f = dn.map g) : f = g :=
  smallEquiv.fullyFaithfulInverse.map_injective h

noncomputable instance : Linear ℂ SmallVec where
  smul_comp _ _ _ _ _ _ := dn_map_injective (by
    rw [dn.map_comp, dn_map_smul, dn_map_smul, dn.map_comp, Linear.smul_comp])
  comp_smul _ _ _ _ _ _ := dn_map_injective (by
    rw [dn.map_comp, dn_map_smul, dn_map_smul, dn.map_comp, Linear.comp_smul])

instance : dn.Additive := inferInstanceAs (AsSmall.down (C := FGModuleCat.{0} ℂ)).Additive

instance : dn.Full := smallEquiv.fullyFaithfulInverse.full

instance : dn.Faithful := smallEquiv.fullyFaithfulInverse.faithful

theorem dn_whiskerLeft (X : SmallVec) {Y Z : SmallVec} (f : Y ⟶ Z) :
    dn.map (X ◁ f) = dn.obj X ◁ dn.map f := rfl

theorem dn_whiskerRight {Y Z : SmallVec} (f : Y ⟶ Z) (X : SmallVec) :
    dn.map (f ▷ X) = dn.map f ▷ dn.obj X := rfl

instance : MonoidalPreadditive SmallVec where
  whiskerLeft_zero := dn_map_injective (by
    rw [dn_whiskerLeft, dn.map_zero, dn.map_zero, MonoidalPreadditive.whiskerLeft_zero]; rfl)
  zero_whiskerRight := dn_map_injective (by
    rw [dn_whiskerRight, dn.map_zero, dn.map_zero, MonoidalPreadditive.zero_whiskerRight]; rfl)
  whiskerLeft_add _ _ := dn_map_injective (by
    rw [dn_whiskerLeft, dn.map_add, dn.map_add, MonoidalPreadditive.whiskerLeft_add,
      dn_whiskerLeft, dn_whiskerLeft]; rfl)
  add_whiskerRight _ _ := dn_map_injective (by
    rw [dn_whiskerRight, dn.map_add, dn.map_add, MonoidalPreadditive.add_whiskerRight,
      dn_whiskerRight, dn_whiskerRight]; rfl)

instance : MonoidalLinear ℂ SmallVec where
  whiskerLeft_smul _ _ _ _ _ := dn_map_injective (by
    rw [dn_whiskerLeft, dn_map_smul, dn_map_smul, MonoidalLinear.whiskerLeft_smul,
      dn_whiskerLeft]; rfl)
  smul_whiskerRight _ _ _ _ _ := dn_map_injective (by
    rw [dn_whiskerRight, dn_map_smul, dn_map_smul, MonoidalLinear.smul_whiskerRight,
      dn_whiskerRight]; rfl)

/-- Right duals in `SmallVec`, pulled back from `Vec_ℂ` along the monoidal functor `dn`. -/
noncomputable instance (X : SmallVec) : HasRightDual X where
  rightDual := smallEquiv.functor.obj (dn.obj X)ᘁ
  exact :=
    letI : ExactPairing (dn.obj X) (dn.obj (smallEquiv.functor.obj (dn.obj X)ᘁ)) :=
      inferInstanceAs (ExactPairing (dn.obj X) (dn.obj X)ᘁ)
    ExactPairing.ofFullyFaithful dn X (smallEquiv.functor.obj (dn.obj X)ᘁ)

noncomputable instance : RightRigidCategory SmallVec where

noncomputable instance : RigidCategory SmallVec :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The trivial ribbon structure on the symmetric category `SmallVec`: `θ = 𝟙`. -/
noncomputable instance : RibbonCategory SmallVec where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

attribute [local instance] Abelian.hasFiniteBiproducts

section Vec

/-- `Hom(𝟙, W) ≃ W` in `Vec_ℂ`, `f ↦ f 1`. -/
def homUnitEquiv (W : FGModuleCat.{0} ℂ) : (𝟙_ (FGModuleCat.{0} ℂ) ⟶ W) ≃ₗ[ℂ] W where
  toFun f := f.hom.hom (1 : ℂ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ W w)
  left_inv _ := FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℂ _))
  right_inv w := one_smul ℂ w

/-- `Hom(X, ⨁ S) ≃ Π i, Hom(X, S i)` as `ℂ`-modules. -/
noncomputable def homBiproductEquiv {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [HasFiniteBiproducts C] {n : ℕ} (X : C) (S : Fin n → C) :
    (X ⟶ ⨁ S) ≃ₗ[ℂ] ((i : Fin n) → (X ⟶ S i)) where
  toFun g i := g ≫ biproduct.π S i
  map_add' f g := by funext i; exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := by funext i; exact Linear.smul_comp _ _ _ _ _ _
  invFun h := biproduct.lift h
  left_inv g := biproduct.hom_ext _ _ fun i => by simp only [biproduct.lift_π]
  right_inv h := by funext i; simp only [biproduct.lift_π]

/-- A monomorphism of `Vec_ℂ` is injective. -/
theorem injective_of_mono {X Y : FGModuleCat.{0} ℂ} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  let ι : FGModuleCat.of ℂ (LinearMap.ker f.hom.hom) ⟶ Y :=
    FGModuleCat.ofHom (LinearMap.ker f.hom.hom).subtype
  have h : ι ≫ f = 0 ≫ f := by
    ext z
    simp only [ι, Limits.zero_comp]
    exact z.2
  exact congrArg (fun g => g.hom.hom ⟨y, hy⟩) ((cancel_mono f).1 h)

/-- The unit `ℂ` of `Vec_ℂ` is simple. -/
theorem simple_unit : Simple (𝟙_ (FGModuleCat.{0} ℂ)) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h
      subst h
      have h1 := IsIso.inv_hom_id (0 : Y ⟶ 𝟙_ (FGModuleCat.{0} ℂ))
      rw [Limits.comp_zero] at h1
      exact one_ne_zero (α := ℂ) (congrArg (fun g => g.hom.hom (1 : ℂ)) h1.symm)
    · intro hf
      have hs : Function.Surjective f.hom.hom := by
        obtain ⟨y, hy⟩ : ∃ y, f.hom.hom y ≠ 0 := by
          by_contra! h
          exact hf (by ext y; exact h y)
        intro c
        let a : ℂ := f.hom.hom y
        have ha : a ≠ 0 := hy
        refine ⟨a⁻¹ • (show ℂ from c) • y, ?_⟩
        rw [map_smul, map_smul]
        change a⁻¹ * ((show ℂ from c) * a) = (show ℂ from c)
        rw [mul_comm (show ℂ from c), ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, hs⟩
      exact (e.toFGModuleCatIso).isIso_hom

/-- Every simple object of `Vec_ℂ` is isomorphic to the unit `ℂ`. -/
theorem nonempty_iso_unit_of_simple (X : FGModuleCat.{0} ℂ) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FGModuleCat.{0} ℂ)) := by
  have := simple_unit
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (by ext x; exact h x)
  let f : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ X := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X x)
  have : Mono f := ⟨fun g h hgh => by
    ext y
    exact smul_left_injective ℂ hx (congrArg (fun u => u.hom.hom y) hgh)⟩
  have hf : f ≠ 0 := fun h =>
    hx ((one_smul ℂ x).symm.trans (congrArg (fun u => u.hom.hom (1 : ℂ)) h))
  have := (Simple.mono_isIso_iff_nonzero f).2 hf
  exact ⟨(asIso f).symm⟩

/-- `dim ⨁_{i < n} ℂ = n` in `Vec_ℂ`. -/
theorem finrank_biproduct_unit (n : ℕ) :
    Module.finrank ℂ (⨁ fun _ : Fin n => 𝟙_ (FGModuleCat.{0} ℂ) : FGModuleCat.{0} ℂ) = n := by
  rw [← (homUnitEquiv _).finrank_eq, (homBiproductEquiv _ _).finrank_eq,
    (LinearEquiv.piCongrRight fun _ => homUnitEquiv (𝟙_ (FGModuleCat.{0} ℂ))).finrank_eq]
  exact Module.finrank_fin_fun ℂ

end Vec

section Fusion

/-- `dn` on morphisms, as a `ℂ`-linear equivalence. -/
noncomputable def dnEquiv (X Y : SmallVec) : (X ⟶ Y) ≃ₗ[ℂ] (dn.obj X ⟶ dn.obj Y) where
  toFun := dn.map
  map_add' _ _ := dn.map_add
  map_smul' := dn_map_smul
  invFun := dn.preimage
  left_inv _ := dn.preimage_map _
  right_inv _ := dn.map_preimage _

instance : dn.IsEquivalence := smallEquiv.isEquivalence_inverse

instance simple_unit_small : Simple (𝟙_ SmallVec) :=
  haveI := simple_unit
  (simple_obj_iff dn (𝟙_ SmallVec)).1 (inferInstanceAs (Simple (𝟙_ (FGModuleCat.{0} ℂ))))

instance : IsFusionCategory ℂ SmallVec where
  finiteDimensional_hom X Y := Module.Finite.equiv (dnEquiv X Y).symm
  exists_iso_biproduct_simple X := by
    refine ⟨Module.finrank ℂ (dn.obj X), fun _ => 𝟙_ _, fun _ => inferInstance, ⟨?_⟩⟩
    refine dn.preimageIso (?_ ≪≫ (dn.mapBiproduct _).symm)
    exact (LinearEquiv.ofFinrankEq (dn.obj X) _
      (finrank_biproduct_unit (Module.finrank ℂ (dn.obj X))).symm).toFGModuleCatIso
  exists_simple_representatives :=
    ⟨1, fun _ => 𝟙_ _, fun X _ =>
      haveI := simple_obj dn X
      ⟨0, ⟨dn.preimageIso (nonempty_iso_unit_of_simple (dn.obj X)).some⟩⟩⟩
  finrank_end_tensorUnit :=
    ((dnEquiv (𝟙_ SmallVec) (𝟙_ SmallVec)).trans (homUnitEquiv _)).finrank_eq.trans
      (Module.finrank_self ℂ)

instance : IsAbsolutelySimple ℂ (𝟙_ SmallVec) where
  surjective_algebraMap f := ⟨(homUnitEquiv _ (dn.map f) : ℂ), dn_map_injective (by
    erw [Algebra.algebraMap_eq_smul_one, dn_map_smul]
    ext
    change (show ℂ from homUnitEquiv _ (dn.map f)) • (1 : ℂ) = (dn.map f).hom.hom (1 : ℂ)
    rw [smul_eq_mul, mul_one]; rfl)⟩

end Fusion

open Functor.LaxMonoidal Functor.OplaxMonoidal

theorem dn_coevaluation (X : SmallVec) :
    dn.map (η_ X Xᘁ) = ε dn ≫ η_ (dn.obj X) (dn.obj X)ᘁ ≫ μ dn _ _ :=
  dn.map_preimage _

theorem dn_evaluation (X : SmallVec) :
    dn.map (ε_ X Xᘁ) = δ dn _ _ ≫ ε_ (dn.obj X) (dn.obj X)ᘁ ≫ η dn :=
  dn.map_preimage _

/-- The quantum-dimension loop of `V` in `Vec_ℂ` with trivial twist. -/
noncomputable def dimFG (V : FGModuleCat.{0} ℂ) : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ _ :=
  η_ V Vᘁ ≫ ((ρ_ V).inv ≫ V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ (α_ V Vᘁ (Vᘁ)ᘁ).inv ≫ (β_ V Vᘁ).hom ▷ (Vᘁ)ᘁ ≫
    ε_ V Vᘁ ▷ (Vᘁ)ᘁ ≫ (λ_ (Vᘁ)ᘁ).hom) ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ

theorem dn_μ (X Y : SmallVec) : μ dn X Y = 𝟙 _ := rfl
theorem dn_δ (X Y : SmallVec) : δ dn X Y = 𝟙 _ := rfl
theorem dn_ε : ε dn = 𝟙 _ := rfl
theorem dn_η : η dn = 𝟙 _ := rfl
theorem dn_braiding (X Y : SmallVec) : dn.map (β_ X Y).hom = (β_ (dn.obj X) (dn.obj Y)).hom :=
  rfl
theorem dn_associator_inv (X Y Z : SmallVec) :
    dn.map (α_ X Y Z).inv = (α_ (dn.obj X) (dn.obj Y) (dn.obj Z)).inv := by
  rw [Functor.Monoidal.map_associator_inv, dn_μ, dn_δ, dn_δ]
  erw [Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
theorem dn_leftUnitor (X : SmallVec) : dn.map (λ_ X).hom = (λ_ (dn.obj X)).hom := by
  rw [Functor.Monoidal.map_leftUnitor, dn_η, dn_δ]
  erw [Category.id_comp, MonoidalCategory.id_whiskerRight, Category.id_comp]
theorem dn_rightUnitor_inv (X : SmallVec) : dn.map (ρ_ X).inv = (ρ_ (dn.obj X)).inv := by
  rw [Functor.Monoidal.map_rightUnitor_inv, dn_ε, dn_μ]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem dn_dim (X : SmallVec) : dn.map (RibbonCategory.dim X) = dimFG (dn.obj X) := by
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, Functor.map_comp,
    dn_whiskerLeft, dn_whiskerRight, dn_coevaluation, dn_evaluation, dn_associator_inv,
    dn_leftUnitor, dn_rightUnitor_inv, dn_braiding, dn_ε, dn_η, dimFG]
  rfl

/-- The pivotal loop `V → V**` of `dimFG`. -/
noncomputable def pivFG (V : FGModuleCat.{0} ℂ) : V ⟶ (Vᘁ)ᘁ :=
  (ρ_ V).inv ≫ V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ (α_ V Vᘁ (Vᘁ)ᘁ).inv ≫ (β_ V Vᘁ).hom ▷ (Vᘁ)ᘁ ≫
    ε_ V Vᘁ ▷ (Vᘁ)ᘁ ≫ (λ_ (Vᘁ)ᘁ).hom

theorem pivFG_apply (V : FGModuleCat.{0} ℂ) (v : V) :
    (pivFG V).hom.hom v =
      ∑ j, (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V) j) v •
        (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V)).coord j := by
  show TensorProduct.lid ℂ _ (LinearMap.rTensor _ (contractLeft ℂ V)
    (LinearMap.rTensor _ (TensorProduct.comm ℂ V (Module.Dual ℂ V)).toLinearMap
      ((TensorProduct.assoc ℂ V (Module.Dual ℂ V) (Module.Dual ℂ (Module.Dual ℂ V))).symm
        (v ⊗ₜ[ℂ] coevaluation ℂ (Module.Dual ℂ V) (1 : ℂ))))) = _
  rw [coevaluation_apply_one, TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, contractLeft_apply, TensorProduct.lid_tmul]

/-- `pivFG` as a linear map between the plain duals. -/
noncomputable def pivLin (V : FGModuleCat.{0} ℂ) : V →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ V) :=
  (pivFG V).hom.hom

theorem dimFG_apply (V : FGModuleCat.{0} ℂ) :
    (show ℂ from (dimFG V).hom.hom (1 : ℂ)) = Module.finrank ℂ V := by
  show contractLeft ℂ (Module.Dual ℂ V) (LinearMap.rTensor (Module.Dual ℂ V) (pivLin V)
    (coevaluation ℂ V (1 : ℂ))) = _
  have hp : ∀ v, pivLin V v = _ := pivFG_apply V
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, contractLeft_apply, hp, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have key : ∀ i, ∑ j, (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V) j)
      (Module.Basis.ofVectorSpace ℂ V i) *
      (Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V)).coord j
        ((Module.Basis.ofVectorSpace ℂ V).coord i) = 1 := by
    intro i
    set b := Module.Basis.ofVectorSpace ℂ V
    set f := Module.Basis.ofVectorSpace ℂ (Module.Dual ℂ V)
    have h := congrArg (fun φ : Module.Dual ℂ V => φ (b i)) (f.sum_repr (b.coord i))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [Module.Basis.coord_apply, mul_comm]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℂ V)]

theorem homUnitEquiv_algebraMap (c : ℂ) :
    homUnitEquiv _ (dn.map (algebraMap ℂ (End (𝟙_ SmallVec)) c)) = c := by
  change homUnitEquiv _ (dn.map (c • 𝟙 (𝟙_ SmallVec))) = c
  refine (congrArg (homUnitEquiv _) (dn_map_smul c (𝟙 (𝟙_ SmallVec)))).trans ?_
  change c * 1 = c
  rw [mul_one]

theorem scalar_eq (f : 𝟙_ SmallVec ⟶ 𝟙_ SmallVec) :
    IsAbsolutelySimple.scalar ℂ f = homUnitEquiv _ (dn.map f) := by
  have h := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ SmallVec) f)
  rw [IsAbsolutelySimple.scalar]
  conv_rhs => rw [← h]
  rw [homUnitEquiv_algebraMap]

theorem qdim_unit : RibbonCategory.qdim ℂ (𝟙_ SmallVec) = 1 := by
  rw [RibbonCategory.qdim, scalar_eq]
  erw [dn_dim]
  refine (dimFG_apply _).trans ?_
  exact_mod_cast Module.finrank_self ℂ

theorem balancedInt_one (v : ℂˣ) : balancedInt v (((0 : ℕ) : ℤ) + 1) = 1 := by
  simp [balancedInt]

theorem qPow_zero (r : ℕ) : QuantumSl2.qPow r (((0 : ℕ) : ℂ) * ((0 : ℕ) + 2) / 2) = 1 := by
  simp [QuantumSl2.qPow]

theorem qPow_zero' :
    QuantumSl2.qPow (0 + 2) ((((0 : Fin 1) : ℕ) : ℂ) * (((0 : Fin 1) : ℕ) + 2) / 2) = 1 := by
  simp [QuantumSl2.qPow]

/-- The one sigma-summand of the level-`0` fusion rule. -/
@[instance_reducible]
def uniqueFusion (i j : Fin 1) : Unique (Σ m : Fin 1, Fin (AffineSl2.fusionCoeff 0 i j m)) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact { default := ⟨0, ⟨0, by decide⟩⟩, uniq := by decide }

theorem nonempty_iso_unit (X : SmallVec) [Simple X] : Nonempty (X ≅ 𝟙_ SmallVec) :=
  haveI := simple_obj dn X
  ⟨dn.preimageIso (nonempty_iso_unit_of_simple (dn.obj X)).some⟩

/-- DEGENERATE witness for `AffineSl2.VerlindeCategory` at level `l = 0`: the trivial ribbon
fusion category `Vec_ℂ` (made small), with `V_0 = 𝟙`, trivial twist and `dim V_0 = 1`. It shows
the fields are jointly satisfiable; it is not the Verlinde category at any level `l ≥ 1`. -/
noncomputable def ver0 : AffineSl2.VerlindeCategory.{1} 0 where
  C := SmallVec
  V _ := 𝟙_ SmallVec
  simple _ := inferInstance
  eq_of_iso i j _ := Fin.ext (by omega)
  exists_iso X _ := ⟨0, nonempty_iso_unit X⟩
  unitIso := Iso.refl _
  fusion i j :=
    letI := uniqueFusion i j
    λ_ _ ≪≫ (biproductUniqueIso
      (fun _ : Σ m : Fin 1, Fin (AffineSl2.fusionCoeff 0 i j m) => 𝟙_ SmallVec)).symm
  qdim_eq j := by
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    exact qdim_unit.trans (balancedInt_one _).symm
  twist_eq j := by
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [qPow_zero', one_smul]
    rfl

namespace Semion

noncomputable section

/-- `i^k` for `k ∈ ℤ/4`. -/
noncomputable def ipow (k : ZMod 4) : ℂ := Complex.I ^ k.val

theorem ipow_add (a b : ZMod 4) : ipow (a + b) = ipow a * ipow b := by
  rw [ipow, ipow, ipow, ← pow_add, ZMod.val_add,
    ← pow_eq_pow_mod (a.val + b.val) Complex.I_pow_four]

theorem ipow_zero : ipow 0 = 1 := by
  simp [ipow]

/-- Complex matrices between finite label sets: `Vec_ℂ` with chosen bases. -/
structure HMat where
  /-- The basis labels. -/
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]

attribute [instance] HMat.fintype HMat.decEq

namespace HMat

instance : Category HMat where
  Hom X Y := Matrix X.ι Y.ι ℂ
  id X := (1 : Matrix X.ι X.ι ℂ)
  comp {X Y Z} f g := (show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g)
  id_comp := Matrix.one_mul
  comp_id := Matrix.mul_one
  assoc := Matrix.mul_assoc

@[ext]
theorem hom_ext {X Y : HMat} {f g : X ⟶ Y} (h : ∀ i j, f i j = g i j) : f = g :=
  Matrix.ext h

theorem comp_apply {X Y Z : HMat} (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (k : Z.ι) :
    (f ≫ g) i k = ∑ j, f i j * g j k :=
  Matrix.mul_apply

theorem id_apply (X : HMat) (i j : X.ι) : (𝟙 X : X ⟶ X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

instance (X Y : HMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι ℂ))

instance (X Y : HMat) : Module ℂ (X ⟶ Y) :=
  inferInstanceAs (Module ℂ (Matrix X.ι Y.ι ℂ))

@[simp] theorem add_apply {X Y : HMat} (f g : X ⟶ Y) (i j) : (f + g) i j = f i j + g i j := rfl
@[simp] theorem zero_apply {X Y : HMat} (i j) : (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem smul_apply {X Y : HMat} (c : ℂ) (f : X ⟶ Y) (i j) : (c • f) i j = c * f i j :=
  rfl

instance : Preadditive HMat where
  add_comp _ _ _ f f' g := by
    ext i k; simp only [comp_apply, add_apply, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ f g g' := by
    ext i k; simp only [comp_apply, add_apply, mul_add, Finset.sum_add_distrib]

instance : Linear ℂ HMat where
  smul_comp _ _ _ c f g := by
    ext i k; simp only [comp_apply, smul_apply, mul_assoc, Finset.mul_sum]
  comp_smul _ _ _ f c g := by
    ext i k; simp only [comp_apply, smul_apply, mul_left_comm, Finset.mul_sum]

/-- The tensor product: labels are pairs. -/
abbrev tensorObj (X Y : HMat) : HMat := ⟨X.ι × Y.ι⟩

/-- The unit: one label. -/
abbrev unitObj : HMat := ⟨PUnit.{1}⟩

variable {X Y Z X' Y' Z' : HMat}

/-- The Kronecker product of matrices. -/
def kron (f : X ⟶ Y) (g : X' ⟶ Y') : tensorObj X X' ⟶ tensorObj Y Y' :=
  fun p q => f p.1 q.1 * g p.2 q.2

@[simp] theorem kron_apply (f : X ⟶ Y) (g : X' ⟶ Y') (p : X.ι × X'.ι) (q : Y.ι × Y'.ι) :
    kron f g p q = f p.1 q.1 * g p.2 q.2 := rfl

theorem kron_comp_kron (f : X ⟶ Y) (g : X' ⟶ Y') (f' : Y ⟶ Z) (g' : Y' ⟶ Z') :
    kron f g ≫ kron f' g' = kron (f ≫ f') (g ≫ g') := by
  ext p q
  rw [comp_apply, kron_apply, comp_apply, comp_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [kron_apply]
  ring

theorem kron_id (X Y : HMat) : kron (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, id_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The signed permutation matrix `e_a ↦ i^{s a} e_{e a}`. -/
def sperm (e : X.ι → Y.ι) (s : X.ι → ZMod 4) : X ⟶ Y :=
  fun a b => if e a = b then ipow (s a) else 0

theorem sperm_comp_apply (e : X.ι → Y.ι) (s : X.ι → ZMod 4) (f : Y ⟶ Z) (a : X.ι) (c : Z.ι) :
    (sperm e s ≫ f) a c = ipow (s a) * f (e a) c := by
  rw [comp_apply]
  simp [sperm]

theorem comp_sperm_apply (f : X ⟶ Y) (e : Y.ι → Z.ι) (e' : Z.ι → Y.ι)
    (h₁ : ∀ y, e' (e y) = y) (h₂ : ∀ z, e (e' z) = z) (s : Y.ι → ZMod 4) (a : X.ι) (c : Z.ι) :
    (f ≫ sperm e s) a c = f a (e' c) * ipow (s (e' c)) := by
  rw [comp_apply]
  have h : ∀ b, (e b = c) ↔ (b = e' c) := fun b =>
    ⟨fun h => h ▸ (h₁ b).symm, fun h => h ▸ h₂ c⟩
  simp only [sperm, mul_ite, mul_zero, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sperm_comp_sperm (e : X.ι → Y.ι) (s : X.ι → ZMod 4) (e' : Y.ι → Z.ι)
    (s' : Y.ι → ZMod 4) : sperm e s ≫ sperm e' s' = sperm (e' ∘ e) (fun a => s a + s' (e a)) := by
  ext a c
  rw [sperm_comp_apply]
  simp only [sperm, Function.comp, ipow_add]
  split_ifs <;> simp

theorem kron_sperm (e : X.ι → Y.ι) (s : X.ι → ZMod 4) (e' : X'.ι → Y'.ι) (s' : X'.ι → ZMod 4) :
    kron (sperm e s) (sperm e' s') =
      sperm (Prod.map e e') (fun p : X.ι × X'.ι => s p.1 + s' p.2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [kron_apply, sperm, Prod.map, Prod.mk.injEq, ipow_add]
  split_ifs <;> simp_all

theorem id_eq_sperm (X : HMat) : 𝟙 X = sperm id (fun _ => 0) := by
  ext a b
  rw [id_apply]
  simp [sperm, ipow_zero]

theorem sperm_eq {e e' : X.ι → Y.ι} {s s' : X.ι → ZMod 4} (he : ∀ a, e a = e' a)
    (hs : ∀ a, s a = s' a) : sperm e s = sperm e' s' := by
  rw [funext he, funext hs]

/-- The linear map `v ↦ v ᵥ* f` of a matrix. -/
def lin {X Y : HMat} (f : X ⟶ Y) : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ) :=
  Matrix.toLin' (Matrix.transpose (show Matrix X.ι Y.ι ℂ from f))

/-- `HMat ⥤ FGModuleCat ℂ`, `X ↦ ℂ^X.ι`. -/
def toFG : HMat ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ (X.ι → ℂ)
  map f := FGModuleCat.ofHom (lin f)
  map_id X := by
    ext1
    change lin (1 : Matrix X.ι X.ι ℂ) = LinearMap.id
    rw [lin, Matrix.transpose_one, Matrix.toLin'_one]
  map_comp {X Y Z} f g := by
    ext1
    change Matrix.toLin' (Matrix.transpose
      ((show Matrix X.ι Y.ι ℂ from f) * (show Matrix Y.ι Z.ι ℂ from g))) = lin g ∘ₗ lin f
    rw [lin, lin, Matrix.transpose_mul, Matrix.toLin'_mul]

/-- `toFG` is fully faithful. -/
def toFGFullyFaithful : toFG.FullyFaithful where
  preimage {X Y} φ := show Matrix X.ι Y.ι ℂ from
    Matrix.transpose (LinearMap.toMatrix' (φ.hom.hom : (X.ι → ℂ) →ₗ[ℂ] (Y.ι → ℂ)))
  map_preimage {X Y} φ := by
    ext1
    exact (congrArg Matrix.toLin' (Matrix.transpose_transpose _)).trans
      (Matrix.toLin'_toMatrix' _)
  preimage_map {X Y} f := by
    change Matrix.transpose (LinearMap.toMatrix' (lin f)) = f
    rw [lin, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]

instance : toFG.Full := toFGFullyFaithful.full

instance : toFG.Faithful := toFGFullyFaithful.faithful

instance : toFG.EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank ℂ V)⟩,
    ⟨((Module.finBasis ℂ V).equivFun.toFGModuleCatIso).symm⟩⟩

instance : toFG.IsEquivalence where

instance : HasFiniteProducts HMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toFG⟩

instance : Abelian HMat := abelianOfEquivalence toFG

/-- The permutation matrix of a map of labels. -/
def perm (e : X.ι → Y.ι) : X ⟶ Y := fun a b => if e a = b then 1 else 0

theorem perm_comp (e : X.ι → Y.ι) (e' : Y.ι → Z.ι) : perm e ≫ perm e' = perm (e' ∘ e) := by
  ext a c
  rw [comp_apply, Finset.sum_eq_single (e a)]
  · simp [perm]
  · intro b _ hb
    simp [perm, Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem perm_id (X : HMat) : perm (id : X.ι → X.ι) = 𝟙 X := by
  ext a b
  rw [id_apply]
  rfl

/-- The isomorphism given by a bijection of labels. -/
def permIso' (e : X.ι → Y.ι) (e' : Y.ι → X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) : X ≅ Y where
  hom := perm e
  inv := perm e'
  hom_inv_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₁)
  inv_hom_id := by
    rw [perm_comp, ← perm_id]
    exact congrArg perm (funext h₂)

theorem sum_unit (φ : unitObj.ι → ℂ) : ∑ x, φ x = φ PUnit.unit :=
  Finset.sum_eq_single PUnit.unit (fun _ _ h => absurd rfl h)
    (fun h => absurd (Finset.mem_univ _) h)

theorem hom_sum_apply {J : Type*} {X Y : HMat} (s : Finset J) (g : J → (X ⟶ Y)) (a : X.ι)
    (b : Y.ι) : (∑ j ∈ s, g j) a b = ∑ j ∈ s, g j a b :=
  Matrix.sum_apply a b s g

end HMat

/-- An object of the semion category: basis labels with a degree in `ℤ/2`. -/
structure SMat where
  /-- The underlying labelled space. -/
  X : HMat
  /-- The degree of each basis vector. -/
  deg : X.ι → ZMod 2

namespace SMat

open HMat

/-- The degree-preserving matrices. -/
def graded (X Y : SMat) : Submodule ℂ (X.X ⟶ Y.X) where
  carrier := {f | ∀ a b, X.deg a ≠ Y.deg b → f a b = 0}
  add_mem' {f g} hf hg a b h := by
    rw [HMat.add_apply, hf a b h, hg a b h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c f hf a b h := by
    rw [HMat.smul_apply, hf a b h, mul_zero]

instance : Category.{1} SMat where
  Hom X Y := ULift.{1} (graded X Y)
  id X := ⟨⟨𝟙 X.X, fun a b h => by
    rw [HMat.id_apply, if_neg fun e => h (congrArg X.deg e)]⟩⟩
  comp {X Y Z} f g := ⟨⟨f.down.1 ≫ g.down.1, fun a c h => by
    rw [HMat.comp_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : X.deg a = Y.deg b
    · rw [g.down.2 b c fun e => h (hb.trans e), mul_zero]
    · rw [f.down.2 a b hb, zero_mul]⟩⟩
  id_comp f := ULift.ext _ _ (Subtype.ext (Category.id_comp f.down.1))
  comp_id f := ULift.ext _ _ (Subtype.ext (Category.comp_id f.down.1))
  assoc f g h := ULift.ext _ _ (Subtype.ext (Category.assoc f.down.1 g.down.1 h.down.1))

variable {X Y Z : SMat}

/-- The matrix of a morphism. -/
def v (f : X ⟶ Y) : X.X ⟶ Y.X := f.down.1

/-- A degree-preserving matrix as a morphism. -/
def mk' (m : X.X.ι → Y.X.ι → ℂ) (hm : ∀ a b, X.deg a ≠ Y.deg b → m a b = 0) : X ⟶ Y := ⟨⟨m, hm⟩⟩

@[simp] theorem v_mk'_apply (m : X.X.ι → Y.X.ι → ℂ) (hm : ∀ a b, X.deg a ≠ Y.deg b → m a b = 0)
    (a : X.X.ι) (b : Y.X.ι) : v (mk' m hm) a b = m a b := rfl

theorem hom_ext' {f g : X ⟶ Y} (h : v f = v g) : f = g := ULift.ext _ _ (Subtype.ext h)

theorem hom_zero (f : X ⟶ Y) {a : X.X.ι} {b : Y.X.ι} (h : X.deg a ≠ Y.deg b) : v f a b = 0 :=
  f.down.2 a b h

@[simp] theorem comp_v (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f ≫ v g := rfl
@[simp] theorem id_v (X : SMat) : v (𝟙 X) = 𝟙 X.X := rfl

instance (X Y : SMat) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (ULift (graded X Y)))

instance (X Y : SMat) : Module ℂ (X ⟶ Y) := inferInstanceAs (Module ℂ (ULift (graded X Y)))

@[simp] theorem add_v (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl
@[simp] theorem smul_v (c : ℂ) (f : X ⟶ Y) : v (c • f) = c • v f := rfl
@[simp] theorem zero_v : v (0 : X ⟶ Y) = 0 := rfl

instance : Preadditive SMat where
  add_comp _ _ _ f f' g := hom_ext' (by
    rw [comp_v, add_v, add_v, comp_v, comp_v]
    exact Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ f g g' := hom_ext' (by
    rw [comp_v, add_v, add_v, comp_v, comp_v]
    exact Preadditive.comp_add _ _ _ _ _ _)

instance : Linear ℂ SMat where
  smul_comp _ _ _ c f g := hom_ext' (by
    rw [comp_v, smul_v, smul_v, comp_v]
    exact Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ f c g := hom_ext' (by
    rw [comp_v, smul_v, smul_v, comp_v]
    exact Linear.comp_smul _ _ _ _ _ _)

theorem sum_v {J : Type*} (s : Finset J) (g : J → (X ⟶ Y)) :
    v (∑ j ∈ s, g j) = ∑ j ∈ s, v (g j) :=
  map_sum ((graded X Y).subtype.comp (ULift.moduleEquiv (R := ℂ)).toLinearMap) g s

/-- The semion `3`-cocycle, as an exponent of `i`: `ω(1,1,1) = i² = −1`, else `1`. -/
def omega (x y z : ZMod 2) : ZMod 4 := if x = 1 ∧ y = 1 ∧ z = 1 then 2 else 0

/-- The semion braiding, as an exponent of `i`: `c(1,1) = i`, else `1`. -/
def braid (x y : ZMod 2) : ZMod 4 := if x = 1 ∧ y = 1 then 1 else 0

/-- The semion twist, as an exponent of `i`: `θ_1 = i`, `θ_0 = 1`. -/
def tw (x : ZMod 2) : ZMod 4 := if x = 1 then 1 else 0

/-- The tensor product, degrees adding. -/
abbrev tensorObj (X Y : SMat) : SMat := ⟨HMat.tensorObj X.X Y.X, fun p => X.deg p.1 + Y.deg p.2⟩

/-- The unit, in degree `0`. -/
abbrev unitObj : SMat := ⟨HMat.unitObj, fun _ => 0⟩

theorem sperm_mem (e : X.X.ι → Y.X.ι) (s : X.X.ι → ZMod 4) (he : ∀ a, Y.deg (e a) = X.deg a) :
    ∀ a b, X.deg a ≠ Y.deg b → sperm e s a b = 0 := fun a b h => by
  simp only [sperm]
  rw [if_neg]
  rintro rfl
  exact h (he a).symm

/-- The isomorphism of a degree-preserving signed bijection of labels. -/
def spermIso (e : X.X.ι → Y.X.ι) (e' : Y.X.ι → X.X.ι) (h₁ : ∀ x, e' (e x) = x)
    (h₂ : ∀ y, e (e' y) = y) (he : ∀ a, Y.deg (e a) = X.deg a) (s : X.X.ι → ZMod 4)
    (s' : Y.X.ι → ZMod 4) (hs : ∀ a, s a + s' (e a) = 0) (hs' : ∀ b, s' b + s (e' b) = 0) :
    X ≅ Y where
  hom := mk' (sperm e s) (sperm_mem e s he)
  inv := mk' (sperm e' s') (sperm_mem e' s' fun b => by
    have := he (e' b)
    rw [h₂] at this
    exact this.symm)
  hom_inv_id := hom_ext' (by
    change sperm e s ≫ sperm e' s' = 𝟙 X.X
    rw [sperm_comp_sperm, id_eq_sperm]
    exact sperm_eq h₁ hs)
  inv_hom_id := hom_ext' (by
    change sperm e' s' ≫ sperm e s = 𝟙 Y.X
    rw [sperm_comp_sperm, id_eq_sperm]
    exact sperm_eq h₂ hs')

theorem kron_mem {X Y X' Y' : SMat} (f : X ⟶ Y) (g : X' ⟶ Y') :
    ∀ p q, (tensorObj X X').deg p ≠ (tensorObj Y Y').deg q → HMat.kron (v f) (v g) p q = 0 :=
  fun p q h => by
  rw [HMat.kron_apply]
  by_cases h₁ : X.deg p.1 = Y.deg q.1
  · rw [hom_zero g fun h₂ => h (by
      change X.deg p.1 + X'.deg p.2 = Y.deg q.1 + Y'.deg q.2
      rw [h₁, h₂]), mul_zero]
  · rw [hom_zero f h₁, zero_mul]

theorem omega_add_self (x y z : ZMod 2) : omega x y z + omega x y z = 0 := by
  revert x y z
  decide

instance : MonoidalCategoryStruct SMat where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := mk' (HMat.kron (𝟙 X.X) (v g)) (kron_mem (𝟙 X) g)
  whiskerRight f Y := mk' (HMat.kron (v f) (𝟙 Y.X)) (kron_mem f (𝟙 Y))
  tensorHom f g := mk' (HMat.kron (v f) (v g)) (kron_mem f g)
  tensorUnit := unitObj
  associator X Y Z := spermIso (X := tensorObj (tensorObj X Y) Z)
    (Y := tensorObj X (tensorObj Y Z))
    (fun p => (p.1.1, (p.1.2, p.2))) (fun p => ((p.1, p.2.1), p.2.2))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (add_assoc _ _ _).symm)
    (fun p => omega (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2))
    (fun p => omega (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2))
    (fun _ => omega_add_self _ _ _) (fun _ => omega_add_self _ _ _)
  leftUnitor X := spermIso (fun p : PUnit.{1} × X.X.ι => p.2) (fun a => (PUnit.unit, a))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (zero_add _).symm) (fun _ => 0) (fun _ => 0)
    (fun _ => add_zero 0) (fun _ => add_zero 0)
  rightUnitor X := spermIso (fun p : X.X.ι × PUnit.{1} => p.1) (fun a => (a, PUnit.unit))
    (fun _ => rfl) (fun _ => rfl) (fun _ => (add_zero _).symm) (fun _ => 0) (fun _ => 0)
    (fun _ => add_zero 0) (fun _ => add_zero 0)

theorem whiskerLeft_v (X : SMat) (g : Y ⟶ Z) : v (X ◁ g) = HMat.kron (𝟙 X.X) (v g) := rfl
theorem whiskerRight_v (f : Y ⟶ Z) (X : SMat) : v (f ▷ X) = HMat.kron (v f) (𝟙 X.X) := rfl
theorem tensorHom_v {X Y X' Y' : SMat} (f : X ⟶ Y) (g : X' ⟶ Y') :
    v (f ⊗ₘ g) = HMat.kron (v f) (v g) := rfl
theorem associator_hom_v (X Y Z : SMat) : v (α_ X Y Z).hom =
    sperm (X := HMat.tensorObj (HMat.tensorObj X.X Y.X) Z.X)
      (Y := HMat.tensorObj X.X (HMat.tensorObj Y.X Z.X)) (fun p => (p.1.1, (p.1.2, p.2)))
      (fun p => omega (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2)) := rfl
theorem associator_inv_v (X Y Z : SMat) : v (α_ X Y Z).inv =
    sperm (X := HMat.tensorObj X.X (HMat.tensorObj Y.X Z.X))
      (Y := HMat.tensorObj (HMat.tensorObj X.X Y.X) Z.X) (fun p => ((p.1, p.2.1), p.2.2))
      (fun p => omega (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2)) := rfl
theorem leftUnitor_hom_v (X : SMat) : v (λ_ X).hom =
    sperm (X := HMat.tensorObj HMat.unitObj X.X) (fun p => p.2) (fun _ => 0) := rfl
theorem leftUnitor_inv_v (X : SMat) : v (λ_ X).inv =
    sperm (Y := HMat.tensorObj HMat.unitObj X.X) (fun a => (PUnit.unit, a)) (fun _ => 0) := rfl
theorem rightUnitor_hom_v (X : SMat) : v (ρ_ X).hom =
    sperm (X := HMat.tensorObj X.X HMat.unitObj) (fun p => p.1) (fun _ => 0) := rfl
theorem rightUnitor_inv_v (X : SMat) : v (ρ_ X).inv =
    sperm (Y := HMat.tensorObj X.X HMat.unitObj) (fun a => (a, PUnit.unit)) (fun _ => 0) := rfl

theorem unit_id_apply : (𝟙 (𝟙_ SMat).X : (𝟙_ SMat).X ⟶ _) PUnit.unit PUnit.unit = 1 := rfl

@[simp] theorem tensor_deg (X Y : SMat) (p : X.X.ι × Y.X.ι) :
    (X ⊗ Y).deg p = X.deg p.1 + Y.deg p.2 := rfl

theorem sum_tensor (X Y : SMat) (f : (X ⊗ Y).X.ι → ℂ) : ∑ p, f p = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type f

@[simp] theorem unit_deg (u : PUnit.{1}) : (𝟙_ SMat).deg u = 0 := rfl

instance : MonoidalCategory SMat where
  tensorHom_def f g := hom_ext' (by
    rw [comp_v, tensorHom_v, whiskerRight_v, whiskerLeft_v, kron_comp_kron, Category.comp_id,
      Category.id_comp])
  id_tensorHom_id X Y := hom_ext' (kron_id X.X Y.X)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext' (kron_comp_kron _ _ _ _)
  whiskerLeft_id X Y := hom_ext' (kron_id X.X Y.X)
  id_whiskerRight X Y := hom_ext' (kron_id X.X Y.X)
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := hom_ext' (by
    rw [comp_v, comp_v, tensorHom_v, tensorHom_v, tensorHom_v, tensorHom_v, associator_hom_v,
      associator_hom_v]
    ext ⟨⟨a, b⟩, c⟩ ⟨x, y, z⟩
    rw [comp_sperm_apply _ _ (fun p : Y₁.X.ι × (Y₂.X.ι × Y₃.X.ι) => ((p.1, p.2.1), p.2.2))
      (fun _ => rfl) (fun _ => rfl),
      sperm_comp_apply]
    simp only [kron_apply]
    by_cases h₁ : X₁.deg a = Y₁.deg x
    · by_cases h₂ : X₂.deg b = Y₂.deg y
      · by_cases h₃ : X₃.deg c = Y₃.deg z
        · rw [h₁, h₂, h₃]; ring
        · simp [hom_zero f₃ h₃]
      · simp [hom_zero f₂ h₂]
    · simp [hom_zero f₁ h₁])
  leftUnitor_naturality {X Y} f := hom_ext' (by
    rw [comp_v, comp_v, whiskerLeft_v, leftUnitor_hom_v, leftUnitor_hom_v]
    ext ⟨⟨⟩, a⟩ b
    rw [comp_sperm_apply _ _ (fun b => (PUnit.unit, b)) (fun _ => rfl) (fun _ => rfl),
      sperm_comp_apply]
    simp [unit_id_apply, ipow_zero])
  rightUnitor_naturality {X Y} f := hom_ext' (by
    rw [comp_v, comp_v, whiskerRight_v, rightUnitor_hom_v, rightUnitor_hom_v]
    ext ⟨a, ⟨⟩⟩ b
    rw [comp_sperm_apply _ _ (fun b => (b, PUnit.unit)) (fun _ => rfl) (fun _ => rfl),
      sperm_comp_apply]
    simp [unit_id_apply, ipow_zero])
  pentagon W X Y Z := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, id_eq_sperm,
      kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, unit_deg]
    generalize W.deg a = w
    generalize X.deg b = x
    generalize Y.deg c = y
    generalize Z.deg d = z
    revert w x y z
    decide)
  triangle X Y := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, leftUnitor_hom_v,
      rightUnitor_hom_v, id_eq_sperm, kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨⟨a, u⟩, b⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, unit_deg]
    generalize X.deg a = x
    generalize Y.deg b = y
    revert x y
    decide)

instance : MonoidalPreadditive SMat where
  whiskerLeft_zero := hom_ext' (by ext; simp [whiskerLeft_v])
  zero_whiskerRight := hom_ext' (by ext; simp [whiskerRight_v])
  whiskerLeft_add _ _ := hom_ext' (by ext; simp [whiskerLeft_v, mul_add])
  add_whiskerRight _ _ := hom_ext' (by ext; simp [whiskerRight_v, add_mul])

instance : MonoidalLinear ℂ SMat where
  whiskerLeft_smul _ _ _ _ _ := hom_ext' (by ext; simp [whiskerLeft_v]; ring)
  smul_whiskerRight _ _ _ _ _ := hom_ext' (by ext; simp [whiskerRight_v]; ring)

theorem two_deg (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

@[simp] theorem ipow_omega_mul_self (x y z : ZMod 2) :
    ipow (omega x y z) * ipow (omega x y z) = 1 := by
  rw [← ipow_add, omega_add_self, ipow_zero]

/-- The braiding `c_{X,Y}`, `e_a ⊗ e_b ↦ i^{deg a · deg b} e_b ⊗ e_a`. -/
def braidIso (X Y : SMat) : X ⊗ Y ≅ Y ⊗ X :=
  spermIso (X := tensorObj X Y) (Y := tensorObj Y X) Prod.swap Prod.swap
    (fun _ => rfl) (fun _ => rfl) (fun _ => add_comm _ _)
    (fun p => braid (X.deg p.1) (Y.deg p.2)) (fun p => -braid (X.deg p.2) (Y.deg p.1))
    (fun _ => add_neg_cancel _) (fun _ => neg_add_cancel _)

theorem braidIso_hom_v (X Y : SMat) : v (braidIso X Y).hom =
    sperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) Prod.swap
      (fun p => braid (X.deg p.1) (Y.deg p.2)) := rfl

theorem braidIso_inv_v (X Y : SMat) : v (braidIso X Y).inv =
    sperm (X := HMat.tensorObj Y.X X.X) (Y := HMat.tensorObj X.X Y.X) Prod.swap
      (fun p => -braid (X.deg p.2) (Y.deg p.1)) := rfl

instance : BraidedCategory SMat where
  braiding := braidIso
  braiding_naturality_right X {Y Z} f := hom_ext' (by
    rw [comp_v, comp_v, whiskerLeft_v, whiskerRight_v, braidIso_hom_v, braidIso_hom_v]
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [comp_sperm_apply _ _ Prod.swap (fun _ => rfl) (fun _ => rfl), sperm_comp_apply]
    simp only [kron_apply, Prod.swap, HMat.id_apply]
    by_cases h : Y.deg b = Z.deg c
    · rw [h]
      by_cases had : a = d
      · subst had; simp; ring
      · simp [had, Ne.symm had]
    · simp [hom_zero f h])
  braiding_naturality_left {X Y} f Z := hom_ext' (by
    rw [comp_v, comp_v, whiskerLeft_v, whiskerRight_v, braidIso_hom_v, braidIso_hom_v]
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [comp_sperm_apply _ _ Prod.swap (fun _ => rfl) (fun _ => rfl), sperm_comp_apply]
    simp only [kron_apply, Prod.swap, HMat.id_apply]
    by_cases h : X.deg a = Y.deg d
    · rw [h]
      by_cases hbc : b = c
      · subst hbc; simp; ring
      · simp [hbc, Ne.symm hbc]
    · simp [hom_zero f h])
  hexagon_forward X Y Z := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, braidIso_hom_v,
      id_eq_sperm, kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨⟨a, b⟩, c⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, Prod.swap]
    generalize X.deg a = x
    generalize Y.deg b = y
    generalize Z.deg c = z
    revert x y z
    decide)
  hexagon_reverse X Y Z := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v, braidIso_hom_v,
      id_eq_sperm, kron_sperm, sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨a, ⟨b, c⟩⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, Prod.swap]
    generalize X.deg a = x
    generalize Y.deg b = y
    generalize Z.deg c = z
    revert x y z
    decide)

theorem braiding_hom_v (X Y : SMat) : v (β_ X Y).hom =
    sperm (X := HMat.tensorObj X.X Y.X) (Y := HMat.tensorObj Y.X X.X) Prod.swap
      (fun p => braid (X.deg p.1) (Y.deg p.2)) := rfl

/-- The coevaluation `1 ↦ Σ_a e_a ⊗ e_a`. -/
def cup (X : SMat) : 𝟙_ SMat ⟶ X ⊗ X :=
  mk' (fun _ p => if p.1 = p.2 then 1 else 0) fun _ p h => by
    rw [if_neg]
    intro e
    apply h
    change (0 : ZMod 2) = X.deg p.1 + X.deg p.2
    rw [e, two_deg]

/-- The evaluation `e_a ⊗ e_b ↦ δ_{ab} ω(a,a,a)`. -/
def cap (X : SMat) : X ⊗ X ⟶ 𝟙_ SMat :=
  mk' (fun p _ => if p.1 = p.2 then ipow (omega (X.deg p.1) (X.deg p.1) (X.deg p.1)) else 0)
    fun p _ h => by
    rw [if_neg]
    intro e
    apply h
    change X.deg p.1 + X.deg p.2 = (0 : ZMod 2)
    rw [e, two_deg]

theorem cup_apply (X : SMat) (u : PUnit.{1}) (p : X.X.ι × X.X.ι) :
    v (cup X) u p = if p.1 = p.2 then 1 else 0 := rfl

theorem cap_apply (X : SMat) (p : X.X.ι × X.X.ι) (u : PUnit.{1}) :
    v (cap X) p u = if p.1 = p.2 then ipow (omega (X.deg p.1) (X.deg p.1) (X.deg p.1)) else 0 :=
  rfl

instance exactPairing (X : SMat) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v, rightUnitor_hom_v,
      leftUnitor_inv_v, sperm_comp_sperm]
    ext ⟨b, ⟨⟩⟩ ⟨⟨⟩, b'⟩
    simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [sum_tensor, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, ipow_zero, Function.comp_apply]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', ipow_zero]
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl, if_pos rfl, ipow_omega_mul_self]
    · rw [if_neg h, if_neg fun e => h (congrArg Prod.snd e)])
  evaluation_coevaluation' := hom_ext' (by
    simp only [comp_v, whiskerLeft_v, whiskerRight_v, associator_hom_v, rightUnitor_inv_v,
      leftUnitor_hom_v, sperm_comp_sperm]
    ext ⟨⟨⟩, b⟩ ⟨b', ⟨⟩⟩
    simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [sum_tensor, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, ipow_zero, Function.comp_apply]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', ipow_zero]
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg fun e => h (congrArg Prod.fst e)])

instance : RigidCategory SMat where
  rightDual X := ⟨X⟩
  leftDual X := ⟨X⟩

theorem coev_v (X : SMat) : v (η_ X Xᘁ) = v (cup X) := rfl
theorem ev_v (X : SMat) : v (ε_ X Xᘁ) = v (cap X) := rfl
@[simp] theorem card_unit : Fintype.card (𝟙_ SMat).X.ι = 1 := rfl
@[simp] theorem dual_deg (X : SMat) (a : X.X.ι) : (Xᘁ).deg a = X.deg a := rfl

/-- The twist `θ_X`, `e_a ↦ i^{deg a} e_a`. -/
def twistIso (X : SMat) : X ≅ X :=
  spermIso (X := X) (Y := X) id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => tw (X.deg a)) (fun a => -tw (X.deg a)) (fun _ => add_neg_cancel _)
    (fun _ => neg_add_cancel _)

theorem twistIso_hom_v (X : SMat) :
    v (twistIso X).hom = sperm (X := X.X) id (fun a => tw (X.deg a)) := rfl

instance : BalancedCategory SMat where
  twist := twistIso
  twist_naturality {X Y} f := hom_ext' (by
    rw [comp_v, comp_v, twistIso_hom_v, twistIso_hom_v]
    ext a b
    rw [comp_sperm_apply _ _root_.id _root_.id (fun _ => rfl) (fun _ => rfl), sperm_comp_apply]
    simp only [id_eq]
    by_cases h : X.deg a = Y.deg b
    · rw [h]; ring
    · simp [hom_zero f h])
  twist_tensor X Y := hom_ext' (by
    simp only [comp_v, tensorHom_v, twistIso_hom_v, braiding_hom_v, kron_sperm,
      sperm_comp_sperm]
    refine sperm_eq (fun _ => rfl) fun ⟨a, b⟩ => ?_
    simp only [Function.comp_apply, Prod.map, id_eq, tensor_deg, Prod.swap]
    generalize X.deg a = x
    generalize Y.deg b = y
    revert x y
    decide)

theorem twist_hom_v (X : SMat) :
    v (BalancedCategory.twist X).hom = sperm (X := X.X) id (fun a => tw (X.deg a)) := rfl

instance : RibbonCategory SMat where
  twist_rightDual X := hom_ext' (by
    simp only [rightAdjointMate, comp_v, whiskerLeft_v, whiskerRight_v, associator_inv_v,
      rightUnitor_inv_v, leftUnitor_hom_v, coev_v, ev_v, twist_hom_v]
    ext b a
    simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
      sum_tensor, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ipow_zero]
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
    by_cases h : b = a
    · subst h
      simp
    · simp [h])

/-- The one-dimensional object in degree `g`. -/
abbrev simpleObj (g : ZMod 2) : SMat := ⟨HMat.unitObj, fun _ => g⟩

theorem dim_simpleObj (g : ZMod 2) :
    v (RibbonCategory.dim (simpleObj g)) PUnit.unit PUnit.unit = 1 := by
  simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, comp_v, whiskerLeft_v,
    whiskerRight_v, associator_inv_v, rightUnitor_inv_v, leftUnitor_hom_v, coev_v, ev_v,
    twist_hom_v, braiding_hom_v]
  simp only [HMat.comp_apply, kron_apply, cup_apply, cap_apply, HMat.id_apply, sperm,
    sum_tensor, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ipow_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq']
  simp only [← ipow_add]
  convert ipow_zero using 2
  revert g
  decide

/-- The degree-`g` part of `X`. -/
abbrev part (X : SMat) (g : ZMod 2) : HMat := ⟨{a // X.deg a = g}⟩

theorem sum_part (f : X ⟶ Y) (h : Y ⟶ Z) {g : ZMod 2} (a : (part X g).ι) (c : Z.X.ι) :
    ∑ b, v f a.1 b * v h b c = ∑ b : (part Y g).ι, v f a.1 b.1 * v h b.1 c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => Y.deg b = g)
    (fun b => v f a.1 b * v h b c), add_eq_left]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hom_zero f fun e => b.2 (e.symm.trans a.2), zero_mul]

/-- `X ↦ (X_g)_{g ∈ ℤ/2}`. -/
def toPieces : SMat ⥤ (Discrete (ZMod 2) ⥤ HMat) where
  obj X := Discrete.functor (part X)
  map {X Y} f := Discrete.natTrans fun g =>
    (show Matrix (part X g.as).ι (part Y g.as).ι ℂ from fun a b => v f a.1 b.1)
  map_id X := by
    ext g a b
    change (𝟙 X.X : X.X ⟶ X.X) a.1 b.1 = (𝟙 (part X g.as) : _ ⟶ _) a b
    rw [HMat.id_apply, HMat.id_apply]
    simp only [Subtype.ext_iff]
  map_comp {X Y Z} f h := by
    ext g a c
    change (v f ≫ v h) a.1 c.1 = ∑ b : (part Y g.as).ι, v f a.1 b.1 * v h b.1 c.1
    rw [HMat.comp_apply, sum_part]

/-- `toPieces` is fully faithful. -/
def toPiecesFullyFaithful : toPieces.FullyFaithful where
  preimage {X Y} η := mk' (fun a b => if h : Y.deg b = X.deg a then
      η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, h⟩ else 0) fun _ _ h => dif_neg (Ne.symm h)
  map_preimage {X Y} η := by
    ext g a b
    obtain ⟨g⟩ := g
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have key : ∀ (g' : ZMod 2) (ha : X.deg a = g') (hb : Y.deg b = g'),
        η.app ⟨g'⟩ ⟨a, ha⟩ ⟨b, hb⟩ = η.app ⟨X.deg a⟩ ⟨a, rfl⟩ ⟨b, hb.trans ha.symm⟩ := by
      rintro g' rfl hb
      rfl
    exact (dif_pos (hb.trans ha.symm)).trans (key g ha hb).symm
  preimage_map {X Y} f := by
    refine hom_ext' (HMat.hom_ext fun a b => ?_)
    change (if h : Y.deg b = X.deg a then v f a b else 0) = v f a b
    split_ifs with h
    · rfl
    · exact (hom_zero f (Ne.symm h)).symm

instance : toPieces.Full := toPiecesFullyFaithful.full

instance : toPieces.Faithful := toPiecesFullyFaithful.faithful

instance : toPieces.EssSurj where
  mem_essImage F := ⟨⟨⟨Σ g : ZMod 2, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩, ⟨Discrete.natIso fun g =>
    HMat.permIso' (X := part ⟨⟨Σ g : ZMod 2, (F.obj ⟨g⟩).ι⟩, Sigma.fst⟩ g.as) (Y := F.obj g)
      (fun p => cast (congrArg (fun g' : ZMod 2 => (F.obj ⟨g'⟩).ι) p.2 :) p.1.2)
      (fun x => ⟨⟨g.as, x⟩, rfl⟩)
      (fun p => Subtype.ext (Sigma.ext p.2.symm (cast_heq _ _)))
      (fun _ => rfl)⟩⟩

instance : toPieces.IsEquivalence where

instance : HasFiniteProducts SMat :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toPieces⟩

instance : Abelian SMat := abelianOfEquivalence toPieces

@[simp] theorem simpleObj_deg (g : ZMod 2) (u : PUnit.{1}) : (simpleObj g).deg u = g := rfl

/-- The basis vector `e_y : ℂ_{deg y} ⟶ Y`. -/
def basisVec (Y : SMat) (y : Y.X.ι) : simpleObj (Y.deg y) ⟶ Y :=
  mk' (fun _ z => if z = y then 1 else 0) fun _ _ h => if_neg fun e => h (congrArg Y.deg e).symm

theorem basisVec_comp_apply {Y W : SMat} (y : Y.X.ι) (f : Y ⟶ W) (u : PUnit.{1})
    (w : W.X.ι) : v (basisVec Y y ≫ f) u w = v f y w := by
  rw [comp_v, HMat.comp_apply]
  simp [basisVec]

instance mono_basisVec (Y : SMat) (y : Y.X.ι) : Mono (basisVec Y y) :=
  ⟨fun h k hhk => hom_ext' (HMat.hom_ext fun a u => by
    cases u
    have := congrFun (congrFun (congrArg v hhk) a) y
    rw [comp_v, comp_v, HMat.comp_apply, HMat.comp_apply] at this
    simpa [basisVec, HMat.sum_unit] using this)⟩

theorem basisVec_ne_zero (Y : SMat) (y : Y.X.ι) : basisVec Y y ≠ 0 := fun h => by
  have h' := congrFun (congrFun (congrArg v h) PUnit.unit) y
  change (if y = y then (1 : ℂ) else 0) = 0 at h'
  simp at h'

theorem one_ne_zero_end (g : ZMod 2) : 𝟙 (simpleObj g) ≠ 0 := fun h => by
  have : (1 : ℂ) = 0 := congrFun (congrFun (congrArg v h) PUnit.unit) PUnit.unit
  exact one_ne_zero this

instance simple_simpleObj (g : ZMod 2) : Simple (simpleObj g) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      exact one_ne_zero_end g (by
        rw [← IsIso.inv_hom_id f]
        simp [h0])
    · intro hf
      have hrow : ∀ y, v f y PUnit.unit ≠ 0 := fun y hy => by
        have h0 : basisVec Y y ≫ f = 0 ≫ f := by
          rw [Limits.zero_comp]
          refine hom_ext' (HMat.hom_ext fun u w => ?_)
          cases w
          rw [basisVec_comp_apply]
          exact hy
        exact basisVec_ne_zero Y y ((cancel_mono f).1 h0)
      have hdeg : ∀ y, Y.deg y = g := fun y => by
        by_contra h
        exact hrow y (hom_zero f h)
      obtain ⟨y⟩ : Nonempty Y.X.ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hf (hom_ext' (HMat.hom_ext fun a => isEmptyElim a))
      have hY : ∀ y', y' = y := fun y' => by
        by_contra hne
        let t : simpleObj g ⟶ Y := mk' (fun _ z =>
          (if z = y then v f y' PUnit.unit else 0) - (if z = y' then v f y PUnit.unit else 0))
          fun _ z h => by
            have hz : z ≠ y ∧ z ≠ y' := ⟨fun e => h ((congrArg Y.deg e).trans (hdeg y)).symm,
              fun e => h ((congrArg Y.deg e).trans (hdeg y')).symm⟩
            simp only [if_neg hz.1, if_neg hz.2, sub_zero]
        have ht : t ≫ f = 0 ≫ f := by
          rw [Limits.zero_comp]
          refine hom_ext' (HMat.hom_ext fun a b => ?_)
          cases b
          change ∑ z, v t a z * v f z PUnit.unit = 0
          simp only [t, v_mk'_apply, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          ring
        have h0 := congrFun (congrFun (congrArg v ((cancel_mono f).1 ht)) PUnit.unit) y'
        change (if y' = y then v f y' PUnit.unit else 0) -
          (if y' = y' then v f y PUnit.unit else 0) = 0 at h0
        rw [if_neg hne, if_pos rfl, zero_sub, neg_eq_zero] at h0
        exact hrow y h0
      refine ⟨⟨mk' (fun _ z => if z = y then (v f y PUnit.unit)⁻¹ else 0) fun _ z h => by
        exact if_neg fun _ => h (hdeg z).symm, ?_, ?_⟩⟩
      · refine hom_ext' (HMat.hom_ext fun a b => ?_)
        rw [comp_v, HMat.comp_apply, hY a, hY b, id_v, HMat.id_apply]
        simp [hrow y]
      · refine hom_ext' (HMat.hom_ext fun a b => ?_)
        rw [comp_v, HMat.comp_apply, id_v, HMat.id_apply]
        cases a; cases b
        simp [hrow y, Finset.sum_ite_eq']

instance : Simple (𝟙_ SMat) := simple_simpleObj 0

/-- Every simple object is `ℂ₀` or `ℂ₁`. -/
theorem exists_iso_simpleObj (X : SMat) [Simple X] :
    ∃ i : Fin 2, Nonempty (X ≅ simpleObj i) := by
  obtain ⟨x⟩ : Nonempty X.X.ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact id_nonzero X (hom_ext' (HMat.hom_ext fun a => isEmptyElim a))
  have : IsIso (basisVec X x) := (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero X x)
  exact ⟨X.deg x, ⟨(asIso (basisVec X x)).symm⟩⟩

/-- `ℂ_g` and `ℂ_h` are not isomorphic for `g ≠ h`. -/
theorem not_iso_simpleObj {g h : ZMod 2} (hgh : g ≠ h) : IsEmpty (simpleObj g ≅ simpleObj h) :=
  ⟨fun e => by
  have h0 : e.hom = 0 := hom_ext' (HMat.hom_ext fun _ _ => hom_zero e.hom hgh)
  exact one_ne_zero_end g (by rw [← e.hom_inv_id, h0, Limits.zero_comp])⟩

/-- The bicone exhibiting `X` as `⨁_a ℂ_{deg a}`. -/
def bicone (X : SMat) :
    Bicone fun i : Fin (Fintype.card X.X.ι) => simpleObj (X.deg ((Fintype.equivFin _).symm i))
    where
  pt := X
  π i := mk' (fun a _ => if Fintype.equivFin X.X.ι a = i then 1 else 0) fun a _ h => if_neg
    fun e => h (by rw [← e, Equiv.symm_apply_apply])
  ι i := mk' (fun _ a => if Fintype.equivFin X.X.ι a = i then 1 else 0) fun _ a h => if_neg
    fun e => h (by rw [← e, Equiv.symm_apply_apply])
  ι_π i j := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      refine hom_ext' (HMat.hom_ext fun u w => ?_)
      cases u; cases w
      change ∑ a, (if Fintype.equivFin X.X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.X.ι a = i then 1 else 0) = 1
      refine ((Fintype.equivFin X.X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = i then 1 else 0))).trans ?_
      simp
    · refine hom_ext' (HMat.hom_ext fun u w => ?_)
      cases u; cases w
      change ∑ a, (if Fintype.equivFin X.X.ι a = i then (1 : ℂ) else 0) *
        (if Fintype.equivFin X.X.ι a = j then 1 else 0) = 0
      refine ((Fintype.equivFin X.X.ι).sum_comp
        (fun k => (if k = i then (1 : ℂ) else 0) * (if k = j then 1 else 0))).trans ?_
      simp [Ne.symm h]

theorem isBilimit_bicone (X : SMat) : Nonempty (bicone X).IsBilimit :=
  ⟨isBilimitOfTotal _ (by
    refine hom_ext' (HMat.hom_ext fun a b => ?_)
    rw [sum_v, HMat.hom_sum_apply]
    change ∑ j, ∑ _u : PUnit.{1}, (if Fintype.equivFin X.X.ι a = j then (1 : ℂ) else 0) *
      (if Fintype.equivFin X.X.ι b = j then 1 else 0) = if a = b then 1 else 0
    simp only [Fintype.univ_punit, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((Fintype.equivFin X.X.ι).injective h₁).symm h₂
    · exact absurd (congrArg _ h₂.symm) h₁
    · rfl)⟩

instance isFusionCategory : IsFusionCategory ℂ SMat where
  finiteDimensional_hom X Y := by
    have : FiniteDimensional ℂ (X.X ⟶ Y.X) :=
      inferInstanceAs (FiniteDimensional ℂ (Matrix X.X.ι Y.X.ι ℂ))
    exact Module.Finite.equiv (ULift.moduleEquiv (R := ℂ) (M := graded X Y)).symm
  exists_iso_biproduct_simple X := ⟨Fintype.card X.X.ι, _, fun _ => inferInstance,
    ⟨biproduct.uniqueUpToIso _ (isBilimit_bicone X).some⟩⟩
  exists_simple_representatives := ⟨2, fun i => simpleObj i, fun X _ => exists_iso_simpleObj X⟩
  finrank_end_tensorUnit := by
    have htop : graded (𝟙_ SMat) (𝟙_ SMat) = ⊤ :=
      Submodule.eq_top_iff'.2 fun _ _ _ h => absurd rfl h
    rw [show Module.finrank ℂ (𝟙_ SMat ⟶ 𝟙_ SMat) =
      Module.finrank ℂ (graded (𝟙_ SMat) (𝟙_ SMat)) from
        (ULift.moduleEquiv (R := ℂ)).finrank_eq, htop, finrank_top]
    change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
    simp [Module.finrank_matrix]

instance : IsAbsolutelySimple ℂ (𝟙_ SMat) where
  surjective_algebraMap f := ⟨v f PUnit.unit PUnit.unit, by
    refine hom_ext' (HMat.hom_ext fun a b => ?_)
    rw [Algebra.algebraMap_eq_smul_one]
    cases a; cases b
    change v f PUnit.unit PUnit.unit * 1 = _
    rw [mul_one]⟩

/-- The scalar of an endomorphism of the unit is its one entry. -/
theorem scalar_eq (g : 𝟙_ SMat ⟶ 𝟙_ SMat) :
    IsAbsolutelySimple.scalar ℂ g = v g PUnit.unit PUnit.unit := by
  have h : algebraMap ℂ (End (𝟙_ SMat)) (IsAbsolutelySimple.scalar ℂ g) = g :=
    Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ SMat) g)
  have := congrFun (congrFun (congrArg v h) PUnit.unit) PUnit.unit
  rw [Algebra.algebraMap_eq_smul_one] at this
  change IsAbsolutelySimple.scalar ℂ g * 1 = _ at this
  rwa [mul_one] at this

theorem qdim_simpleObj (g : ZMod 2) : RibbonCategory.qdim ℂ (simpleObj g) = 1 := by
  rw [RibbonCategory.qdim, scalar_eq]
  exact dim_simpleObj g

/-- `ℂ_g ⊗ ℂ_h ≅ ℂ_{g+h}`. -/
def tensorSimpleIso (g h : ZMod 2) : simpleObj g ⊗ simpleObj h ≅ simpleObj (g + h) :=
  spermIso (X := tensorObj (simpleObj g) (simpleObj h)) (Y := simpleObj (g + h))
    (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => 0) (fun _ => 0) (fun _ => add_zero 0) (fun _ => add_zero 0)

end SMat

end

end Semion

section Level1

open Semion Semion.SMat

/-- The one sigma-summand of the level-`1` fusion rule `V_i ⊗ V_j ≅ V_{i+j}`. -/
@[instance_reducible]
def uniqueFusion1 (i j : Fin 2) : Unique (Σ m : Fin 2, Fin (AffineSl2.fusionCoeff 1 i j m)) where
  default := ⟨i + j, ⟨0, by revert i j; decide⟩⟩
  uniq := by revert i j; decide

/-- `[2] = q + q⁻¹ = 2 cos(π/3) = 1` at `q = e^{πi/3}`. -/
theorem balancedInt_two_three :
    balancedInt (QuantumSl2.qRootUnit (1 + 2)) (((1 : ℕ) : ℤ) + 1) = 1 := by
  have h2 : (((1 : ℕ) : ℤ) + 1) = 2 := rfl
  rw [h2, balancedInt, show (2 : ℤ).sign = 1 from rfl, show (2 : ℤ).natAbs = 2 from rfl]
  simp only [Int.cast_one, Nat.cast_ofNat, Int.reduceSub, Units.val_zpow_eq_zpow_val,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, mul_zero,
    sub_zero, zpow_ofNat, pow_one, Nat.cast_one, mul_one, zpow_neg, one_mul]
  rw [QuantumSl2.qRootUnit, Units.val_mk0, QuantumSl2.qPow, ← Complex.exp_neg]
  have e1 : (Real.pi : ℂ) * Complex.I * 1 / ((1 + 2 : ℕ) : ℂ) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h := Complex.two_cos ((Real.pi / 3 : ℝ) : ℂ)
  rw [← Complex.ofReal_cos, Real.cos_pi_div_three, neg_mul] at h
  rw [e1, ← h]
  push_cast
  ring

/-- `θ_1 = q^{3/2} = e^{πi/2} = i` at `q = e^{πi/3}`. -/
theorem qPow_three_half : QuantumSl2.qPow (1 + 2) ((1 : ℂ) * (1 + 2) / 2) = Complex.I := by
  rw [QuantumSl2.qPow]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

theorem twist_simpleObj (g : ZMod 2) (c : ℂ) (h : ipow (tw g) = c) :
    (BalancedCategory.twist (simpleObj g)).hom = c • 𝟙 (simpleObj g) :=
  hom_ext' (HMat.hom_ext fun a b => by
    cases a; cases b
    rw [twist_hom_v, smul_v, id_v, HMat.smul_apply, HMat.id_apply]
    simp [HMat.sperm, h])

theorem twist_eq_one (j : Fin (1 + 1)) :
    (BalancedCategory.twist (simpleObj j)).hom =
      QuantumSl2.qPow (1 + 2) ((j : ℕ) * ((j : ℕ) + 2) / 2 : ℂ) • 𝟙 (simpleObj j) := by
  refine twist_simpleObj _ _ ?_
  fin_cases j
  · rw [show tw ((⟨0, by omega⟩ : Fin (1 + 1)) : ZMod 2) = 0 from rfl, ipow_zero]
    simp [QuantumSl2.qPow]
  · rw [show tw ((⟨1, by omega⟩ : Fin (1 + 1)) : ZMod 2) = 1 from rfl]
    simp only [Fin.mk_one, Fin.val_one, Nat.cast_one]
    rw [qPow_three_half]
    exact pow_one _

theorem qdim_eq_one (j : Fin (1 + 1)) : RibbonCategory.qdim ℂ (simpleObj j) =
    balancedInt (QuantumSl2.qRootUnit (1 + 2)) ((j : ℕ) + 1 : ℤ) := by
  refine (qdim_simpleObj (j : ZMod 2)).trans ?_
  fin_cases j
  · exact (balancedInt_one _).symm
  · exact balancedInt_two_three.symm

/-- Instance of `AffineSl2.VerlindeCategory` at level `l = 1`: the semion category
`Vec_{ℤ/2}^ω` (`SMat`), with `ω(1,1,1) = −1`, braiding `c(1,1) = i`, twist `θ_1 = i`,
`V_0 = ℂ₀ = 𝟙`, `V_1 = ℂ₁`, `V_1 ⊗ V_1 ≅ V_0`, `dim V_1 = [2] = 1` at `q = e^{πi/3}`. This is
`C(sl₂, 1)`, the level-`1` category of Kirillov–Ostrik, Example 5.1 (pdf p. 26). -/
noncomputable def ver1 : AffineSl2.VerlindeCategory.{1} 1 where
  C := SMat
  V i := simpleObj i
  simple _ := simple_simpleObj _
  eq_of_iso i j h := by
    by_contra hij
    exact (not_iso_simpleObj hij).false h.some
  exists_iso X hX := by
    have := hX
    exact exists_iso_simpleObj X
  unitIso := Iso.refl _
  fusion i j :=
    letI := uniqueFusion1 i j
    tensorSimpleIso i j ≪≫ (biproductUniqueIso
      (fun p : Σ m : Fin 2, Fin (AffineSl2.fusionCoeff 1 i j m) => simpleObj p.1)).symm
  qdim_eq j := qdim_eq_one j
  twist_eq j := twist_eq_one j

end Level1

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Examples

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace VerlindeLevelTwo.Header

/-- ROW: multiplicity-free at level 2: `fusionCoeff 2 a b c ≤ 1`. -/
theorem fusionCoeff_le_one : ∀ a b c : Fin 3, AffineSl2.fusionCoeff 2 a b c ≤ 1 := by
  decide +kernel

/-- `ζ = e^{πi/8}`. -/
def ζ : ℂ := Complex.exp (Real.pi * Complex.I / 8)

/-- `e^{ix} + e^{-ix} = 2 cos x`. -/
theorem twoCos (x : ℝ) : Complex.exp (x * Complex.I) + Complex.exp (-(x * Complex.I)) =
    2 * ((Real.cos x : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]; ring_nf

end VerlindeLevelTwo.Header

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace VerlindeLevelTwo.Header

section FitsTheBuild

end FitsTheBuild

end VerlindeLevelTwo.Header

noncomputable section

open CategoryTheory MonoidalCategory

namespace VerlindeLevelTwo.HeaderBraid

end VerlindeLevelTwo.HeaderBraid

noncomputable section

namespace VerlindeLevelTwo.Header

open CategoryTheory MonoidalCategory Limits
/-- `ζ ≠ 0`. -/
theorem ζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _

section Fusion

end Fusion

end VerlindeLevelTwo.Header

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace VerlindeLevelTwo.Header

section Fusion

end Fusion

end VerlindeLevelTwo.Header

namespace AffineSl2

end AffineSl2

namespace VerlindeLevelTwo.Header

end VerlindeLevelTwo.Header

namespace CategoryTheory

open GradedObject.Monoidal in
/-- The fusion rule of `Vec_G`: `V_g ⊗ V_h ≅ V_{gh}` for every finite group `G` and all
`g, h ∈ G` (ENO: `Vg ⊗ Vh = Vgh`). The convolution puts the summand `V_g(g) ⊗ V_h(h) = k ⊗ k ≅ k`
in degree `gh` and a zero summand everywhere else; a convolution in the opposite order would land
in degree `hg`, and a zero tensor product would give no isomorphism onto `V_{gh} ≠ 0`.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.simple_tensor_simple_iso (k : Type u) [Field k] {G : Type} [Group G]
    [Finite G] [DecidableEq G] (g h : G) :
    Nonempty (GrFGModuleCat.simple k g ⊗ GrFGModuleCat.simple k h ≅
      GrFGModuleCat.simple k (g * h)) := by
  classical
  have hz (a : G) {i : Additive G} (hi : i ≠ Additive.ofMul a) :
      IsZero (GrFGModuleCat.simple k a i) :=
    (GradedObject.isInitialSingleObjApply _ _ _ hi).isZero
  have hzt {X Y : FGModuleCat.{u} k} (hXY : IsZero X ∨ IsZero Y) : IsZero (X ⊗ Y) := by
    rw [IsZero.iff_id_eq_zero]
    rcases hXY with hX | hY
    · rw [← id_whiskerRight, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]
    · rw [← MonoidalCategory.whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0,
        MonoidalPreadditive.whiskerLeft_zero]
  have hsum {i j : Additive G} (hij : ¬ (i = Additive.ofMul g ∧ j = Additive.ofMul h)) :
      IsZero (GrFGModuleCat.simple k g i ⊗ GrFGModuleCat.simple k h j) := by
    rw [not_and_or] at hij
    rcases hij with hi | hj
    · exact hzt (Or.inl (hz g hi))
    · exact hzt (Or.inr (hz h hj))
  refine ⟨GradedObject.isoMk _ _ fun d => ?_⟩
  by_cases hd : d = Additive.ofMul (g * h)
  · subst hd
    let ι := ιTensorObj (GrFGModuleCat.simple k g) (GrFGModuleCat.simple k h)
      (Additive.ofMul g) (Additive.ofMul h) (Additive.ofMul (g * h)) rfl
    let r : GradedObject.Monoidal.tensorObj (GrFGModuleCat.simple k g)
        (GrFGModuleCat.simple k h) (Additive.ofMul (g * h)) ⟶
        GrFGModuleCat.simple k g (Additive.ofMul g) ⊗
          GrFGModuleCat.simple k h (Additive.ofMul h) :=
      tensorObjDesc fun a' b' _ =>
        if h' : a' = Additive.ofMul g ∧ b' = Additive.ofMul h then
          eqToHom (by rw [h'.1, h'.2]) else 0
    have hr : ι ≫ r = 𝟙 _ :=
      (ι_tensorObjDesc _ _ _ _).trans ((dif_pos ⟨rfl, rfl⟩).trans (eqToHom_refl _ _))
    have : IsIso ι := ⟨r, hr, tensorObj_ext _ _ fun i j hij => by
      by_cases hh : i = Additive.ofMul g ∧ j = Additive.ofMul h
      · obtain ⟨hi, hj⟩ := hh
        subst i
        subst j
        rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
      · exact (hsum hh).eq_of_src _ _⟩
    exact (asIso ι).symm ≪≫
      tensorIso (GradedObject.singleObjApplyIso _ _) (GradedObject.singleObjApplyIso _ _) ≪≫
      λ_ _ ≪≫ (GradedObject.singleObjApplyIso _ _).symm
  · refine IsZero.iso ?_ (hz (g * h) hd)
    rw [IsZero.iff_id_eq_zero]
    refine tensorObj_ext _ _ fun i j hij => (hsum fun hh => hd ?_).eq_of_src _ _
    rw [← hij, hh.1, hh.2]
    rfl

/-- The carrier off finite groups: over `ℚ` with the infinite group `G = ℤ` (written
multiplicatively) the object with the line `ℚ` in every degree is an object of
`GrFGModuleCat ℚ G` (each degree is finite-dimensional) that is nonzero in every degree, so its
total dimension is not finite; ENO's `Vec_G` (finite `G`, finite total dimension) has no such
object. A carrier that asked finite total dimension, or one whose objects were all zero, would
make this false.
Catalogue: qt-con-category-of-g-graded-vector-spaces. -/
theorem GrFGModuleCat.test_wide_int :
    ∃ X : GrFGModuleCat ℚ (Multiplicative ℤ), ∀ n : Additive (Multiplicative ℤ), ¬ IsZero (X n) :=
  ⟨fun _ => 𝟙_ (FGModuleCat ℚ), fun _ h => by
    have h₂ := (ModuleCat.isFG ℚ).ι.map_isZero h
    rw [ModuleCat.isZero_iff_subsingleton] at h₂
    exact not_subsingleton ℚ h₂⟩

end CategoryTheory

end
end
end
end
end
end
