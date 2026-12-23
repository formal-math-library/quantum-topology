/-
Tests for the pseudofunctor of right modules.
-/
import Canon.DefectTQFT.RightModulePseudofunctor
import Canon.Lemmas.DefectTQFT.BimodStructure
import Canon.Lemmas.DefectTQFT.LineBimodules
import Canon.Lemmas.DefectTQFT.Walls.ModuleMorita.Biequivalence
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebra
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.RightModule.TensorFunctor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Tests for the pseudofunctor of right modules

* An algebra goes to its right modules, acted on by the tensor product from the left.
* A bimodule gives a presentation of the module functor of tensoring with it over the algebra.
* A morphism of bimodules acts on the second factor; the two coherences are the action and the
  associator.
* The structure morphism of tensoring with a bimodule is forced by the projections.
* The algebra as a right module over itself goes to the bimodule that it is tensored with.
* Equivalent algebras have equivalent categories of right modules; in a fusion category separable
  algebras go to finite semisimple module categories.
* Over the trivial algebra nothing is divided out; a zero bimodule gives the zero functor and
  the identity bimodule a functor isomorphic to the identity, so over the field the two differ.
* The functor of a right module, as a bimodule from the trivial algebra, tensors the objects of the
  category with it.
* In a braided category the left modules over an algebra are the value at the opposite algebra.
* Over the pairs the tensor product is relative: a line carries the module of the coordinate on its
  left to a nonzero module and that of the other coordinate to zero.
* Separable algebras are Morita equivalent exactly when their module categories are equivalent, so
  the field and the pairs go to inequivalent ones; on semisimple algebras right modules are an
  equivalence with the finite semisimple module categories.
* A Δ-separable symmetric Frobenius algebra goes to a module category traced by the left trace; on
  these algebras right modules are an equivalence with the module categories with a trace.
-/

namespace DefectTQFT.RightModulesSanity

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj MonoidalLeftAction TensorCat RightModules
  Functor.OplaxLeftLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]
  {A B D : AlgebraBicat C}

/-- An algebra goes to the category of its right modules. -/
theorem carrier_value (A : AlgebraBicat C) :
    ((rightModules C k).obj A).carrier = RightMod A.toMon.X :=
  rfl

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The action is the tensor product from the left, the algebra acting on the module factor. -/
theorem action_values (c : C) (N : RightMod A.toMon.X) :
    (MonoidalLeftActionStruct.actionObj (D := (category k A).carrier) c N).X = c ⊗ N.X ∧
      (c ⊙ₗ N).act = (α_ c N.X A.toMon.X).hom ≫ c ◁ N.act :=
  ⟨rfl, rfl⟩

/-- A bimodule goes to a presentation of tensoring with it over the algebra. -/
noncomputable def presentation (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
    (P : A ⟶ B) :
    RightMod.TensorFunctor (BimodStructure.of P) where
  functor := ((rightModules C k).map P).functor
  leftLinear := ((rightModules C k).map P).leftLinear
  proj := projection P
  proj_natural f := (projection_map P f).symm
  condition := projection_condition P
  isCoequalizer _ := ⟨coequalizerIsCoequalizer _ _⟩
  proj_act := projection_act P
  proj_lineator c N := projection_lineatorInv P c N

/-- The projections present the value at a bimodule. -/
theorem presentation_values (P : A ⟶ B) (N : RightMod A.toMon.X) :
    (presentation k P).functor = ((rightModules C k).map P).functor ∧
      (presentation k P).proj N = projection P N :=
  ⟨rfl, rfl⟩

/-- A morphism of bimodules acts on the second factor. -/
theorem map₂_value {P Q : A ⟶ B} (g : P ⟶ Q) (N : RightMod A.toMon.X) :
    projection P N ≫ (((rightModules C k).map₂ g).1.app N).1 =
      N.X ◁ g.hom ≫ projection Q N :=
  Bimod.tensorπ_whiskerLeft_hom (asBimod N) g

/-- The coherence at an identity is the action of the algebra. -/
theorem mapId_value (A : AlgebraBicat C) (N : RightMod A.toMon.X) :
    projection (𝟙 A) N ≫ (((rightModules C k).mapId A).hom.1.app N).1 = N.act :=
  Bimod.tensorπ_rightUnitor_hom (asBimod N)

/-- The coherence at a composite rebrackets the factors. -/
theorem mapComp_value (P : A ⟶ B) (Q : B ⟶ D) (N : RightMod A.toMon.X) :
    N.X ◁ Bimod.tensorπ P Q ≫ projection (P ≫ Q) N ≫
        (((rightModules C k).mapComp P Q).hom.1.app N).1 =
      (α_ N.X P.X Q.X).inv ≫ projection P N ▷ Q.X ≫ projection Q (tensorObj P N) :=
  BimodTensor.tensorπ_associator_inv (asBimod N) P Q

/-- The structure morphism of tensoring with a bimodule is the only morphism that moves the
acting object out past the projection. -/
theorem lineator_unique (P : A ⟶ B) (c : C) (N : RightMod A.toMon.X)
    (l : (tensorObj P (c ⊙ₗ N)).X ⟶ c ⊗ (tensorObj P N).X)
    (h : projection P (c ⊙ₗ N) ≫ l = (α_ c N.X P.X).hom ≫ c ◁ projection P N) :
    letI := ((rightModules C k).map P).leftLinear
    l = (δₗ ((rightModules C k).map P).functor c N).1 :=
  (cancel_epi (projection P (c ⊙ₗ N))).1 (h.trans (projection_lineatorInv P c N).symm)

variable (k) in
/-- An equivalence of algebras gives an equivalence of the categories of right modules. -/
theorem nonempty_rightMod_equivalence (e : Bicategory.Equivalence A B) :
    ∃ E : RightMod A.toMon.X ≌ RightMod B.toMon.X,
      E.functor = ((rightModules C k).map e.hom).functor := by
  let R := rightModules C k
  let unit := (R.mapId A).symm ≪≫ R.map₂Iso e.unit ≪≫ R.mapComp e.hom e.inv
  let counit := (R.mapComp e.inv e.hom).symm ≪≫ R.map₂Iso e.counit ≪≫ R.mapId B
  exact ⟨CategoryTheory.Equivalence.mk (R.map e.hom).functor (R.map e.inv).functor
    { hom := unit.hom.1, inv := unit.inv.1,
      hom_inv_id := congrArg Subtype.val unit.hom_inv_id,
      inv_hom_id := congrArg Subtype.val unit.inv_hom_id }
    { hom := counit.hom.1, inv := counit.inv.1,
      hom_inv_id := congrArg Subtype.val counit.hom_inv_id,
      inv_hom_id := congrArg Subtype.val counit.inv_hom_id }, rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Over the trivial algebra nothing is divided out. -/
theorem isIso_projection_unit (P : unitAlgebra C ⟶ B) (N : RightMod (unitAlgebra C).toMon.X) :
    IsIso (projection P N) := by
  have hN : N.act = (ρ_ N.X).hom := by
    have h := N.act_one
    change N.X ◁ 𝟙 (𝟙_ C) ≫ N.act = _ at h
    rw [MonoidalCategory.whiskerLeft_id] at h
    exact (Category.id_comp _).symm.trans h
  have hP : P.actLeft = (λ_ P.X).hom := by
    have h := P.one_actLeft
    change 𝟙 (𝟙_ C) ▷ P.X ≫ P.actLeft = _ at h
    rw [id_whiskerRight] at h
    exact (Category.id_comp _).symm.trans h
  have hEq : N.act ▷ P.X = (α_ N.X (𝟙_ C) P.X).hom ≫ N.X ◁ P.actLeft := by
    rw [hN, hP]
    exact (triangle N.X P.X).symm
  exact isIso_colimit_cocone_parallelPair_of_eq hEq (colimit.isColimit _)

/-- The functor of a right module `N`, as a bimodule from the trivial algebra, takes an object `c`
of the category, as a module over the trivial algebra, to `c ⊗ N`. -/
theorem nonempty_iso_rightModule (N : RightMod A.toMon.X)
    (c : RightMod (unitAlgebra C).toMon.X) :
    Nonempty (c.X ⊙ₗ N ≅
      (show RightMod A.toMon.X from ((rightModules C k).map (asHom N)).functor.obj c)) := by
  have := isIso_projection_unit (asHom N) c
  let e := asIso (projection (asHom N) c)
  have h₁ : (c.X ⊙ₗ N).act ≫ e.hom = e.hom ▷ A.toMon.X ≫ (tensorObj (asHom N) c).act :=
    ((projection_act (asHom N) c).trans (Category.assoc _ _ _).symm).symm
  have h₂ : (tensorObj (asHom N) c).act ≫ e.inv = e.inv ▷ A.toMon.X ≫ (c.X ⊙ₗ N).act := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, inv_hom_whiskerRight_assoc]
  exact ⟨⟨⟨e.hom, h₁⟩, ⟨e.inv, h₂⟩, RightMod.hom_ext e.hom_inv_id, RightMod.hom_ext e.inv_hom_id⟩⟩

/-- A zero bimodule gives the zero functor. -/
theorem isZero_of_isZero (P : A ⟶ B) (hP : IsZero P.X) (N : RightMod A.toMon.X) :
    IsZero (((rightModules C k).map P).functor.obj N).X := by
  have h0 : IsZero (N.X ⊗ P.X) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero _).1 hP,
      MonoidalPreadditive.whiskerLeft_zero])
  exact @IsZero.of_epi _ _ _ _ _ (projection P N) (epi_projection P N) h0

/-- The identity bimodule sends a module to one isomorphic to it. -/
theorem nonempty_iso_of_id (A : AlgebraBicat C) (N : RightMod A.toMon.X) :
    Nonempty ((((rightModules C k).map (𝟙 A)).functor.obj N).X ≅ N.X) :=
  ⟨(RightMod.forget A.toMon.X).mapIso
    { hom := ((rightModules C k).mapId A).hom.1.app N
      inv := ((rightModules C k).mapId A).inv.1.app N
      hom_inv_id := congrArg (fun t => t.1.app N) ((rightModules C k).mapId A).hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app N) ((rightModules C k).mapId A).inv_hom_id }⟩

/-- A bimodule with the action of its right algebra alone; for the identity bimodule this is the
algebra as a right module over itself. -/
abbrev rightPart (P : A ⟶ B) : RightMod B.toMon.X where
  X := P.X
  act := P.actRight
  act_one := P.actRight_one
  act_mul := P.right_assoc

/-- Tensoring with a bimodule sends the algebra, as a right module over itself, to the bimodule. -/
theorem nonempty_regular_iso (P : A ⟶ B) :
    Nonempty (((rightModules C k).map P).functor.obj (rightPart (𝟙 A)) ≅ rightPart P) :=
  ⟨{ hom := ⟨(Bimod.leftUnitorBimod P).hom.hom, (Bimod.leftUnitorBimod P).hom.right_act_hom⟩
     inv := ⟨(Bimod.leftUnitorBimod P).inv.hom, (Bimod.leftUnitorBimod P).inv.right_act_hom⟩
     hom_inv_id := RightMod.hom_ext
       (congrArg Bimod.Hom.hom (Bimod.leftUnitorBimod P).hom_inv_id)
     inv_hom_id := RightMod.hom_ext
       (congrArg Bimod.Hom.hom (Bimod.leftUnitorBimod P).inv_hom_id) }⟩

/-- In a fusion category a separable algebra, as the semisimple ones are, goes to a finite
semisimple module category. -/
theorem exists_semisimpleModuleCategory (A : AlgebraBicat C) [IsFusion k C]
    (hA : IsSeparableAlgebra A.toMon.X) :
    ∃ S : SemisimpleModuleCategory.{w, v, max u v} k C,
      S.toLinearModuleCat = (rightModules C k).obj A :=
  ⟨{ toLinearModuleCat := (rightModules C k).obj A
     isFiniteAbelian := RightMod.isFiniteAbelian_of_isSeparableAlgebra k hA
     isSemisimple := RightMod.isSemisimple_of_isSeparableAlgebra k hA }, rfl⟩

variable (k) in
/-- Separable algebras are Morita equivalent exactly when their module categories are equivalent. -/
theorem nonempty_equivalence_iff (hA : IsSeparableAlgebra A.toMon.X)
    (hB : IsSeparableAlgebra B.toMon.X) :
    Nonempty (Bicategory.Equivalence A B) ↔
      IsModuleEquivalent k C ((rightModules C k).obj A).carrier
        ((rightModules C k).obj B).carrier :=
  Walls.nonempty_equivalence_iff_rightMod k hA hB

/-- On semisimple algebras of a fusion category right modules are an equivalence with the finite
semisimple module categories. -/
theorem exists_semisimple_biequivalence [IsAlgClosed k] [CharZero k] [IsFusion k C] :
    ∃ i : Pseudofunctor (SemisimpleAlgebraBicat C) (ModuleCategoryBicat.{w, v, max u v} k C),
      i.IsBiequivalence ∧ i.comp Bicategory.InducedBicategory.forget.toPseudofunctor =
        Bicategory.InducedBicategory.forget.toPseudofunctor.comp (rightModules C k) :=
  ⟨_, Walls.semisimpleRightModules_isBiequivalence k,
    Walls.semisimpleRightModules_comp_forget k⟩

section Braided

open BraidedCategory

variable [BraidedCategory C]

section Opposite

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [Preadditive C] [MonoidalPreadditive C]

/-- The opposite algebra: the factors cross before they are multiplied. -/
@[instance_reducible]
def oppositeAlgebra (F : C) [MonObj F] : MonObj F where
  one := η[F]
  mul := (β_ F F).hom ≫ μ[F]
  one_mul := by simp [braiding_naturality_left_assoc]
  mul_one := by simp [braiding_naturality_right_assoc]
  mul_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      braiding_naturality_left_assoc, braiding_naturality_right_assoc, braiding_tensor_left_hom,
      braiding_tensor_right_hom, MonObj.mul_assoc]
    simp only [Iso.inv_hom_id_assoc]
    rw [← yang_baxter_assoc]
    simp

/-- A map acts from the left exactly when it acts from the right after a crossing. -/
theorem opposite_act_mul_iff {F X : C} [MonObj F] (ρ : F ⊗ X ⟶ X) :
    X ◁ ((β_ F F).hom ≫ μ[F]) ≫ (β_ X F).hom ≫ ρ =
        (α_ X F F).inv ≫ ((β_ X F).hom ≫ ρ) ▷ F ≫ (β_ X F).hom ≫ ρ ↔
      μ[F] ▷ X ≫ ρ = (α_ F F X).hom ≫ F ◁ ρ ≫ ρ := by
  have h : (α_ X F F).inv ≫ (β_ X F).hom ▷ F ≫ (β_ (F ⊗ X) F).hom =
      X ◁ (β_ F F).hom ≫ (β_ X (F ⊗ F)).hom ≫ (α_ F F X).hom := by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simpa using yang_baxter X F F
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, braiding_naturality_right_assoc,
    comp_whiskerRight, Category.assoc, braiding_naturality_left_assoc, reassoc_of% h,
    cancel_epi, cancel_epi]

/-- A map is unital from the left exactly when it is unital from the right after a crossing. -/
theorem opposite_act_one_iff {F X : C} [MonObj F] (ρ : F ⊗ X ⟶ X) :
    X ◁ η[F] ≫ (β_ X F).hom ≫ ρ = (ρ_ X).hom ↔ η[F] ▷ X ≫ ρ = (λ_ X).hom := by
  rw [braiding_naturality_right_assoc, ← braiding_leftUnitor, cancel_epi]

/-- The opposite of an algebra. -/
abbrev opposite (A : AlgebraBicat C) : AlgebraBicat C :=
  ⟨@Mon.mk _ _ _ A.toMon.X (oppositeAlgebra A.toMon.X)⟩

/-- A left module as a right module over the opposite algebra: the module and the algebra cross
before the algebra acts. -/
abbrev ofLeft (M : CategoryTheory.Mod C A.toMon.X) : RightMod (opposite A).toMon.X where
  X := M.X
  act := (β_ M.X A.toMon.X).hom ≫ γ[A.toMon.X, M.X]
  act_one := (opposite_act_one_iff γ[A.toMon.X, M.X]).2 (ModObj.one_smul_self A.toMon.X M.X)
  act_mul := (opposite_act_mul_iff γ[A.toMon.X, M.X]).2 (ModObj.mul_smul_self A.toMon.X M.X)

end Opposite

variable (k) in
/-- **Left modules** over an algebra of a braided category are the right modules over the opposite
algebra, which are the value there. -/
theorem exists_equivalence_leftModules (A : AlgebraBicat C) :
    ∃ E : CategoryTheory.Mod C A.toMon.X ⥤ ((rightModules C k).obj (opposite A)).carrier,
      E.IsEquivalence ∧ ∀ M, E.obj M = ofLeft M := by
  let F := A.toMon.X
  let E : CategoryTheory.Mod C F ⥤ RightMod (opposite A).toMon.X :=
    { obj := ofLeft
      map {M N} f := ⟨f.hom, by
        change ((β_ M.X F).hom ≫ γ[F, M.X]) ≫ f.hom = f.hom ▷ F ≫ (β_ N.X F).hom ≫ γ[F, N.X]
        rw [Category.assoc, IsModHom.smul_hom, braiding_naturality_left_assoc]
        rfl⟩
      map_id M := rfl
      map_comp f g := rfl }
  refine ⟨E, { faithful := ⟨fun h => ?_⟩, full := ⟨fun {M N} g => ?_⟩, essSurj := ⟨fun N => ?_⟩ },
    fun M => rfl⟩
  · exact Mod.hom_ext _ _ (congrArg Subtype.val h)
  · refine ⟨Mod.Hom.mk' g.1 ?_, rfl⟩
    have h : ((β_ M.X F).hom ≫ γ[F, M.X]) ≫ g.1 = g.1 ▷ F ≫ (β_ N.X F).hom ≫ γ[F, N.X] := g.2
    rw [Category.assoc, braiding_naturality_left_assoc, cancel_epi] at h
    exact h
  · let _ : ModObj F N.X :=
      { smul := (β_ N.X F).inv ≫ N.act
        one_smul := (opposite_act_one_iff _).1 (by rw [Iso.hom_inv_id_assoc]; exact N.act_one)
        mul_smul := (opposite_act_mul_iff _).1 (by rw [Iso.hom_inv_id_assoc]; exact N.act_mul) }
    have h : (β_ N.X F).hom ≫ (β_ N.X F).inv ≫ N.act = N.act := Iso.hom_inv_id_assoc _ _
    refine ⟨⟨N.X⟩, ⟨⟨𝟙 N.X, ?_⟩, ⟨𝟙 N.X, ?_⟩, RightMod.hom_ext (Category.id_comp _),
      RightMod.hom_ext (Category.id_comp _)⟩⟩
    · change ((β_ N.X F).hom ≫ (β_ N.X F).inv ≫ N.act) ≫ 𝟙 N.X = 𝟙 N.X ▷ F ≫ N.act
      rw [h, Category.comp_id, id_whiskerRight, Category.id_comp]
    · change N.act ≫ 𝟙 N.X = 𝟙 N.X ▷ F ≫ (β_ N.X F).hom ≫ (β_ N.X F).inv ≫ N.act
      rw [h, Category.comp_id, id_whiskerRight, Category.id_comp]

end Braided

section Frobenius

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

/-- A Δ-separable symmetric Frobenius algebra goes to a module category traced by the left trace
of the underlying morphisms. -/
theorem exists_trace_of_frobenius (F : SymmetricFrobeniusAlgebra C) :
    ∃ Θ : ModuleTrace k C ((rightModules C k).obj F.toAlgebraBicat).carrier,
      ∀ (N : RightMod F.obj) (f : N ⟶ N),
        Θ.tr N f • 𝟙 (𝟙_ C) = PivotalCategoryB.leftTrace f.1 :=
  Walls.exists_moduleTrace_rightMod k F.isDeltaSeparableSymmetric

/-- Restricted to Δ-separable symmetric Frobenius algebras right modules are an equivalence with
the module categories with a trace. -/
theorem exists_frobenius_biequivalence [IsAlgClosed k] [CharZero k] :
    ∃ i : Pseudofunctor (FrobeniusAlgebraBicat C) (TracedModuleCategoryBicat.{w, v, max u v} k C),
      i.IsBiequivalence ∧ i.comp Bicategory.InducedBicategory.forget.toPseudofunctor =
        Bicategory.InducedBicategory.forget.toPseudofunctor.comp (rightModules C k) :=
  ⟨_, Walls.frobeniusRightModules_isBiequivalence k,
    Walls.frobeniusRightModules_comp_forget k⟩

end Frobenius

section Vec

open DomainWallModels

/-- The field as a module over itself. -/
abbrev field : RightMod (unitAlgebra (FGModuleCat.{0} ℚ)).toMon.X where
  X := 𝟙_ (FGModuleCat.{0} ℚ)
  act := (Bimod.regular (unitAlgebra (FGModuleCat.{0} ℚ)).toMon).actRight
  act_one := (Bimod.regular (unitAlgebra (FGModuleCat.{0} ℚ)).toMon).actRight_one
  act_mul := (Bimod.regular (unitAlgebra (FGModuleCat.{0} ℚ)).toMon).right_assoc

/-- Over the field the pseudofunctor exists, some bimodule sends the field to zero and the
identity does not. -/
theorem identity_ne_zero :
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (P : unitAlgebra (FGModuleCat.{0} ℚ) ⟶ unitAlgebra (FGModuleCat.{0} ℚ)),
      IsZero (((rightModules (FGModuleCat.{0} ℚ) ℚ).map P).functor.obj field).X ∧
        ¬ IsZero (((rightModules (FGModuleCat.{0} ℚ) ℚ).map
          (𝟙 (unitAlgebra (FGModuleCat.{0} ℚ)))).functor.obj field).X := by
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  let h1 := IsMultitensor.preservesColimits_tensorLeft ℚ (C := FGModuleCat.{0} ℚ)
  let h2 := IsMultitensor.preservesColimits_tensorRight ℚ (C := FGModuleCat.{0} ℚ)
  exact ⟨h1, h2, asHom (zeroSpace ⊙ₗ field),
    isZero_of_isZero _ (isZero_zeroSpace.of_iso (ρ_ zeroSpace)) field,
    fun hz => not_isZero_unit (hz.of_iso (nonempty_iso_of_id (k := ℚ) _ field).some.symm)⟩

section Pairs

attribute [local instance] AlgebraOverModels.pairsMon

open AlgebraOverModels

/-- The field, as the right module of the pairs at a coordinate. -/
noncomputable abbrev coordinateModule (i : Fin 2) :
    RightMod (AlgebraBicat.of pairsObj).toMon.X where
  X := (LineBimodules.line (coordinate i) (coordinate i)).X
  act := (LineBimodules.line (coordinate i) (coordinate i)).actRight
  act_one := (LineBimodules.line (coordinate i) (coordinate i)).actRight_one
  act_mul := (LineBimodules.line (coordinate i) (coordinate i)).right_assoc

/-- The line with coordinate `0` on its left keeps the module of coordinate `0` and kills that of
coordinate `1`, though their plain tensor product is not zero. -/
theorem lines_values :
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
      ∀ P : AlgebraBicat.of pairsObj ⟶ AlgebraBicat.of pairsObj,
        P = LineBimodules.line (coordinate 0) (coordinate 1) →
          ¬ IsZero (((rightModules (FGModuleCat.{0} ℚ) ℚ).map P).functor.obj
              (coordinateModule 0)).X ∧
            IsZero (((rightModules (FGModuleCat.{0} ℚ) ℚ).map P).functor.obj
              (coordinateModule 1)).X ∧
            ¬ IsZero ((coordinateModule 1).X ⊗ P.X) := by
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  let h1 := IsMultitensor.preservesColimits_tensorLeft ℚ (C := FGModuleCat.{0} ℚ)
  let h2 := IsMultitensor.preservesColimits_tensorRight ℚ (C := FGModuleCat.{0} ℚ)
  refine ⟨h1, h2, ?_⟩
  rintro _ rfl
  refine ⟨LineBimodules.not_isZero_comp (coordinate 0) (coordinate 0) (coordinate 1)
      not_isZero_unit,
    LineBimodules.isZero_comp (coordinate 1) (coordinate 1) (coordinate 0) (coordinate 1)
      (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (Pi.single 0 1))) ?_ ?_,
    fun hz => not_isZero_unit (hz.of_iso (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).symm)⟩
  · refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) 1 = 0
    simp
  · refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (1 : ℚ) • (Pi.single 0 1 : Fin 2 → ℚ) 0 = 1
    simp

end Pairs

/-- The field and the pairs go to inequivalent module categories. -/
theorem unit_pairs_not_equivalent :
    letI := SymmetricFrobeniusModels.pairs
    ∃ (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : FGModuleCat.{0} ℚ, PreservesColimitsOfSize.{0, 0} (tensorRight X)),
      ¬ IsModuleEquivalent ℚ (FGModuleCat.{0} ℚ)
        ((rightModules (FGModuleCat.{0} ℚ) ℚ).obj
          (AlgebraBicat.of (𝟙_ (FGModuleCat.{0} ℚ)))).carrier
        ((rightModules (FGModuleCat.{0} ℚ) ℚ).obj
          (AlgebraBicat.of (FGModuleCat.of ℚ (Fin 2 → ℚ)))).carrier := by
  let _ := SymmetricFrobeniusModels.pairs
  have : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  let h1 := IsMultitensor.preservesColimits_tensorLeft ℚ (C := FGModuleCat.{0} ℚ)
  let h2 := IsMultitensor.preservesColimits_tensorRight ℚ (C := FGModuleCat.{0} ℚ)
  refine ⟨h1, h2, fun h => ?_⟩
  obtain ⟨e⟩ := (nonempty_equivalence_iff ℚ (A := AlgebraBicat.of (𝟙_ (FGModuleCat.{0} ℚ)))
    (B := AlgebraBicat.of (FGModuleCat.of ℚ (Fin 2 → ℚ))) isSeparableAlgebra_trivial
    (Walls.isSeparableAlgebra_of_comul_mul
      SymmetricFrobeniusModels.pairs_comul_mul_symmetric.1)).2 h
  let _ : MonObj (FGModuleCat.of ℚ (Fin 1 → ℚ)) := (DomainWallModels.line 1).toMonObj
  have := proj_isMonHom 0
  have := proj_isMonHom 1
  have hne : ¬ IsZero (FGModuleCat.of ℚ (Fin 1 → ℚ)) := fun hz =>
    one_ne_zero (α := ℚ)
      (congrArg (fun f => f.hom.hom (fun _ => (1 : ℚ)) 0) ((IsZero.iff_id_eq_zero _).1 hz))
  exact product_not_moritaEquivalent_unit (proj 0) (proj 1) pairsIsLimit hne hne
    ⟨_, _, BimodStructure.of e.hom, BimodStructure.of e.inv,
      ⟨_, BimodStructure.isTensorOver_self _ _ e.unit.symm⟩,
      ⟨_, BimodStructure.isTensorOver_self _ _ e.counit⟩⟩

end Vec

end DefectTQFT.RightModulesSanity
