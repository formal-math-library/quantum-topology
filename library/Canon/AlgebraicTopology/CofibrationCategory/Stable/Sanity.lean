import Canon.AlgebraicTopology.CofibrationCategory.Stable
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Preadditive.OfBiproducts
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Shift.Localization

universe v u

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

section Fold

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C] [HasZeroMorphisms C]
  [HasBinaryCoproducts C] (hC : HoCat.WedgeIsProduct C)

/-- Characterisation: `γ(0)` is a right unit for the fold-map addition, `γ(a) + γ(0) = γ(a)`. -/
theorem HoCat.foldAdd_zero_right {X Z : C} (a : X ⟶ Z) :
    HoCat.foldAdd hC ((weakEquivalences C).Q.map a) ((weakEquivalences C).Q.map 0) =
      (weakEquivalences C).Q.map a := by
  have h : HoCat.cotuple hC ((weakEquivalences C).Q.map a)
      ((weakEquivalences C).Q.map (0 : X ⟶ Z)) =
      (weakEquivalences C).Q.map (a ≫ coprod.inl) := by
    refine (Equiv.ofBijective _ (hC X Z Z)).symm_apply_eq.mpr ?_
    simp only [Equiv.ofBijective_apply, ← Functor.map_comp, Category.assoc, coprod.inl_desc,
      Category.comp_id, comp_zero]
  rw [HoCat.foldAdd, h, ← Functor.map_comp, Category.assoc, coprod.inl_desc, Category.comp_id]

/-- Characterisation: `γ(0)` is a left unit for the fold-map addition, `γ(0) + γ(b) = γ(b)`. -/
theorem HoCat.foldAdd_zero_left {X Z : C} (b : X ⟶ Z) :
    HoCat.foldAdd hC ((weakEquivalences C).Q.map 0) ((weakEquivalences C).Q.map b) =
      (weakEquivalences C).Q.map b := by
  have h : HoCat.cotuple hC ((weakEquivalences C).Q.map (0 : X ⟶ Z))
      ((weakEquivalences C).Q.map b) =
      (weakEquivalences C).Q.map (b ≫ coprod.inr) := by
    refine (Equiv.ofBijective _ (hC X Z Z)).symm_apply_eq.mpr ?_
    simp only [Equiv.ofBijective_apply, ← Functor.map_comp, Category.assoc, coprod.inr_desc,
      Category.comp_id, comp_zero]
  rw [HoCat.foldAdd, h, ← Functor.map_comp, Category.assoc, coprod.inr_desc, Category.comp_id]

end Fold

section Elementary

variable {C : Type u} [Category.{v} C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations C] [HasZeroMorphisms C] [HasZeroObject C]
  [CofibrationCategory C] [∀ X : C, IsCofibrant X]

/-- Characterisation: the elementary triangle `A → B → B/A → ΣA` of a cofibration is
distinguished. -/
theorem ConeFunctor.isDistinguished_elementary (K : ConeFunctor C)
    (hK : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), weakEquivalences C f →
      weakEquivalences C (K.suspension.map f))
    {A B : C} (i : A ⟶ B) [Cofibration i]
    (hi : weakEquivalences C (K.mappingConeToQuotient i)) :
    K.IsDistinguished hK ((weakEquivalences C).Q.map i)
      ((weakEquivalences C).Q.map (pushout.inl i (0 : A ⟶ 0))) (K.connectingMap i hi) :=
  ⟨A, B, i, inferInstance, hi, Iso.refl _, Iso.refl _, Iso.refl _, by simp, by simp, by
    simp only [Iso.refl_hom, Category.id_comp]
    exact Category.comp_id _⟩

end Elementary

section Iso

local instance : CategoryWithWeakEquivalences AddCommGrpCat.{0} :=
  ⟨MorphismProperty.isomorphisms _⟩
local instance : CategoryWithCofibrations AddCommGrpCat.{0} := ⟨⊤⟩

local instance : CofibrationCategory AddCommGrpCat.{0} where
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (MorphismProperty.isomorphisms AddCommGrpCat.{0}).IsMultiplicative
  twoOutOfThree :=
    inferInstanceAs (MorphismProperty.isomorphisms AddCommGrpCat.{0}).HasTwoOutOfThreeProperty
  isMultiplicative_cofibrations :=
    inferInstanceAs (⊤ : MorphismProperty AddCommGrpCat.{0}).IsMultiplicative
  hasPushout _ _ _ _ _ _ := inferInstance
  cofibrations_inr _ _ _ _ _ := MorphismProperty.top_apply _
  weakEquivalences_inr := by
    intro _ _ _ _ i _ _ _ sq _ _ _ hi
    have : IsIso i := hi.2
    exact sq.isIso_inr_of_isIso
  factorization f _ := ⟨_, f, 𝟙 _, MorphismProperty.top_apply _,
    (inferInstance : IsIso (𝟙 _)), Category.comp_id f⟩

local instance (X : AddCommGrpCat.{0}) : IsCofibrant X := ⟨MorphismProperty.top_apply _⟩

/-- The cone functor constant at `0` (weak equivalences the isomorphisms). -/
noncomputable def coneZeroIso : ConeFunctor AddCommGrpCat.{0} where
  cone := (Functor.const AddCommGrpCat.{0}).obj 0
  ι := { app := fun _ ↦ 0 }
  cofibrations_ι _ := MorphismProperty.top_apply _
  isWeaklyContractible_cone _ := by
    change IsIso (0 : (0 : AddCommGrpCat.{0}) ⟶ 0)
    rw [show (0 : (0 : AddCommGrpCat.{0}) ⟶ 0) = 𝟙 0 from Subsingleton.elim _ _]
    infer_instance

private theorem id_int_ne_zero : 𝟙 (AddCommGrpCat.of ℤ) ≠ 0 := by
  intro e
  have h := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ ↦ f.hom (1 : ℤ)) e
  simp at h

private theorem hL : (weakEquivalences AddCommGrpCat.{0}).IsInvertedBy (𝟭 _) :=
  fun _ _ _ hf ↦ hf

/-- The retraction `Ho(C) ⥤ C` when the weak equivalences are the isomorphisms. -/
private noncomputable abbrev L : HoCat AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  Localization.Construction.lift (𝟭 _) hL

private theorem L_map_Q {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) :
    L.map ((weakEquivalences AddCommGrpCat.{0}).Q.map f) = f := by
  refine (Functor.congr_hom (Localization.Construction.fac (𝟭 _) hL) f).trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Non-instance: with the isomorphisms as weak equivalences, the cone functor constant at `0`
is not stable: its suspension on `Ho(C)` is not essentially surjective, `ℤ` not being zero. -/
theorem not_isStable_coneZeroIso : ¬ coneZeroIso.IsStable := by
  intro hS
  have := hS.isEquivalence_hoSuspension.essSurj
  let F := coneZeroIso.hoSuspension hS.map_weakEquivalences
  let e := F.objObjPreimageIso ((weakEquivalences AddCommGrpCat.{0}).Q.obj (AddCommGrpCat.of ℤ))
  let Y := (F.objPreimage ((weakEquivalences AddCommGrpCat.{0}).Q.obj (AddCommGrpCat.of ℤ))).as.obj
  let e' : coneZeroIso.suspension.obj Y ≅ AddCommGrpCat.of ℤ := L.mapIso e
  have h0 : e'.hom = 0 := by
    apply pushout.hom_ext
    · exact (isZero_zero AddCommGrpCat.{0}).eq_of_src _ _
    · exact (isZero_zero AddCommGrpCat.{0}).eq_of_src _ _
  apply id_int_ne_zero
  rw [← e'.inv_hom_id, h0, comp_zero]

/-- Non-instance: with the isomorphisms as weak equivalences, `ℤ --1--> ℤ --1--> ℤ --0--> Σℤ` is
not distinguished: the cofiber of a cofibration isomorphic to `1 : ℤ ⟶ ℤ` is zero, not `ℤ`. -/
theorem not_isDistinguished_id_id
    (hK : ∀ ⦃X Y : AddCommGrpCat.{0}⦄ (f : X ⟶ Y), weakEquivalences _ f →
      weakEquivalences _ (coneZeroIso.suspension.map f)) :
    ¬ coneZeroIso.IsDistinguished hK
      (𝟙 ((weakEquivalences AddCommGrpCat.{0}).Q.obj (AddCommGrpCat.of ℤ)))
      (𝟙 ((weakEquivalences AddCommGrpCat.{0}).Q.obj (AddCommGrpCat.of ℤ)))
      ((weakEquivalences AddCommGrpCat.{0}).Q.map
        (0 : AddCommGrpCat.of ℤ ⟶ coneZeroIso.suspension.obj (AddCommGrpCat.of ℤ))) := by
  rintro ⟨A, B, i, hc, hi, e₁, e₂, e₃, h₁, h₂, -⟩
  let E₁ : AddCommGrpCat.of ℤ ≅ A := L.mapIso e₁
  let E₂ : AddCommGrpCat.of ℤ ≅ B := L.mapIso e₂
  let E₃ : AddCommGrpCat.of ℤ ≅ pushout i (0 : A ⟶ 0) := L.mapIso e₃
  have h₁' : E₂.hom = E₁.hom ≫ i := by
    have h := congrArg L.map h₁
    simp only [Functor.map_comp, L_map_Q, Category.id_comp] at h
    exact h
  have h₂' : E₃.hom = E₂.hom ≫ pushout.inl i (0 : A ⟶ 0) := by
    have h := congrArg L.map h₂
    simp only [Functor.map_comp, L_map_Q, Category.id_comp] at h
    exact h
  have : IsIso i := by
    rw [show i = E₁.inv ≫ E₂.hom by rw [h₁', Iso.inv_hom_id_assoc]]
    infer_instance
  have hq : pushout.inl i (0 : A ⟶ 0) = 0 := by
    rw [← cancel_epi i, pushout.condition, zero_comp, comp_zero]
  apply id_int_ne_zero
  rw [← E₃.hom_inv_id, h₂', hq, comp_zero, zero_comp]

end Iso

section Top

local instance : CategoryWithWeakEquivalences AddCommGrpCat.{0} := ⟨⊤⟩
local instance : CategoryWithCofibrations AddCommGrpCat.{0} := ⟨⊤⟩

local instance : CofibrationCategory AddCommGrpCat.{0} where
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (⊤ : MorphismProperty AddCommGrpCat.{0}).IsMultiplicative
  twoOutOfThree :=
    inferInstanceAs (⊤ : MorphismProperty AddCommGrpCat.{0}).HasTwoOutOfThreeProperty
  isMultiplicative_cofibrations :=
    inferInstanceAs (⊤ : MorphismProperty AddCommGrpCat.{0}).IsMultiplicative
  hasPushout _ _ _ _ _ _ := inferInstance
  cofibrations_inr _ _ _ _ _ := MorphismProperty.top_apply _
  weakEquivalences_inr _ _ _ _ _ := MorphismProperty.top_apply _
  factorization f _ := ⟨_, f, 𝟙 _, MorphismProperty.top_apply _, MorphismProperty.top_apply _,
    Category.comp_id f⟩

local instance (X : AddCommGrpCat.{0}) : IsCofibrant X := ⟨MorphismProperty.top_apply _⟩

/-- The cone functor constant at `0` (every map a weak equivalence). -/
noncomputable def coneZeroTop : ConeFunctor AddCommGrpCat.{0} where
  cone := (Functor.const AddCommGrpCat.{0}).obj 0
  ι := { app := fun _ ↦ 0 }
  cofibrations_ι _ := MorphismProperty.top_apply _
  isWeaklyContractible_cone _ := MorphismProperty.top_apply _

private theorem hom_eq_top {X Y : HoCat AddCommGrpCat.{0}} (φ ψ : X ⟶ Y) : φ = ψ := by
  let Q := (weakEquivalences AddCommGrpCat.{0}).Q
  let P : MorphismProperty (HoCat AddCommGrpCat.{0}) := fun X Y φ ↦
    Q.map (0 : (0 : AddCommGrpCat.{0}) ⟶ X.as.obj) ≫ φ =
      Q.map (0 : (0 : AddCommGrpCat.{0}) ⟶ Y.as.obj)
  have : P.IsStableUnderComposition := ⟨fun f g hf hg ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hf).trans hg)⟩
  have hP := Localization.Construction.morphismProperty_eq_top P
    (fun X Y f ↦ by
      change Q.map (0 : (0 : AddCommGrpCat.{0}) ⟶ X) ≫ Q.map f = Q.map 0
      rw [← Functor.map_comp, zero_comp])
    (fun X Y w hw ↦ by
      change Q.map (0 : (0 : AddCommGrpCat.{0}) ⟶ Y) ≫ (Localization.Construction.wIso w hw).inv =
        Q.map 0
      rw [show (0 : (0 : AddCommGrpCat.{0}) ⟶ Y) = 0 ≫ w from (zero_comp).symm, Q.map_comp,
        Category.assoc]
      exact (Localization.Construction.wIso w hw).hom_inv_id ▸ Category.comp_id _)
  have hφ : P φ := by rw [hP]; exact MorphismProperty.top_apply _
  have hψ : P ψ := by rw [hP]; exact MorphismProperty.top_apply _
  have hiso : IsIso ((weakEquivalences AddCommGrpCat.{0}).Q.map
      (0 : (0 : AddCommGrpCat.{0}) ⟶ X.as.obj)) :=
    (weakEquivalences AddCommGrpCat.{0}).Q_inverts _ (MorphismProperty.top_apply _)
  have hepi : Epi ((weakEquivalences AddCommGrpCat.{0}).Q.map
      (0 : (0 : AddCommGrpCat.{0}) ⟶ X.as.obj)) := @IsIso.epi_of_iso _ _ _ _ _ hiso
  exact (cancel_epi ((weakEquivalences AddCommGrpCat.{0}).Q.map
    (0 : (0 : AddCommGrpCat.{0}) ⟶ X.as.obj))).1 (hφ.trans hψ.symm)

private theorem nonempty_hom_top (X Y : HoCat AddCommGrpCat.{0}) : Nonempty (X ⟶ Y) := by
  have hiso : IsIso ((weakEquivalences AddCommGrpCat.{0}).Q.map
      (0 : (0 : AddCommGrpCat.{0}) ⟶ X.as.obj)) :=
    (weakEquivalences AddCommGrpCat.{0}).Q_inverts _ (MorphismProperty.top_apply _)
  exact ⟨(@asIso _ _ _ _ _ hiso).inv ≫
    (weakEquivalences AddCommGrpCat.{0}).Q.map (0 : (0 : AddCommGrpCat.{0}) ⟶ Y.as.obj)⟩

/-- Degenerate case: when every map is a weak equivalence, the cone functor constant at `0` is
stable (`Ho(C)` is trivial), although `Σ = 0` is not an equivalence of `C` itself. -/
theorem isStable_coneZeroTop : coneZeroTop.IsStable where
  map_weakEquivalences _ _ _ _ := MorphismProperty.top_apply _
  isEquivalence_hoSuspension :=
    { faithful := ⟨fun _ ↦ hom_eq_top _ _⟩
      full := ⟨fun _ ↦ ⟨(nonempty_hom_top _ _).some, hom_eq_top _ _⟩⟩
      essSurj := ⟨fun Y ↦ ⟨Y, ⟨{ hom := (nonempty_hom_top _ _).some
                                 inv := (nonempty_hom_top _ _).some
                                 hom_inv_id := hom_eq_top _ _
                                 inv_hom_id := hom_eq_top _ _ }⟩⟩⟩ }

/-- Degenerate case: when every map is a weak equivalence, coproducts are products in `Ho(C)`. -/
theorem wedgeIsProduct_top : HoCat.WedgeIsProduct AddCommGrpCat.{0} := fun _ _ _ ↦
  ⟨fun _ _ _ ↦ hom_eq_top _ _,
    fun _ ↦ ⟨(nonempty_hom_top _ _).some, Prod.ext (hom_eq_top _ _) (hom_eq_top _ _)⟩⟩

end Top

/-- In the category of abelian groups, Schwede's `a + b = (a ⊥ b) ∘ ∆`
(`SemiadditiveOfBinaryBiproducts.rightAdd`) is the pointwise sum of homomorphisms. -/
theorem rightAdd_apply_addCommGrp {A X : AddCommGrpCat.{0}} (a b : A ⟶ X) (x : A) :
    SemiadditiveOfBinaryBiproducts.rightAdd A X a b x = a x + b x := by
  rw [SemiadditiveOfBinaryBiproducts.rightAdd, biprod.lift_desc, Category.id_comp,
    Category.id_comp]
  rfl

section Laws

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryProducts C]
  [HasBinaryCoproducts C]

private theorem lift_id_zero_mul {X : C} (μ : FoldExtension X) :
    prod.lift (𝟙 X) 0 ≫ μ.mul = 𝟙 X :=
  calc prod.lift (𝟙 X) 0 ≫ μ.mul
      = coprod.inl ≫ coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 X)) ≫ μ.mul :=
        (coprod.inl_desc_assoc _ _ _).symm
    _ = coprod.inl ≫ coprod.desc (𝟙 X) (𝟙 X) := congrArg (coprod.inl ≫ ·) μ.wedge_comp_mul
    _ = 𝟙 X := coprod.inl_desc _ _

private theorem lift_zero_id_mul {X : C} (μ : FoldExtension X) :
    prod.lift 0 (𝟙 X) ≫ μ.mul = 𝟙 X :=
  calc prod.lift 0 (𝟙 X) ≫ μ.mul
      = coprod.inr ≫ coprod.desc (prod.lift (𝟙 X) 0) (prod.lift 0 (𝟙 X)) ≫ μ.mul :=
        (coprod.inr_desc_assoc _ _ _).symm
    _ = coprod.inr ≫ coprod.desc (𝟙 X) (𝟙 X) := congrArg (coprod.inr ≫ ·) μ.wedge_comp_mul
    _ = 𝟙 X := coprod.inr_desc _ _

end Laws

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryProducts C]
  [HasBinaryCoproducts C]

/-- Agreement: in a preadditive category, the addition of every fold-map extension is the sum of
morphisms, `m ∘ (f, g) = f + g`. -/
theorem FoldExtension.add_eq_add {X : C} (μ : FoldExtension X) {A : C} (f g : A ⟶ X) :
    μ.add f g = f + g := by
  have h₁ := lift_id_zero_mul μ
  have h₂ := lift_zero_id_mul μ
  have hl : prod.lift f g = f ≫ prod.lift (𝟙 X) 0 + g ≫ prod.lift 0 (𝟙 X) := by
    apply prod.hom_ext <;>
      simp only [prod.lift_fst, prod.lift_snd, Preadditive.add_comp, Category.assoc,
        Category.comp_id, comp_zero, add_zero, zero_add]
  rw [FoldExtension.add, hl, Preadditive.add_comp, Category.assoc, Category.assoc, h₁, h₂,
    Category.comp_id, Category.comp_id]

/-- Instance: in a preadditive category, `fst + snd : X × X ⟶ X` is a fold-map extension. -/
theorem nonempty_foldExtension (X : C) : Nonempty (FoldExtension X) :=
  ⟨⟨prod.fst + prod.snd, by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc, Preadditive.comp_add, prod.lift_fst,
        prod.lift_snd, add_zero]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc, Preadditive.comp_add, prod.lift_fst,
        prod.lift_snd, zero_add]⟩⟩

end Preadditive

/-- Non-instance: the first projection `ℤ × ℤ ⟶ ℤ` is not a fold-map extension: on the second
wedge summand it is `0`, not the identity. -/
theorem not_exists_foldExtension_fst :
    ¬ ∃ μ : FoldExtension (AddCommGrpCat.of ℤ), μ.mul = prod.fst := by
  rintro ⟨μ, hμ⟩
  have h := lift_zero_id_mul μ
  rw [hμ, prod.lift_fst] at h
  exact id_int_ne_zero h.symm

section RightAdd

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Agreement: Mathlib's `SemiadditiveOfBinaryBiproducts.rightAdd` is Schwede's
`a + b = (a ⊥ b) ∘ ∆`: for any `s : A × A ⟶ X` with `s ∘ (Id, 0) = a` and `s ∘ (0, Id) = b`
(that is, `s = a ⊥ b`), `rightAdd a b = s ∘ (Id, Id)`.
Catalogue: ht-con-biproduct-addition-of-morphisms-semiadditive-structure. -/
theorem rightAdd_eq_diag_comp {A X : C} (a b : A ⟶ X) (s : A ⊞ A ⟶ X)
    (h₁ : biprod.lift (𝟙 A) 0 ≫ s = a) (h₂ : biprod.lift 0 (𝟙 A) ≫ s = b) :
    SemiadditiveOfBinaryBiproducts.rightAdd A X a b = biprod.lift (𝟙 A) (𝟙 A) ≫ s := by
  have hl : biprod.lift (𝟙 A) (0 : A ⟶ A) = biprod.inl := by
    apply biprod.hom_ext <;> simp
  have hr : biprod.lift (0 : A ⟶ A) (𝟙 A) = biprod.inr := by
    apply biprod.hom_ext <;> simp
  have hs : s = biprod.desc a b := by
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, ← hl, h₁]
    · rw [biprod.inr_desc, ← hr, h₂]
  rw [hs]
  rfl

end RightAdd

namespace StablePrep

open CochainComplex

/-- Instance: the addition `fst + snd : ℤ × ℤ ⟶ ℤ` of abelian groups is a fold-map extension.
Catalogue: ht-con-explicit-addition-of-morphisms-into-an-injective-omega-spect. -/
noncomputable def foldExtension_prepWitness : FoldExtension (AddCommGrpCat.of ℤ) where
  mul := prod.fst + prod.snd
  wedge_comp_mul := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc, Preadditive.comp_add, prod.lift_fst,
        prod.lift_snd, add_zero]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc, Preadditive.comp_add, prod.lift_fst,
        prod.lift_snd, zero_add]

/-- Cochain complexes of abelian groups, `ℤ`-graded, unbounded. -/
abbrev Cx : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- In a short exact sequence of complexes with acyclic third term, the first map is a
quasi-isomorphism. -/
theorem quasiIso_f_of_acyclic {S : ShortComplex Cx} (hS : S.ShortExact) (h : S.X₃.Acyclic) :
    QuasiIso S.f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n - 1) n (by simp)).mono_g
      (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h (n - 1))).eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f
      (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h n)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cone inclusion `inr : K ⟶ mappingCone (𝟙 K)` is a monomorphism. -/
theorem mono_inr_id (K : Cx) : Mono (mappingCone.inr (𝟙 K)) :=
  HomologicalComplex.mono_of_mono_f _ fun p ↦
    mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 K) p)

/-- The projection `mappingCone (𝟙 K) ⊞ L ⟶ L` is a homotopy equivalence. -/
noncomputable def biprodSndHomotopyEquiv (K L : Cx) :
    HomotopyEquiv (mappingCone (𝟙 K) ⊞ L) L where
  hom := biprod.snd
  inv := biprod.inr
  homotopyHomInvId :=
    let h₁ := ((mappingCone.homotopyToZeroOfId K).compRight
      (biprod.inl : _ ⟶ mappingCone (𝟙 K) ⊞ L)).compLeft
        (biprod.fst : mappingCone (𝟙 K) ⊞ L ⟶ _)
    let h₂ := Homotopy.add h₁ (Homotopy.refl (biprod.snd ≫ biprod.inr))
    (Homotopy.ofEq (by simp)).trans (h₂.symm.trans (Homotopy.ofEq (by simp)))
  homotopyInvHomId := Homotopy.ofEq (by simp)

/-- The cone functor `K ↦ mappingCone (𝟙 K)` on cochain complexes. -/
noncomputable abbrev coneFunctor : Cx ⥤ Cx where
  obj K := mappingCone (𝟙 K)
  map {K L} f := mappingCone.map (𝟙 K) (𝟙 L) f f (by simp)
  map_id K := mappingCone.map_id _
  map_comp f g := mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The cone inclusion `i_K = inr : K ⟶ mappingCone (𝟙 K)`. -/
noncomputable def coneInclusion : 𝟭 Cx ⟶ coneFunctor where
  app K := mappingCone.inr (𝟙 K)
  naturality {K L} f := by
    dsimp [coneFunctor, mappingCone.map]
    rw [mappingCone.inr_desc]

/-- The mapping cone of an identity is homotopy equivalent to the zero complex. -/
noncomputable def coneHomotopyEquivZero (K : Cx) :
    HomotopyEquiv (mappingCone (𝟙 K)) 0 where
  hom := 0
  inv := 0
  homotopyHomInvId :=
    (Homotopy.ofEq (by simp)).trans (mappingCone.homotopyToZeroOfId K).symm
  homotopyInvHomId := Homotopy.ofEq (Subsingleton.elim _ _)

/-- The projection `δ : Cone(K) ⟶ K[1]` of the standard triangle. -/
noncomputable def coneδ (K : Cx) : mappingCone (𝟙 K) ⟶ K⟦(1 : ℤ)⟧ :=
  (mappingCone.triangle (𝟙 K)).mor₃

@[reassoc]
theorem inl_coneδ (K : Cx) (n : ℤ) :
    (mappingCone.inl (𝟙 K)).v (n + 1) n (by lia) ≫ (coneδ K).f n =
      -(K.shiftFunctorObjXIso 1 n (n + 1) rfl).inv :=
  mappingCone.inl_v_triangle_mor₃_f _ _ _ _

@[reassoc]
theorem inr_coneδ_f (K : Cx) (n : ℤ) : (mappingCone.inr (𝟙 K)).f n ≫ (coneδ K).f n = 0 :=
  mappingCone.inr_f_triangle_mor₃_f _ _

theorem inr_coneδ (K : Cx) : mappingCone.inr (𝟙 K) ≫ coneδ K = 0 :=
  mappingCone.inr_triangleδ _

/-- The section `K[1]ⁿ = Kⁿ⁺¹ ⟶ Cone(K)ⁿ` of the degree-`n` projection. -/
noncomputable def coneSec (K : Cx) (n : ℤ) :
    ((CategoryTheory.shiftFunctor Cx (1 : ℤ)).obj K).X n ⟶ (mappingCone (𝟙 K)).X n :=
  -((K.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ (mappingCone.inl (𝟙 K)).v (n + 1) n (by lia))

theorem coneSec_comp (K : Cx) (n : ℤ) : coneSec K n ≫ (coneδ K).f n = 𝟙 _ := by
  rw [coneSec, Preadditive.neg_comp, Category.assoc, inl_coneδ, Preadditive.comp_neg, neg_neg,
    Iso.hom_inv_id]

theorem cone_id_X (K : Cx) (n : ℤ) :
    (mappingCone.snd (𝟙 K)).v n n (add_zero n) ≫ (mappingCone.inr (𝟙 K)).f n +
      (coneδ K).f n ≫ coneSec K n = 𝟙 _ := by
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [coneSec, Preadditive.comp_add, reassoc_of% inl_coneδ, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_neg, Iso.inv_hom_id_assoc, mappingCone.inl_v_snd_v_assoc,
      zero_comp, zero_add, Category.comp_id]
  · rw [coneSec, Preadditive.comp_add, reassoc_of% inr_coneδ_f, zero_comp, add_zero,
      mappingCone.inr_f_snd_v_assoc, Category.comp_id]

/-- The sequence `K → Cone(K) → K[1]`. -/
noncomputable abbrev coneSES (K : Cx) : ShortComplex Cx :=
  ShortComplex.mk (mappingCone.inr (𝟙 K)) (coneδ K) (inr_coneδ K)

/-- In each degree, `K → Cone(K) → K[1]` is split. -/
noncomputable def coneSplitting (K : Cx) (n : ℤ) :
    ((coneSES K).map (HomologicalComplex.eval _ _ n)).Splitting where
  r := (mappingCone.snd (𝟙 K)).v n n (add_zero n)
  s := coneSec K n
  f_r := mappingCone.inr_f_snd_v _ _
  s_g := coneSec_comp K n
  id := cone_id_X K n

/-- The sequence `K → Cone(K) → K[1]` is short exact. -/
theorem shortExact_cone (K : Cx) : (coneSES K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n ↦ (coneSplitting K n).shortExact

/-- The map `Cone(K) ⟶ K[1]` is an epimorphism. -/
instance epi_coneδ (K : Cx) : Epi (coneδ K) :=
  (shortExact_cone K).epi_g

/-- `δ` is a cokernel of the cone inclusion. -/
noncomputable def coneδIsCokernel (K : Cx) :
    IsColimit (CokernelCofork.ofπ (coneδ K) (inr_coneδ K)) :=
  (shortExact_cone K).exact.gIsCokernel

/-- The weak equivalences of `Cx`: the quasi-isomorphisms. -/
local instance weakEquivalencesQuasiIso : CategoryWithWeakEquivalences Cx :=
  ⟨HomologicalComplex.quasiIso _ _⟩

/-- The cofibrations of `Cx`: the monomorphisms (degreewise injections). -/
local instance cofibrationsMono : CategoryWithCofibrations Cx :=
  ⟨MorphismProperty.monomorphisms _⟩

/-- Every complex is cofibrant: maps out of the zero complex are monomorphisms. -/
local instance isCofibrantCx (X : Cx) : IsCofibrant X :=
  ⟨show Mono (initial.to X) from
    ⟨fun g h _ ↦ (initialIsInitial (C := Cx)).isZero.eq_of_tgt g h⟩⟩

/-- Complexes of abelian groups, with quasi-isomorphisms and monomorphisms, form a cofibration
category. -/
local instance cofibrationCategoryCx : CofibrationCategory Cx where
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) _).IsMultiplicative
  twoOutOfThree :=
    inferInstanceAs (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) _).HasTwoOutOfThreeProperty
  isMultiplicative_cofibrations :=
    inferInstanceAs (MorphismProperty.monomorphisms Cx).IsMultiplicative
  hasPushout _ _ _ _ _ _ := inferInstance
  cofibrations_inr {y x y' p i v u i'} sq _ _ _ hi := by
    have : Mono i := hi
    exact Abelian.mono_inr_of_isColimit _ _ sq.isColimit
  weakEquivalences_inr {y x y' p i v u i'} sq _ _ _ hi := by
    have : Mono i := hi.1
    have hq : QuasiIso i := hi.2
    have hm : Mono i' := Abelian.mono_inr_of_isColimit _ _ sq.isColimit
    have hS : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
      { exact := ShortComplex.exact_cokernel i }
    have hA : (cokernel i).Acyclic := hS.acyclic_X₃ hq
    let q : p ⟶ cokernel i := sq.desc (cokernel.π i) 0 (by simp)
    have hq₁ : u ≫ q = cokernel.π i := sq.inl_desc _ _ _
    have hq₂ : i' ≫ q = 0 := sq.inr_desc _ _ _
    have hc : IsColimit (CokernelCofork.ofπ q hq₂) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun t ht ↦ cokernel.desc i (u ≫ t) (by rw [← Category.assoc, sq.w, Category.assoc,
          ht, comp_zero]))
        (fun t ht ↦ sq.hom_ext (by simp [reassoc_of% hq₁]) (by simp [reassoc_of% hq₂, ht]))
        (fun t ht m hm ↦ by
          apply coequalizer.hom_ext
          change cokernel.π i ≫ m = cokernel.π i ≫ _
          rw [cokernel.π_desc, ← hm, ← hq₁, Category.assoc])
    have hE : Epi q := epi_of_epi_fac hq₁
    have hS' : (ShortComplex.mk _ _ hq₂).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hc }
    exact quasiIso_f_of_acyclic hS' hA
  factorization {x y} f _ := by
    have := mono_inr_id x
    refine ⟨mappingCone (𝟙 x) ⊞ y, biprod.lift (mappingCone.inr (𝟙 x)) f, biprod.snd, ?_,
      (biprodSndHomotopyEquiv x y).quasiIso_hom, biprod.lift_snd _ _⟩
    exact mono_of_mono_fac (biprod.lift_fst _ _)

/-- The cone functor on `Cx`: `Cone(K) = mappingCone (𝟙 K)`, `i_K` the inclusion of `K`. -/
noncomputable abbrev mappingConeId : ConeFunctor Cx where
  cone := coneFunctor
  ι := coneInclusion
  cofibrations_ι K := mono_inr_id K
  isWeaklyContractible_cone K := by
    change QuasiIso (0 : mappingCone (𝟙 K) ⟶ 0)
    rw [show (0 : mappingCone (𝟙 K) ⟶ 0) = (coneHomotopyEquivZero K).hom from
      Subsingleton.elim _ _]
    infer_instance

theorem susp_hom_ext (K : Cx) {W : Cx} {a b : mappingConeId.suspension.obj K ⟶ W}
    (h : mappingConeId.toSuspension K ≫ a = mappingConeId.toSuspension K ≫ b) : a = b :=
  pushout.hom_ext h ((isZero_zero _).eq_of_src _ _)

theorem toSuspension_map {K L : Cx} (f : K ⟶ L) :
    mappingConeId.toSuspension K ≫ mappingConeId.suspension.map f =
      coneFunctor.map f ≫ mappingConeId.toSuspension L :=
  pushout.inl_desc _ _ _

/-- The comparison `Σ K = Cone(K)/K ⟶ K[1]`. -/
noncomputable def suspToShift (K : Cx) : mappingConeId.suspension.obj K ⟶ K⟦(1 : ℤ)⟧ :=
  pushout.desc (coneδ K) 0 (by
    change mappingCone.inr (𝟙 K) ≫ _ = _
    rw [inr_coneδ, zero_comp])

theorem toSuspension_suspToShift (K : Cx) :
    mappingConeId.toSuspension K ≫ suspToShift K = coneδ K :=
  pushout.inl_desc _ _ _

/-- The inverse comparison `K[1] ⟶ Σ K`. -/
noncomputable def shiftToSusp (K : Cx) : K⟦(1 : ℤ)⟧ ⟶ mappingConeId.suspension.obj K :=
  (coneδIsCokernel K).desc (CokernelCofork.ofπ (mappingConeId.toSuspension K)
    (pushout.condition.trans (zero_comp (X := K) (Y := 0))))

theorem coneδ_shiftToSusp (K : Cx) :
    coneδ K ≫ shiftToSusp K = mappingConeId.toSuspension K :=
  (coneδIsCokernel K).fac _ WalkingParallelPair.one

/-- `Σ K ≅ K[1]`. -/
noncomputable def suspIsoShiftObj (K : Cx) : mappingConeId.suspension.obj K ≅ K⟦(1 : ℤ)⟧ where
  hom := suspToShift K
  inv := shiftToSusp K
  hom_inv_id := susp_hom_ext K (by
    rw [Category.comp_id, ← Category.assoc, toSuspension_suspToShift, coneδ_shiftToSusp])
  inv_hom_id := by
    rw [← cancel_epi (coneδ K), Category.comp_id, ← Category.assoc, coneδ_shiftToSusp,
      toSuspension_suspToShift]

/-- The suspension functor of `mappingConeId` is isomorphic to the shift `[1]`. -/
noncomputable def suspIsoShift :
    mappingConeId.suspension ≅ CategoryTheory.shiftFunctor Cx (1 : ℤ) :=
  NatIso.ofComponents suspIsoShiftObj fun {K L} f ↦ susp_hom_ext K (by
    change _ ≫ _ ≫ suspToShift L = _ ≫ suspToShift K ≫ _
    rw [reassoc_of% toSuspension_map, toSuspension_suspToShift,
      reassoc_of% toSuspension_suspToShift]
    exact ((mappingCone.triangleMap (𝟙 K) (𝟙 L) f f (by simp)).comm₃).symm)

/-- `Σ` preserves quasi-isomorphisms. -/
theorem suspension_map_quasiIso ⦃X Y : Cx⦄ (f : X ⟶ Y) :
    weakEquivalences Cx f → weakEquivalences Cx (mappingConeId.suspension.map f) := by
  intro hf
  have : QuasiIso f := hf
  change QuasiIso _
  exact quasiIso_of_arrow_mk_iso (f⟦(1 : ℤ)⟧') _
    (Arrow.isoOfNatIso suspIsoShift (Arrow.mk f)).symm

local instance : (weakEquivalences Cx).IsCompatibleWithShift ℤ :=
  inferInstanceAs ((HomologicalComplex.quasiIso (ModuleCat.{0} ℤ)
    (ComplexShape.up ℤ)).IsCompatibleWithShift ℤ)

/-- On `Ho(C) = D(ℤ)`, the suspension is the localized shift `[1]`. -/
noncomputable def hoSuspensionIsoShift :
    mappingConeId.hoSuspension suspension_map_quasiIso ≅
    CategoryTheory.shiftFunctor (HoCat Cx) (1 : ℤ) :=
  (Localization.whiskeringLeftFunctor' (weakEquivalences Cx).Q (weakEquivalences Cx)
      (HoCat Cx)).preimageIso
    (eqToIso (Localization.Construction.fac _ _) ≪≫
      Functor.isoWhiskerRight suspIsoShift (weakEquivalences Cx).Q ≪≫
      (weakEquivalences Cx).Q.commShiftIso (1 : ℤ))

/-- Instance: cochain complexes of abelian groups (quasi-isomorphisms, monomorphisms) with the
mapping cone of the identity are stable: `Σ` is the shift of the derived category `D(ℤ)`.
Catalogue: ht-def-stable-model-category-2. -/
theorem isStable_prepWitness : ConeFunctor.IsStable mappingConeId where
  map_weakEquivalences := suspension_map_quasiIso
  isEquivalence_hoSuspension := Functor.isEquivalence_of_iso hoSuspensionIsoShift.symm

end StablePrep

end HomotopicalAlgebra

