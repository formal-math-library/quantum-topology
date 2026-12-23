import Canon.CategoryTheory.Linear.SemisimpleFCategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Conj
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.LinearAlgebra.Complex.Module
import Canon.Aliases.CategoryC
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

universe v u u₁

namespace CategoryTheory

open Limits TensorProduct

/-- The category `FGModuleCat F` of finitely generated `F`-modules is an `F`-category:
it has finite biproducts and finite-dimensional hom spaces.
Catalogue: nt-def-f-linear-category. -/
theorem isFLinearCategory_fgModuleCat (F : Type u) [Field F] :
    IsFLinearCategory F (FGModuleCat.{u} F) where
  toHasFiniteBiproducts := HasFiniteBiproducts.of_hasFiniteProducts
  finiteDimensional_hom _ _ := inferInstance

/-- Non-instance: the category of all `ℚ`-vector spaces is not a `ℚ`-category, since
`Hom(ℚ, ℚ^{(ℕ)}) ≅ ℚ^{(ℕ)}` is infinite-dimensional.
Catalogue: nt-def-f-linear-category. -/
theorem not_isFLinearCategory_moduleCat : ¬ IsFLinearCategory ℚ (ModuleCat.{0} ℚ) := by
  intro h
  have h1 := h.finiteDimensional_hom (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ (ℕ →₀ ℚ))
  have h2 : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.equiv ((ModuleCat.homLinearEquiv (S := ℚ) (M := ModuleCat.of ℚ ℚ)
      (N := ModuleCat.of ℚ (ℕ →₀ ℚ))).trans (LinearMap.ringLmapEquivSelf ℚ ℚ (ℕ →₀ ℚ)))
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- The trivial action of `Aut(ℚ/ℚ)` on `Bool`. -/
@[instance_reducible]
def boolTrivialAction : MulAction (ℚ ≃ₐ[ℚ] ℚ) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] boolTrivialAction

/-- Every simple `ℚ`-vector space is isomorphic to `ℚ`. -/
theorem nonempty_iso_of_simple (X : ModuleCat.{0} ℚ) [Simple X] :
    Nonempty (X ≅ ModuleCat.of ℚ ℚ) := by
  have hX : IsSimpleModule ℚ X := (simple_iff_isSimpleModule' X).mp inferInstance
  have h1 : Module.finrank ℚ X = 1 := isSimpleModule_iff_finrank_eq_one.mp hX
  have : Module.Finite ℚ X := Module.finite_of_finrank_eq_succ (n := 0) h1
  exact ⟨(LinearEquiv.ofFinrankEq X ℚ (by rw [h1, Module.finrank_self])).toModuleIso⟩

/-- `Σ(Vect_ℚ)` has at most one element: all simple `ℚ`-vector spaces are isomorphic (and the
zero space, not being simple, does not contribute a class).
Catalogue: nt-def-numerical-invariants-of-a-semisimple-f-category. -/
theorem subsingleton_simpleIsoClasses_moduleCat :
    Subsingleton (SimpleIsoClasses (ModuleCat.{0} ℚ)) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun X Y => Quotient.sound ?_⟩
  have := X.2
  have := Y.2
  obtain ⟨e⟩ := nonempty_iso_of_simple X.1
  obtain ⟨e'⟩ := nonempty_iso_of_simple Y.1
  exact Nonempty.intro (e ≪≫ e'.symm)

/-- `Σ(Vect_ℚ)` is nonempty: `ℚ` itself is simple.
Catalogue: nt-def-numerical-invariants-of-a-semisimple-f-category. -/
theorem nonempty_simpleIsoClasses_moduleCat : Nonempty (SimpleIsoClasses (ModuleCat.{0} ℚ)) :=
  haveI : Simple (ModuleCat.of ℚ ℚ) := simple_iff_isSimpleModule.mpr
    (isSimpleModule_iff_finrank_eq_one.mpr (Module.finrank_self ℚ))
  ⟨Quotient.mk _ ⟨ModuleCat.of ℚ ℚ, this⟩⟩

/-- `[D_τ]` is the isomorphism class of `End(e)` for every simple `e` in the class `τ`, not only
for the chosen representative.
Catalogue: nt-def-numerical-invariants-of-a-semisimple-f-category. -/
theorem endAlgebraClass_mk (F : Type u₁) [Field F] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear F C] (e : C) [Simple e] :
    endAlgebraClass F C (Quotient.mk _ ⟨e, inferInstance⟩) = ⟦AlgCat.of F (End e)⟧ := by
  unfold endAlgebraClass
  obtain ⟨α⟩ : Nonempty ((Quotient.out (Quotient.mk _ ⟨e, inferInstance⟩ :
      SimpleIsoClasses C)).1 ≅ e) := Quotient.mk_out (s := (isIsomorphicSetoid C).comap
        (Subtype.val : {X : C // Simple X} → C)) ⟨e, inferInstance⟩
  refine Quotient.sound (Nonempty.intro (AlgEquiv.toAlgebraIso
    { α.conj with
      map_add' := fun f g =>
        (congrArg (α.inv ≫ ·) (Preadditive.add_comp _ _ _ f g α.hom)).trans
          (Preadditive.comp_add _ _ _ _ _ _)
      commutes' := fun c => by
        simp [Iso.conj_apply, Algebra.algebraMap_eq_smul_one, End.one_def]
        exact (congrArg (α.inv ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
          ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (c • ·) (by simp))) }))

/-- The trivial action of `Γ = Aut(ℂ/ℝ)` on `ℤ`, the character group of the split
torus `𝔾_m` over `ℝ`. -/
@[instance_reducible]
def intTrivialActionComplex : MulAction (ℂ ≃ₐ[ℝ] ℂ) ℤ where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] intTrivialActionComplex

/-- Agreement (fully faithful functor): Mathlib's `Full ∧ Faithful` is the source's definition,
namely that for all objects `a a'` the map `G.map : (a ⟶ a') → (G.obj a ⟶ G.obj a')` is
bijective.
Catalogue: nt-def-fully-faithful-functor. -/
theorem full_and_faithful_agreement {A : Type u} {B : Type u₁} [Category.{v} A]
    [Category.{v} B] (G : A ⥤ B) :
    G.Full ∧ G.Faithful ↔
      ∀ a a' : A, Function.Bijective (G.map : (a ⟶ a') → (G.obj a ⟶ G.obj a')) :=
  ⟨fun ⟨_, _⟩ _ _ => ⟨G.map_injective, G.map_surjective⟩,
    fun h => ⟨⟨fun {a a'} => (h a a').2⟩, ⟨fun {a a'} => (h a a').1⟩⟩⟩

/-- Agreement (fully faithful functor): the data `Functor.FullyFaithful G` exists exactly when
`G` is bijective on every hom set.
Catalogue: nt-def-fully-faithful-functor. -/
theorem nonempty_fullyFaithful_agreement {A : Type u} {B : Type u₁} [Category.{v} A]
    [Category.{v} B] (G : A ⥤ B) :
    Nonempty G.FullyFaithful ↔
      ∀ a a' : A, Function.Bijective (G.map : (a ⟶ a') → (G.obj a ⟶ G.obj a')) :=
  ⟨fun ⟨h⟩ => (full_and_faithful_agreement G).1 ⟨h.full, h.faithful⟩,
    fun h => by
      obtain ⟨_, _⟩ := (full_and_faithful_agreement G).2 h
      exact ⟨Functor.FullyFaithful.ofFullyFaithful G⟩⟩

/-- Agreement (essential image): an object `b` lies in Mathlib's `essImage G` exactly when it is
isomorphic to `G a` for some `a`, the source's definition.
Catalogue: nt-def-essential-image-of-a-functor. -/
theorem essImage_agreement {A : Type u} {B : Type u₁} [Category.{v} A] [Category.{v} B]
    (G : A ⥤ B) (b : B) : G.essImage b ↔ ∃ a : A, Nonempty (G.obj a ≅ b) :=
  Iff.rfl

/-- Agreement (essential image): for fully faithful `G`, the corestriction of `G` to the full
subcategory `G.EssImageSubcategory` is full, faithful and essentially surjective.
Catalogue: nt-def-essential-image-of-a-functor. -/
theorem essImageSubcategory_agreement {A : Type u} {B : Type u₁} [Category.{v} A]
    [Category.{v} B] (G : A ⥤ B) [G.Full] [G.Faithful] :
    (G.toEssImage : A ⥤ G.EssImageSubcategory).Full ∧ G.toEssImage.Faithful ∧
      G.toEssImage.EssSurj :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end CategoryTheory

namespace AliasAgreement.CategoryC
open CategoryTheory MonoidalCategory
universe v₁ v₂ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-def-fully-faithful-functor. -/
theorem fullyFaithful_iff_bijective (F : A ⥤ B) :
    ((F.Full ∧ F.Faithful) ↔
        ∀ a a' : A, Function.Bijective (F.map : (a ⟶ a') → (F.obj a ⟶ F.obj a'))) ∧
      (Nonempty F.FullyFaithful ↔
        ∀ a a' : A, Function.Bijective (F.map : (a ⟶ a') → (F.obj a ⟶ F.obj a'))) := by
  first
  | exact Aliases.CategoryC.fullyFaithful_iff_bijective
      (F := F)
  | exact Aliases.CategoryC.fullyFaithful_iff_bijective
      (F := F) ..
  | (apply Aliases.CategoryC.fullyFaithful_iff_bijective <;> assumption)

end AliasAgreement.CategoryC

namespace CategoryTheory

open TensorProduct

attribute [local instance] boolTrivialAction intTrivialActionComplex

/-- The trivial action of `Gal(ℚ/ℚ)` on the discrete `Bool` is continuous (both
spaces are discrete). -/
theorem boolTrivialAction_continuousSMul : ContinuousSMul (ℚ ≃ₐ[ℚ] ℚ) Bool :=
  ⟨continuous_of_discreteTopology⟩

/-- `ℂ/ℝ` is a Galois extension (a separable quadratic extension). -/
theorem isGalois_real_complex : IsGalois ℝ ℂ :=
  haveI : Algebra.IsQuadraticExtension ℝ ℂ := { finrank_eq_two' := Complex.finrank_real_complex }
  inferInstance

/-- The trivial action of `Gal(ℂ/ℝ)` (a finite, hence discrete, group) on the
discrete `ℤ` is continuous. -/
theorem intTrivialActionComplex_continuousSMul : ContinuousSMul (ℂ ≃ₐ[ℝ] ℂ) ℤ :=
  ⟨continuous_of_discreteTopology⟩

attribute [local instance] boolTrivialAction_continuousSMul isGalois_real_complex
  intTrivialActionComplex_continuousSMul

/-- The line `ℚ` with `ℚ ⊗ ℚ` concentrated in degree `a`, over the Galois extension
`ℚ/ℚ` with the trivial (continuous) action on the discrete `Bool`. -/
noncomputable abbrev discreteLine (a : Bool) : GaloisGradedSpace.{0} ℚ ℚ Bool where
  V := ℚ
  grading n := if n = a then ⊤ else ⊥
  iSupIndep_grading := by
    rw [iSupIndep_def]
    intro i
    by_cases h : i = a
    · subst h
      rw [iSup₂_eq_bot.mpr fun j hj => if_neg hj]
      exact disjoint_bot_right
    · rw [if_neg h]
      exact disjoint_bot_left
  iSup_grading := eq_top_iff.mpr (le_iSup_of_le a (by rw [if_pos rfl]))
  map_grading σ n := by
    change _ = Submodule.restrictScalars ℚ (if n = a then ⊤ else ⊥)
    split_ifs
    · rw [Submodule.restrictScalars_top, Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.rTensor_surjective _ σ.surjective
    · rw [Submodule.restrictScalars_bot, Submodule.map_bot]

/-- Lines concentrated in different degrees have only the zero morphism. The definition puts a Galois extension and a continuous action on a discrete `N` into the type, and
the trivial action of `Gal(ℚ/ℚ)` on `Bool` is declared continuous.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
theorem discreteLine_hom_eq_zero (f : discreteLine false ⟶ discreteLine true) : f = 0 := by
  have hx : f.1.lTensor ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∈ (⊥ : Submodule ℚ (ℚ ⊗[ℚ] ℚ)) :=
    f.2 false _ Submodule.mem_top
  rw [Submodule.mem_bot, LinearMap.lTensor_tmul] at hx
  have h1 : f.1 1 = 0 := by simpa using congrArg (TensorProduct.lid ℚ ℚ) hx
  exact Subtype.ext (LinearMap.ext_ring h1)

/-- Every `ℚ`-linear map between lines in the same degree is a morphism. In this definition the
Galois extension and a continuous action on a discrete `N` are part of the type.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
theorem gradedHoms_discreteLine_self (a : Bool) :
    GaloisGradedSpace.gradedHoms (discreteLine a) (discreteLine a) = ⊤ := by
  refine eq_top_iff.mpr fun f _ n x hx => ?_
  simp only [discreteLine] at hx ⊢
  split_ifs at hx ⊢
  · exact Submodule.mem_top
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- Witness: the weight-one character of `𝔾_m` over `ℝ` as an object of the
Galois-graded category for the Galois extension `ℂ/ℝ` (`Γ = Gal(ℂ/ℝ)` of order two, discrete)
acting trivially, hence continuously, on the discrete `N = ℤ`: the line `V = ℝ` with
`ℂ ⊗_ℝ V` concentrated in degree `1`. The type asks `IsGalois ℝ ℂ` and a continuous action.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
noncomputable def galoisGradedSpace_gmWeightOneGalois : GaloisGradedSpace.{0} ℝ ℂ ℤ where
  V := ℝ
  grading n := if n = 1 then ⊤ else ⊥
  iSupIndep_grading := by
    rw [iSupIndep_def]
    intro i
    by_cases h : i = 1
    · subst h
      rw [iSup₂_eq_bot.mpr fun j hj => if_neg hj]
      exact disjoint_bot_right
    · rw [if_neg h]
      exact disjoint_bot_left
  iSup_grading := eq_top_iff.mpr (le_iSup_of_le 1 (by rw [if_pos rfl]))
  map_grading σ n := by
    change _ = Submodule.restrictScalars ℝ (if n = 1 then ⊤ else ⊥)
    split_ifs
    · rw [Submodule.restrictScalars_top, Submodule.map_top, LinearMap.range_eq_top]
      exact LinearMap.rTensor_surjective _ σ.surjective
    · rw [Submodule.restrictScalars_bot, Submodule.map_bot]

/-- The object `galoisGradedSpace_gmWeightOneGalois` satisfies the definition
and is not degenerate: its degree-one piece is all of `ℂ ⊗_ℝ ℝ`.
Catalogue: nt-con-semisimple-category-from-a-finitely-generated-module. -/
theorem galoisGradedSpace_gmWeightOneGalois_grading_one :
    galoisGradedSpace_gmWeightOneGalois.grading 1 = ⊤ :=
  show (if (1 : ℤ) = 1 then ⊤ else ⊥) = ⊤ from if_pos rfl

end CategoryTheory

