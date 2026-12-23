import Canon.CategoryTheory.Abelian.ProjectiveClass
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.ZMod.Basic

namespace HT.Witnesses.CategoryTheory.Abelian.ProjectiveClass

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- The categorical projective class of a category with enough projectives: the projective
objects and the epimorphisms (Dugger, Example 17.3(a)). -/
def categorical [EnoughProjectives C] : ProjectiveClass C where
  P U := Projective U
  E _ _ p := Epi p
  mem_P_iff U := by
    constructor
    · intro hU X Y p hp g
      have : Projective U := hU
      have : Epi p := hp
      exact Projective.factors g p
    · intro h
      exact ⟨fun f e he => h e he f⟩
  mem_E_iff X Y p := by
    constructor
    · intro hp U hU g
      have : Projective U := hU
      have : Epi p := hp
      exact Projective.factors g p
    · intro h
      obtain ⟨q, hq⟩ := h (Projective.over Y) inferInstance (Projective.π Y)
      exact epi_of_epi_fac hq
  exists_mem X := ⟨Projective.over X, Projective.π X, inferInstance, inferInstance⟩

/-- The categorical injective class of a category with enough injectives: the injective
objects and the monomorphisms (dual of Dugger, Example 17.3(a)). -/
def categoricalInjective [EnoughInjectives C] : InjectiveClass C where
  I J := Injective J
  M _ _ m := Mono m
  mem_I_iff J := by
    constructor
    · intro hJ X Y m hm g
      have : Injective J := hJ
      have : Mono m := hm
      exact Injective.factors g m
    · intro h
      exact ⟨fun g f hf => h f hf g⟩
  mem_M_iff X Y m := by
    constructor
    · intro hm J hJ g
      have : Injective J := hJ
      have : Mono m := hm
      exact Injective.factors g m
    · intro h
      obtain ⟨q, hq⟩ := h (Injective.under X) inferInstance (Injective.ι X)
      exact mono_of_mono_fac hq
  exists_mem X := ⟨Injective.under X, Injective.ι X, inferInstance, inferInstance⟩

variable [Abelian C] [EnoughProjectives C]

/-- An exact short complex is `P`-exact for the categorical class: a map from a projective
killed by `g` lifts through the epimorphism `X₁ ⟶ cycles`. -/
theorem isPExact_of_exact {S : ShortComplex C} (hS : S.Exact) :
    (categorical (C := C)).IsPExact S := by
  intro U hU g hg
  have : Projective U := hU
  have : Epi S.toCycles := hS.epi_toCycles
  refine ⟨Projective.factorThru (S.liftCycles g hg) S.toCycles, ?_⟩
  rw [← S.toCycles_i, ← Category.assoc, Projective.factorThru_comp, S.liftCycles_i]

/-- A projective resolution in Mathlib's sense is a `P`-resolution for the categorical class. -/
noncomputable abbrev ofProjectiveResolution {X : C} (R : ProjectiveResolution X) :
    (categorical (C := C)).Resolution X where
  complex := R.complex
  mem n := R.projective n
  π := R.π.f 0
  d_comp_π := R.complex_d_comp_π_f_zero
  isPExact n := by
    rcases n with _ | n
    · exact isPExact_of_exact (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk _ _ R.complex_d_comp_π_f_zero) R.isColimitCokernelCofork)
    · exact isPExact_of_exact (R.exact_succ n)
  E_π := (inferInstance : Epi (R.π.f 0))

/-- For the categorical class, Mathlib's `F.leftDerived k` is a relative left derived functor,
each object resolved by its chosen projective resolution. -/
noncomputable def leftDerivedOfCategorical {D : Type*} [Category D] [Abelian D] (F : C ⥤ D)
    [F.Additive] (k : ℕ) : (categorical (C := C)).LeftDerivedFunctor F k where
  functor := F.leftDerived k
  resolution X := ofProjectiveResolution (projectiveResolution X)
  iso X := (projectiveResolution X).isoLeftDerivedObj F k
  map_eq X Y f φ hφ := by
    have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f _ _ φ hφ F k
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).2 h

end General

/-- Genuine instance: the categorical projective class on `ℤ`-modules — projective modules and
surjections (Dugger, *A primer on homotopy colimits*, Example 17.3(a)). -/
noncomputable def moduleCatProjectiveClass : ProjectiveClass (ModuleCat.{0} ℤ) :=
  categorical

/-- Genuine instance: the categorical injective class on `ℤ`-modules — injective (divisible)
groups and injections (dual of Dugger, *A primer on homotopy colimits*, Example 17.3(a)). -/
noncomputable def moduleCatInjectiveClass : InjectiveClass (ModuleCat.{0} ℤ) :=
  categoricalInjective

/-- Genuine instance: a `P`-projective resolution of the non-projective module `ℤ/2` for the
categorical projective class on `ℤ`-modules (Dugger, *A primer on homotopy colimits*, §17.1). -/
noncomputable def zmodTwoResolution :
    moduleCatProjectiveClass.Resolution (ModuleCat.of ℤ (ZMod 2)) :=
  ofProjectiveResolution (projectiveResolution _)

/-- Genuine instance: the first relative left derived functor of `ℤ/2 ⊗ -` on `ℤ`-modules for
the categorical class, i.e. `Tor₁(ℤ/2, -)` (Dugger, *A primer on homotopy colimits*, §17.1 and
Example 17.3(a)). -/
noncomputable def torOneZModTwo :
    moduleCatProjectiveClass.LeftDerivedFunctor (tensorLeft (ModuleCat.of ℤ (ZMod 2))) 1 :=
  leftDerivedOfCategorical _ 1

end HT.Witnesses.CategoryTheory.Abelian.ProjectiveClass

