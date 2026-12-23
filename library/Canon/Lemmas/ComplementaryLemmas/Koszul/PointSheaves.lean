import Canon.Lemmas.ComplementaryLemmas.HeartAbelian
import Canon.Lemmas.ComplementaryLemmas.Perverse.ClosedPoints
import Canon.Lemmas.ComplementaryLemmas.Perverse.Dimension
import Canon.Lemmas.ComplementaryLemmas.Perverse.Line
import Canon.Lemmas.ComplementaryLemmas.Perverse.PointCategory
import Canon.Lemmas.ComplementaryLemmas.Perverse.ProjectiveLine
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Steinberg
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Modules over a polynomial ring as monodromic perverse sheaves

With coefficients in `ℚ[X]` the perverse sheaves on the point are the modules over `ℚ[X]`. For the
trivial group acting on the point all of them are unipotently monodromic, and `X` acts on them. On
the modules on which `X` is nilpotent, the unipotent local systems on the multiplicative group, this
is the logarithm of the monodromy.

## Main definitions and results

* `ComplementaryLemmas.PointSheaves.modules`: the formalism.
* `ComplementaryLemmas.PointSheaves.single`: a module as a monodromic perverse sheaf.
* `ComplementaryLemmas.PointSheaves.logMonodromy`: the action of a line by the multiples of `X`.
* `ComplementaryLemmas.PointSheaves.shortExact_free`: the exact sequence of `X : ℚ[X] ⟶ ℚ[X]`.
-/

open CategoryTheory Limits MonoidalCategory Polynomial Triangulated
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas.PointSheaves

attribute [local instance] HasDerivedCategory.standard

/-- A line acts on the modules over `ℚ[X]` by the multiples of `X`. -/
def mulX : ℚ →ₗ[ℚ] (𝟭 (ModuleCat.{0} ℚ[X]) ⟶ 𝟭 (ModuleCat.{0} ℚ[X])) :=
  LinearMap.toSpanSingleton ℚ _ ((X : ℚ[X]) • 𝟙 _)

theorem mulX_one_app_apply (M : ModuleCat.{0} ℚ[X]) (m : M) :
    (mulX 1).app M m = (X : ℚ[X]) • m := by
  simp [mulX]

/-- The free module `ℚ[X]`. -/
abbrev free : ModuleCat.{0} ℚ[X] := ModuleCat.of ℚ[X] ℚ[X]

instance mono_mulX : Mono ((mulX 1).app free) := by
  rw [ModuleCat.mono_iff_injective]
  intro (p : ℚ[X]) (q : ℚ[X]) h
  rw [mulX_one_app_apply, mulX_one_app_apply] at h
  exact mul_left_cancel₀ (M₀ := ℚ[X]) X_ne_zero h

/-- The module `ℚ = ℚ[X] / (X)`. -/
abbrev residue : ModuleCat.{0} ℚ[X] := cokernel ((mulX 1).app free)

theorem not_isZero_residue : ¬ IsZero residue := fun h => by
  have : Epi ((mulX 1).app free) := Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_of_tgt _ _)
  obtain ⟨p, hp⟩ := (ModuleCat.epi_iff_surjective _).1 this (1 : ℚ[X])
  rw [mulX_one_app_apply] at hp
  exact not_isUnit_X (IsUnit.of_mul_eq_one (M := ℚ[X]) p hp)

theorem mulX_residue : (mulX 1).app residue = 0 := by
  rw [← cancel_epi (cokernel.π ((mulX 1).app free)), Limits.comp_zero]
  exact ((mulX 1).naturality (cokernel.π _)).trans (cokernel.condition _)

theorem residue_hom_free_eq_zero (f : residue ⟶ free) : f = 0 := by
  rw [← cancel_mono ((mulX 1).app free), Limits.zero_comp]
  exact ((mulX 1).naturality f).trans (by rw [mulX_residue]; exact Limits.zero_comp)

/-- The derived category of the modules over `ℚ[X]`. -/
abbrev PolyD : Type _ := DerivedCategory (ModuleCat.{0} ℚ[X])

/-- One triangulated category as the sheaves on every space, all functors the identity. -/
def constantFunctors (C E : Type*) [Category* C] [Category* E] [Preadditive E] [HasZeroObject E]
    [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] :
    FourFunctorFormalism C (fun _ : C => E) where
  pushforward _ := 𝟭 E
  pushforwardProper _ := 𝟭 E
  pullback _ := 𝟭 E
  pullbackShriek _ := 𝟭 E
  adjPullback _ := Adjunction.id
  adjShriek _ := Adjunction.id
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pullbackShriekId _ := Iso.refl _
  pullbackShriekComp _ _ := (Functor.leftUnitor _).symm
  forgetSupports _ := 𝟙 _

open Perverse in
/-- The complexes of `ℚ[X]`-modules as sheaves on the point, and the `ℚ[X]`-modules as perverse
sheaves. -/
def modules : PerverseFourFunctorFormalism PointCategory (fun _ => PolyD) where
  toFourFunctorFormalism := constantFunctors PointCategory PolyD
  schemes := pointScheme (AlgebraicClosure ℚ)
  isZero_of_disjoint _ _ _ h := absurd h (SchemeCategory.not_disjoint_range _ () () rfl)
  constant := (DerivedCategory.singleFunctor _ 0).obj free
  isLine_constant := isLine_ring ℚ[X]
  perverse _ := DerivedCategory.TStructure.t
  le_zero_iff {X} K := by
    cases X
    let S := pointScheme (AlgebraicClosure ℚ)
    refine (le_zero_iff (isSeparator_ring ℚ[X]) K).trans ⟨fun H i n hn => ?_, fun H i hi f => ?_⟩
    · obtain ⟨⟨y, x, -, f, hf⟩, rfl⟩ :=
        (le_topologicalKrullDim_closure_iff (X := (S.scheme.obj S.point).left) _ n).1 hn
      by_contra hi
      exact hf (H i (by omega) f)
    · by_contra hf
      have y : (S.scheme.obj S.point).left := Classical.arbitrary _
      have := H i 0 ((zero_le_topologicalKrullDim_closure_iff _).2 ⟨_, 𝟙 _, ⟨y, rfl⟩, f, hf⟩)
      omega

/-- The trivial group acts on the point. -/
@[instance_reducible]
def pointAction : ModObj (𝟙_ Perverse.PointCategory) Perverse.PointCategory.point where
  smul := CartesianMonoidalCategory.snd _ _

attribute [local instance] pointAction

/-- The unipotently monodromic perverse sheaves of `modules` on a point. -/
abbrev monodromic : ObjectProperty PolyD :=
  modules.unipotentlyMonodromic (𝟙_ Perverse.PointCategory) (X := .point)

theorem monodromic_single (M : ModuleCat.{0} ℚ[X]) :
    monodromic ((DerivedCategory.singleFunctor _ 0).obj M) :=
  have h := (DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩
  ⟨h, fun _ hQ _ => hQ _ h ⟨Iso.refl _⟩⟩

instance : monodromic.ContainsZero :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj 0,
    (DerivedCategory.singleFunctor _ 0).map_isZero (isZero_zero _), monodromic_single _⟩

/-- A `ℚ[X]`-module as a monodromic perverse sheaf. -/
def single : ModuleCat.{0} ℚ[X] ⥤ monodromic.FullSubcategory :=
  monodromic.lift (DerivedCategory.singleFunctor _ 0) monodromic_single

instance : single.Full where
  map_surjective f :=
    ⟨(DerivedCategory.singleFunctor _ 0).preimage f.hom,
      ObjectProperty.hom_ext _ ((DerivedCategory.singleFunctor _ 0).map_preimage f.hom)⟩

theorem not_isZero_single_residue : ¬ IsZero (single.obj residue) := fun h =>
  not_isZero_residue ((IsZero.iff_id_eq_zero _).2 ((DerivedCategory.singleFunctor _ 0).map_injective
    (((CategoryTheory.Functor.map_id _ _).trans (congrArg (·.hom) (h.eq_of_src (𝟙 _) 0))).trans
      ((DerivedCategory.singleFunctor _ 0).map_zero _ _).symm)))

theorem single_map_zero (M N : ModuleCat.{0} ℚ[X]) : single.map (0 : M ⟶ N) = 0 :=
  ObjectProperty.hom_ext _ ((DerivedCategory.singleFunctor _ 0).map_zero _ _)

theorem single_residue_hom_eq_zero (f : single.obj residue ⟶ single.obj free) : f = 0 := by
  rw [← single.map_preimage f, residue_hom_free_eq_zero (single.preimage f), single_map_zero]

/-- A line acts on the monodromic perverse sheaves by the multiples of `X`. -/
def logMonodromy : ℚ →ₗ[ℚ] (𝟭 monodromic.FullSubcategory ⟶ 𝟭 _) :=
  LinearMap.toSpanSingleton ℚ _ ((X : ℚ[X]) • 𝟙 _)

theorem logMonodromy_single (M : ModuleCat.{0} ℚ[X]) :
    (logMonodromy 1).app (single.obj M) = single.map ((mulX 1).app M) := by
  have h₁ : (logMonodromy 1).app (single.obj M) = (X : ℚ[X]) • 𝟙 (single.obj M) := by
    simp [logMonodromy]
  have h₂ : (mulX 1).app M = (X : ℚ[X]) • 𝟙 M := by simp [mulX]
  rw [h₁, h₂]
  exact ObjectProperty.hom_ext _ (((DerivedCategory.singleFunctor _ 0).map_smul (X : ℚ[X])
    (𝟙 M)).trans (congrArg _ (CategoryTheory.Functor.map_id _ _))).symm

theorem logMonodromy_residue : (logMonodromy 1).app (single.obj residue) = 0 := by
  rw [logMonodromy_single, mulX_residue, single_map_zero]

/-- The projection `ℚ[X] ⟶ ℚ` as a map of perverse sheaves. -/
abbrev toResidue : single.obj free ⟶ single.obj residue :=
  single.map (cokernel.π ((mulX 1).app free))

theorem logMonodromy_comp_toResidue :
    (logMonodromy 1).app (single.obj free) ≫ toResidue = 0 := by
  rw [logMonodromy_single, ← Functor.map_comp, cokernel.condition, single_map_zero]

/-- The inclusion of the monodromic perverse sheaves in all perverse sheaves. -/
abbrev inclusion : monodromic.FullSubcategory ⥤
    (modules.perverse .point).heart.FullSubcategory :=
  ObjectProperty.ιOfLE fun _ h => h.1

instance : inclusion.Additive where
  map_add := rfl

theorem inclusion_comp : inclusion.map ((logMonodromy 1).app (single.obj free)) ≫
    inclusion.map toResidue = 0 := by
  rw [← inclusion.map_comp, logMonodromy_comp_toResidue, inclusion.map_zero]

attribute [local instance] HeartAbelian.abelianFullSubcategory

/-- The sequence `0 ⟶ ℚ[X] ⟶ ℚ[X] ⟶ ℚ ⟶ 0` is an exact sequence of perverse sheaves. -/
theorem shortExact_free : (ShortComplex.mk _ _ inclusion_comp).ShortExact := by
  let t : TStructure PolyD := modules.perverse .point
  let := t.hasHeartFullSubcategory
  have h : (ShortComplex.mk _ _ (cokernel.condition ((mulX 1).app free))).ShortExact :=
    { exact := ShortComplex.exact_cokernel _
      mono_f := mono_mulX }
  rw [HeartAbelian.shortExact_iff t]
  refine ⟨h.singleδ, ?_⟩
  have e : t.ιHeart.map (inclusion.map ((logMonodromy 1).app (single.obj free))) =
      (DerivedCategory.singleFunctor _ 0).map ((mulX 1).app free) :=
    congrArg (fun f => t.ιHeart.map (inclusion.map f)) (logMonodromy_single free)
  dsimp only
  rw [e]
  exact h.singleTriangle_distinguished

end ComplementaryLemmas.PointSheaves
