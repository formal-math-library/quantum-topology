import Canon.Algebra.Homology.DerivedCategory.LeftDerivedFunctorMinus
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Flat.TorsionFree

open CategoryTheory

namespace CochainComplex.Minus

/-- `ℤ/2` is not a projective `ℤ`-module: a projective module is flat, hence torsion-free over
`ℤ`, while `2 • 1 = 0` in `ℤ/2`. -/
theorem not_projective_moduleCat_zmod_two : ¬ Projective (ModuleCat.of ℤ (ZMod 2)) := by
  intro h
  have : Module.Projective ℤ (ZMod 2) := (IsProjective.iff_projective _).mpr h
  have hreg : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (by decide : (2 : ℤ) ≠ 0))
  have h2 : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by decide
  exact absurd (hreg h2) (by decide)

/-- With enough projectives, `localizerMorphismOp C` is a LEFT derivability structure
(characterisation item 1 of the definition). -/
theorem localizerMorphismOp_isLeftDerivabilityStructure (C : Type*) [Category* C] [Abelian C]
    [EnoughProjectives C] : (localizerMorphismOp C).IsLeftDerivabilityStructure :=
  inferInstance

/-- Every complex in the source of `localizerMorphismOp C` is, read back in `C`, a complex
of projective objects. -/
theorem projective_localizerMorphismOp_functor_obj (C : Type*) [Category* C] [Abelian C]
    (X : (Plus (InjectiveObject Cᵒᵖ))ᵒᵖ) (n : ℤ) :
    Projective (((localizerMorphismOp C).functor.obj X).unop.obj.X n).unop := by
  have : Injective (X.unop.obj.X n).obj := (X.unop.obj.X n).property
  exact (inferInstance : Projective (Opposite.unop (X.unop.obj.X n).obj))

/-- Specialisation at `C = ModuleCat ℤ` of the two general checks above
(`localizerMorphismOp_isLeftDerivabilityStructure` and
`projective_localizerMorphismOp_functor_obj`); the Tor case of the source needs
`leftDerivedFunctorMinus`, which is not built here. -/
theorem localizerMorphismOp_moduleCat_int :
    (localizerMorphismOp (ModuleCat.{0} ℤ)).IsLeftDerivabilityStructure ∧
      ∀ (X : (Plus (InjectiveObject (ModuleCat.{0} ℤ)ᵒᵖ))ᵒᵖ) (n : ℤ),
        Projective (((localizerMorphismOp (ModuleCat.{0} ℤ)).functor.obj X).unop.obj.X n).unop :=
  ⟨localizerMorphismOp_isLeftDerivabilityStructure _,
    projective_localizerMorphismOp_functor_obj _⟩

/-- Agreement with Mathlib at `C = ModuleCat ℤ`: the underlying functor of
`localizerMorphismOp` is the opposite of the functor of Mathlib's injective localizer
morphism `CochainComplex.Plus.localizerMorphism` for `(ModuleCat ℤ)ᵒᵖ`. -/
theorem localizerMorphismOp_functor_moduleCat_int :
    (localizerMorphismOp (ModuleCat.{0} ℤ)).functor =
      (Plus.localizerMorphism (ModuleCat.{0} ℤ)ᵒᵖ).functor.op :=
  rfl

/-- Exclusion at `C = ModuleCat ℤ`: no component of a complex in the image of
`(localizerMorphismOp (ModuleCat ℤ)).functor` is isomorphic to the non-projective `ℤ/2`, so
the source does not contain all bounded-above complexes. -/
theorem not_nonempty_iso_zmod_two_localizerMorphismOp_functor_obj
    (X : (Plus (InjectiveObject (ModuleCat.{0} ℤ)ᵒᵖ))ᵒᵖ) (n : ℤ) :
    ¬ Nonempty ((((localizerMorphismOp (ModuleCat.{0} ℤ)).functor.obj X).unop.obj.X n).unop ≅
      ModuleCat.of ℤ (ZMod 2)) := by
  rintro ⟨e⟩
  exact not_projective_moduleCat_zmod_two
    (Projective.of_iso e (projective_localizerMorphismOp_functor_obj _ X n))

end CochainComplex.Minus
