import Canon.Lemmas.ClassicalLanglands.DerivedAdjunction
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Complexes
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.OperatorsProjective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# The fibres of K-projective complexes of modules over the operators

The operators being projective over functions, coextension of scalars from functions to the
operators is exact, so restriction to functions followed by extension to the algebra of a point
preserves K-projective complexes.

## Main results

* `DerivedGeometry.SmoothCrystals.isKProjective_fibreComplex`.
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

namespace ModuleCat

variable {R S A : Type u} [CommRing R] [Ring S] [CommRing A] (j : R →+* S) (f : R →+* A)

/-- Coextension of scalars to a ring projective over the first one is exact. -/
theorem preservesFiniteColimits_coextendScalars
    [Module.Projective R ((restrictScalars j).obj (of S S))] :
    PreservesFiniteColimits (coextendScalars.{u, u, u} j) := by
  have : (coextendScalars.{u, u, u} j).IsRightAdjoint :=
    (restrictCoextendScalarsAdj.{u, u, u} j).isRightAdjoint
  have : (coextendScalars.{u, u, u} j).Additive := ⟨fun {X Y φ ψ} =>
    hom_ext (LinearMap.ext fun h => CoextendScalars.ext (LinearMap.ext fun _ => rfl))⟩
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun T hT => ?_
  have hleft : PreservesFiniteLimits (coextendScalars.{u, u, u} j) ↔
      ∀ T : ShortComplex (ModuleCat.{u} R), T.ShortExact →
        (T.map (coextendScalars.{u, u, u} j)).Exact ∧
          Mono ((coextendScalars.{u, u, u} j).map T.f) :=
    (Functor.preservesFiniteLimits_tfae _).out 3 0
  refine ⟨(hleft.1 inferInstance T hT).1, ?_⟩
  rw [epi_iff_surjective]
  intro h
  obtain ⟨h', e⟩ := Module.projective_lifting_property T.g.hom
    (CoextendScalars.equiv _ _ h) ((epi_iff_surjective _).1 hT.epi_g)
  exact ⟨(CoextendScalars.equiv _ _).symm h', CoextendScalars.ext e⟩

/-- Restriction from a projective ring preserves K-projective complexes. -/
theorem isKProjective_restrictScalars [Module.Projective R ((restrictScalars j).obj (of S S))]
    (K : CochainComplex (ModuleCat.{u} S) ℤ) [K.IsKProjective] :
    CochainComplex.IsKProjective
      (((restrictScalars.{u} j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  have := preservesFiniteColimits_coextendScalars j
  have : (coextendScalars.{u, u, u} j).IsRightAdjoint :=
    (restrictCoextendScalarsAdj.{u, u, u} j).isRightAdjoint
  have : (coextendScalars.{u, u, u} j).Additive := Functor.additive_of_preserves_binary_products _
  exact (restrictCoextendScalarsAdj.{u, u, u} j).isKProjective_map K

/-- Restriction from a projective ring followed by extension preserves K-projective complexes. -/
theorem isKProjective_restrict_extend [Module.Projective R ((restrictScalars j).obj (of S S))]
    (K : CochainComplex (ModuleCat.{u} S) ℤ) [K.IsKProjective] :
    CochainComplex.IsKProjective
      (((restrictScalars.{u} j ⋙ extendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) := by
  have := preservesFiniteColimits_coextendScalars j
  have : (coextendScalars.{u, u, u} j).IsRightAdjoint :=
    (restrictCoextendScalarsAdj.{u, u, u} j).isRightAdjoint
  have : (coextendScalars.{u, u, u} j).Additive := Functor.additive_of_preserves_binary_products _
  have : PreservesFiniteLimits (restrictScalars.{u} f) := inferInstance
  have : PreservesFiniteColimits (restrictScalars.{u} f) := inferInstance
  have : (restrictScalars.{u} j ⋙ extendScalars.{u, u, u} f).Additive :=
    ⟨fun {X Y φ ψ} => ExtendScalars.hom_ext fun m => (TensorProduct.mk R
      ((restrictScalars f).obj (of A A)) ((restrictScalars j).obj Y) (1 : A)).map_add _ _⟩
  have : PreservesFiniteColimits (restrictScalars.{u} f ⋙ coextendScalars.{u, u, u} j) :=
    comp_preservesFiniteColimits _ _
  exact ((restrictCoextendScalarsAdj.{u, u, u} j).comp
    (extendRestrictScalarsAdj.{u, u, u} f)).isKProjective_map K

end ModuleCat

namespace DerivedGeometry.SmoothCrystals

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The inclusion of functions in the operators. -/
abbrev functionsHom : R →+* differentialOperators k R :=
  (mulOperator (k := k) (A := R)).toRingHom

/-- The operators of finite order and the differential operators are the same module over
functions. -/
def operatorsEquiv : operators k R R ≃ₗ[R]
    (ModuleCat.restrictScalars (functionsHom k R)).obj
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) where
  toFun P := toDifferentialOperator k R P
  invFun P := ⟨P.1, (mem_operators k R R).2 P.2⟩
  map_add' _ _ := rfl
  map_smul' a P := toDifferentialOperator_smul a P
  left_inv _ := rfl
  right_inv _ := rfl

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

variable {k R}

attribute [local instance] functionsModule

variable (z : ClassicalPoint k R)

/-- The fibre complex is the extension of scalars of the restriction to functions. -/
def fibreComplexIso (K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    ((ModuleCat.restrictScalars.{u} (functionsHom k R) ⋙
      ModuleCat.extendScalars.{u, u, u} z.pt.toRingHom).mapHomologicalComplex _).obj K ≅
      fibreComplex z K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    fun i j _ => (Category.id_comp _).trans (Eq.trans (ModuleCat.hom_ext (LinearMap.ext fun x => by
      induction x using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add x y hx hy =>
        exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
      | tmul a m => rfl)) (Category.comp_id _).symm)

/-- The fibres of a K-projective complex are K-projective. -/
theorem isKProjective_fibreComplex
    (K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) [K.IsKProjective] :
    (fibreComplex z K).IsKProjective := by
  have : Module.Projective R ((ModuleCat.restrictScalars (functionsHom k R)).obj
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R))) :=
    Module.Projective.of_equiv (operatorsEquiv k R)
  have := ModuleCat.isKProjective_restrict_extend (R := R) (S := differentialOperators k R)
    (functionsHom k R) z.pt.toRingHom K
  exact CochainComplex.isKProjective_of_iso (fibreComplexIso z K)

end DerivedGeometry.SmoothCrystals
