/-
Endomorphisms of a vector space act on the complex with it in degree zero.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Complexes in one degree

The endomorphisms of a vector space act on the complex that has it in degree zero, and this action
is the given one on the cohomology in degree zero.

## Main definitions

* `ComplementaryLemmas.singleComplex`, `ComplementaryLemmas.singleEnd`: the complex and the action.
* `ComplementaryLemmas.singleHomologyEquiv`: the cohomology in degree zero.
-/

noncomputable section

open CategoryTheory HomologicalComplex

namespace ComplementaryLemmas

universe u w

variable {k : Type u} [Field k] (V : Type w) [AddCommGroup V] [Module k V]

variable (k) in
/-- The complex with the vector space `V` in degree zero. -/
abbrev singleComplex : CochainComplex (ModuleCat.{w} k) ℤ :=
  (single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).obj (ModuleCat.of k V)

/-- The endomorphisms of `V` act on the complex with `V` in degree zero. -/
def singleEnd : Module.End k V →ₐ[k] End (singleComplex k V) :=
  AlgHom.ofLinearMap
    { toFun f := (single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map (ModuleCat.ofHom f)
      map_add' f f' := (single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map_add
      map_smul' c f := by
        refine from_single_hom_ext ?_
        change ((single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map (c • ModuleCat.ofHom f)).f 0 =
          c • ((single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map (ModuleCat.ofHom f)).f 0
        rw [single_map_f_self, single_map_f_self, Linear.smul_comp, Linear.comp_smul] }
    ((single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map_id _)
    fun f f' => (single (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).map_comp (ModuleCat.ofHom f')
      (ModuleCat.ofHom f)

variable (k) in
/-- The term of degree zero. -/
def singleEquiv : (singleComplex k V).X 0 ≃ₗ[k] V :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of k V)).toLinearEquiv

variable {V} in
/-- The action in degree zero is the given one. -/
theorem singleEquiv_singleEnd (f : Module.End k V) (v : (singleComplex k V).X 0) :
    singleEquiv k V (((singleEnd V f : singleComplex k V ⟶ _).f 0).hom v) =
      f (singleEquiv k V v) := by
  have h := congrArg (fun g => g.hom v) (single_map_f_self (c := ComplexShape.up ℤ) 0
    (ModuleCat.ofHom f))
  refine (congrArg (singleEquiv k V) h).trans ?_
  exact (singleEquiv k V).apply_symm_apply _

/-- The terms in the other degrees are zero. -/
theorem subsingleton_singleComplex {n : ℤ} (hn : n ≠ 0) : Subsingleton ((singleComplex k V).X n) :=
  ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ _ _ _ hn)

variable {V} in
/-- A matrix coefficient of the complex is one of the vector space. -/
theorem exists_coefficient {n : ℤ} (l : Module.Dual k ((singleComplex k V).X n))
    (v : (singleComplex k V).X n) : ∃ (l' : Module.Dual k V) (v' : V), ∀ f : Module.End k V,
      l (((singleEnd V f : singleComplex k V ⟶ _).f n).hom v) = l' (f v') := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨l ∘ₗ (singleEquiv k V).symm, singleEquiv k V v, fun f => ?_⟩
    rw [← singleEquiv_singleEnd, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  · have := subsingleton_singleComplex (k := k) V hn
    exact ⟨0, 0, fun f => by rw [Subsingleton.elim (((singleEnd V f : singleComplex k V ⟶ _).f
      n).hom v) 0, map_zero, map_zero, map_zero]⟩

variable {V} in
/-- A vector of the complex lies in a finite-dimensional subspace that is invariant if one of the
vector space is. -/
theorem exists_invariant {n : ℤ} (v : (singleComplex k V).X n) : ∃ v' : V, ∀ W : Submodule k V,
    v' ∈ W → FiniteDimensional k W → ∃ U : Submodule k ((singleComplex k V).X n), v ∈ U ∧
      FiniteDimensional k U ∧ ∀ f : Module.End k V, W ≤ W.comap f →
        U ≤ U.comap ((singleEnd V f : singleComplex k V ⟶ _).f n).hom := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨singleEquiv k V v, fun W hv hW => ⟨W.comap (singleEquiv k V).toLinearMap, hv,
      Module.Finite.equiv ((singleEquiv k V).ofSubmodule' W).symm, fun f hf w hw => ?_⟩⟩
    change singleEquiv k V _ ∈ W
    rw [singleEquiv_singleEnd]
    exact hf hw
  · have := subsingleton_singleComplex (k := k) V hn
    exact ⟨0, fun W _ _ => ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ => le_top⟩⟩

variable (k) in
/-- The cohomology in degree zero is the vector space. -/
def singleHomologyEquiv : (singleComplex k V).homology 0 ≃ₗ[k] V :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of k V)).toLinearEquiv

variable {V} in
/-- The action on the cohomology in degree zero is the given one. -/
theorem singleHomologyEquiv_homologyMap (f : Module.End k V) (v : (singleComplex k V).homology 0) :
    singleHomologyEquiv k V ((homologyMap (singleEnd V f : singleComplex k V ⟶ _) 0).hom v) =
      f (singleHomologyEquiv k V v) :=
  congrArg (fun g => g.hom v) (singleObjHomologySelfIso_hom_naturality (ComplexShape.up ℤ) 0
    (ModuleCat.ofHom f))

end ComplementaryLemmas
