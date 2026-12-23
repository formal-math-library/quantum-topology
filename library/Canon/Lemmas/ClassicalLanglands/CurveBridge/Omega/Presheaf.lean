/-
The presheaf of differentials of a scheme over a field, in the differentials of the function field.
-/
import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.CurveBridge.SheafifyFrame
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.Module

/-!
# Differentials on opens and at the generic point

For an integral scheme over a field the differentials of the functions on a non-empty open map to
the differentials of the function field, compatibly with restriction.  A basis of the differentials
of an affine open restricts to a basis on each basic open inside it, and gives one of those of the
function field.

## Main definitions

* `CurveBridge.differentials`, `CurveBridge.differential`, `CurveBridge.genericDifferential`.

## Main results

* `CurveBridge.genericDifferential_map`, `CurveBridge.exists_nhds_bijective_combination`,
  `CurveBridge.exists_basis_genericDifferential`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (Presheaves)

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The presheaf of differentials over the constants. -/
abbrev differentials : Presheaves X :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials' f.constToPresheaf

/-- The differential of a function on an open. -/
def differential {U : X.Opens} (a : Γ(X, U)) : (differentials f).obj (op U) :=
  CommRingCat.KaehlerDifferential.d a

/-- Restriction commutes with the differential. -/
theorem map_differential {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) :
    ((differentials f).map (homOfLE h).op (differential f a) : (differentials f).obj (op V)) =
      differential f (X.presheaf.map (homOfLE h).op a) :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d _ _ a

/-- The differentials of functions generate the sections of the presheaf. -/
theorem differentials_induction {U : X.Opens} {P : (differentials f).obj (op U) → Prop}
    (hd : ∀ a, P (differential f a)) (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (a : Γ(X, U)) p, P p → P (a • p)) (p : (differentials f).obj (op U)) : P p := by
  let _ := (constants f U).toAlgebra
  have hp : p ∈ Submodule.span Γ(X, U) (Set.range (KaehlerDifferential.D k Γ(X, U))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, rfl⟩ := hq
    exact hd a
  | zero => exact h0
  | add q r _ _ hq hr => exact hadd q r hq hr
  | smul a q _ hq => exact hsmul a q hq

variable [AlgebraicGeometry.IsIntegral X]

/-- A differential on an open, at the generic point. -/
def genericDifferential (U : X.Opens) [Nonempty U] :
    letI := functionFieldAlgebra f
    (differentials f).obj (op U) →+ Ω[X.functionField⁄k] :=
  letI := functionFieldAlgebra f
  letI := (constants f U).toAlgebra
  haveI : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f U c).symm
  (KaehlerDifferential.map k k Γ(X, U) X.functionField).toAddMonoidHom

/-- The differential of a function, at the generic point. -/
@[simp]
theorem genericDifferential_differential (U : X.Opens) [Nonempty U] (a : Γ(X, U)) :
    letI := functionFieldAlgebra f
    genericDifferential f U (differential f a) =
      KaehlerDifferential.D k X.functionField (X.germToFunctionField U a) :=
  letI := functionFieldAlgebra f
  letI := (constants f U).toAlgebra
  haveI : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f U c).symm
  KaehlerDifferential.map_D k k Γ(X, U) X.functionField a

/-- The passage to the generic point is semilinear. -/
theorem genericDifferential_smul (U : X.Opens) [Nonempty U] (a : Γ(X, U))
    (p : (differentials f).obj (op U)) :
    letI := functionFieldAlgebra f
    genericDifferential f U (a • p) =
      X.germToFunctionField U a • genericDifferential f U p := by
  let _ := functionFieldAlgebra f
  let _ := (constants f U).toAlgebra
  have : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f U c).symm
  exact ((KaehlerDifferential.map k k Γ(X, U) X.functionField).map_smul a p).trans
    (algebraMap_smul X.functionField a _).symm

/-- The passage to the generic point commutes with restriction. -/
theorem genericDifferential_map {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (p : (differentials f).obj (op U)) :
    genericDifferential f V ((differentials f).map (homOfLE h).op p) =
      genericDifferential f U p := by
  induction p using differentials_induction with
  | hd a =>
    rw [map_differential, genericDifferential_differential, genericDifferential_differential]
    exact congrArg _ (X.presheaf.germ_res_apply (homOfLE h) _ _ a)
  | h0 =>
    exact (congrArg _ (map_zero ((differentials f).map (homOfLE h).op).hom)).trans
      ((map_zero _).trans (map_zero _).symm)
  | hadd p q hp hq =>
    exact (congrArg _ (map_add ((differentials f).map (homOfLE h).op).hom p q)).trans
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) hp hq).trans (map_add _ _ _).symm))
  | hsmul a p hp =>
    refine (congrArg _ ((differentials f).map_smul (homOfLE h).op a p)).trans ?_
    refine (genericDifferential_smul f V _ _).trans (Eq.trans ?_ (genericDifferential_smul f U a p).symm)
    exact congrArg₂ (· • ·) (X.presheaf.germ_res_apply (homOfLE h) _ _ a) hp

omit [AlgebraicGeometry.IsIntegral X] in
/-- **A basis on an affine open restricts to a basis on affine opens near every point.** -/
theorem exists_affine_nhds_bijective_combination {U : X.Opens} (hU : IsAffineOpen U)
    {ι : Type*} [Fintype ι]
    (b : letI := (constants f U).toAlgebra; Module.Basis ι Γ(X, U) Ω[Γ(X, U)⁄k])
    {V : X.Opens} (h : V ≤ U) {x : X} (hx : x ∈ V) :
    ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ IsAffineOpen W ∧ Function.Bijective
      (combination (differentials f) (fun i ↦ (b i : (differentials f).obj (op U)))
        (hW.trans h)) := by
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (h hx)
  refine ⟨X.basicOpen g, hg, hxg, hU.basicOpen g, ?_⟩
  have hgU : X.basicOpen g ≤ U := X.basicOpen_le g
  let _ := (constants f U).toAlgebra
  let _ := (constants f (X.basicOpen g)).toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    .of_algebraMap_eq fun c ↦ (map_constants f hgU c).symm
  have := hU.isLocalization_basicOpen g
  let B := b.ofIsLocalizedModule Γ(X, X.basicOpen g) (Submonoid.powers g)
    (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen g))
  have hmap : ∀ p : (differentials f).obj (op U),
      ((differentials f).map (homOfLE hgU).op p : (differentials f).obj (op (X.basicOpen g))) =
        KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen g) p := by
    intro p
    induction p using differentials_induction with
    | hd a =>
      exact (map_differential f hgU a).trans
        (KaehlerDifferential.map_D k k Γ(X, U) Γ(X, X.basicOpen g) a).symm
    | h0 => exact (map_zero ((differentials f).map (homOfLE hgU).op).hom).trans (map_zero _).symm
    | hadd p q hp hq =>
      exact (map_add ((differentials f).map (homOfLE hgU).op).hom p q).trans
        ((congrArg₂ (· + ·) hp hq).trans (map_add _ p q).symm)
    | hsmul a p hp =>
      refine ((differentials f).map_smul (homOfLE hgU).op a p).trans ?_
      refine (congrArg (_ • ·) hp).trans ?_
      exact (algebraMap_smul Γ(X, X.basicOpen g) a
        (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen g) p)).trans
        ((KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen g)).map_smul a p).symm
  have hcomb : ∀ a, combination (differentials f)
      (fun i ↦ (b i : (differentials f).obj (op U))) hgU a = B.equivFun.symm a := fun a ↦ by
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) ?_
    rw [Module.Basis.ofIsLocalizedModule_apply]
    exact hmap (b i)
  exact (funext hcomb) ▸ B.equivFun.symm.bijective

omit [AlgebraicGeometry.IsIntegral X] in
/-- **A basis on an affine open restricts to a basis near every point.** -/
theorem exists_nhds_bijective_combination {U : X.Opens} (hU : IsAffineOpen U)
    {ι : Type*} [Fintype ι]
    (b : letI := (constants f U).toAlgebra; Module.Basis ι Γ(X, U) Ω[Γ(X, U)⁄k])
    {V : X.Opens} (h : V ≤ U) {x : X} (hx : x ∈ V) :
    ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ Function.Bijective
      (combination (differentials f) (fun i ↦ (b i : (differentials f).obj (op U)))
        (hW.trans h)) :=
  let ⟨W, hW, hx, _, hb⟩ := exists_affine_nhds_bijective_combination f hU b h hx
  ⟨W, hW, hx, hb⟩

/-- **A basis on an affine open gives a basis at the generic point.** -/
theorem exists_basis_genericDifferential {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {ι : Type*} [Fintype ι]
    (b : letI := (constants f U).toAlgebra; Module.Basis ι Γ(X, U) Ω[Γ(X, U)⁄k]) :
    letI := functionFieldAlgebra f
    ∃ B : Module.Basis ι X.functionField Ω[X.functionField⁄k],
      ∀ i, B i = genericDifferential f U (b i) := by
  let _ := functionFieldAlgebra f
  let _ := (constants f U).toAlgebra
  have : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq fun c ↦ (germToFunctionField_constants f U c).symm
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  exact ⟨b.ofIsLocalizedModule X.functionField (nonZeroDivisors Γ(X, U))
    (KaehlerDifferential.map k k Γ(X, U) X.functionField),
    fun i ↦ Module.Basis.ofIsLocalizedModule_apply ..⟩

end ClassicalLanglands.CurveBridge
