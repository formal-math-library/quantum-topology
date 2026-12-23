import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.AffineSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.Expansion
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Operators of the functions on an affine open acting on sheaves of D-modules

On an affine open of a smooth scheme the operators of finite order on the functions are the
sections of the sheaf of operators, so they act on the sections of a sheaf of D-modules. On a
smaller affine open they have unique extensions, and expansions along a point restrict.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.sheafOperator`: the section of an operator.
* `DerivedGeometry.SmoothCrystals.sectionOrbit`: the orbit map of a section.
* `DerivedGeometry.SmoothCrystals.exists_isExpansion_restrict`: restriction of expansions.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- The functions on an affine open of a smooth scheme form a smooth algebra. -/
theorem smooth_functions [Smooth X.hom] {U : X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.Smooth k Γ(X.left, U) :=
  RingHom.smooth_algebraMap.1 <| (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hU _)

/-- The inclusion of an affine open in another is formally étale on functions. -/
theorem formallyEtale_restrictSections {U U' : X.left.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) :
    letI := (restrictSections X h).toRingHom.toAlgebra
    Algebra.FormallyEtale Γ(X.left, U) Γ(X.left, U') := by
  let := (restrictSections X h).toRingHom.toAlgebra
  have hh : ((𝟙 X.left : X.left ⟶ X.left).appLE U U' h).hom.Etale :=
    Scheme.Hom.etale_appLE _ hU hU' _
  rw [show ((𝟙 X.left : X.left ⟶ X.left).appLE U U' h) = X.left.presheaf.map (homOfLE h).op by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]; exact Category.id_comp _] at hh
  have : Algebra.Etale Γ(X.left, U) Γ(X.left, U') := hh
  infer_instance

/-- Operators of finite order into an algebra over the functions on a smaller affine open are
determined by their restrictions. -/
theorem eq_of_comp_restrictSections {U U' : X.left.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U) {B : Type u} [CommRing B] [Algebra k B]
    [Algebra Γ(X.left, U') B] [IsScalarTower k Γ(X.left, U') B] {P Q : Γ(X.left, U') →ₗ[k] B}
    (hP : P ∈ operators k Γ(X.left, U') B) (hQ : Q ∈ operators k Γ(X.left, U') B)
    (e : ∀ r, P (restrictSections X h r) = Q (restrictSections X h r)) : P = Q := by
  let := (restrictSections X h).toRingHom.toAlgebra
  let := ((algebraMap Γ(X.left, U') B).comp (restrictSections X h).toRingHom).toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, U') :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
  have : IsScalarTower Γ(X.left, U) Γ(X.left, U') B := IsScalarTower.of_algebraMap_eq fun r => rfl
  have : IsScalarTower k Γ(X.left, U) B := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k Γ(X.left, U') B]
    exact congrArg _ ((restrictSections X h).commutes c).symm
  have := formallyEtale_restrictSections hU hU' h
  exact (restrictOperator_bijOn_operators (k := k) (R := Γ(X.left, U)) (S := Γ(X.left, U'))
    (N := B)).injOn hP hQ (LinearMap.ext e)

section Sheaf

variable {U : X.left.Opens} (hU : IsAffineOpen U)

include hU in
/-- An operator on the functions on an affine open as a section of the sheaf of operators. -/
theorem exists_sheafOperator (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    ∃ Q : differentialOperatorsOn X U, Q.1 ⟨U, le_rfl⟩ = P.1 := by
  obtain ⟨n, hn⟩ := (mem_operators _ _ _).1 P.2
  exact exists_eval_eq_of_isAffineOpen X hU P.1 hn

/-- The section of the sheaf of operators given by an operator. -/
def sheafOperator (P : operators k Γ(X.left, U) Γ(X.left, U)) : differentialOperatorsOn X U :=
  (exists_sheafOperator hU P).choose

@[simp]
theorem sheafOperator_eval (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    (sheafOperator hU P).1 ⟨U, le_rfl⟩ = P.1 :=
  (exists_sheafOperator hU P).choose_spec

/-- The section is characterised by its value at the open. -/
theorem eq_sheafOperator {Q : differentialOperatorsOn X U}
    {P : operators k Γ(X.left, U) Γ(X.left, U)} (h : Q.1 ⟨U, le_rfl⟩ = P.1) :
    Q = sheafOperator hU P :=
  eval_injective_of_isAffineOpen X hU (h.trans (sheafOperator_eval hU P).symm)

include hU in
/-- The value at an affine open of a section of the sheaf of operators has finite order. -/
theorem eval_mem_operators (Q : differentialOperatorsOn X U) :
    Q.1 ⟨U, le_rfl⟩ ∈ operators k Γ(X.left, U) Γ(X.left, U) :=
  (mem_operators _ _ _).2 (exists_isDifferentialOperatorLE_of_isCompact X Q ⟨U, le_rfl⟩
    hU.isCompact)

theorem sheafOperator_add (P Q : operators k Γ(X.left, U) Γ(X.left, U)) :
    sheafOperator hU (P + Q) = sheafOperator hU P + sheafOperator hU Q := by
  refine (eq_sheafOperator hU ?_).symm
  rw [Subalgebra.coe_add, Pi.add_apply, sheafOperator_eval, sheafOperator_eval]
  rfl

theorem sheafOperator_smul (a : Γ(X.left, U)) (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    sheafOperator hU (a • P) = mulOn X U a * sheafOperator hU P := by
  refine (eq_sheafOperator hU ?_).symm
  refine LinearMap.ext fun r => ?_
  rw [Subalgebra.coe_mul, Pi.mul_apply, sheafOperator_eval]
  change restrictSections X le_rfl a * P.1 r = a * P.1 r
  rw [restrictSections_self]

theorem sheafOperator_compose (P Q : operators k Γ(X.left, U) Γ(X.left, U)) :
    sheafOperator hU (composeOperators P Q) = sheafOperator hU P * sheafOperator hU Q := by
  refine (eq_sheafOperator hU ?_).symm
  rw [Subalgebra.coe_mul, Pi.mul_apply, sheafOperator_eval, sheafOperator_eval]
  rfl

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The orbit map of a section: linear over functions. -/
def sectionOrbit (m : Γ((forgetAction X).obj M, U)) :
    operators k Γ(X.left, U) Γ(X.left, U) →ₗ[Γ(X.left, U)] Γ((forgetAction X).obj M, U) where
  toFun P := operatorSMul M (sheafOperator hU P) m
  map_add' P Q := by
    rw [sheafOperator_add]
    exact add_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) (M := DSections M U) _ _ _
  map_smul' a P := by
    rw [sheafOperator_smul]
    exact mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) (β := DSections M U) _ _ _

theorem sectionOrbit_apply (m : Γ((forgetAction X).obj M, U))
    (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    sectionOrbit hU M m P = operatorSMul M (sheafOperator hU P) m :=
  rfl

/-- The orbit of a value of an orbit map. -/
theorem sectionOrbit_sectionOrbit (m : Γ((forgetAction X).obj M, U))
    (P Q : operators k Γ(X.left, U) Γ(X.left, U)) :
    sectionOrbit hU M (sectionOrbit hU M m Q) P = sectionOrbit hU M m (composeOperators P Q) := by
  simp only [sectionOrbit_apply, sheafOperator_compose]
  exact (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) (β := DSections M U) _ _ _).symm

/-- The identity operator fixes every section. -/
theorem sectionOrbit_one (m : Γ((forgetAction X).obj M, U))
    (h : (1 : Module.End k Γ(X.left, U)) ∈ operators k Γ(X.left, U) Γ(X.left, U)) :
    sectionOrbit hU M m ⟨1, h⟩ = m := by
  rw [sectionOrbit_apply, ← eq_sheafOperator hU (Q := 1) (P := ⟨1, h⟩) rfl]
  exact one_smul ((differentialOperatorSheaf X).obj.obj (op U)) (show DSections M U from m)

end Sheaf

variable {U U' : X.left.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U)

/-- The operator on a smaller affine open. -/
def restrictFinite (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    operators k Γ(X.left, U') Γ(X.left, U') :=
  ⟨(restrictOperators X h (sheafOperator hU P)).1 ⟨U', le_rfl⟩, eval_mem_operators hU' _⟩

/-- The restricted operator commutes with restriction of functions. -/
theorem restrictFinite_restrictSections (P : operators k Γ(X.left, U) Γ(X.left, U))
    (r : Γ(X.left, U)) : (restrictFinite hU hU' h P).1 (restrictSections X h r) =
      restrictSections X h (P.1 r) := by
  rw [← sheafOperator_eval hU P]
  exact ((sheafOperator hU P).2.1 ⟨U, le_rfl⟩ ⟨U', h⟩ h r).symm

/-- Orbit maps commute with restriction. -/
theorem restrict_sectionOrbit (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (m : Γ((forgetAction X).obj M, U)) (P : operators k Γ(X.left, U) Γ(X.left, U)) :
    ((forgetAction X).obj M).presheaf.map (homOfLE h).op (sectionOrbit hU M m P) =
      sectionOrbit hU' M (((forgetAction X).obj M).presheaf.map (homOfLE h).op m)
        (restrictFinite hU hU' h P) := by
  rw [sectionOrbit_apply, sectionOrbit_apply,
    ← eq_sheafOperator hU' (Q := restrictOperators X h (sheafOperator hU P)) rfl]
  exact M.val.map_smul (homOfLE h).op _ m

variable [∀ n, Module.Finite Γ(X.left, U) (PrincipalParts k Γ(X.left, U) n)]
  [∀ n, Module.Projective Γ(X.left, U) (PrincipalParts k Γ(X.left, U) n)]

include hU hU' in
/-- A product of maps of finite order has an expansion over the larger open whose restriction
expands it over the smaller one. -/
theorem exists_isExpansion_restrict {ι : Type} [Fintype ι] [DecidableEq ι] {B : Type u} [CommRing B]
    [Algebra k B] (p g : Γ(X.left, U') →ₐ[k] B)
    (hg : letI := p.toRingHom.toAlgebra
      haveI : IsScalarTower k Γ(X.left, U') B :=
        IsScalarTower.of_algebraMap_eq fun c => (p.commutes c).symm
      g.toLinearMap ∈ operators k Γ(X.left, U') B) :
    ∃ (σ : Type) (_ : Fintype σ) (c : σ → B) (P : σ → ι → operators k Γ(X.left, U) Γ(X.left, U)),
      IsExpansion (p.comp (restrictSections X h))
          (fun r => ∏ a, g (restrictSections X h (r a))) c P ∧
        IsExpansion p (fun r => ∏ a, g (r a)) c fun i a => restrictFinite hU hU' h (P i a) := by
  let := p.toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U') B :=
    IsScalarTower.of_algebraMap_eq fun c => (p.commutes c).symm
  let := (p.comp (restrictSections X h)).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) B :=
    IsScalarTower.of_algebraMap_eq fun c => ((p.comp (restrictSections X h)).commutes c).symm
  let := (restrictSections X h).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) Γ(X.left, U') :=
    IsScalarTower.of_algebraMap_eq' (restrictSections X _).comp_algebraMap.symm
  have : IsScalarTower Γ(X.left, U) Γ(X.left, U') B := IsScalarTower.of_algebraMap_eq fun r => rfl
  obtain ⟨σ, _, c, P, hP⟩ := exists_isExpansion_prod (ι := Unit) (p.comp (restrictSections X h))
    (fun _ => g.toLinearMap ∘ₗ (restrictSections X h).toLinearMap)
    fun _ => comp_algebraMap_mem_operators hg
  have hP' : IsExpansion p (fun r : Unit → Γ(X.left, U') => ∏ a, g (r a)) c
      fun i a => restrictFinite hU hU' h (P i a) := by
    have key : g.toLinearMap = ∑ i,
        (Algebra.lsmul k k B (c i)).comp (p.toLinearMap.comp (restrictFinite hU hU' h (P i ())).1) := by
      refine eq_of_comp_restrictSections hU hU' h hg (Submodule.sum_mem _ fun i _ => ?_) fun r => ?_
      · obtain ⟨n, hn⟩ := (mem_operators _ _ _).1 (restrictFinite hU hU' h (P i ())).2
        have h₀ : IsDifferentialOperatorLE Γ(X.left, U') 0
            ((Algebra.lsmul k k B (c i)).comp p.toLinearMap) := fun a x => by
          simp only [LinearMap.comp_apply, Algebra.lsmul_coe, AlgHom.toLinearMap_apply, smul_eq_mul,
            map_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          ring
        exact (mem_operators _ _ _).2 ⟨0 + n, h₀.comp hn⟩
      · have := hP fun _ => r
        simp only [Fintype.univ_unit, Finset.prod_singleton] at this
        rw [LinearMap.sum_apply]
        refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
        simp [restrictFinite_restrictSections]
    intro r
    have h₁ := DFunLike.congr_fun key (r ())
    simpa [Fintype.univ_unit] using h₁
  refine ⟨ι → σ, inferInstance, fun i => ∏ j, c (i j), fun i a => P (i a) (), fun r => ?_,
    fun r => ?_⟩
  · simpa [← Finset.prod_mul_distrib] using
      IsExpansion.blocks (Equiv.sigmaPUnit ι) (fun _ : ι => hP) r
  · simpa [← Finset.prod_mul_distrib] using
      IsExpansion.blocks (Equiv.sigmaPUnit ι) (fun _ : ι => hP') r

end DerivedGeometry.SmoothCrystals
