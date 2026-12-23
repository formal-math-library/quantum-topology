/-
Tests for the operator-state correspondence of a two-dimensional theory.
-/
import Canon.Bordism.TwoDim.OperatorState
import Canon.Bordism.TwoDim.FusionProduct
import Canon.Bordism.TwoDim.CircleAlgebra.Sanity
import Canon.Lemmas.Bordism.CircleLaws
import Canon.Lemmas.Bordism.CirclePairing

/-!
# Tests for the operator-state correspondence

* The operator of a state `φ` sends `φ'` to the image of `φ ⊗ φ'` under the pair of pants; as a
  bilinear map the correspondence is the fusion product `BordismB.TQFT.fusionProduct`.
* The operator of the image of the disc, the vacuum, is the identity, and every state is
  recovered from its operator by applying it to the vacuum; so the correspondence is injective.
* The operator of `φ̂ (φ')` is the composite of the operators of `φ` and `φ'`, and any two
  operators commute.
* Correlation functions on the sphere with one, two and three punctures are read through the
  operators: they are the image under the reversed disc of the operators applied one after
  the other to the vacuum, in any order.
* Examples: in the theory of the algebra of functions on a finite set the operators of the
  indicator functions are the coordinate projections; in the theory of the dual numbers the
  operator of the generator is nilpotent; in gauge theory with a finite group the operator of
  a class function is convolution with it.
* The correspondence is not onto the endomorphisms in general, it is not the map of the
  surface of genus one with the same boundary, and not the map of a disc together with a
  cylinder.
-/

namespace BordismB.OperatorStateSanity

open scoped TensorProduct

open CategoryTheory MonoidalCategory TQFT

universe u

section Laws

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The operator of a state `φ` sends `φ'` to the image of `φ ⊗ φ'` under the product that the
theory induces on its value on the circle. -/
theorem operatorStateCorrespondence_apply (φ φ' : Z.obj circle) :
    Z.operatorStateCorrespondence φ φ' = Z.circleMul (φ ⊗ₜ[k] φ') :=
  rfl

/-- The operator of a state `φ` sends `φ'` to the image under the pair of pants of the element
of the value on two circles that corresponds to `φ ⊗ φ'`. -/
theorem operatorStateCorrespondence_eq_map_pants (φ φ' : Z.obj circle) :
    Z.operatorStateCorrespondence φ φ' =
      (Z.map (Hom.mk pants)).hom ((Functor.LaxMonoidal.μ Z.toFunctor circle circle).hom
        (φ ⊗ₜ[k] φ')) :=
  rfl

/-- Read as a bilinear map, the operator-state correspondence is the fusion product on the
space of states: the operator of `φ` is multiplication by `φ`. -/
theorem operatorStateCorrespondence_eq_fusionProduct (φ φ' : Z.obj circle) :
    Z.operatorStateCorrespondence φ φ' = Z.fusionProduct φ φ' :=
  rfl

/-- The operator of the vacuum, the image of the disc, is the identity. -/
theorem operatorStateCorrespondence_circleUnit :
    Z.operatorStateCorrespondence (Z.circleUnit 1) = LinearMap.id :=
  LinearMap.ext fun φ' =>
    (LinearMap.congr_fun Z.circleMul_comp_rTensor_circleUnit ((1 : k) ⊗ₜ[k] φ')).trans
      (one_smul k φ')

/-- A state is recovered from its operator: applied to the vacuum, the operator of `φ` gives
`φ`. -/
theorem operatorStateCorrespondence_apply_circleUnit (φ : Z.obj circle) :
    Z.operatorStateCorrespondence φ (Z.circleUnit 1) = φ :=
  (LinearMap.congr_fun Z.circleMul_comp_lTensor_circleUnit (φ ⊗ₜ[k] (1 : k))).trans
    (one_smul k φ)

/-- The operator-state correspondence is injective: distinct states have distinct operators. -/
theorem injective_operatorStateCorrespondence :
    Function.Injective Z.operatorStateCorrespondence := fun φ ψ h => by
  rw [← operatorStateCorrespondence_apply_circleUnit Z φ, h,
    operatorStateCorrespondence_apply_circleUnit]

/-- The operator of the state `φ̂ (φ')` is the composite of the operators of `φ` and `φ'`. -/
theorem operatorStateCorrespondence_operatorStateCorrespondence (φ φ' : Z.obj circle) :
    Z.operatorStateCorrespondence (Z.operatorStateCorrespondence φ φ') =
      Z.operatorStateCorrespondence φ ∘ₗ Z.operatorStateCorrespondence φ' :=
  LinearMap.ext fun ψ => LinearMap.congr_fun Z.circleMul_assoc ((φ ⊗ₜ[k] φ') ⊗ₜ[k] ψ)

/-- The operator of `φ` applied to `φ'` is the operator of `φ'` applied to `φ`. -/
theorem operatorStateCorrespondence_comm (φ φ' : Z.obj circle) :
    Z.operatorStateCorrespondence φ φ' = Z.operatorStateCorrespondence φ' φ := by
  have h := LinearMap.congr_fun Z.circleMul_comp_comm (φ' ⊗ₜ[k] φ)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h
  exact h

/-- The operators of any two states commute. -/
theorem commute_operatorStateCorrespondence (φ φ' : Z.obj circle) :
    Commute (Z.operatorStateCorrespondence φ) (Z.operatorStateCorrespondence φ') := by
  change Z.operatorStateCorrespondence φ ∘ₗ Z.operatorStateCorrespondence φ' =
    Z.operatorStateCorrespondence φ' ∘ₗ Z.operatorStateCorrespondence φ
  rw [← operatorStateCorrespondence_operatorStateCorrespondence,
    ← operatorStateCorrespondence_operatorStateCorrespondence,
    operatorStateCorrespondence_comm Z φ φ']

/-- The correlation function of one state on the sphere: the sphere with one puncture is the
reversed disc, and its value at `φ` is the image under the reversed disc of the operator of
`φ` applied to the vacuum. -/
theorem hom_map_mk_cap_apply (φ : Z.obj circle) :
    (Z.map (Hom.mk cap) ≫ Functor.OplaxMonoidal.η Z.toFunctor).hom φ =
      Z.circleCounit (Z.operatorStateCorrespondence φ (Z.circleUnit 1)) := by
  rw [operatorStateCorrespondence_apply_circleUnit]
  rfl

/-- The correlation function of two states on the sphere: the sphere with two punctures is the
pair of pants closed by a reversed disc, and its value at `φ₁ ⊗ φ₂` is the image under the
reversed disc of the operators of `φ₁` and `φ₂` applied one after the other to the vacuum. -/
theorem hom_map_mk_pants_comp_mk_cap_apply (φ₁ φ₂ : Z.obj circle) :
    (Functor.LaxMonoidal.μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants ≫ Hom.mk cap) ≫
        Functor.OplaxMonoidal.η Z.toFunctor).hom (φ₁ ⊗ₜ[k] φ₂) =
      Z.circleCounit (Z.operatorStateCorrespondence φ₁
        (Z.operatorStateCorrespondence φ₂ (Z.circleUnit 1))) := by
  rw [operatorStateCorrespondence_apply_circleUnit, Z.hom_map_mk_pants_comp_mk_cap]
  rfl

/-- The correlation function of three states on the sphere: the sphere with three punctures is
a pair of pants on the first two punctures followed by a pair of pants and a reversed disc,
and its value at `(φ₁ ⊗ φ₂) ⊗ φ₃` is the image under the reversed disc of the operators of
`φ₁`, `φ₂` and `φ₃` applied one after the other to the vacuum. -/
theorem hom_map_mk_pants_whiskerRight_comp_mk_pants_comp_mk_cap_apply
    (φ₁ φ₂ φ₃ : Z.obj circle) :
    (Functor.LaxMonoidal.μ Z.toFunctor (circle ⊗ circle) circle ≫
        Z.map (Hom.mk pants ▷ circle ≫ Hom.mk pants ≫ Hom.mk cap) ≫
          Functor.OplaxMonoidal.η Z.toFunctor).hom
        ((Functor.LaxMonoidal.μ Z.toFunctor circle circle).hom (φ₁ ⊗ₜ[k] φ₂) ⊗ₜ[k] φ₃) =
      Z.circleCounit (Z.operatorStateCorrespondence φ₁ (Z.operatorStateCorrespondence φ₂
        (Z.operatorStateCorrespondence φ₃ (Z.circleUnit 1)))) := by
  rw [operatorStateCorrespondence_apply_circleUnit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc]
  exact congrArg Z.circleCounit
    (LinearMap.congr_fun Z.circleMul_assoc ((φ₁ ⊗ₜ[k] φ₂) ⊗ₜ[k] φ₃))

/-- The correlation functions on the sphere do not depend on the order in which the operators
are applied to the vacuum. -/
theorem circleCounit_operatorStateCorrespondence_swap (φ₁ φ₂ φ₃ : Z.obj circle) :
    Z.circleCounit (Z.operatorStateCorrespondence φ₁ (Z.operatorStateCorrespondence φ₂
        (Z.operatorStateCorrespondence φ₃ (Z.circleUnit 1)))) =
      Z.circleCounit (Z.operatorStateCorrespondence φ₂ (Z.operatorStateCorrespondence φ₃
        (Z.operatorStateCorrespondence φ₁ (Z.circleUnit 1)))) := by
  rw [operatorStateCorrespondence_apply_circleUnit, operatorStateCorrespondence_apply_circleUnit,
    operatorStateCorrespondence_comm Z φ₃ φ₁]
  exact congrArg Z.circleCounit
    (LinearMap.congr_fun (commute_operatorStateCorrespondence Z φ₁ φ₂).eq φ₃)

end Laws

/-! ### Examples -/

/-- A semisimple example.  Over every commutative ring `k`, for every family `θ` of units
indexed by a finite set `ι`, there is a two-dimensional theory with a basis `e` of its space of
states, the indicator functions in the algebra of functions on `ι`, such that the operator of
`e i` is the projection `x ↦ x_i e_i` onto the line of `e i` along the other basis vectors;
these projections add up to the identity, and the two-point function of `e i` and `e j` on
the sphere is `θ i` for `i = j` and zero otherwise. -/
theorem exists_operatorStateCorrespondence_eq_proj (k : Type u) [CommRing k] {ι : Type}
    [Fintype ι] [DecidableEq ι] (θ : ι → kˣ) :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (e : Module.Basis ι k (Z.obj circle)),
      (∀ i x, Z.operatorStateCorrespondence (e i) x = e.repr x i • e i) ∧
      ∑ i, Z.operatorStateCorrespondence (e i) = LinearMap.id ∧
      ∀ i j, Z.circleCounit (Z.operatorStateCorrespondence (e i) (e j)) =
        if i = j then (θ i : k) else 0 := by
  obtain ⟨Z, e, hmul, hunit, hcounit, -⟩ := TQFT.exists_basis_weighted k θ
  refine ⟨Z, e, fun i x => ?_, ?_, fun i j => ?_⟩
  · have h : Z.operatorStateCorrespondence (e i) = (e.coord i).smulRight (e i) := by
      refine e.ext fun j => ?_
      rw [operatorStateCorrespondence_apply, hmul, LinearMap.smulRight_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij.symm, one_smul]
      · rw [if_neg hij, if_neg (Ne.symm hij), zero_smul]
    rw [h, LinearMap.smulRight_apply, Module.Basis.coord_apply]
  · rw [← map_sum, ← hunit, operatorStateCorrespondence_circleUnit]
  · rw [operatorStateCorrespondence_apply, hmul]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, hcounit]
    · rw [if_neg hij, if_neg hij, map_zero]

/-- A theory that is not semisimple.  Over every nontrivial commutative ring `k` there is a
two-dimensional theory whose space of states is the algebra `k[X]/(X²)` of dual numbers, the
operator of a state being multiplication by it: the operator of the generator `X` is not zero
and its square is zero. -/
theorem exists_operatorStateCorrespondence_nilpotent (k : Type u) [CommRing k] [Nontrivial k] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k)) (e : Z.obj circle ≃ₗ[k] DualNumber k),
      (∀ φ φ', e (Z.operatorStateCorrespondence φ φ') = e φ * e φ') ∧
      Z.operatorStateCorrespondence (e.symm DualNumber.eps) ≠ 0 ∧
      Z.operatorStateCorrespondence (e.symm DualNumber.eps) ∘ₗ
        Z.operatorStateCorrespondence (e.symm DualNumber.eps) = 0 := by
  obtain ⟨Z, e, h₁, -⟩ := CircleAlgebraSanity.exists_tqft_dualNumber k
  refine ⟨Z, e, h₁, fun h => ?_, ?_⟩
  · have h1 := congrArg (fun f : Module.End k (Z.obj circle) => (e (f (e.symm 1))).snd) h
    simp only [operatorStateCorrespondence_apply, h₁, LinearEquiv.apply_symm_apply, mul_one,
      DualNumber.snd_eps, LinearMap.zero_apply, map_zero, TrivSqZeroExt.snd_zero] at h1
    exact one_ne_zero h1
  · rw [← operatorStateCorrespondence_operatorStateCorrespondence]
    have h0 : Z.operatorStateCorrespondence (e.symm DualNumber.eps) (e.symm DualNumber.eps) =
        0 := by
      apply e.injective
      rw [operatorStateCorrespondence_apply, h₁, LinearEquiv.apply_symm_apply, map_zero,
        DualNumber.eps_mul_eps]
    rw [h0, map_zero]

/-- Gauge theory with a finite group.  Over every commutative ring `k` and for every finite
group `G` whose order is invertible in `k` there is a two-dimensional theory whose space of
states is the space of class functions on `G`, the centre of the group algebra `k[G]`, in
which the operator of a class function is convolution with it, the product of `k[G]`; the
state whose operator is the identity is the delta function at the identity of `G`. -/
theorem exists_operatorStateCorrespondence_eq_convolution (k : Type u) [CommRing k]
    (G : Type u) [Group G] [Fintype G] [Invertible (Fintype.card G : k)] :
    ∃ (Z : TQFT 1 (ModuleCat.{u} k))
      (e : Z.obj circle ≃ₗ[k] Subalgebra.center k (MonoidAlgebra k G)),
      (∀ φ φ', (e (Z.operatorStateCorrespondence φ φ') : MonoidAlgebra k G) = e φ * e φ') ∧
      ∀ φ, Z.operatorStateCorrespondence φ = LinearMap.id ↔
        (e φ : MonoidAlgebra k G) = MonoidAlgebra.single 1 1 := by
  obtain ⟨Z, e, -, -, h₃, h₄, -⟩ := CircleAlgebraSanity.exists_tqft_groupAlgebra_center k G
  refine ⟨Z, e, h₃, fun φ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← operatorStateCorrespondence_apply_circleUnit Z φ, h, LinearMap.id_apply, h₄]
  · have hφ : φ = Z.circleUnit 1 := e.injective (Subtype.ext (h.trans h₄.symm))
    rw [hφ, operatorStateCorrespondence_circleUnit]

/-! ### What the operator-state correspondence is not -/

/-- The operator-state correspondence is not onto the endomorphisms of the space of states in
general: over every nontrivial commutative ring `k`, in the theory of the algebra of functions
on a set with two elements, the endomorphism that sends `x` to `x_0 e_1` is the operator of no
state, since the operators of states are diagonal in the basis of the indicator functions. -/
theorem exists_not_surjective_operatorStateCorrespondence (k : Type u) [CommRing k]
    [Nontrivial k] :
    ∃ Z : TQFT 1 (ModuleCat.{u} k), ¬ Function.Surjective Z.operatorStateCorrespondence := by
  obtain ⟨Z, e, h, -⟩ := exists_operatorStateCorrespondence_eq_proj k (fun _ : Fin 2 => (1 : kˣ))
  refine ⟨Z, fun hs => ?_⟩
  obtain ⟨φ, hφ⟩ := hs ((e.coord 0).smulRight (e 1))
  have h1 := LinearMap.congr_fun hφ (e 0)
  rw [operatorStateCorrespondence_comm, h, LinearMap.smulRight_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at h1
  have h2 := congrArg (fun x => e.repr x 1) h1
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul] at h2
  rw [Finsupp.single_eq_of_ne (by decide), mul_zero] at h2
  exact zero_ne_one h2

/-- The operator of a state is not defined by the surface of genus one with two incoming
circles and one outgoing circle, a pair of pants with a handle: in a theory of the dual
numbers over the integers the operator of the vacuum fixes the vacuum, while the surface with
a handle sends the pair to twice the generator. -/
theorem exists_operatorStateCorrespondence_ne_circleMul_circleComul :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℤ)) (φ φ' : Z.obj circle),
      Z.operatorStateCorrespondence φ φ' ≠
        Z.circleMul (Z.circleComul (Z.operatorStateCorrespondence φ φ')) := by
  obtain ⟨Z, e, h₁, h₂, -, -, -, h₆⟩ := CircleAlgebraSanity.exists_tqft_dualNumber ℤ
  have hv : Z.circleUnit 1 = e.symm 1 := e.injective (h₂.trans (e.apply_symm_apply 1).symm)
  refine ⟨Z, Z.circleUnit 1, Z.circleUnit 1, fun h => ?_⟩
  rw [operatorStateCorrespondence_apply_circleUnit, hv] at h
  have h2 := congrArg (fun a => TrivSqZeroExt.fst (e a)) h
  simp only [LinearEquiv.apply_symm_apply, h₆] at h2
  simp at h2

/-- The operator of a state is not its one-point function on the sphere times the identity,
the map of a reversed disc together with a cylinder: in a theory of the dual numbers over the
integers the operator of the vacuum fixes the vacuum, while the one-point function of the
vacuum is zero. -/
theorem exists_operatorStateCorrespondence_ne_circleCounit_smul :
    ∃ (Z : TQFT 1 (ModuleCat.{0} ℤ)) (φ φ' : Z.obj circle),
      Z.operatorStateCorrespondence φ φ' ≠ Z.circleCounit φ • φ' := by
  obtain ⟨Z, e, h₁, h₂, h₃, -⟩ := CircleAlgebraSanity.exists_tqft_dualNumber ℤ
  refine ⟨Z, Z.circleUnit 1, Z.circleUnit 1, fun h => ?_⟩
  rw [operatorStateCorrespondence_apply_circleUnit, h₃, h₂] at h
  have h2 := congrArg (fun a => TrivSqZeroExt.fst (e a)) h
  simp [h₂] at h2

end BordismB.OperatorStateSanity
