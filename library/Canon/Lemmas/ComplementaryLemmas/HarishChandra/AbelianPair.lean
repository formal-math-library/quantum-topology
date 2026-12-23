import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Torus
import Canon.RepresentationTheory.Lie.HarishChandraPair

/-!
# Harish-Chandra pairs of commutative groups

A commutative affine group `K` acts trivially on its Lie algebra `𝔨`, so `(𝔨, K)` is a
Harish-Chandra pair with trivial action.

## Main definitions

All names are in `ComplementaryLemmas`.

* `abelianPair`: the pair of a commutative group and its Lie algebra.
* `torusPair`: the pair `(Lie 𝔾_m, 𝔾_m)` over an infinite field.

## Main results

* `ActsByDerivative.apply_eq_zero`: for any pair, the Lie algebra of `K` kills what `K` fixes.
* `isAlgebraic_of_weights`, `apply_of_weight`: on a vector of weight `n` the Lie algebra of `𝔾_m`
  acts by `n`.
-/

noncomputable section

open HopfAlgebra LieAlgebra TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable {k K : Type*} [Field k]

/-- A group that acts trivially has the derivative zero. -/
theorem RegularFunctions.hasDerivative_of_trivial [Group K] (S : RegularFunctions k K) {V : Type*}
    [AddCommGroup V] [Module k V] {ρ : K → Module.End k V}
    {a : PointDerivation k S.Ring → Module.End k V} (hρ : ∀ x v, ρ x v = v) (ha : ∀ ξ v, a ξ v = 0)
    (l : Module.Dual k V) : S.HasDerivative ρ a l := fun v =>
  ⟨algebraMap k S.Ring (l v), fun x => by rw [AlgHom.commutes, hρ]; rfl, fun ξ => by
    rw [ha, map_zero, RegularFunctions.toForm_algebraMap]⟩

/-- If the Lie algebra of `K` acts on `V` by the derivative of the action of `K`, then it kills the
vectors that `K` fixes. -/
theorem ActsByDerivative.apply_eq_zero [Group K] {g : Type*} [LieRing g] [LieAlgebra k g]
    {P : HarishChandraPair k g K} {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : K → Module.End k V} {a : P.lieAlgebra → Module.End k V} (h : ActsByDerivative P ρ a)
    {v : V} (hv : ∀ κ, ρ κ v = v) (ξ : P.lieAlgebra) : a ξ v = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ ζ, P.lieEquiv ζ = ξ := ⟨_, LieEquiv.apply_symm_apply _ ξ⟩
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_
  obtain ⟨f, hf, hf'⟩ := h l v
  have e : f = algebraMap k P.regular.Ring (l v) := RegularFunctions.Ring.ext fun κ => by
    rw [hf, hv, AlgHom.commutes]
    rfl
  rw [← hf' ζ, e, RegularFunctions.toForm_algebraMap]

variable [CommGroup K] (S : RegularFunctions k K)

/-- A commutative group acts trivially on its Lie algebra. -/
theorem RegularFunctions.adjoint_eq_self (x : K) (ξ : PointDerivation k S.Ring) :
    PointDerivation.adjoint (S.eval x) ξ = ξ :=
  PointDerivation.ext fun f => by
    rw [PointDerivation.adjoint_apply, show pointConjugation (S.eval x) f = f from
      RegularFunctions.Ring.ext fun y => by
        rw [RegularFunctions.eval_pointConjugation, mul_comm x, mul_inv_cancel_right]]

variable {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The Harish-Chandra pair of a commutative group `K` and its Lie algebra `𝔤 = 𝔨`. -/
def abelianPair (e : PointDerivation k S.Ring ≃ₗ⁅k⁆ g) : HarishChandraPair k g K where
  regular := S
  Ad := 1
  map_lie _ _ _ := rfl
  lieAlgebra := ⊤
  lieEquiv := e.trans LieSubalgebra.topEquiv.symm
  lieEquiv_adjoint κ ξ := by
    rw [S.adjoint_eq_self]
    rfl
  exists_hasDerivative x hx := by
    obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
    refine ⟨l, hl, S.hasDerivative_of_trivial (fun _ _ => rfl) (fun ξ y => ?_) l⟩
    change ⁅e ξ, y⁆ = 0
    rw [← e.apply_symm_apply y, ← LieEquiv.map_lie, trivial_lie_zero, map_zero]

variable (k) in
/-- The Harish-Chandra pair of the multiplicative group and its Lie algebra, over an infinite
field. -/
def torusPair [Infinite k] : HarishChandraPair k k kˣ :=
  abelianPair (RegularFunctions.units k) (RegularFunctions.unitsLieEquiv k)

section Weights

variable [Infinite k] {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k kˣ V}
  {a : k → Module.End k V}

/-- If `V` is spanned by weight vectors for the multiplicative group and the Lie algebra acts on
a vector of weight `n` by `n`, then the action is algebraic with this derivative. -/
theorem isAlgebraic_of_weights {s : Set V} (hs : Submodule.span k s = ⊤)
    (h : ∀ v ∈ s, ∃ n : ℤ, (∀ x, ρ x v = ((x ^ n : kˣ) : k) • v) ∧ ∀ c, a c v = (n * c) • v) :
    (RegularFunctions.units k).IsAlgebraic ρ fun ξ => a (RegularFunctions.unitsLieEquiv k ξ) := by
  refine RegularFunctions.isAlgebraic_of_span hs fun v hv => ?_
  obtain ⟨n, hρ, ha⟩ := h v hv
  refine ⟨v ⊗ₜ ((RegularFunctions.unitsCoordinate k ^ n : (RegularFunctions.units k).Ringˣ) :
    (RegularFunctions.units k).Ring), fun x => ?_, fun ξ => ?_⟩
  · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hρ, AlgHom.toLinearMap_apply,
      RegularFunctions.eval_unitsCoordinate_zpow]
  · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ha, RegularFunctions.toForm_units_zpow]
    rfl

/-- The Lie algebra of the multiplicative group acts on a vector of weight `n` by `n`. -/
theorem apply_of_weight {ρ : kˣ → Module.End k V}
    {a : PointDerivation k (RegularFunctions.units k).Ring → Module.End k V}
    (h : ∀ l, (RegularFunctions.units k).HasDerivative ρ a l) {v : V} {n : ℤ}
    (hv : ∀ x, ρ x v = ((x ^ n : kˣ) : k) • v)
    (ξ : PointDerivation k (RegularFunctions.units k).Ring) :
    a ξ v = (n * RegularFunctions.unitsLieEquiv k ξ) • v := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro l
  obtain ⟨f, hf, hf'⟩ := h l v
  have e : f = l v • ((RegularFunctions.unitsCoordinate k ^ n :
      (RegularFunctions.units k).Ringˣ) : (RegularFunctions.units k).Ring) :=
    RegularFunctions.Ring.ext fun x => by
      rw [hf, hv, map_smul, map_smul, RegularFunctions.eval_unitsCoordinate_zpow, smul_eq_mul,
        smul_eq_mul, mul_comm]
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm, ← hf', e, map_smul,
    RegularFunctions.toForm_units_zpow, smul_eq_mul]
  rfl

end Weights

end ComplementaryLemmas
