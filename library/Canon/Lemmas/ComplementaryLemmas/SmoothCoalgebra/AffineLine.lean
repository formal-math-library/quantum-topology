import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.Lemmas.ComplementaryLemmas.DividedPowerCoalgebra
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The formal affine line

A point of the cospectrum of the divided power coalgebra in one variable over an algebra `S` is
`∑ sⁿ γₙ` for a nilpotent element `s` of `S`. So the functor of nilpotent elements is a formal
hyperplane. The dual algebra of the coalgebra is the ring of power series.

## Main results

* `ComplementaryLemmas.FormalLine.isFormalHyperplane`: the nilpotent elements are a formal hyperplane.
* `ComplementaryLemmas.FormalLine.exists_algEquiv_powerSeries`: the dual algebra.
-/

universe u

open Coalgebra TensorProduct CategoryTheory Finset

noncomputable section

namespace ComplementaryLemmas.FormalLine

section Points

variable {R C S : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [CommRing S]
  [Algebra R S] (b : Module.Basis ℕ R C)

/-- The coordinates of an element of the base change. -/
abbrev coord (g : S ⊗[R] C) (n : ℕ) : S := (b.baseChange S).repr g n

variable (hΔ : ∀ n, comul (R := R) (b n) = ∑ p ∈ antidiagonal n, b p.1 ⊗ₜ b p.2)
  (hε : ∀ n, counit (R := R) (b n) = if n = 0 then 1 else 0)

include hε in
theorem counit_eq (g : S ⊗[R] C) : counit (R := S) g = coord b g 0 := by
  have h : counit (R := S) (A := S ⊗[R] C) = (b.baseChange S).coord 0 :=
    (b.baseChange S).ext fun n => by
      rw [Module.Basis.baseChange_apply, TensorProduct.counit_tmul, hε, Module.Basis.coord_apply,
        ← Module.Basis.baseChange_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp
  exact LinearMap.congr_fun h g

include hΔ in
theorem comul_baseChange (n : ℕ) : comul (R := S) (b.baseChange S n) =
    ∑ p ∈ antidiagonal n, b.baseChange S p.1 ⊗ₜ[S] b.baseChange S p.2 := by
  rw [Module.Basis.baseChange_apply, TensorProduct.comul_tmul, hΔ, CommSemiring.comul_apply,
    TensorProduct.tmul_sum, map_sum]
  simp only [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
    Module.Basis.baseChange_apply]

include hΔ in
theorem repr_comul (g : S ⊗[R] C) (i j : ℕ) :
    ((b.baseChange S).tensorProduct (b.baseChange S)).repr (comul (R := S) g) (i, j) =
      coord b g (i + j) := by
  let B := (b.baseChange S).tensorProduct (b.baseChange S)
  have h : B.coord (i, j) ∘ₗ comul (R := S) = (b.baseChange S).coord (i + j) :=
    (b.baseChange S).ext fun n => by
      rw [LinearMap.comp_apply, comul_baseChange b hΔ, map_sum, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      have hp (p : ℕ × ℕ) : B.coord (i, j) (b.baseChange S p.1 ⊗ₜ b.baseChange S p.2) =
          if p = (i, j) then 1 else 0 := by
        rw [← Module.Basis.tensorProduct_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
      rw [sum_congr rfl fun p _ => hp p, sum_ite_eq']
      simp [eq_comm]
  exact LinearMap.congr_fun h g

include hΔ hε in
/-- The points of the cospectrum in coordinates. -/
theorem isGroupLikeElem_iff (g : S ⊗[R] C) :
    IsGroupLikeElem S g ↔ ∀ n, coord b g n = coord b g 1 ^ n := by
  let B := (b.baseChange S).tensorProduct (b.baseChange S)
  have hg (i j : ℕ) : B.repr (g ⊗ₜ g) (i, j) = coord b g i * coord b g j := by
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
  constructor
  · intro h n
    induction n with
    | zero => rw [pow_zero, ← counit_eq b hε, h.counit_eq_one]
    | succ n ih => rw [pow_succ, ← ih, ← hg, ← repr_comul b hΔ, h.comul_eq_tmul_self]
  · refine fun h => ⟨by rw [counit_eq b hε, h, pow_zero], B.repr.injective (Finsupp.ext ?_)⟩
    rintro ⟨i, j⟩
    rw [repr_comul b hΔ, hg, h, h i, h j, pow_add]

omit [Coalgebra R C] in
theorem coord_rTensor {T : Type u} [CommRing T] [Algebra R T] (f : S →ₐ[R] T) (g : S ⊗[R] C)
    (n : ℕ) : coord b (f.toLinearMap.rTensor C g) n = f (coord b g n) := by
  induction g using TensorProduct.induction_on with
  | zero => simp [coord]
  | tmul s c => simp [coord, Algebra.smul_def]
  | add g h hg hh =>
    rw [coord] at hg hh
    rw [coord, map_add, map_add, Finsupp.add_apply, hg, hh, ← map_add]
    simp [coord]

include hΔ hε in
/-- The points of the cospectrum over an algebra are its nilpotent elements. -/
theorem bijective_coord : Function.Bijective fun g : GroupLike S (S ⊗[R] C) =>
    (⟨coord b g.val 1, by
      obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ((b.baseChange S).repr g.val).support
      exact ⟨n, ((isGroupLikeElem_iff b hΔ hε _).1 g.2 n).symm.trans
        (Finsupp.notMem_support_iff.1 hn)⟩⟩ : {s : S // IsNilpotent s}) := by
  refine ⟨fun g h hgh => GroupLike.val_injective ((b.baseChange S).repr.injective
    (Finsupp.ext fun n => ?_)), fun ⟨s, hs⟩ => ?_⟩
  · have h1 : coord b g.val 1 = coord b h.val 1 := congrArg Subtype.val hgh
    exact ((isGroupLikeElem_iff b hΔ hε _).1 g.2 n).trans ((congrArg (· ^ n) h1).trans
      ((isGroupLikeElem_iff b hΔ hε _).1 h.2 n).symm)
  · obtain ⟨N, hN⟩ := hs
    let c : ℕ →₀ S := .onFinset (range N) (fun n => s ^ n) fun n hn =>
      mem_range.2 (not_le.1 fun h => hn (pow_eq_zero_of_le h hN))
    have hc (n : ℕ) : coord b ((b.baseChange S).repr.symm c) n = s ^ n := by
      rw [coord, LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨⟨_, (isGroupLikeElem_iff b hΔ hε _).2 fun n => ?_⟩,
      Subtype.ext ((hc 1).trans (pow_one s))⟩
    rw [hc, hc, pow_one]

end Points

section Dual

variable {R C : Type u} [CommRing R] [AddCommGroup C] [Module R C] (b : Module.Basis ℕ R C)

/-- The power series `∑ f(γₙ) tⁿ` of a functional `f` on the divided powers. -/
def toPowerSeries : WithConv (C →ₗ[R] R) →ₗ[R] PowerSeries R where
  toFun f := .mk fun n => f (b n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_toPowerSeries (f : WithConv (C →ₗ[R] R)) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries b f) = f (b n) :=
  PowerSeries.coeff_mk n fun n => f (b n)

/-- **The dual algebra of the divided power coalgebra in one variable is the ring of power
series.** -/
theorem exists_algEquiv_powerSeries [Coalgebra R C]
    (hΔ : ∀ n, comul (R := R) (b n) = ∑ p ∈ antidiagonal n, b p.1 ⊗ₜ b p.2)
    (hε : ∀ n, counit (R := R) (b n) = if n = 0 then 1 else 0) :
    letI : TopologicalSpace R := ⊥
    letI : TopologicalSpace (WithConv (C →ₗ[R] R)) :=
      .induced (fun f : WithConv (C →ₗ[R] R) => ⇑f.ofConv) inferInstance
    ∃ f : WithConv (C →ₗ[R] R) ≃ₐ[R] PowerSeries R,
      Topology.IsInducing fun a n => PowerSeries.coeff n (f a) := by
  let _ : TopologicalSpace R := ⊥
  let _ : TopologicalSpace (WithConv (C →ₗ[R] R)) :=
    .induced (fun f : WithConv (C →ₗ[R] R) => ⇑f.ofConv) inferInstance
  have h₁ : toPowerSeries b 1 = 1 := PowerSeries.ext fun n => by
    rw [coeff_toPowerSeries, PowerSeries.coeff_one]
    exact hε n
  have hmul (f g : WithConv (C →ₗ[R] R)) :
      toPowerSeries b (f * g) = toPowerSeries b f * toPowerSeries b g := PowerSeries.ext fun n => by
    rw [coeff_toPowerSeries, PowerSeries.coeff_mul, LinearMap.convMul_apply, hΔ]
    simp [coeff_toPowerSeries]
  have hb : Function.Bijective (toPowerSeries b) := by
    refine ⟨fun f g h => WithConv.ext (b.ext fun n => ?_),
      fun p => ⟨.toConv (b.constr R fun n => PowerSeries.coeff n p), PowerSeries.ext fun n => ?_⟩⟩
    · rw [← coeff_toPowerSeries, h, coeff_toPowerSeries]
    · exact (coeff_toPowerSeries b _ n).trans (b.constr_basis R _ n)
  refine ⟨.ofLinearEquiv (.ofBijective _ hb) h₁ hmul, ?_⟩
  have : DiscreteTopology R := ⟨rfl⟩
  let s (v : ℕ → R) (c : C) : R := ∑ n ∈ (b.repr c).support, b.repr c n * v n
  have hs : Continuous s := continuous_pi fun c => continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_apply n)
  have he : Continuous fun a : WithConv (C →ₗ[R] R) => ⇑a.ofConv := continuous_induced_dom
  refine .of_comp (f := fun a n => PowerSeries.coeff n (toPowerSeries b a))
    (continuous_pi fun n => ?_) hs ⟨?_⟩
  · simp only [coeff_toPowerSeries]
    exact (continuous_apply (b n)).comp he
  · refine congrArg (fun f => TopologicalSpace.induced f inferInstance) (funext fun a => ?_)
    refine funext fun c => ?_
    conv_lhs => rw [← b.linearCombination_repr c, Finsupp.linearCombination_apply, map_finsuppSum]
    simp [s, coeff_toPowerSeries, Finsupp.sum]

end Dual

variable {R : Type u} [CommRing R]

/-- The divided power coalgebra in one variable is free on the divided powers. -/
theorem exists_basis : ∃ b : Module.Basis ℕ R (dividedPowerCoalg R).obj,
    (∀ n, comul (R := R) (b n) = ∑ p ∈ antidiagonal n, b p.1 ⊗ₜ b p.2) ∧
      ∀ n, counit (R := R) (b n) = if n = 0 then 1 else 0 := by
  let b : Module.Basis ℕ R (DividedPowerCoalgebra R R) := .ofRepr <| LinearEquiv.ofLinearMap
    (dividedPowerLift R fun n => Finsupp.single n 1)
    (Finsupp.linearCombination R (dividedPower R))
    (Finsupp.lhom_ext' fun n => LinearMap.ext_ring (by simp))
    (dividedPower_hom_ext fun n => by simp)
  have hb : ⇑b = dividedPower R := funext fun n => by simp [b]
  let _ := dividedPowerStruct R
  have h : (∀ n, comul (R := R) (b n) = ∑ p ∈ antidiagonal n, b p.1 ⊗ₜ b p.2) ∧
      ∀ n, counit (R := R) (b n) = if n = 0 then 1 else 0 := by
    rw [hb]
    exact ⟨comul_dividedPower R, counit_dividedPower R⟩
  exact ⟨b, h⟩

variable (R) in
/-- The divided power coalgebra in one variable is smooth. -/
theorem isSmooth_dividedPowerCoalg : IsSmooth R (dividedPowerCoalg R).obj := by
  obtain ⟨M, h1, h2, h3, h4, -, e, he⟩ := isSmoothOfDim_dividedPowerCoalg R
  exact ⟨M, h1, h2, h3, h4, e, he⟩

/-- The cospectrum of the divided power coalgebra in one variable is the functor of nilpotent
elements. -/
theorem nonempty_iso_cospectrum (F : FormalGroup R) : Nonempty
    (F.nilpotentPointFunctor ⋙ forget AddMonCat.{u} ≅ cospectrum R (dividedPowerCoalg R).obj) := by
  obtain ⟨b, hΔ, hε⟩ := exists_basis (R := R)
  let i : cospectrum R (dividedPowerCoalg R).obj ≅
      F.nilpotentPointFunctor ⋙ forget AddMonCat.{u} :=
    NatIso.ofComponents (fun S => (Equiv.ofBijective _ (bijective_coord b hΔ hε (S := S))).toIso)
      fun {S T} f => by
        ext g
        exact Subtype.ext (coord_rTensor b f.hom g.val 1)
  exact ⟨i.symm⟩

/-- **The nilpotent points of a formal group law are a formal hyperplane.** -/
theorem isFormalHyperplane (F : FormalGroup R) :
    IsFormalHyperplane R (F.nilpotentPointFunctor ⋙ forget AddMonCat.{u}) :=
  ⟨⟨dividedPowerCoalg R, isSmooth_dividedPowerCoalg R⟩, nonempty_iso_cospectrum F⟩

end ComplementaryLemmas.FormalLine
