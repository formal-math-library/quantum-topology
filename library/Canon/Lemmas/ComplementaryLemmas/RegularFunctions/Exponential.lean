import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Additive
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Comodule
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.LocalExponential
import Mathlib.Algebra.CharZero.Infinite

/-!
# Representations of the additive group

Over a field of characteristic zero the algebraic representations of the additive group are the
exponentials `t ↦ exp (t N)` of the locally nilpotent endomorphisms `N`, and `N` is the derivative.

## Main definitions

* `ComplementaryLemmas.RegularFunctions.expRepresentation`: the representation `t ↦ exp (t N)`.

## Main results

* `ComplementaryLemmas.RegularFunctions.isAlgebraic_additive_iff`: these are the algebraic representations
  of the additive group.
-/

noncomputable section

open HopfAlgebra Polynomial

namespace ComplementaryLemmas.RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

section Expansion

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K} {V : Type*} [AddCommGroup V]
  [Module k V] {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}

/-- The derivative of an algebraic representation at a vector, from any expression of the orbit of
this vector by regular functions. -/
theorem IsAlgebraic.derivative_eq_sum (h : S.IsAlgebraic ρ a) {ι : Type*} {s : Finset ι} {v : V}
    {f : ι → S.Ring} {w : ι → V} (hv : ∀ x, ρ x v = ∑ i ∈ s, S.eval x (f i) • w i)
    (ξ : PointDerivation k S.Ring) :
    a ξ v = ∑ i ∈ s, PointDerivation.toForm k S.Ring ξ (f i) • w i := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ℓ
  obtain ⟨g, hg, hg'⟩ := h.hasDerivative ℓ v
  have hgf : g = ∑ i ∈ s, ℓ (w i) • f i := Ring.ext fun x ↦ by simp [hg, hv, mul_comm]
  simp [← hg', hgf, mul_comm]

end Expansion

variable {k : Type*} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]

omit [CharZero k] in
/-- Multiples of a locally nilpotent endomorphism are locally nilpotent. -/
theorem exists_smul_pow_apply_eq_zero {N : Module.End k V} (hN : ∀ v, ∃ m, (N ^ m) v = 0) (t : k)
    (v : V) : ∃ m, ((t • N) ^ m) v = 0 :=
  (hN v).imp fun m hm ↦ by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero]

/-- The representation `t ↦ exp (t N)` of the additive group on a vector space with a locally
nilpotent endomorphism `N`. -/
def expRepresentation (N : Module.End k V) (hN : ∀ v, ∃ m, (N ^ m) v = 0) :
    Representation k (Multiplicative k) V where
  toFun t := (t.toAdd • N).locExp (exists_smul_pow_apply_eq_zero hN _)
  map_one' := LinearMap.ext fun v ↦
    Module.End.locExp_apply_of_eq_zero _ (by rw [toAdd_one, zero_smul, LinearMap.zero_apply])
  map_mul' s t := LinearMap.ext fun v ↦ by
    have h : (s * t).toAdd • N = s.toAdd • N + t.toAdd • N := by rw [toAdd_mul, add_smul]
    rw [Module.End.locExp_congr (h ▸ exists_smul_pow_apply_eq_zero hN _) h]
    exact Module.End.locExp_add (exists_smul_pow_apply_eq_zero hN _)
      (exists_smul_pow_apply_eq_zero hN _) _ (((Commute.refl N).smul_left _).smul_right _) v

/-- The value of `expRepresentation` at a vector that a power of `N` kills. -/
theorem expRepresentation_apply {N : Module.End k V} (hN : ∀ v, ∃ m, (N ^ m) v = 0)
    (t : Multiplicative k) {v : V} {m : ℕ} (hm : (N ^ m) v = 0) :
    expRepresentation N hN t v =
      ∑ j ∈ Finset.range m, (t.toAdd ^ j / (j.factorial : k)) • (N ^ j) v := by
  refine (Module.End.locExp_apply_eq_truncExp (exists_smul_pow_apply_eq_zero hN _) (N := m)
    (by rw [smul_pow, LinearMap.smul_apply, hm, smul_zero]) le_rfl).trans ?_
  rw [Module.End.truncExp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_pow, LinearMap.smul_apply, smul_smul, div_eq_inv_mul]

/-- The representation `t ↦ exp (t N)` is algebraic with derivative `N`. -/
theorem isAlgebraic_expRepresentation {N : Module.End k V} (hN : ∀ v, ∃ m, (N ^ m) v = 0) :
    (additive k).IsAlgebraic (expRepresentation N hN) fun ξ ↦ additiveLieEquiv k ξ • N :=
  isAlgebraic_iff_forall_exists_sum.2 fun v ↦ by
    obtain ⟨m, hm⟩ := hN v
    refine ⟨m + 2, fun j ↦ aeval (additiveCoordinate k) (C ((j : ℕ).factorial : k)⁻¹ * X ^ (j : ℕ)),
      fun j ↦ (N ^ (j : ℕ)) v, fun x ↦ ?_, fun ξ ↦ ?_⟩
    · rw [expRepresentation_apply hN x (Module.End.pow_map_zero_of_le (Nat.le_add_right m 2) hm),
        Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_aeval_additiveCoordinate, div_eq_inv_mul, eval_mul, eval_C, eval_pow, eval_X]
    · simp only [toForm_aeval_additiveCoordinate]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ ?_]
      · simp [additiveLieEquiv_apply]
      · simp

variable {ρ : Representation k (Multiplicative k) V}
  {a : PointDerivation k (additive k).Ring → Module.End k V}

/-- In an algebraic representation of the additive group the action on the derivative of a vector is
the derivative of the action. -/
theorem IsAlgebraic.iterate_derivative_additive (h : (additive k).IsAlgebraic ρ a) {ι : Type*}
    {s : Finset ι} {p : ι → k[X]} {w : ι → V} {v : V}
    (hv : ∀ x, ρ x v = ∑ i ∈ s, (p i).eval x.toAdd • w i) (j : ℕ) (x : Multiplicative k) :
    ρ x ((a ((additiveLieEquiv k).symm 1) ^ j) v) =
      ∑ i ∈ s, (derivative^[j] (p i)).eval x.toAdd • w i := by
  induction j generalizing x with
  | zero => exact hv x
  | succ j ih =>
    have hc (y : Multiplicative k) (u : V) : ρ x (ρ y u) = ρ y (ρ x u) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
    rw [pow_succ', Module.End.mul_apply, h.map_derivative h (ρ x) hc,
      h.derivative_eq_sum (s := s) (w := w) (f := fun i ↦ aeval (additiveCoordinate k)
        ((derivative^[j] (p i)).comp (X + C x.toAdd))) fun y ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toForm_aeval_additiveCoordinate, ← additiveLieEquiv_apply, LieEquiv.apply_symm_apply,
        mul_one, derivative_comp, Function.iterate_succ_apply']
      simp
    · rw [← Module.End.mul_apply, ← map_mul, ih]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_aeval_additiveCoordinate, eval_comp]
      simp

/-- In an algebraic representation of the additive group every vector `v` is killed by a power of
the derivative `N`, and the group acts on it by `t v = ∑ tʲ / j! Nʲ v`. -/
theorem IsAlgebraic.exists_apply_eq_sum_additive (h : (additive k).IsAlgebraic ρ a) (v : V) :
    ∃ m, (a ((additiveLieEquiv k).symm 1) ^ m) v = 0 ∧ ∀ t, ρ t v = ∑ j ∈ Finset.range m,
      (t.toAdd ^ j / (j.factorial : k)) • (a ((additiveLieEquiv k).symm 1) ^ j) v := by
  obtain ⟨n, f, w, hv, -⟩ := isAlgebraic_iff_forall_exists_sum.1 h v
  choose p hp using fun i ↦ (aeval_additiveCoordinate_bijective k).2 (f i)
  simp only [← hp, eval_aeval_additiveCoordinate] at hv
  let m := Finset.univ.sup (fun i ↦ (p i).natDegree) + 1
  have hm (i : Fin n) : (p i).natDegree < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i ↦ (p i).natDegree) (Finset.mem_univ i))
  have hN (j : ℕ) : (a ((additiveLieEquiv k).symm 1) ^ j) v =
      ∑ i, ((j.factorial : k) * (p i).coeff j) • w i := by
    have := h.iterate_derivative_additive hv j 1
    rw [map_one, Module.End.one_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toAdd_one, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  refine ⟨m, ?_, fun t ↦ ?_⟩
  · rw [hN]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [coeff_eq_zero_of_natDegree_lt (hm i), mul_zero, zero_smul]
  · simp only [hv, hN, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_eq_sum_range' (hm i), Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 j.factorial_ne_zero), mul_comm]

/-- The algebraic representations of the additive group are the exponentials `t ↦ exp (t N)` of the
locally nilpotent endomorphisms `N`, and `N` is the derivative. -/
theorem isAlgebraic_additive_iff : (additive k).IsAlgebraic ρ a ↔
    ∃ (N : Module.End k V) (hN : ∀ v, ∃ m, (N ^ m) v = 0),
      ρ = expRepresentation N hN ∧ a = fun ξ ↦ additiveLieEquiv k ξ • N := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hN (v : V) := (h.exists_apply_eq_sum_additive v).imp fun m hm ↦ hm.1
    refine ⟨a ((additiveLieEquiv k).symm 1), hN, ?_, funext fun ξ ↦ ?_⟩
    · refine MonoidHom.ext fun t ↦ LinearMap.ext fun v ↦ ?_
      obtain ⟨m, hm, hv⟩ := h.exists_apply_eq_sum_additive v
      rw [hv, expRepresentation_apply hN t hm]
    · rw [← h.map_smul, ← map_smul, smul_eq_mul, mul_one, LieEquiv.symm_apply_apply]
  · rintro ⟨N, hN, rfl, rfl⟩
    exact isAlgebraic_expRepresentation hN

/-- An algebraic representation of the additive group at a vector `v` with `Nᵐ v = 0`, for `N` the
derivative: `t v = ∑ tʲ / j! Nʲ v`, with the sum over `j < m`. -/
theorem IsAlgebraic.apply_eq_sum_additive (h : (additive k).IsAlgebraic ρ a)
    (t : Multiplicative k) {v : V} {m : ℕ} (hm : (a ((additiveLieEquiv k).symm 1) ^ m) v = 0) :
    ρ t v = ∑ j ∈ Finset.range m,
      (t.toAdd ^ j / (j.factorial : k)) • (a ((additiveLieEquiv k).symm 1) ^ j) v := by
  obtain ⟨N, hN, rfl, rfl⟩ := isAlgebraic_additive_iff.1 h
  simp only [LieEquiv.apply_symm_apply, one_smul] at hm ⊢
  exact expRepresentation_apply hN t hm

end ComplementaryLemmas.RegularFunctions
