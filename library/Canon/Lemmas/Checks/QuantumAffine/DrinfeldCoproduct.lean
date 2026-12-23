import Canon.Lemmas.Checks.QuantumAffine.DiagonalSeries
import Canon.Lemmas.Checks.QuantumAffine.TensorContours
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopTensor.Exists

/-!
# The deformed Drinfeld coproduct of the quantum loop algebra

Drinfeld's coproduct, with the first factor rotated by `ζ`, is a series in `ζ⁻¹`.  On
finite-dimensional modules it is the expansion at infinity of a rational function of `ζ`, whose
values give the tensor product `V ⊗_ζ W` of `QuantumGroup.QuantumAffine.IsDrinfeldTensor`, which is
defined by integrals.

## Main definitions

* `Checks.QuantumAffine.expansionValue`: the value of a rational function given by its expansion.

## Main results

* `Checks.QuantumAffine.isDrinfeldTensor_iff_coproduct`
-/

noncomputable section

open Polynomial Finset LinearRecurrence TensorProduct
open QuantumGroup QuantumGroup.QuantumAffine StatementNotions.MeromorphicTensor
open QuantumGroup.GTL hiding leftAction rightAction commute_leftAction_rightAction
open Checks.DiagonalSeries Filter Topology
open scoped Pointwise

namespace Checks.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {i : I}

section Hom

variable {A : Type*} [Ring A] [Algebra ℂ A] {r₁ r₂ : QuantumAffine C q →ₐ[ℂ] A}

/-- The commutator of `h_{i,±1}` with a current. -/
theorem map_h_units_commutator_x (h₁ : r₁ (cHalf C q 1) = 1) (s t : ℤˣ) (l : ℤ) :
    r₁ (h C q i ⟨t, t.ne_zero⟩) * r₁ (x C q s i l) -
        r₁ (x C q s i l) * r₁ (h C q i ⟨t, t.ne_zero⟩) =
      (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) + ((qPow C q i)⁻¹ : ℂˣ))) • r₁ (x C q s i (t + l)) := by
  refine (map_h_commutator_x h₁ s i i ⟨t, t.ne_zero⟩ l).trans (congrArg (· • _) ?_)
  rcases Int.units_eq_one_or t with rfl | rfl
  · simp [C.cartan_diag, qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
  · simp [C.cartan_diag, qInt, Finset.sum_range_succ, show Int.sign 2 = 1 from rfl]
    ring

/-- The products of two commuting currents satisfy a recurrence along the diagonals. -/
theorem exists_isGeneratingPoly_diagonal [FiniteDimensional ℂ A]
    (hcomm : ∀ a b, Commute (r₁ a) (r₂ b)) (h₁ : r₁ (cHalf C q 1) = 1) (h₂ : r₂ (cHalf C q 1) = 1)
    (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) (s t : ℤˣ) :
    ∃ g : ℂ[X], g ≠ 0 ∧ ∀ (L : A →ₗ[ℂ] A) (m n : ℤ),
      IsGeneratingPoly g fun N : ℕ => L (r₁ (x C q s i (m - N)) * r₂ (x C q t i (n + N))) := by
  set H₁ := r₁ (h C q i ⟨((-1 : ℤˣ) : ℤ), (-1 : ℤˣ).ne_zero⟩)
  set H₂ := r₂ (h C q i ⟨((1 : ℤˣ) : ℤ), (1 : ℤˣ).ne_zero⟩)
  set d := (qPow C q i : ℂ) + ((qPow C q i)⁻¹ : ℂˣ)
  have hd : d ≠ 0 := (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hq).1
  have hs : ∀ s : ℤˣ, ((s : ℤ) : ℂ) * d ≠ 0 := fun s =>
    mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) hd
  set T₁ : Module.End ℂ A :=
    (((s : ℤ) : ℂ) * d)⁻¹ • (LinearMap.mulLeft ℂ H₁ - LinearMap.mulRight ℂ H₁)
  set T₂ : Module.End ℂ A :=
    (((t : ℤ) : ℂ) * d)⁻¹ • (LinearMap.mulLeft ℂ H₂ - LinearMap.mulRight ℂ H₂)
  have hT₁ : ∀ m n, T₁ (r₁ (x C q s i m) * r₂ (x C q t i n)) =
      r₁ (x C q s i (m - 1)) * r₂ (x C q t i n) := fun m n => by
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_assoc (r₁ _) (r₂ _), ← (hcomm _ _).eq, ← mul_assoc, ← mul_assoc,
      ← sub_mul, map_h_units_commutator_x h₁, smul_mul_assoc, inv_smul_smul₀ (hs s), Units.val_neg,
      Units.val_one, neg_add_eq_sub]
  have hT₂ : ∀ m n, T₂ (r₁ (x C q s i m) * r₂ (x C q t i n)) =
      r₁ (x C q s i m) * r₂ (x C q t i (n + 1)) := fun m n => by
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← mul_assoc H₂, ← (hcomm _ _).eq, mul_assoc, mul_assoc, ← mul_sub,
      map_h_units_commutator_x h₂, mul_smul_comm, inv_smul_smul₀ (hs t), Units.val_one, add_comm]
  have hD : ∀ (m n : ℤ) (N : ℕ), ((T₁ * T₂) ^ N) (r₁ (x C q s i m) * r₂ (x C q t i n)) =
      r₁ (x C q s i (m - N)) * r₂ (x C q t i (n + N)) := fun m n N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, hT₂, hT₁]
      push_cast
      rw [sub_sub, add_assoc]
  refine ⟨(T₁ * T₂).charpoly, (T₁ * T₂).charpoly_monic.ne_zero, fun L m n =>
    isGeneratingPoly_iff.2 fun f => ?_⟩
  simp only [← hD]
  rw [evalSeq_pow_apply, map_mul (aeval _), LinearMap.aeval_self_charpoly, mul_zero,
    LinearMap.zero_apply, map_zero]

variable [FiniteDimensional ℂ A] (hcomm : ∀ a b, Commute (r₁ a) (r₂ b))
  (h₁ : r₁ (cHalf C q 1) = 1) (h₂ : r₂ (cHalf C q 1) = 1) (hq : (qPow C q i : ℂ) ^ 4 ≠ 1)
  {p e : ℂ[X]} (K : ShiftKernel p e) {ζ : ℂ} (hζ : ζ ≠ 0)
include hcomm h₁ h₂ hq hζ

/-- **The second summand of the raising currents as a series.** -/
theorem dressed_raising (hp : aeval (seqShift A) p (fun k => r₁ (x C q 1 i k)) = 0)
    (he : aeval (seqShift A) e (fun k => r₂ (x C q 1 i k)) = 0) (k : ℤ) :
    K.dressed (fun n => r₁ (phi C q 1 i n))
        (fun n => r₁ (phi C q 1 i n) - r₁ (phi C q (-1) i n)) (fun n => r₂ (x C q 1 i n)) k =
      r₁ (phi C q (-1) i 0) * r₂ (x C q 1 i k) + RationalSeries.value (fun N : ℕ => ζ ^ (N + 1) •
        (r₁ (phi C q (-1) i (-1 - N)) * r₂ (x C q 1 i (k + 1 + N)))) ζ := by
  set d : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hd : d ≠ 0 := (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hq).2
  set Y := r₁ (x C q (-1) i 0)
  set b : ℤ → ℤ → A := fun m n => (r₁ (phi C q 1 i m) - r₁ (phi C q (-1) i m)) * r₂ (x C q 1 i n)
    with hb
  have hbL : ∀ m n, (d • (LinearMap.mulRight ℂ Y - LinearMap.mulLeft ℂ Y))
      (r₁ (x C q 1 i m) * r₂ (x C q 1 i n)) = b m n := fun m n => by
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, mul_assoc, ← (hcomm _ _).eq, ← mul_assoc, ← mul_assoc, ← sub_mul,
      map_x_commutator h₁, add_zero, smul_mul_assoc, smul_inv_smul₀ hd]
  have hbp : ∀ m n, IsGeneratingPoly p fun j : ℕ => b (m + j) n := fun m n => by
    refine isGeneratingPoly_map (isGeneratingPoly_of_aeval_eq_zero
      (c := fun n => r₁ (phi C q 1 i n) - r₁ (phi C q (-1) i n)) ?_ m) (LinearMap.mulRight ℂ _)
    exact (map_sub (aeval (seqShift A) p) _ _).trans (sub_eq_zero.2 (aeval_phi_eq hq h₁ hp))
  have hbe : ∀ m n, IsGeneratingPoly e fun j : ℕ => b m (n + j) := fun m n =>
    isGeneratingPoly_map (isGeneratingPoly_of_aeval_eq_zero he n) (LinearMap.mulLeft ℂ _)
  obtain ⟨g, hg0, hg⟩ := exists_isGeneratingPoly_diagonal hcomm h₁ h₂ hq 1 1
  have key := value_diagonal K hbp hbe hg0 (fun m n => by
    simpa only [hbL] using hg (d • (LinearMap.mulRight ℂ Y - LinearMap.mulLeft ℂ Y)) m n) hζ
    (-1) (k + 1)
  have hser : (fun N : ℕ => ζ ^ (N + 1) • (r₁ (phi C q (-1) i (-1 - N)) *
      r₂ (x C q 1 i (k + 1 + N)))) = fun N : ℕ => (-LinearMap.id : A →ₗ[ℂ] A)
        (ζ ^ (N + 1) • b (-1 - N) (k + 1 + N)) := funext fun N => by
    simp only [hb]
    rw [phi_eq_zero (s := 1) i (by simp; omega), map_zero, zero_sub, neg_mul, smul_neg]
    simp
  rw [hser, value_map neg_injective, key, neg_add_cancel, LinearMap.neg_apply, LinearMap.id_apply,
    neg_neg, sub_eq_iff_eq_add.1 (K.sum_sub hbp hbe 0 k), ShiftKernel.dressed]
  simp only [hb, zero_add, sub_mul]
  abel

/-- **The second summand of the lowering currents as a series.** -/
theorem dressed_lowering (hp : aeval (seqShift A) p (fun k => r₁ (x C q (-1) i k)) = 0)
    (he : aeval (seqShift A) e (fun k => r₂ (x C q 1 i k)) = 0) (k : ℤ) :
    K.swap.dressed (fun n => r₂ (phi C q 1 i n))
        (fun n => r₂ (phi C q 1 i n) - r₂ (phi C q (-1) i n)) (fun n => r₁ (x C q (-1) i n)) k =
      r₁ (x C q (-1) i k) * r₂ (phi C q 1 i 0) + RationalSeries.value (fun N : ℕ => ζ ^ (N + 1) •
        (r₁ (x C q (-1) i (k - 1 - N)) * r₂ (phi C q 1 i (1 + N)))) ζ := by
  set d : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hd : d ≠ 0 := (qPow_add_inv_ne_zero_and_sub_inv_ne_zero hq).2
  set Y := r₂ (x C q (-1) i 0)
  set b : ℤ → ℤ → A := fun m n => r₁ (x C q (-1) i m) *
    (r₂ (phi C q 1 i n) - r₂ (phi C q (-1) i n)) with hb
  have hbL : ∀ m n, (d • (LinearMap.mulRight ℂ Y - LinearMap.mulLeft ℂ Y))
      (r₁ (x C q (-1) i m) * r₂ (x C q 1 i n)) = b m n := fun m n => by
    rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← mul_assoc Y, ← (hcomm _ _).eq, mul_assoc, mul_assoc, ← mul_sub,
      map_x_commutator h₂, add_zero, mul_smul_comm, smul_inv_smul₀ hd]
  have hbp : ∀ m n, IsGeneratingPoly p fun j : ℕ => b (m + j) n := fun m n =>
    isGeneratingPoly_map (isGeneratingPoly_of_aeval_eq_zero hp m) (LinearMap.mulRight ℂ _)
  have hbe : ∀ m n, IsGeneratingPoly e fun j : ℕ => b m (n + j) := fun m n => by
    refine isGeneratingPoly_map (isGeneratingPoly_of_aeval_eq_zero
      (c := fun n => r₂ (phi C q 1 i n) - r₂ (phi C q (-1) i n)) ?_ n) (LinearMap.mulLeft ℂ _)
    exact (map_sub (aeval (seqShift A) e) _ _).trans (sub_eq_zero.2 (aeval_phi_eq hq h₂ he))
  obtain ⟨g, hg0, hg⟩ := exists_isGeneratingPoly_diagonal hcomm h₁ h₂ hq (-1) 1
  have key := value_diagonal K hbp hbe hg0 (fun m n => by
    simpa only [hbL] using hg (d • (LinearMap.mulRight ℂ Y - LinearMap.mulLeft ℂ Y)) m n) hζ
    (k - 1) 1
  have hser : (fun N : ℕ => ζ ^ (N + 1) • (r₁ (x C q (-1) i (k - 1 - N)) *
      r₂ (phi C q 1 i (1 + N)))) = fun N : ℕ => ζ ^ (N + 1) • b (k - 1 - N) (1 + N) :=
    funext fun N => by
      simp only [hb]
      rw [phi_eq_zero (s := -1) i (by simp; omega), map_zero, sub_zero]
  rw [hser, key, sub_add_cancel, ShiftKernel.dressed, ShiftKernel.swap_sum, (hcomm _ _).eq]
  congr 3
  funext m n
  exact ((hcomm _ _).sub_right (hcomm _ _)).eq.symm

omit K

/-- The raising currents given by the series have the recurrences of the contour integrals. -/
theorem raising_recurrences (hpe : IsCoprime p e)
    (hp : aeval (seqShift A) p (fun k => r₁ (x C q 1 i k)) = 0)
    (he : aeval (seqShift A) e (fun k => r₂ (x C q 1 i k)) = 0) {X : ℤ → A}
    (hX : ∀ k, X k = r₁ (x C q 1 i k) + (r₁ (phi C q (-1) i 0) * r₂ (x C q 1 i k) +
      RationalSeries.value (fun N : ℕ => ζ ^ (N + 1) •
        (r₁ (phi C q (-1) i (-1 - N)) * r₂ (x C q 1 i (k + 1 + N)))) ζ)) :
    aeval (seqShift A) e X = aeval (seqShift A) e (fun k => r₁ (x C q 1 i k)) ∧
      ∀ k, aeval (seqShift A) p X k = ∑ n ∈ range (p.natDegree + 1),
        aeval (seqShift A) p (fun k => r₁ (phi C q 1 i k)) (-n) * r₂ (x C q 1 i (k + n)) := by
  obtain ⟨K⟩ := exists_shiftKernel hpe
  obtain rfl := funext fun k => (hX k).trans (congrArg (_ + ·)
    (dressed_raising hcomm h₁ h₂ hq K hζ hp he k).symm)
  refine ⟨(map_add (aeval (seqShift A) e) _ _).trans ?_, fun k =>
    (congrFun (map_add (aeval (seqShift A) p) (fun k => r₁ (x C q 1 i k)) _) k).trans ?_⟩
  · rw [K.aeval_dressed_eq_zero he, add_zero]
  · rw [hp, zero_add, K.aeval_dressed (fun n hn => ?_) (fun n hn => ?_) ?_ he]
    · exact (map_sub (aeval (seqShift A) p) _ _).trans (sub_eq_zero.2 (aeval_phi_eq hq h₁ hp))
    · rw [phi_eq_zero i (by simpa using hn), map_zero]
    · rw [phi_eq_zero (s := -1) i (by simpa using hn), map_zero, sub_zero]

/-- The lowering currents given by the series have the recurrences of the contour integrals. -/
theorem lowering_recurrences (hpe : IsCoprime p e)
    (hp : aeval (seqShift A) p (fun k => r₁ (x C q (-1) i k)) = 0)
    (he : ∀ s, aeval (seqShift A) e (fun k => r₂ (x C q s i k)) = 0) {X : ℤ → A}
    (hX : ∀ k, X k = r₂ (x C q (-1) i k) + (r₁ (x C q (-1) i k) * r₂ (phi C q 1 i 0) +
      RationalSeries.value (fun N : ℕ => ζ ^ (N + 1) •
        (r₁ (x C q (-1) i (k - 1 - N)) * r₂ (phi C q 1 i (1 + N)))) ζ)) :
    aeval (seqShift A) p X = aeval (seqShift A) p (fun k => r₂ (x C q (-1) i k)) ∧
      ∀ k, aeval (seqShift A) e X k = ∑ n ∈ range (e.natDegree + 1),
        r₁ (x C q (-1) i (k + n)) * aeval (seqShift A) e (fun k => r₂ (phi C q 1 i k)) (-n) := by
  obtain ⟨K⟩ := exists_shiftKernel hpe
  obtain rfl := funext fun k => (hX k).trans (congrArg (_ + ·)
    (dressed_lowering hcomm h₁ h₂ hq K hζ hp (he 1) k).symm)
  refine ⟨(map_add (aeval (seqShift A) p) _ _).trans ?_, fun k =>
    (congrFun (map_add (aeval (seqShift A) e) (fun k => r₂ (x C q (-1) i k)) _) k).trans ?_⟩
  · rw [K.swap.aeval_dressed_eq_zero hp, add_zero]
  · rw [he, zero_add, K.swap.aeval_dressed (fun n hn => ?_) (fun n hn => ?_) ?_ hp]
    · refine sum_congr rfl fun n _ => ?_
      rw [aeval_seqShift_eq_sum, sum_mul, mul_sum]
      exact sum_congr rfl fun m _ => by rw [smul_mul_assoc, mul_smul_comm, (hcomm _ _).eq]
    · exact (map_sub (aeval (seqShift A) e) _ _).trans (sub_eq_zero.2 (aeval_phi_eq hq h₂ (he 1)))
    · rw [phi_eq_zero i (by simpa using hn), map_zero]
    · rw [phi_eq_zero (s := -1) i (by simpa using hn), map_zero, sub_zero]

end Hom

section Poles

/-- A two-sided sequence with a recurrence without the root `0` is zero if its terms from `0` on
are. -/
theorem eq_zero_of_natCast {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℤ → M} {g : ℂ[X]}
    (hg0 : g.coeff 0 ≠ 0) (hg : aeval (seqShift M) g c = 0) (hc : ∀ n : ℕ, c n = 0) : c = 0 := by
  have hall : ∀ n : ℕ, ∀ k : ℤ, -n ≤ k → c k = 0 := fun n => by
    induction n with
    | zero =>
      intro k hk
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by simpa using hk)
      exact hc m
    | succ n ih =>
      intro k hk
      have := congrFun hg k
      rw [aeval_seqShift_eq_sum, sum_range_succ', sum_eq_zero fun m _ => by
        rw [ih _ (by push_cast at hk ⊢; omega), smul_zero], zero_add] at this
      simpa [hg0] using this
  exact funext fun k => hall k.natAbs k (by omega)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]

/-- The currents of a module at a node have a recurrence whose roots are poles of the module. -/
theorem exists_recurrence (hc : ∀ v : V, cHalf C q 1 • v = v) (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) :
    ∃ p : ℂ[X], p.coeff 0 ≠ 0 ∧ (∀ z, p.eval z = 0 → z ∈ poleSet C q V) ∧
      ∀ s : ℤˣ, aeval (seqShift (Module.End ℂ V)) p
        (fun k => Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0 := by
  have key : ∀ s : ℤˣ, ∃ p : ℂ[X], p.coeff 0 ≠ 0 ∧ (∀ z, p.eval z = 0 → z ∈ poleSet C q V) ∧
      aeval (seqShift (Module.End ℂ V)) p
        (fun k => Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0 := fun s => by
    obtain ⟨g, hg0, hg⟩ := exists_isGeneratingPoly_x hc hq s 1
    simp only [Units.val_one, one_mul] at hg
    obtain ⟨P, K, hP, hpoles⟩ := exists_isAdapted (exists_isGeneratingPoly_xModeOp hc hq s)
    have hroot : ∀ z, (polesPoly P K).eval z = 0 → z ∈ P := fun z hz => by
      simp only [polesPoly, eval_prod, eval_pow, eval_sub, eval_X, eval_C] at hz
      obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.1 hz
      exact sub_eq_zero.1 (pow_eq_zero_iff'.1 hp0).1 ▸ hp
    have hsub : ∀ z ∈ P, z ∈ RationalSeries.poles (xModeOp C q V s i) := fun z hz =>
      hpoles ▸ mem_coe.2 hz
    refine ⟨polesPoly P K, fun h => (finite_poles_xModeOp hc hq s).2 (hsub 0 (hroot 0 ?_)),
      fun z hz => poles_xModeOp_subset s i (hsub z (hroot z hz)), eq_zero_of_natCast hg0 ?_ ?_⟩
    · rw [← coeff_zero_eq_eval_zero, h]
    · rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply,
        aeval_eq_zero_of_isGeneratingPoly (M := Module.End ℂ V) (c := fun k =>
          Algebra.lsmul ℂ ℂ V (x C q s i k)) hg, map_zero]
    · intro n
      rw [aeval_seqShift_apply, ← hP (X ^ n), evalSeq_X_pow_mul]
      simp [xModeOp]
  choose p hp0 hp hpx using key
  refine ⟨p 1 * p (-1), by simp [mul_coeff_zero, hp0], fun z hz => ?_, fun s => ?_⟩
  · rw [eval_mul, mul_eq_zero] at hz
    exact hz.elim (hp 1 z) (hp (-1) z)
  · rcases Int.units_eq_one_or s with rfl | rfl
    · rw [mul_comm, map_mul, Module.End.mul_apply, hpx, map_zero]
    · rw [map_mul, Module.End.mul_apply, hpx, map_zero]

end Poles

section Tensor

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U]
  [IsScalarTower ℂ (QuantumAffine C q) U]

variable (C q V) in
/-- The operator of `x^s_{i,k}` on a module. -/
def xOp (s : ℤˣ) (i : I) (k : ℤ) : Module.End ℂ V :=
  Algebra.lsmul ℂ ℂ V (x C q s i k)

/-- The value at `z` of the rational function with expansion `∑ a_l z ^ (-l)` at infinity. -/
def expansionValue {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℕ → M) (z : ℂ) : M :=
  a 0 + RationalSeries.value (fun l => a (l + 1)) z

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hcV : ∀ v : V, cHalf C q 1 • v = v)
  (hcW : ∀ w : W, cHalf C q 1 • w = w) (hq : (qPow C q i : ℂ) ^ 4 ≠ 1) {ζ : ℂˣ}
  (hd : Disjoint ((ζ : ℂ) • poleSet C q V) (poleSet C q W))
include hcV hcW hq hd

/-- The currents of the two factors at a node have coprime recurrences. -/
theorem exists_isCoprime_recurrences : ∃ p e : ℂ[X], IsCoprime p e ∧ p.coeff 0 ≠ 0 ∧ e.coeff 0 ≠ 0 ∧
    (∀ s : ℤˣ, aeval (seqShift (Module.End ℂ V)) p
      (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0) ∧
    ∀ s : ℤˣ, aeval (seqShift (Module.End ℂ W)) e
      (fun k => Algebra.lsmul ℂ ℂ W (x C q s i k)) = 0 := by
  obtain ⟨p, hp0, hp, hpx⟩ := exists_recurrence hcV hq
  obtain ⟨e, he0, he, hex⟩ := exists_recurrence hcW hq
  refine ⟨p.comp (Polynomial.C (ζ : ℂ)⁻¹ * X), e, ?_, by simpa using hp0, he0, fun s => ?_, hex⟩
  · refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun z => ?_
    by_contra! h
    simp only [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id, eval_comp,
      eval_mul, eval_C, eval_X] at h
    exact Set.disjoint_left.1 hd ⟨_, hp _ h.1, mul_inv_cancel_left₀ ζ.ne_zero z⟩ (he z h.2)
  · funext k
    rw [aeval_seqShift_comp (inv_ne_zero ζ.ne_zero)]
    simp only [smul_smul, ← mul_zpow, inv_mul_cancel₀ ζ.ne_zero, one_zpow, one_smul]
    rw [hpx, Pi.zero_apply, smul_zero]

omit hcW hq hd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- The central element acts trivially on the rotated first factor. -/
theorem leftAction_cHalf : leftAction C q V W ζ (cHalf C q 1) = 1 := by
  rw [leftAction, AlgHom.comp_apply, AlgHom.comp_apply, scaleAffine_cHalf,
    show Algebra.lsmul ℂ ℂ V (cHalf C q 1) = 1 from LinearMap.ext hcV, map_one]

omit hcV hq hd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] in
/-- The central element acts trivially on the second factor. -/
theorem rightAction_cHalf : rightAction C q V W (cHalf C q 1) = 1 := by
  rw [rightAction, AlgHom.comp_apply,
    show Algebra.lsmul ℂ ℂ W (cHalf C q 1) = 1 from LinearMap.ext hcW, map_one]

omit hcV hcW hq hd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- A recurrence of the currents of the rotated first factor is one of their action. -/
theorem aeval_leftAction_x {p : ℂ[X]} {s : ℤˣ} (hp : aeval (seqShift (Module.End ℂ V)) p
    (fun k => (ζ : ℂ) ^ k • Algebra.lsmul ℂ ℂ V (x C q s i k)) = 0) :
    aeval (seqShift (Module.End ℂ (V ⊗[ℂ] W))) p
      (fun k => leftAction C q V W ζ (x C q s i k)) = 0 := by
  simp only [leftAction_x]
  funext k
  exact (map_aeval_seqShift (Module.End.rTensorAlgHom ℂ V W).toLinearMap p _ k).symm.trans
    (by rw [hp, Pi.zero_apply, map_zero, Pi.zero_apply])

omit hcV hcW hq hd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] in
/-- A recurrence of the currents of the second factor is one of their action. -/
theorem aeval_rightAction_x {e : ℂ[X]} {s : ℤˣ} (he : aeval (seqShift (Module.End ℂ W)) e
    (fun k => Algebra.lsmul ℂ ℂ W (x C q s i k)) = 0) :
    aeval (seqShift (Module.End ℂ (V ⊗[ℂ] W))) e
      (fun k => rightAction C q V W (x C q s i k)) = 0 := by
  funext k
  exact (map_aeval_seqShift (Module.End.lTensorAlgHom ℂ W V).toLinearMap e
    (fun k => Algebra.lsmul ℂ ℂ W (x C q s i k)) k).symm.trans
      (by rw [he, Pi.zero_apply, map_zero, Pi.zero_apply])

omit hcV hcW hq hd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The product of a series on the first factor and an operator on the second. -/
theorem leftAction_phi_mul (s : ℤˣ) (n : ℤ) (b : QuantumAffine C q) :
    leftAction C q V W ζ (phi C q s i n) * rightAction C q V W b = (ζ : ℂ) ^ n •
      TensorProduct.map (Algebra.lsmul ℂ ℂ V (phi C q s i n)) (Algebra.lsmul ℂ ℂ W b) := by
  rw [leftAction_phi, map_smul, smul_mul_assoc]
  exact congrArg _ (TensorProduct.ext' fun _ _ => rfl)

omit hcV hcW hq hd [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- The product of a current on the first factor and an operator on the second. -/
theorem leftAction_x_mul (s : ℤˣ) (n : ℤ) (b : QuantumAffine C q) :
    leftAction C q V W ζ (x C q s i n) * rightAction C q V W b = (ζ : ℂ) ^ n •
      TensorProduct.map (xOp C q V s i n) (Algebra.lsmul ℂ ℂ W b) := by
  rw [leftAction_x, map_smul, smul_mul_assoc]
  exact congrArg _ (TensorProduct.ext' fun _ _ => rfl)

/-- The contour integrals of the raising operators are the expansion of the coproduct. -/
theorem eventually_raising (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dualDistrib ℂ V W (φ ⊗ₜ ψ)
      (((ζ : ℂ) ^ k • TensorProduct.map (xOp C q V 1 i k) 1 + expansionValue (fun l =>
        TensorProduct.map (phiOp C q V (-1) i l) (xOp C q W 1 i (k + l))) ζ :
          Module.End ℂ (V ⊗[ℂ] W)) (v ⊗ₜ w)) =
      (ζ : ℂ) ^ k * φ (x C q 1 i k • v) * ψ w +
        ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q W 1 i),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
            z ^ k * φ (psiField C q V i (z / ζ) v) *
              ψ (RationalSeries.value (xModeOp C q W 1 i) z w) := by
  obtain ⟨p, e, hpe, hp0, he0, hp, he⟩ := exists_isCoprime_recurrences hcV hcW hq hd
  obtain ⟨h1, h2⟩ := raising_recurrences (commute_leftAction_rightAction ζ) (leftAction_cHalf hcV)
    (rightAction_cHalf hcW) hq ζ.ne_zero hpe (aeval_leftAction_x (hp 1))
    (aeval_rightAction_x (he 1)) fun k => rfl
  refine (xPlus_of_recurrences hq hcV hpe he0 (hp 1) (he 1) h1 h2 k φ ψ v w).mono fun ε h => ?_
  rw [← h]
  refine congrArg (fun A : Module.End ℂ (V ⊗[ℂ] W) => dualDistrib ℂ V W (φ ⊗ₜ ψ) (A (v ⊗ₜ w)))
    (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg (RationalSeries.value · _)
      (funext fun N => ?_))))
  · rw [leftAction_x, map_smul]
    rfl
  · rw [leftAction_phi_mul, zpow_zero, one_smul]
    simp [phiOp, xOp]
  · rw [leftAction_phi_mul, smul_smul, ← zpow_natCast, ← zpow_add₀ ζ.ne_zero]
    have h1 : ((-1 : ℤˣ) : ℤ) * ((N + 1 : ℕ) : ℤ) = -1 - N := by push_cast; ring
    have h2 : k + ((N + 1 : ℕ) : ℤ) = k + 1 + N := by push_cast; ring
    have h3 : ((N + 1 : ℕ) : ℤ) + (-1 - N) = 0 := by push_cast; ring
    simp only [h3, zpow_zero, one_smul, phiOp, xOp, h1, h2]

/-- The contour integrals of the lowering operators are the expansion of the coproduct. -/
theorem eventually_lowering (k : ℤ) (φ : Module.Dual ℂ V) (ψ : Module.Dual ℂ W) (v : V) (w : W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dualDistrib ℂ V W (φ ⊗ₜ ψ)
      ((TensorProduct.map 1 (xOp C q W (-1) i k) + (ζ : ℂ) ^ k • expansionValue (fun l =>
        TensorProduct.map (xOp C q V (-1) i (k - l)) (phiOp C q W 1 i l)) ζ :
          Module.End ℂ (V ⊗[ℂ] W)) (v ⊗ₜ w)) =
      φ v * ψ (x C q (-1) i k • w) +
        ∑ᶠ p ∈ RationalSeries.poles (xModeOp C q V (-1) i),
          (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(ζ * p, ε),
            z ^ k * (ζ : ℂ)⁻¹ * φ (RationalSeries.value (xModeOp C q V (-1) i) (z / ζ) v) *
              ψ (psiField C q W i z w) := by
  obtain ⟨p, e, hpe, hp0, he0, hp, he⟩ := exists_isCoprime_recurrences hcV hcW hq hd
  obtain ⟨h1, h2⟩ := lowering_recurrences (commute_leftAction_rightAction ζ) (leftAction_cHalf hcV)
    (rightAction_cHalf hcW) hq ζ.ne_zero hpe (aeval_leftAction_x (hp (-1)))
    (fun s => aeval_rightAction_x (he s)) fun k => rfl
  refine (xMinus_of_recurrences hq hcW hpe hp0 (hp (-1)) he h1 h2 k φ ψ v w).mono fun ε h => ?_
  rw [← h, expansionValue, smul_add]
  refine congrArg (fun A : Module.End ℂ (V ⊗[ℂ] W) => dualDistrib ℂ V W (φ ⊗ₜ ψ) (A (v ⊗ₜ w)))
    (congrArg₂ (· + ·) (TensorProduct.ext' fun _ _ => rfl) (congrArg₂ (· + ·) ?_ ?_))
  · rw [leftAction_x_mul]
    simp [phiOp]
  · refine (value_map (LinearMap.lsmul_injective (zpow_ne_zero k ζ.ne_zero)) _ _).symm.trans
      (congrArg (RationalSeries.value · _) (funext fun N => ?_))
    have h1 : ((1 : ℤˣ) : ℤ) * ((N + 1 : ℕ) : ℤ) = 1 + N := by push_cast; ring
    have h2 : k - ((N + 1 : ℕ) : ℤ) = k - 1 - N := by push_cast; ring
    have h3 : ((N + 1 : ℕ) : ℤ) + (k - 1 - N) = k := by push_cast; ring
    rw [leftAction_x_mul, smul_smul, ← zpow_natCast, ← zpow_add₀ ζ.ne_zero]
    simp only [h3, phiOp, h1, h2]
    rfl

omit hcV hcW hq hd [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- An operator is given by its matrix coefficients. -/
theorem forall_eventually_iff {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} {a : QuantumAffine C q}
    {X : Module.End ℂ (V ⊗[ℂ] W)} {J : Module.Dual ℂ V → Module.Dual ℂ W → V → W → ℝ → ℂ}
    (hX : ∀ φ ψ v w, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (X (v ⊗ₜ w)) = J φ ψ v w ε) :
    (∀ φ ψ v w, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dualDistrib ℂ V W (φ ⊗ₜ ψ) (e.symm (a • e (v ⊗ₜ w))) = J φ ψ v w ε) ↔
      ∀ t, a • e t = e (X t) := by
  refine ⟨fun h t => ?_, fun h φ ψ v w => by simpa only [h, e.symm_apply_apply] using hX φ ψ v w⟩
  rw [← e.symm_apply_eq]
  refine LinearMap.congr_fun (f := e.symm.toLinearMap ∘ₗ Algebra.lsmul ℂ ℂ U a ∘ₗ e.toLinearMap)
    (TensorProduct.ext' fun v w => eq_of_dualDistrib_eq fun φ ψ => ?_) t
  obtain ⟨ε, h1, h2⟩ := ((h φ ψ v w).and (hX φ ψ v w)).exists
  exact h1.trans h2.symm

omit hq in
/-- **The deformed Drinfeld coproduct.**  The raising operators act on `V ⊗_ζ W` by the series
`ζ ^ k x^+_{i,k} ⊗ 1 + ∑ ζ ^ (-l) φ^-_{i,-l} ⊗ x^+_{i,k+l}` and the lowering ones by
`1 ⊗ x^-_{i,k} + ∑ ζ ^ (k-l) x^-_{i,k-l} ⊗ φ^+_{i,l}`, over `l ≥ 0`, which are the expansions at
infinity of rational functions of `ζ`. -/
theorem isDrinfeldTensor_iff_coproduct (hq : ¬IsOfFinOrder q) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) :
    IsDrinfeldTensor C q ζ e ↔ (∀ u : U, cHalf C q 1 • u = u) ∧
      (∀ (s : ℤˣ) i (m : ℕ) v w, phi C q s i ((s : ℤ) * m) • e (v ⊗ₜ w) =
        e (∑ p ∈ Finset.range (m + 1),
          (ζ : ℂ) ^ ((s : ℤ) * p) • (phiOp C q V s i p v ⊗ₜ phiOp C q W s i (m - p) w))) ∧
      (∀ i (k : ℤ) t, x C q 1 i k • e t =
        e (((ζ : ℂ) ^ k • TensorProduct.map (xOp C q V 1 i k) 1 + expansionValue (fun l =>
          TensorProduct.map (phiOp C q V (-1) i l) (xOp C q W 1 i (k + l))) ζ :
            Module.End ℂ (V ⊗[ℂ] W)) t)) ∧
      ∀ i (k : ℤ) t, x C q (-1) i k • e t =
        e ((TensorProduct.map 1 (xOp C q W (-1) i k) + (ζ : ℂ) ^ k • expansionValue (fun l =>
          TensorProduct.map (xOp C q V (-1) i (k - l)) (phiOp C q W 1 i l)) ζ :
            Module.End ℂ (V ⊗[ℂ] W)) t) := by
  have hq' (i : I) : (qPow C q i : ℂ) ^ 4 ≠ 1 := fun h => hq <| isOfFinOrder_iff_pow_eq_one.2
    ⟨C.d i * 4, Nat.mul_pos (C.d_pos i) four_pos, by
      rw [pow_mul]
      exact Units.ext h⟩
  have hp i k := forall_eventually_iff (e := e) (a := x C q 1 i k)
    (eventually_raising hcV hcW (hq' i) hd k)
  have hm i k := forall_eventually_iff (e := e) (a := x C q (-1) i k)
    (eventually_lowering hcV hcW (hq' i) hd k)
  exact ⟨fun h => ⟨h.cHalf_smul, h.phi_apply, fun i k => (hp i k).1 (h.xPlus_apply i k),
      fun i k => (hm i k).1 (h.xMinus_apply i k)⟩,
    fun ⟨hU, hphi, hplus, hminus⟩ => ⟨⟨inferInstance, inferInstance⟩, ⟨hcV, hcW⟩, hd, hU, hphi,
      fun i k => (hp i k).2 (hplus i k), fun i k => (hm i k).2 (hminus i k)⟩⟩

end Tensor

end Checks.QuantumAffine
