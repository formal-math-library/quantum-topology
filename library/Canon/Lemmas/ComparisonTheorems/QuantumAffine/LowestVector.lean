import Canon.Lemmas.ComparisonTheorems.QuantumAffine.HalfLoop
import Canon.Lemmas.QuantumAffine.Borel.DegreeTwo

/-!
# The lowest vector of half of a quantum affine algebra

Along a path to the highest root `θ` the lowering operators carry `x⁻_{j,1}` to a vector `Z` of
weight `-θ` killed by all of them.  The element `e₀ = Z k_θ⁻¹` commutes with the `x⁻_{i,0}` and
satisfies the Serre relations with the `x⁺_{i,0}`.

## Main definitions

* `ComparisonTheorems.QuantumAffine.HalfLoop.lowest`: the vector `Z`.
* `ComparisonTheorems.QuantumAffine.HalfLoop.eZero`: the element `e₀`.

## Main statements

* `ComparisonTheorems.QuantumAffine.HalfLoop.x_neg_mul_eZero`
* `ComparisonTheorems.QuantumAffine.HalfLoop.qSerre_x_eZero`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace ComparisonTheorems.QuantumAffine.HalfLoop

variable {I : Type} [Fintype I] [DecidableEq I] {A : Type*} [Ring A] [Algebra ℂ A]

/-- The vector at the end of a path. -/
noncomputable def lowest (K : (I → ℤ) → Aˣ) (x : ℤˣ → I → ℕ → A) (l : List I) (j : I) : A :=
  l.foldr (fun i => ⇑(adLower (x (-1) i 0) (K (Pi.single i 1)))) (x (-1) j 1)

/-- The generator of the node zero. -/
noncomputable def eZero (K : (I → ℤ) → Aˣ) (x : ℤˣ → I → ℕ → A) (l : List I) (j : I) : A :=
  lowest K x l j * ((K (pathSum l j))⁻¹ : Aˣ)

omit [Fintype I] in
/-- The vector from the generator. -/
theorem eZero_mul (K : (I → ℤ) → Aˣ) (x : ℤˣ → I → ℕ → A) (l : List I) (j : I) :
    eZero K x l j * K (pathSum l j) = lowest K x l j := Units.inv_mul_cancel_right _ _

variable {C : CartanDatum I} {q : ℂˣ} {K : (I → ℤ) → Aˣ} {x : ℤˣ → I → ℕ → A} {h : I → ℕ → A}
  (H : HalfLoop C q K x h)
include H

/-- The monomials of the multiples of a weight. -/
theorem K_zsmul (n : ℤ) (μ : I → ℤ) : K (n • μ) = K μ ^ n :=
  (MonoidHom.mk' (fun μ : Multiplicative (I → ℤ) => K μ.toAdd) fun a b => H.K_add a.toAdd
    b.toAdd).map_zpow (Multiplicative.ofAdd μ) n

/-- A monomial past a weight vector. -/
theorem K_mul_of_mem {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1)) μ) (ν : I → ℤ) :
    (K ν : A) * y = ((q ^ C.form ν (C.toWeight μ) : ℂˣ) : ℂ) • (y * K ν) := by
  induction ν using Pi.single_induction with
  | zero => simp [H.K_zero, C.form_zero_left]
  | add f g hf hg =>
    rw [H.K_add, Units.val_mul, mul_assoc, hg, mul_smul_comm, ← mul_assoc, hf, smul_mul_assoc,
      smul_smul, mul_assoc, C.form_add_left, zpow_add, Units.val_mul, mul_comm]
  | single i n =>
    have hs : (Pi.single i n : I → ℤ) = n • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, H.K_zsmul, units_zpow_mul (mem_adWeight.1 hy i) n, qPow, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, C.form_smul_left, C.form_single_left, mul_comm n, mul_assoc]

variable (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
  (hind : C.IsIndecomposable) {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hC hq hind hpath

/-- The weight of the lowest vector, and its lowering. -/
theorem lowest_mem : lowest K x l j ∈ DegreeOne.part
        (fun i => adRaise (x 1 i 0) (K (Pi.single i 1)))
        (fun i => adLower (x (-1) i 0) (K (Pi.single i 1))) (fun i => x (-1) i 1)
        (-C.highestRoot) ∧
      lowest K x l j ∈ adWeight C (qPow C q) (fun i => K (Pi.single i 1)) (-C.highestRoot) ∧
      ∀ i, adLower (x (-1) i 0) (K (Pi.single i 1)) (lowest K x l j) = 0 := by
  have D := H.degreeOne hC hq
  have h1 := foldr_mem_part D j l
  rw [hpath.2] at h1
  exact ⟨h1, adIntegrable_le _ (D.part_le _ h1), F_foldr_eq_zero D hC hind hpath⟩

/-- `x⁻_{i,0}` and `e₀` commute. -/
theorem x_neg_mul_eZero (i : I) : Commute (x (-1) i 0) (eZero K x l j) := by
  obtain ⟨-, hZ, hlow⟩ := H.lowest_mem hC hq hind hpath
  have h := (adLower_eq_zero_iff hZ i _).1 (hlow i)
  have hk := H.K_x (-pathSum l j) (-1) i 0
  rw [hpath.2] at hk
  simp only [CartanDatum.toWeight_neg, Pi.neg_apply, neg_neg, Units.val_neg, Units.val_one,
    neg_mul_neg, one_mul] at h hk
  rw [eZero, hpath.2, ← H.K_neg, Commute, SemiconjBy, ← mul_assoc, h, smul_mul_assoc, mul_assoc,
    mul_assoc, hk, mul_smul_comm]

/-- **The Serre relation of `x⁺_{i,0}` and `e₀`.** -/
theorem qSerre_x_eZero (i : I) {n : ℕ} (hn : C.toWeight C.highestRoot i = n) :
    qSerre ℂ (qPow C q i) (n + 1) (x 1 i 0) (eZero K x l j) = 0 := by
  obtain ⟨hmem, hZw, hlow⟩ := H.lowest_mem hC hq hind hpath
  have D := H.degreeOne hC hq
  have hg : (K (Pi.single i 1) : A) * x 1 i 0 =
      ((qPow C q i ^ (2 : ℤ) : ℂˣ) : ℂ) • (x 1 i 0 * K (Pi.single i 1)) := by
    simpa [C.cartan_diag] using H.chevalleyTriples.k_mul_e i i
  have hKe : (K (pathSum l j) : A) * x 1 i 0 =
      ((qPow C q i ^ (n : ℤ) : ℂˣ) : ℂ) • (x 1 i 0 * K (pathSum l j)) := by
    have h := H.K_x (pathSum l j) 1 i 0
    rwa [Units.val_one, one_mul, hpath.2, hn, ← hpath.2] at h
  have hkill : (adRaise (x 1 i 0) (K (Pi.single i 1)) ^ (n + 1)) (lowest K x l j) = 0 := by
    by_cases hZ0 : lowest K x l j = 0
    · rw [hZ0, map_zero]
    obtain ⟨p, hp, -, hp1⟩ := (D.string_part i).symm.ev_nonneg_of_raise_eq_zero (hq i) hmem hZ0
      (hlow i)
    simp only [AddMonoidHom.neg_apply, corootHom_apply, CartanDatum.toWeight_neg, Pi.neg_apply,
      neg_neg, hn] at hp
    rwa [Int.natCast_inj.1 hp]
  rw [← eZero_mul, adRaise_pow_mul (qPow C q i) _ n hg hKe] at hkill
  exact (Units.mul_left_eq_zero _).1 hkill

end ComparisonTheorems.QuantumAffine.HalfLoop
