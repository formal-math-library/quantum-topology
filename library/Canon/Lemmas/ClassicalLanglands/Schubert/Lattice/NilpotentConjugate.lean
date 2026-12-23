/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Codirection
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.JordanParts
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Triangular

/-!
# Nilpotent tangent vectors over any field

Let `v` be a tangent vector of a split reductive group with values in a field `K` of characteristic
zero, not necessarily closed, and let its matrix be nilpotent. Then `v` is conjugate over `K` to a
combination of positive root vectors. The loop `exp (- v / t)` is a product of a loop of the Borel
subgroup and of an arc, and its derivative compares `v` with the velocity of the first factor.

## Main results

* `HopfAlgebra.WeightRep.exists_iterate_eq_zero`: nilpotent matrices have locally nilpotent
  invariant derivations.
* `HopfAlgebra.exists_tangentAdjoint_eq_sum`: the conjugation.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open Matrix WithConv
open scoped LaurentSeries PowerSeries TensorProduct
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

section

variable {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  (ξ : PointDerivation k H)

include hc in
/-- The invariant derivation of a point derivation on a matrix of coefficients. -/
theorem invariantDerivation_comatrix (i j : Fin n) :
    invariantDerivation k H ξ (c i j) =
      ∑ l, PointDerivation.toForm k H ξ (c l j) • c i l := by
  rw [invariantDerivation_apply]
  change TensorProduct.rid k H ((PointDerivation.toForm k H ξ).lTensor H
    (Coalgebra.comul (R := k) (c i j))) = _
  rw [hc.1]
  simp

include hc in
/-- Iterates of an invariant derivation on a matrix of coefficients. -/
theorem iterate_invariantDerivation_comatrix (m : ℕ) (i j : Fin n) :
    (invariantDerivation k H ξ)^[m] (c i j) =
      ∑ l, ((Matrix.of fun i j ↦ PointDerivation.toForm k H ξ (c i j)) ^ m) l j • c i l := by
  induction m with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, pow_succ']
    simp only [Derivation.map_smul, invariantDerivation_comatrix hc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_comm]

end

/-- A point derivation with a nilpotent matrix has a locally nilpotent invariant derivation. -/
theorem WeightRep.exists_iterate_eq_zero {X : Type*} [AddCommGroup X]
    {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n) {ξ : PointDerivation k H}
    (hξ : IsNilpotent (V.formMat (toConv (PointDerivation.toForm k H ξ)))) (f : H) :
    ∃ m, (invariantDerivation k H ξ)^[m] f = 0 := by
  have key {m m' : ℕ} {f : H} (hle : m ≤ m') (h : (invariantDerivation k H ξ)^[m] f = 0) :
      (invariantDerivation k H ξ)^[m'] f = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hle
    rw [Function.iterate_add_apply, h, iterate_map_zero]
  have hf : f ∈ Algebra.adjoin k _ := V.adjoin_eq_top ▸ Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨m, hm⟩ := hξ
    refine ⟨m, ?_⟩
    rcases hf with ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩
    · rw [iterate_invariantDerivation_comatrix V.isComatrix]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [show (Matrix.of fun i j ↦ PointDerivation.toForm k H ξ (V.c i j)) ^ m = 0 from hm]
      exact zero_smul _ _
    · have h := iterate_invariantDerivation_comatrix V.isComatrix.transpose_antipode ξ m j i
      refine h.trans (Finset.sum_eq_zero fun l _ ↦ ?_)
      have h1 : (Matrix.of fun i j ↦ PointDerivation.toForm k H ξ (antipode k (V.c j i))) =
          -(V.formMat (toConv (PointDerivation.toForm k H ξ))).transpose := by
        ext i j
        exact V.toForm_antipode_c ξ j i
      rw [h1, neg_pow, ← Matrix.transpose_pow, hm]
      simp
  | algebraMap r => exact ⟨1, Derivation.map_algebraMap _ r⟩
  | add f g _ _ hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨m', hm'⟩ := hg
    refine ⟨max m m', ?_⟩
    rw [iterate_map_add, key (le_max_left _ _) hm, key (le_max_right _ _) hm', add_zero]
  | mul f g _ _ hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨m', hm'⟩ := hg
    refine ⟨m + m', ?_⟩
    rw [Derivation.iterate_apply_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases le_or_gt m p.1 with h | h
    · rw [key h hm, zero_mul, smul_zero]
    · rw [key (by omega : m' ≤ p.2) hm', mul_zero, smul_zero]

variable [CharZero k]

/-- The derivative of the exponential of a nilpotent vector. -/
theorem WeightRep.map_mat_expCurve {X : Type*} [AddCommGroup X]
    {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n) {ξ : PointDerivation k H}
    (hξ : ∀ f, ∃ m, (invariantDerivation k H ξ)^[m] f = 0) {R : Type*} [CommRing R] [Algebra k R]
    (d : Derivation k R R) (z : R) :
    (V.mat (rootPoint (expCurve ξ hξ) z)).map d =
      d z • (V.mat (rootPoint (expCurve ξ hξ) z) *
        (V.formMat (toConv (PointDerivation.toForm k H ξ))).map (algebraMap k R)) := by
  ext i j : 1
  have h (l : Fin n) : V.mat (rootPoint (expCurve ξ hξ) z) i l =
    Polynomial.aeval z (expCurve ξ hξ (V.c i l)) := rfl
  simp only [Matrix.map_apply, h, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Derivation.map_aeval, ← expCurve_invariantDerivation,
    invariantDerivation_comatrix V.isComatrix, map_sum, map_sum, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, map_smul, Algebra.smul_def, mul_comm]
  rfl

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) (b : D.P.Base) [D.P.IsReduced] [Module.Finite ℤ X]

/-- **Nilpotent vectors raise weights after a conjugation**, over any field. -/
theorem WeightRep.exists_isAbove_conj [Finite ι] {ξ : PointDerivation k H}
    (hξ : IsNilpotent (V.formMat (toConv (PointDerivation.toForm k H ξ)))) :
    ∃ g : Points k H k, ∀ l m, (V.mat g * V.formMat (toConv (PointDerivation.toForm k H ξ)) *
      V.mat g⁻¹) l m ≠ 0 → V.IsAbove b l m := by
  have hnil := V.exists_iterate_eq_zero hξ
  set M := V.formMat (toConv (PointDerivation.toForm k H ξ)) with hM
  let z : k⸨X⸩ := HahnSeries.single (-1) (-1)
  let u : LoopGroup k H k := rootPoint (expCurve ξ hnil) z
  have hU := V.map_mat_expCurve hnil (LaurentSeries.derivationT k k) z
  have hz : LaurentSeries.derivationT k k z = HahnSeries.single (-2) 1 := by
    rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single]
    simp
  have : Infinite k := .of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  obtain ⟨n₁, hn, y, h, hu⟩ := D.exists_loopUnipotent_mul b u
  obtain ⟨hN, hN'⟩ := V.isUnitriangular_mat b hn
  refine ⟨ArcGroup.reduction k H h, fun l m hlm ↦ ?_⟩
  by_contra hab
  let δ := LaurentSeries.derivationT k k
  let a := V.mat (ArcGroup.toLoopGroup k H k h)
  let a' := V.mat (ArcGroup.toLoopGroup k H k h)⁻¹
  let t := V.mat (D.tpow (ofAdd y))
  let t' := V.mat (D.tpow (ofAdd y))⁻¹
  have ha : a * a' = 1 := V.mat_mul_inv _
  have ht : t' * t = 1 := V.mat_inv_mul _
  have key : HahnSeries.single (-2) (1 : k) • (a * M.map (algebraMap k k⸨X⸩) * a') =
      t' * (V.mat n₁⁻¹ * (V.mat n₁).map δ) * t + t' * t.map δ + a.map δ * a' := by
    have h1 : V.mat (rootPoint (expCurve ξ hnil) z) = V.mat n₁ * t * a := by
      rw [← V.mat_mul, ← V.mat_mul]
      exact congrArg V.mat hu
    rw [h1, hz, LaurentSeries.map_derivationT_mul, LaurentSeries.map_derivationT_mul] at hU
    have h2 := congrArg (t' * V.mat n₁⁻¹ * · * a') hU
    have e1 (x : Matrix (Fin n) (Fin n) k⸨X⸩) : V.mat n₁⁻¹ * (V.mat n₁ * x) = x := by
      rw [← mul_assoc, V.mat_inv_mul, one_mul]
    have e2 (x : Matrix (Fin n) (Fin n) k⸨X⸩) : t' * (t * x) = x := by
      rw [← mul_assoc, ht, one_mul]
    simp only [mul_add, add_mul, mul_assoc, ha, mul_one, e1, e2, smul_mul_assoc,
      mul_smul_comm] at h2
    simp only [mul_assoc]
    exact h2.symm
  have ha₀ : a = (V.mat h).map (HahnSeries.ofPowerSeries ℤ k) := rfl
  have ha₁ : a' = (V.mat h⁻¹).map (HahnSeries.ofPowerSeries ℤ k) := by
    change V.mat (ArcGroup.toLoopGroup k H k h)⁻¹ = _
    rw [← map_inv]
    rfl
  have hda : a.map δ = ((V.mat h).map (PowerSeries.derivative k)).map
      (HahnSeries.ofPowerSeries ℤ k) := by
    ext i j : 1
    exact LaurentSeries.derivationT_coe (V.mat h i j)
  have h3 := congrArg (fun x ↦ (x l m).coeff (-2)) key
  have h4 : (HahnSeries.single (-2) (1 : k) • (a * M.map (algebraMap k k⸨X⸩) * a')) l m =
      HahnSeries.single (-2) (1 : k) * HahnSeries.ofPowerSeries ℤ k
        ((V.mat h * M.map (algebraMap k k⟦X⟧) * V.mat h⁻¹) l m) := by
    rw [Matrix.smul_apply, smul_eq_mul, ha₀, ha₁, show M.map (algebraMap k k⸨X⸩) =
      (M.map (algebraMap k k⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ k) from ?_, ← Matrix.map_mul,
      ← Matrix.map_mul, Matrix.map_apply]
    ext i j : 1
    simp [HahnSeries.algebraMap_apply']
  have ht₀ : t = diagonal fun i ↦ HahnSeries.single (V.exps y i) 1 := V.mat_tpow y
  have ht₁ : t' = diagonal fun i ↦ HahnSeries.single (V.exps (-y) i) 1 := by
    change V.mat (D.tpow (ofAdd y))⁻¹ = _
    rw [← map_inv]
    exact V.mat_tpow (-y)
  have h5 : (t' * (V.mat n₁⁻¹ * (V.mat n₁).map δ) * t) l m = 0 := by
    have h0 : (V.mat n₁⁻¹ * (V.mat n₁).map δ) l m = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_contra hp
      have h1 : V.mat n₁ p m ≠ 0 := fun h1 ↦ right_ne_zero_of_mul hp (by
        rw [Matrix.map_apply, h1, map_zero])
      rcases hN.1 p m h1 with rfl | h1
      · refine right_ne_zero_of_mul hp ?_
        rw [Matrix.map_apply, hN.2]
        simp
      · rcases hN'.1 l p (left_ne_zero_of_mul hp) with rfl | h2
        · exact hab h1
        · exact hab (h2.trans V b h1)
    rw [ht₀, ht₁, mul_diagonal, diagonal_mul, h0, mul_zero, zero_mul]
  have h6 : ((t' * t.map δ) l m).coeff (-2) = 0 := by
    rw [ht₁, diagonal_mul, ht₀, Matrix.map_apply, diagonal_apply]
    split_ifs with hl
    · rw [LaurentSeries.derivationT_apply, LaurentSeries.derivative_apply,
        LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      refine HahnSeries.coeff_single_of_ne ?_
      subst hl
      simp only [exps, map_neg]
      omega
    · rw [map_zero, mul_zero, HahnSeries.coeff_zero]
  have h7 : ((a.map δ * a') l m).coeff (-2) = 0 := by
    rw [hda, ha₁, ← Matrix.map_mul]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))
  simp only [Matrix.add_apply, HahnSeries.coeff_add, h5, h6, h7, h4] at h3
  refine hlm ?_
  have h8 : V.mat (ArcGroup.reduction k H h) * M * V.mat (ArcGroup.reduction k H h)⁻¹ =
      (V.mat h * M.map (algebraMap k k⟦X⟧) * V.mat h⁻¹).map PowerSeries.constantCoeff := by
    rw [Matrix.map_mul, Matrix.map_mul, ← map_inv]
    congr 2
  rw [h8, Matrix.map_apply]
  rw [HahnSeries.coeff_single_mul, sub_self, one_mul, PowerSeries.coeff_coe] at h3
  simpa using h3

open WeightRep in
/-- **A nilpotent tangent vector is conjugate to a combination of positive root vectors**, over
every field that contains the ground field. -/
theorem exists_tangentAdjoint_eq_sum [Fintype ι] {K : Type u} [Field K] [Algebra k K]
    {v : tangentSpace k H K} (hv : IsNilpotent (V.tangentMat v)) :
    ∃ (g : Points k H K) (a : ι → K), (∀ i, ¬ b.IsPos i → a i = 0) ∧
      tangentAdjoint g v = ∑ i, a i • (D.isRootHom i).rootTangent K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨D', hP, hT⟩ := D.exists_extension K
  obtain ⟨V', hc, hχ⟩ : ∃ V' : WeightRep D'.torus n, V'.c = (fun i j ↦ 1 ⊗ₜ V.c i j) ∧
      V'.χ = V.χ := by
    rw [hT]
    exact ⟨V.extension K, rfl, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : D'.P.Base, ∀ i, b'.IsPos i ↔ b.IsPos i := by
    rw [hP]
    exact ⟨b, fun _ ↦ Iff.rfl⟩
  have : D'.P.IsReduced := hP ▸ inferInstance
  have hM : V'.formMat (toConv (PointDerivation.toForm K _ (tangentDerivation K v))) =
      V.tangentMat v := by
    ext i j
    simp [formMat_apply, hc, tangentDerivation, tangentMat_apply]
  obtain ⟨g, hg⟩ := V'.exists_isAbove_conj b' (ξ := tangentDerivation K v) (hM ▸ hv)
  have hmat (g : Points K (K ⊗[k] H) K) : V.mat (extensionPoints H K K g) = V'.mat g := by
    ext i j
    rw [mat_apply, mat_apply, hc]
    rfl
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have hr' (l m : Fin n) (h : V.tangentMat (tangentAdjoint (extensionPoints H K K g) v) l m ≠ 0) :
      V.exps r m < V.exps r l := by
    rw [V.tangentMat_tangentAdjoint, ← map_inv, hmat, hmat, ← hM] at h
    have h1 := (hg l m h).2 r fun i hi ↦ hP ▸ hr i ((hb' i).1 hi)
    rwa [exps, exps, hχ, hP] at h1
  obtain ⟨s, a, hu⟩ := exists_eq_torusTangent_add_sum (D := D)
    (tangentAdjoint (extensionPoints H K K g) v)
  refine ⟨extensionPoints H K K g, fun i ↦ if b.IsPos i then a i else 0, fun i hi ↦ if_neg hi,
    V.tangentMat_injective ?_⟩
  have hneg (i : ι) (hi : ¬ b.IsPos i) : D.P.root' i r < 0 := by
    let := D.P.indexNeg
    have h := hr _ ((RootPairing.Base.IsPos.or_neg b i).resolve_left hi)
    simpa [RootPairing.root'] using h
  have hE (i : ι) (l m : Fin n) (h : V.tangentMat ((D.isRootHom i).rootTangent K) l m ≠ 0) :
      V.exps r l - V.exps r m = D.P.root' i r := by
    rw [exps, exps, ← LinearMap.sub_apply, ← map_sub, V.sub_eq_root_of_tangentMat_ne_zero h]
  have hE' (i : ι) (l m : Fin n) (hi : b.IsPos i ↔ ¬ V.exps r m < V.exps r l) :
      V.tangentMat ((D.isRootHom i).rootTangent K) l m = 0 := by
    by_contra h
    have h1 := hE i l m h
    by_cases hp : b.IsPos i
    · have := hr i hp
      exact hi.1 hp (by omega)
    · have := hneg i hp
      exact hp (hi.2 (by omega))
  ext l m
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul]
  by_cases hlm : V.exps r m < V.exps r l
  · rw [hu, map_add, V.tangentMat_torusTangent, Matrix.add_apply,
      diagonal_apply_ne _ fun h ↦ hlm.ne (by rw [h]), zero_add, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hi
    · rfl
    · rw [hE' i l m (iff_of_false hi (not_not.2 hlm)), mul_zero]
  · rw [Finset.sum_eq_zero fun i _ ↦ ?_]
    · exact not_not.1 fun h ↦ hlm (hr' l m h)
    · split_ifs with hi
      · rw [hE' i l m (iff_of_true hi hlm), mul_zero]
      · rfl

end HopfAlgebra
