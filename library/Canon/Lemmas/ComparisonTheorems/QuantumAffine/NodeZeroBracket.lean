import Canon.Lemmas.ComparisonTheorems.QuantumAffine.NodeZeroRelations
import Canon.Lemmas.QuantumAffine.LoopExistence.RootTriples

/-!
# The commutator of the generators of the node `0` of a quantum affine algebra

Let `a`, `b` be the root vectors built from `x⁻_{j,1}` and `x⁺_{j,-1}` along a path to a positive
root `β`. For a suitable path `[a, b] = λ (c k_β⁻¹ - c⁻¹ k_β)` in the quantum affine algebra, with
its central element `c`. At the highest root this is the relation of the node `0` of the extended
Dynkin diagram.

## Main statements

* `ComparisonTheorems.QuantumAffine.exists_root_commutator`: the commutator of two root vectors.
* `ComparisonTheorems.QuantumAffine.exists_eZero_commutator`: the relation of the node `0`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **The bottom of a string.** A positive root that is not simple is `β + M α_i` for a positive
root `β` at which the string of `α_i` starts. -/
theorem exists_string_bottom (hC : C.IsFiniteType) {γ : I → ℤ} (hγ : γ ∈ C.roots) (hnn : 0 ≤ γ)
    (hs : ∀ i, γ ≠ Pi.single i 1) :
    ∃ (β : I → ℤ) (i : I) (M : ℕ), γ = β + (M : ℤ) • Pi.single i 1 ∧ 0 < M ∧
      (M : ℤ) ≤ -C.toWeight β i ∧ 0 ≤ β ∧ (∀ m ≤ M, β + (m : ℤ) • Pi.single i 1 ∈ C.roots) ∧
      β - Pi.single i 1 ∉ C.roots ∧ ∃ a, a ≠ i ∧ 0 < β a := by
  classical
  have hγ0 : γ ≠ 0 := CartanDatum.ne_zero_of_mem_roots hγ
  obtain ⟨i, hi⟩ : ∃ i, 0 < C.toWeight γ i := by
    by_contra h
    push Not at h
    refine (hC γ hγ0).not_ge (Finset.sum_nonpos fun i _ => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (hnn i)
      (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i))
  obtain ⟨a, hai, haγ⟩ : ∃ a, a ≠ i ∧ 0 < γ a := by
    by_contra h
    push Not at h
    have hγi : γ = γ i • Pi.single i 1 := funext fun a => by
      rcases eq_or_ne a i with rfl | ha
      · simp
      · simp [Pi.single_eq_of_ne ha, le_antisymm (h a ha) (hnn a)]
    rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots (hγi ▸ hγ) with h1 | h1
    · exact hs i (by rw [hγi, h1, one_smul])
    · have := hnn i; simp [h1] at this
  set α : I → ℤ := Pi.single i 1 with hα
  have hval : ∀ m : ℤ, (γ - m • α) a = γ a := fun m => by simp [hα, Pi.single_eq_of_ne hai]
  have hpos : ∀ m : ℤ, γ - m • α ∈ C.roots → 0 ≤ γ - m • α := fun m hm =>
    (hC.nonneg_or_nonpos_of_mem_roots hm).resolve_right fun h =>
      (haγ.trans_eq (hval m).symm).not_ge (h a)
  have hex : ∃ m : ℕ, γ - ((m : ℤ) + 1) • α ∉ C.roots :=
    ⟨(γ i).toNat, fun h => by
      have := hpos _ h i
      simp [hα] at this⟩
  set M := Nat.find hex with hM
  have hin : ∀ m ≤ M, γ - (m : ℤ) • α ∈ C.roots := fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simpa using hγ
    · have h := not_not.1 (Nat.find_min hex (m := m - 1) (by omega))
      rwa [Nat.cast_sub h0, Nat.cast_one, sub_add_cancel] at h
  have hle : C.toWeight γ i ≤ M := by
    by_contra h
    refine Nat.find_spec hex ?_
    have := sub_smul_single_mem_roots hC hγ i (fun t h => ?_) (t := M + 1) (by push_cast; omega)
    · exact_mod_cast this
    · have := congrFun h a
      simp [Pi.single_eq_of_ne hai] at this
      omega
  refine ⟨γ - (M : ℤ) • α, i, M, (sub_add_cancel _ _).symm, by omega, ?_, hpos _ (hin M le_rfl),
    fun m hm => ?_, ?_, a, hai, haγ.trans_eq (hval M).symm⟩
  · rw [ChevalleyTriples.toWeight_string]
    omega
  · rw [sub_add, ← sub_smul, ← Nat.cast_sub hm]
    exact hin _ (Nat.sub_le _ _)
  · rw [sub_sub, ← add_one_zsmul]
    exact Nat.find_spec hex

/-- Raising the bottom of a string of root vectors gives zero. -/
theorem raise_foldr_eq_zero {A : Type*} [Ring A] [Algebra ℂ A] {v : I → ℂˣ}
    {W : (I → ℤ) → Submodule ℂ A} {E F : I → End ℂ A} {X : I → A} (D : DegreeOne C v W E F X)
    (hC : C.IsFiniteType) {l : List I} {i j a : I} (hai : a ≠ i) (ha : 0 < pathSum l j a)
    (hout : pathSum l j - Pi.single i 1 ∉ C.roots) :
    E i (l.foldr (fun i => ⇑(F i)) (X j)) = 0 := by
  have hmem := (D.string_part i).raise_mem _ _ (foldr_mem_part D j l)
  rw [neg_add_eq_sub, ← neg_sub] at hmem
  set δ : I → ℤ := pathSum l j - Pi.single i 1
  have hδ : 0 < δ a := by simpa [δ, Pi.single_eq_of_ne hai] using ha
  have hbot : DegreeOne.part E F X (-δ) = ⊥ := by
    by_contra hbot
    by_cases h0 : 0 ≤ δ
    · exact hout (D.finrank_part_le_one hC h0 (fun h => by simp [h] at hδ) hbot).1
    · exact hbot (DegreeOne.part_eq_bot (fun h => hδ.not_ge (neg_nonneg.1 h a))
        fun h => h0 (neg_nonpos.1 h))
  exact (Submodule.eq_bot_iff _).1 hbot _ hmem

/-- The degree one system of the `x⁻_{i,1}` in the quantum affine algebra. -/
theorem degreeOne_neg (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    DegreeOne C (qPow C q) (adIntegrable C (qPow C q) (kUnit C q) (fun i => x C q 1 i 0)
        (fun i => x C q (-1) i 0))
      (fun i => adRaise (x C q 1 i 0) (kUnit C q i))
      (fun i => adLower (x C q (-1) i 0) (kUnit C q i)) (fun i => x C q (-1) i 1) := by
  simpa [halfX, kWeight_single] using (halfLoop hq 1).degreeOne hC hq

/-- The degree one system of the `x⁺_{i,-1}` in the quantum affine algebra. -/
theorem degreeOne_pos (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    DegreeOne C (qPow C q) (adIntegrable C (qPow C q) (fun i => (kUnit C q i)⁻¹)
        (fun i => x C q (-1) i 0) (fun i => x C q 1 i 0))
      (fun i => adRaise (x C q (-1) i 0) (kUnit C q i)⁻¹)
      (fun i => adLower (x C q 1 i 0) (kUnit C q i)⁻¹) (fun i => x C q 1 i (-1)) := by
  simpa [halfX, kWeight_single, ← Pi.single_neg] using (halfLoop hq (-1)).degreeOne hC hq

omit [Fintype I] [DecidableEq I] in
/-- The root vectors of one sign along a path by the adjoint action. -/
theorem foldr_wOperator_neg (l : List I) (j : I) :
    l.foldr (wOperator C q (-1)) (x C q (-1) j 1) =
      l.foldr (fun i => ⇑(adLower (x C q (-1) i 0) (kUnit C q i))) (x C q (-1) j 1) :=
  map_foldr_lowering (AlgHom.id ℂ (QuantumAffine C q)) l j

omit [Fintype I] [DecidableEq I] in
/-- The root vectors of the other sign along a path by the adjoint action. -/
theorem foldr_wOperator_pos (l : List I) (j : I) :
    l.foldr (wOperator C q 1) (x C q 1 j (-1)) =
      l.foldr (fun i => ⇑(adLower (x C q 1 i 0) (kUnit C q i)⁻¹)) (x C q 1 j (-1)) :=
  map_foldr_raising (AlgHom.id ℂ (QuantumAffine C q)) l j

/-- The elements `c⁻¹ k_β` past the modes of degree zero. -/
theorem cUnit_mul_kWeight_mul_x (β : I → ℤ) (s : ℤˣ) (i : I) :
    ((cUnit C q ^ (-2 : ℤ) * kWeight C q β : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
        x C q s i 0 = ((qPow C q i ^ ((s : ℤ) * C.toWeight β i) : ℂˣ) : ℂ) •
      (x C q s i 0 * (cUnit C q ^ (-2 : ℤ) * kWeight C q β : (QuantumAffine C q)ˣ)) := by
  rw [Units.val_mul, mul_assoc, kWeight_mul_x, mul_smul_comm, ← mul_assoc,
    (commute_cUnit_zpow _ _).eq, mul_assoc]

/-- **The commutators of root vectors.** Every positive root `β` has a path along which the two
root vectors have a commutator proportional to `c k_β⁻¹ - c⁻¹ k_β`. -/
theorem exists_root_commutator (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
    {β : I → ℤ} (hβ : β ∈ C.roots) (hnn : 0 ≤ β) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ pathSum l j = β ∧
      (∀ l', l' <:+ l → pathSum l' j ∈ C.roots) ∧
      l.foldr (wOperator C q (-1)) (x C q (-1) j 1) * l.foldr (wOperator C q 1) (x C q 1 j (-1)) -
          l.foldr (wOperator C q 1) (x C q 1 j (-1)) *
            l.foldr (wOperator C q (-1)) (x C q (-1) j 1) =
        lam • ((((cUnit C q ^ (-2 : ℤ) * kWeight C q β)⁻¹ : (QuantumAffine C q)ˣ) :
            QuantumAffine C q) -
          (cUnit C q ^ (-2 : ℤ) * kWeight C q β : (QuantumAffine C q)ˣ)) := by
  induction hn : (∑ a, β a).toNat using Nat.strong_induction_on generalizing β with
  | _ n ih =>
    by_cases hs : ∃ i, β = Pi.single i 1
    · obtain ⟨i, rfl⟩ := hs
      refine ⟨[], i, ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹, inv_ne_zero (by
        rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder (hq i)),
        pathSum_nil i, fun l' hl' => ?_, ?_⟩
      · rwa [List.suffix_nil.1 hl', pathSum_nil]
      · rw [List.foldr_nil, List.foldr_nil, ← neg_sub, x_commutator, neg_add_cancel, phi_zero,
          phi_zero, kWeight_single, zpow_one, ← smul_neg, neg_sub, mul_inv_rev, ← zpow_neg,
          Units.val_mul, ← (commute_cUnit_zpow _ _).eq]
        rfl
    push Not at hs
    obtain ⟨β, i, M, rfl, hM, hle, hβ0, hin, hout, a, hai, ha⟩ := exists_string_bottom hC hβ hnn hs
    obtain ⟨l, j, lam, hlam, rfl, hpath, hcom⟩ := ih (∑ a, β a).toNat (by
      have h1 : ∑ a, (β + (M : ℤ) • Pi.single i 1 : I → ℤ) a = ∑ a, β a + M := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : (0 : ℤ) ≤ ∑ a, β a := Finset.sum_nonneg fun a _ => hβ0 a
      omega) (by simpa using hin 0 (Nat.zero_le M)) hβ0 rfl
    refine ⟨List.replicate M i ++ l, j,
      lam * commutatorFactor (qPow C q i) (C.toWeight (-pathSum l j) i) M,
      mul_ne_zero hlam (commutatorFactor_ne_zero (hq i) (by rwa [C.toWeight_neg, Pi.neg_apply])),
      pathSum_replicate_append i l j M, fun l' hl' => ?_, ?_⟩
    · rcases suffix_replicate_append hl' with h | ⟨m, hm, rfl⟩
      · exact hpath l' h
      · rw [pathSum_replicate_append]
        exact hin m hm
    · have D := degreeOne_neg (C := C) (q := q) hC hq
      have D' := degreeOne_pos (C := C) (q := q) hC hq
      have hk : Commute (cUnit C q ^ (-2 : ℤ) * kWeight C q (pathSum l j)) (kUnit C q i) :=
        Units.ext ((commute_cUnit_zpow _ _).mul_left (commute_k_kWeight 1 i _).symm)
      have hK : kUnit C q i ^ M * (cUnit C q ^ (-2 : ℤ) * kWeight C q (pathSum l j)) =
          cUnit C q ^ (-2 : ℤ) * kWeight C q (pathSum l j + (M : ℤ) • Pi.single i 1) := by
        rw [← (hk.pow_right M).eq, kWeight_add, ← Pi.single_smul', smul_eq_mul, mul_one,
          kWeight_single, zpow_natCast, mul_assoc]
      have hkey := (chevalleyTriples (AlgHom.id ℂ (QuantumAffine C q))).lower_pow_commutator
        (chevalleyTriples_swap _) hq i
        (adIntegrable_le _ (D.part_le _ (foldr_mem_part D j l)))
        (adIntegrable_le _ (D'.part_le _ (foldr_mem_part D' j l)))
        (raise_foldr_eq_zero D hC hai ha hout) (raise_foldr_eq_zero D' hC hai ha hout)
        (K := cUnit C q ^ (-2 : ℤ) * kWeight C q (pathSum l j)) hk ?_ ?_
        (by simpa only [foldr_wOperator_neg, foldr_wOperator_pos] using hcom) M
      · rw [foldr_wOperator_neg, foldr_wOperator_pos, foldr_replicate_append,
          foldr_replicate_append, ← hK]
        exact hkey
      · rw [C.toWeight_neg, Pi.neg_apply, neg_neg]
        simpa using cUnit_mul_kWeight_mul_x (C := C) (q := q) (pathSum l j) 1 i
      · rw [C.toWeight_neg, Pi.neg_apply]
        simpa using cUnit_mul_kWeight_mul_x (C := C) (q := q) (pathSum l j) (-1) i

/-- **The relation of the node `0`.** For a suitable path to the highest root `θ` the commutator of
the generators `e₀`, `f₀` of the quantum affine algebra is proportional to `k₀ - k₀⁻¹`, with
`k₀ = c k_θ⁻¹`. -/
theorem exists_eZero_commutator (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    ∃ (l : List I) (j : I) (lam : ℂ), lam ≠ 0 ∧ IsHighestRootPath C l j ∧
      eZero C q l j * fZero C q l j - fZero C q l j * eZero C q l j =
        lam • (cHalfPow C q 2 * kTheta C q l j (-1) - cHalfPow C q (-2) * kTheta C q l j 1) := by
  have hθ := hC.isGreatest_highestRoot hind
  obtain ⟨i₀⟩ := hind.1
  have hnn : 0 ≤ C.highestRoot :=
    (Pi.single_nonneg.2 zero_le_one).trans (hθ.2 (C.single_mem_roots i₀))
  obtain ⟨l, j, lam, hlam, hsum, hpath, hcom⟩ := exists_root_commutator hC hq hθ.1 hnn
  refine ⟨l, j, lam, hlam, ⟨hpath, hsum⟩, ?_⟩
  have D := degreeOne_neg (C := C) (q := q) hC hq
  have D' := degreeOne_pos (C := C) (q := q) hC hq
  have ha := adIntegrable_le _ (D.part_le _ (foldr_mem_part D j l))
  have hb := adIntegrable_le _ (D'.part_le _ (foldr_mem_part D' j l))
  rw [← foldr_wOperator_neg] at ha
  rw [← foldr_wOperator_pos] at hb
  have hba : Commute (kWeight C q (pathSum l j) : QuantumAffine C q)
      (l.foldr (wOperator C q 1) (x C q 1 j (-1)) *
        l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) :=
    commute_map_kWeight (AlgHom.id ℂ (QuantumAffine C q))
      (by simpa using! mul_mem_adWeight hb (mem_adWeight_inv ha)) _
  rw [eZero, fZero, kTheta_one, kTheta_neg_one, kWeight_neg, mul_assoc (l.foldr _ _),
    Units.inv_mul_cancel_left, mul_assoc (kWeight C q (pathSum l j) : QuantumAffine C q),
    ← mul_assoc (l.foldr _ _), ← mul_assoc (kWeight C q (pathSum l j) : QuantumAffine C q), hba.eq,
    Units.mul_inv_cancel_right, hcom, hsum, mul_inv_rev, ← zpow_neg, neg_neg, Units.val_mul,
    Units.val_mul, ← (commute_cUnit_zpow _ _).eq, cHalfPow_eq, cHalfPow_eq]

end ComparisonTheorems.QuantumAffine
