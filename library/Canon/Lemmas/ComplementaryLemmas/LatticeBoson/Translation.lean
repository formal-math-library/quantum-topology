import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.VertexOperator

/-!
# Translation covariance of the vertex operators of a lattice of rank one
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

theorem translation_X (j : ℕ) : translation (X j) = ((j : ℂ) + 1) • X (j + 1) :=
  mkDerivation_X _ _ _

/-- The creation exponential is the exponential of a translation. -/
theorem translation_creation (q : ℂ) (m : ℕ) : translation (creation q m) =
    ((m : ℂ) + 1) • creation q (m + 1) - q • (X 0 * creation q m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      rw [creation_succ, creation_zero, translation.map_one_eq_zero, zero_add, Finset.sum_range_one,
        Nat.sub_zero, creation_zero, sub_self]
    | succ m =>
      refine smul_right_injective _ (Nat.cast_add_one_ne_zero (R := ℂ) m) ?_
      dsimp only
      have h : ∀ j ∈ Finset.range (m + 1), translation (X j * creation q (m - j)) =
          (((j + 1 : ℕ) : ℂ) • (X (j + 1) * creation q (m + 1 - (j + 1))) +
            ((m : ℂ) + 1 - j) • (X j * creation q (m + 1 - j))) -
              q • (X 0 * (X j * creation q (m - j))) := fun j hj => by
        rw [Finset.mem_range] at hj
        rw [Derivation.leibniz, ih _ (by omega), translation_X, smul_eq_mul, smul_eq_mul,
          Nat.add_sub_add_right, show m + 1 - j = m - j + 1 by omega, Nat.cast_sub (by omega),
          mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_left_comm (X j),
          mul_comm (creation q (m - j)), sub_add_eq_add_sub (m : ℂ)]
        push_cast
        abel
      rw [← Derivation.map_smul, creation_succ, Derivation.map_smul, map_sum,
        Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
        smul_sub, ← mul_smul_comm, ← creation_succ, mul_smul_comm, smul_sub, smul_comm q (_ + _)]
      congr 1
      have h2 := creation_succ q (m + 1)
      rw [h2, smul_comm]
      congr 1
      rw [Finset.sum_add_distrib]
      have h3 : ∑ j ∈ Finset.range (m + 1), ((m : ℂ) + 1 - j) • (X j * creation q (m + 1 - j)) =
          ∑ j ∈ Finset.range (m + 1 + 1), ((m : ℂ) + 1 - j) • (X j * creation q (m + 1 - j)) := by
        rw [Finset.sum_range_succ (n := m + 1), Nat.cast_succ, sub_self, zero_smul, add_zero]
      have h4 : ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℂ) •
          (X (j + 1) * creation q (m + 1 - (j + 1))) =
          ∑ j ∈ Finset.range (m + 1 + 1), (j : ℂ) • (X j * creation q (m + 1 - j)) := by
        rw [Finset.sum_range_succ' (n := m + 1), Nat.cast_zero, zero_smul, add_zero]
      rw [h3, h4, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul, add_sub_cancel]

variable (r : ℂ)

/-- The translation operator: on the summand of momentum `p` it is that of the Fock space plus
`p α₋₁`. -/
def translationSum : Module.End ℂ FockSum :=
  Finsupp.lsum ℂ fun j => Finsupp.lsingle j ∘ₗ
    (translation.toLinearMap + (j / r : ℂ) • mode (j / r) (-1))

theorem translationSum_single (j : ℤ) (f : Fock) : translationSum r (Finsupp.single j f) =
    Finsupp.single j (translation f + (j / r : ℂ) • mode (j / r) (-1) f) := by
  rw [translationSum, Finsupp.lsum_single]
  rfl

theorem currentMode_commutator (m n : ℤ) (v : FockSum) : currentMode r m (currentMode r n v) =
    currentMode r n (currentMode r m v) + if m + n = 0 then (m : ℂ) • v else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, hv, hw]
    split_ifs
    · rw [smul_add]
      abel
    · abel
  | single j f =>
    simp only [currentMode_single]
    rw [mode_commutator, Finsupp.single_add]
    split_ifs
    · rw [Finsupp.smul_single]
    · rw [Finsupp.single_zero]

theorem mode_eq (p : ℂ) (n : ℤ) (f : Fock) :
    mode p n f = mode 0 n f + if n = 0 then p • f else 0 := by
  induction n using int_cases with
  | hneg k => rw [mode_neg, mode_neg, if_neg (by omega), add_zero]
  | h0 => rw [mode_zero, mode_zero, zero_smul, zero_add, if_pos rfl]
  | hpos k => rw [mode_pos, mode_pos, if_neg (by omega), add_zero]

theorem translationSum_currentMode (n : ℤ) (v : FockSum) : translationSum r (currentMode r n v) =
    currentMode r n (translationSum r v) - n • currentMode r (n - 1) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, hv, hw, smul_add]
    abel
  | single j f =>
    simp only [translationSum_single, currentMode_single]
    rw [Finsupp.smul_single, ← Finsupp.single_sub, mode_commutator, map_add, map_smul,
      ← Int.cast_smul_eq_zsmul ℂ]
    congr 1
    rw [mode_eq _ n f, mode_eq _ n (translation f), mode_eq _ (n - 1), map_add, translation_mode,
      ← Int.cast_smul_eq_zsmul ℂ]
    rcases eq_or_ne n 1 with rfl | h1
    · rw [if_neg one_ne_zero, if_neg one_ne_zero, if_pos (by norm_num), if_pos (by norm_num),
        map_zero]
      push_cast
      module
    · rcases eq_or_ne n 0 with rfl | h0
      · rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega), Derivation.map_smul]
        module
      · rw [if_neg h0, if_neg h0, if_neg (by omega), if_neg (by omega), map_zero]
        module

theorem translation_expMode_one (q : ℂ) (i : ℤ) : translation (expMode q i 1) =
    ((i : ℂ) + 1) • expMode q (i + 1) 1 - q • (X 0 * expMode q i 1) := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [expMode_one_of_neg q hi, map_zero, mul_zero, smul_zero, sub_zero]
    rcases eq_or_ne i (-1) with rfl | h
    · push_cast
      module
    · rw [expMode_one_of_neg q (by omega), smul_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [expMode_one, translation_creation, ← expMode_one]
    push_cast
    rfl

theorem translationSum_vertexMode {c : ℤ} (hr : r ^ 2 = c) (hc : c ≠ 0) (k m : ℤ) (v : FockSum) :
    translationSum r (vertexMode r c k m v) =
      vertexMode r c k m (translationSum r v) - m • vertexMode r c k (m - 1) v := by
  let Z : ℤ → Module.End ℂ FockSum := fun m => translationSum r ∘ₗ vertexMode r c k m -
    vertexMode r c k m ∘ₗ translationSum r + m • vertexMode r c k (m - 1)
  have hZ : ∀ m v, Z m v = translationSum r (vertexMode r c k m v) -
      vertexMode r c k m (translationSum r v) + m • vertexMode r c k (m - 1) v := fun m v => rfl
  have htop := eq_top_of_single_mem (r := r) (U := ⨅ m, LinearMap.ker (Z m)) (fun j => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hZ]
    intro m
    have h1 := expMode_mul_X (k / r) (-m - 1 - k * j / c) 1 0
    have h2 := mode_neg (j / r) 0
    have h3 := mode_neg ((j + k : ℤ) / r) 0
    simp only [Nat.cast_zero, neg_zero, zero_sub, add_zero, one_mul] at h1 h2 h3
    rw [vertexMode_single, translationSum_single, map_zsmul, translationSum_single,
      vertexMode_single, vertexMode_single, translation.map_one_eq_zero, zero_add, h2, h3, one_mul,
      map_smul, h1, translation_expMode_one, smul_comm m, ← zsmul_sub, Finsupp.smul_single m,
      ← zsmul_add, ← Finsupp.single_sub, ← Finsupp.single_add, ← Int.cast_smul_eq_zsmul ℂ m,
      show -(m - 1) - 1 - k * j / c = -m - 1 - k * j / c + 1 by ring]
    by_cases h : c ∣ k * j
    · obtain ⟨e, he⟩ := h
      have he' : (j / r * (k / r) : ℂ) = e := by
        rw [div_mul_div_comm, ← pow_two, hr, div_eq_iff (Int.cast_ne_zero.2 hc)]
        exact_mod_cast (mul_comm j k).trans (he.trans (mul_comm c e))
      rw [he, Int.mul_ediv_cancel_left _ hc, mul_comm (X 0), smul_sub (j / r : ℂ),
        smul_smul (j / r : ℂ), he', Int.cast_add, add_div]
      refine smul_eq_zero_of_right _ (Finsupp.single_eq_zero.2 ?_)
      push_cast
      module
    · have h0 : cocycle c k j = 0 := by
        rw [cocycle, if_neg fun h' => h (h'.mul_right j), if_neg fun h' => h (h'.mul_left k)]
      rw [h0, zero_smul]) fun n v hv => by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      intro m
      have h : Z m (currentMode r n v) = currentMode r n (Z m v) - (k / r : ℂ) • Z (m + n) v := by
        simp only [hZ, vertexMode_currentMode, translationSum_currentMode, map_sub, map_add,
          map_smul, map_zsmul, smul_sub, smul_add]
        rw [show m - 1 + n = m + n - 1 by ring, show m + (n - 1) = m + n - 1 by ring]
        simp only [← Int.cast_smul_eq_zsmul ℂ]
        push_cast
        module
      rw [h, hv, hv, map_zero, smul_zero, sub_zero]
  have hv : v ∈ ⨅ m, LinearMap.ker (Z m) := htop ▸ Submodule.mem_top
  have h := (Submodule.mem_iInf _).1 hv m
  rw [LinearMap.mem_ker, hZ, sub_add, sub_eq_zero] at h
  exact h

end ComplementaryLemmas.LatticeBoson
