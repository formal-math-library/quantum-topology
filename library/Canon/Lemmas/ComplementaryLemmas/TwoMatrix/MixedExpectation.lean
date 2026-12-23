import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.Multiplicities

/-!
# Mixed expectations as sums over multiplicities

* `isCoherent_mixedTrace`: the parts of low degree of the mixed trace do not depend on the degree
  up to which it is taken.
* `coeff_mul_sum_formalIntegral`: the mixed expectation as a sum over multiplicities.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

section box

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]

/-- Two ways to write a sum over bounded multiplicities. -/
theorem sum_fin_eq_sum_box (K : ℕ) (F : (ι → ℕ) → M) :
    ∑ k : ι → Fin (K + 1), F (fun i => k i) = ∑ k ∈ box ι K, F k := by
  refine Finset.sum_nbij' (fun k i => (k i : ℕ)) (fun k i => Fin.ofNat (K + 1) (k i)) ?_ ?_ ?_ ?_ ?_
  · exact fun k _ => Fintype.mem_piFinset.2 fun i => mem_range.2 (k i).2
  · exact fun k _ => mem_univ _
  · exact fun k _ => funext fun i => Fin.ext (Nat.mod_eq_of_lt (k i).2)
  · exact fun k hk => funext fun i =>
      Nat.mod_eq_of_lt (mem_range.1 (Fintype.mem_piFinset.1 hk i))
  · exact fun k _ => rfl

omit [AddCommMonoid M] in
/-- Larger bounds allow more multiplicities. -/
theorem box_subset {d K : ℕ} (h : d ≤ K) : box ι d ⊆ box ι K :=
  Fintype.piFinset_subset _ _ fun _ => range_subset_range.2 (Nat.succ_le_succ h)

omit [AddCommMonoid M] in
/-- Outside the box one multiplicity is large. -/
theorem exists_lt_of_notMem_box {d : ℕ} {κ : ι → ℕ} (h : κ ∉ box ι d) : ∃ i, d < κ i := by
  simpa [box, Fintype.mem_piFinset, Nat.lt_succ_iff] using h

/-- The sum over all multiplicities, by the set of points of positive multiplicity. -/
theorem sum_box_eq_sum_extendMult (K : ℕ) (F : (ι → ℕ) → M) :
    ∑ κ ∈ box ι (K + 1), F κ = ∑ S : Finset ι, ∑ k ∈ box S K, F (extendMult S k) := by
  rw [← Finset.sum_fiberwise (box ι (K + 1)) fun κ => univ.filter fun i => κ i ≠ 0]
  refine sum_congr rfl fun S _ => ?_
  have h1 (κ : ι → ℕ) (hκ : (univ.filter fun i => κ i ≠ 0) = S) :
      extendMult S (fun i : S => κ i - 1) = κ := by
    ext i
    have h2 : i ∈ S ↔ κ i ≠ 0 := by simp [← hκ]
    rw [extendMult]
    split_ifs with h
    · have := h2.1 h
      dsimp only
      omega
    · exact (not_not.1 fun h3 => h (h2.2 h3)).symm
  refine Finset.sum_nbij' (fun κ i => κ i - 1) (extendMult S) ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hκ ⊢
    intro i
    have := hκ.1 i
    omega
  · intro k hk
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range] at hk ⊢
    refine ⟨fun i => ?_, ?_⟩
    · rw [extendMult]
      split_ifs with h
      · have := hk ⟨i, h⟩
        omega
      · omega
    · ext i
      simp [extendMult]
  · exact fun κ hκ => h1 κ (mem_filter.1 hκ).2
  · intro k _
    ext i
    simp [extendMult]
  · exact fun κ hκ => by rw [h1 κ (mem_filter.1 hκ).2]

end box

section model

variable {m : TwoMatrixModel}

/-- The product of traces over the blocks of a set. -/
def traceProduct (S : Finset (Fin m.d)) (k l : S → ℕ) : MvPolynomial m.Var ℂ :=
  ∏ i : S, (m.entryMatrix false i ^ k i * m.entryMatrix true i ^ l i).trace

/-- The product of traces is homogeneous. -/
theorem isHomogeneous_traceProduct (S : Finset (Fin m.d)) (k l : S → ℕ) :
    (traceProduct S k l).IsHomogeneous (∑ i, (k i + l i)) :=
  IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_trace false true i.1 (k i) (l i)

/-- The mixed trace as a sum over bounded multiplicities. -/
theorem mixedTrace_eq (f g : Fin m.d → ℕ → ℂ) (S : Finset (Fin m.d)) (K : ℕ) :
    TwoMatrixModel.mixedTrace m f g S K = ∑ k ∈ box S K, ∑ l ∈ box S K,
      (multDifference (saddle m false) (fun i => PowerSeries.mk (f i)) (extendMult S k) *
        multDifference (saddle m true) (fun i => PowerSeries.mk (g i)) (extendMult S l)) •
          traceProduct S k l := by
  rw [← sum_fin_eq_sum_box]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_fin_eq_sum_box]
  refine sum_congr rfl fun l _ => ?_
  rw [multDifference_extendMult, multDifference_extendMult]
  rfl

/-- The homogeneous parts of the mixed trace do not depend on the truncation. -/
theorem isCoherent_mixedTrace (f g : Fin m.d → ℕ → ℂ) (S : Finset (Fin m.d)) :
    IsCoherent m (TwoMatrixModel.mixedTrace m f g S) := by
  have h (S : Finset (Fin m.d)) {d : ℕ} {k l : S → ℕ} (h1 : k ∉ box S d ∨ l ∉ box S d) :
      jetScale m d (traceProduct S k l) = 0 := by
    refine jet_scale_eq_zero (isHomogeneous_traceProduct S k l) ?_
    obtain ⟨i, hi⟩ : ∃ i, d < k i + l i := by
      rcases h1 with h1 | h1 <;> obtain ⟨i, hi⟩ := exists_lt_of_notMem_box h1
      · exact ⟨i, by omega⟩
      · exact ⟨i, by omega⟩
    exact hi.trans_le
      (single_le_sum (f := fun i => k i + l i) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have h2 {d K : ℕ} (hd : d ≤ K) : jetScale m d (TwoMatrixModel.mixedTrace m f g S K) =
      ∑ k ∈ box S d, ∑ l ∈ box S d,
        (multDifference (saddle m false) (fun i => PowerSeries.mk (f i)) (extendMult S k) *
          multDifference (saddle m true) (fun i => PowerSeries.mk (g i)) (extendMult S l)) •
            jetScale m d (traceProduct S k l) := by
    rw [mixedTrace_eq, map_sum, ← sum_subset (box_subset hd)]
    · refine sum_congr rfl fun k _ => ?_
      rw [map_sum, ← sum_subset (box_subset hd)]
      · exact sum_congr rfl fun l _ => map_smul _ _ _
      · intro l _ hl
        rw [map_smul, h S (.inr hl), smul_zero]
    · intro k _ hk
      rw [map_sum]
      exact sum_eq_zero fun l _ => by rw [map_smul, h S (.inl hk), smul_zero]
  intro d K hd
  have h3 : jet d (scale (TwoMatrixModel.mixedTrace m f g S K)) =
    jet d (scale (TwoMatrixModel.mixedTrace m f g S d)) := (h2 hd).trans (h2 le_rfl).symm
  simpa only [coeff_scale] using jet_eq_iff.1 h3 d le_rfl

/-- Products of coherent observables are coherent. -/
theorem IsCoherent.mul {f g : ℕ → MvPolynomial m.Var ℂ} (hf : IsCoherent m f)
    (hg : IsCoherent m g) : IsCoherent m fun K => f K * g K := by
  intro d K hd
  have h : jet d (scale (f K * g K)) = jet d (scale (f d * g d)) := by
    simp only [map_mul, hf.jet_eq hd le_rfl, hg.jet_eq hd le_rfl]
  simpa only [coeff_scale] using jet_eq_iff.1 h d le_rfl

/-- The traces of the resolvent are coherent. -/
theorem isCoherent_resolventBlock (x : ℂ) :
    IsCoherent m fun K => ∑ i, (m.resolventBlock x i K).trace := by
  intro d K hd
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i _ => by
    rw [TwoMatrixModel.resolventBlock, TwoMatrixModel.resolventBlock,
      homogeneousComponent_trace_matPowerSum m _ _ _ hd,
      homogeneousComponent_trace_matPowerSum m _ _ _ le_rfl]

/-- A power of `s` lowers the degree. -/
theorem average_X_pow_mul {N j : ℕ} (h : j ≤ N) (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    average m N (PowerSeries.X ^ j * f) = average m (N - j) f := by
  rw [average_apply, average_apply, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos h]

/-- A high power of `s` does not contribute. -/
theorem average_X_pow_mul_of_lt {N j : ℕ} (h : N < j) (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    average m N (PowerSeries.X ^ j * f) = 0 := by
  rw [average_apply, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

/-- The weight for equal supports. -/
theorem weight_extendMult (S : Finset (Fin m.d)) (k l : S → ℕ) :
    weight false (extendMult S k) (extendMult S l) =
      (-(m.size : ℂ)⁻¹) ^ S.card • (PowerSeries.X ^ (2 * S.card) * scale (traceProduct S k l)) := by
  have h1 (k : S → ℕ) (i : S) : extendMult S k i = k i + 1 := dif_pos i.2
  have h2 (k : S → ℕ) (i : Fin m.d) (hi : i ∉ S) : extendMult S k i = 0 := dif_neg hi
  rw [weight, ← prod_subset (subset_univ S), ← prod_coe_sort S]
  · simp only [h1, blockFactor, Algebra.smul_def]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, Fintype.card_coe,
      traceProduct, map_prod, map_pow, pow_mul]
    rfl
  · intro i _ hi
    rw [h2 k i hi, h2 l i hi]
    rfl

/-- The weight for different supports. -/
theorem weight_extendMult_of_ne {S S' : Finset (Fin m.d)} (h : S ≠ S') (k : S → ℕ) (l : S' → ℕ) :
    weight false (extendMult S k) (extendMult S' l) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ S') := by
    by_contra h1
    exact h (Finset.ext fun i => not_not.1 fun h2 => h1 ⟨i, h2⟩)
  refine prod_eq_zero (mem_univ i) ?_
  rw [extendMult, extendMult]
  split_ifs with h1 h2 h2
  · exact absurd (iff_of_true h1 h2) hi
  · rfl
  · rfl
  · exact absurd (iff_of_false h1 h2) hi

/-- Large multiplicities do not contribute. -/
theorem average_weight_eq_zero {N : ℕ} (s : Bool) {κ μ : Fin m.d → ℕ}
    (h : κ ∉ box _ N ∨ μ ∉ box _ N) (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    average m N (f * weight s κ μ) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, N < κ i ∨ N < μ i := by
    rcases h with h | h <;> obtain ⟨i, hi⟩ := exists_lt_of_notMem_box h
    · exact ⟨i, .inl hi⟩
    · exact ⟨i, .inr hi⟩
  have h1 : jet N (blockFactor s i (κ i) (μ i)) = 0 := by
    match h2 : κ i, h3 : μ i with
    | 0, 0 => omega
    | k + 1, l + 1 =>
      rw [blockFactor, map_smul, map_mul, map_pow]
      refine (congrArg _ ?_).trans (smul_zero _)
      exact jet_X_pow_mul_jetScale (isHomogeneous_trace s (!s) i k l) (by omega)
    | k + 1, 0 => exact map_zero _
    | 0, l + 1 => exact map_zero _
  have h2 : jet N (f * weight s κ μ) = jet N 0 := by
    rw [map_mul, weight, map_prod, prod_eq_zero (mem_univ i) h1, mul_zero, map_zero]
  rw [average_congr m h2, map_zero]

/-- A sum over all multiplicities is a sum over the sets of blocks. -/
theorem sum_box_weight (N : ℕ) (F G : (Fin m.d → ℕ) → ℂ) (f : PowerSeries (MvPolynomial m.Var ℂ)) :
    ∑ κ ∈ box _ N, ∑ μ ∈ box _ N, F κ * G μ * average m N (f * weight false κ μ) =
      ∑ S : Finset (Fin m.d), ∑ k ∈ box S N, ∑ l ∈ box S N, F (extendMult S k) *
        G (extendMult S l) * average m N (f * weight false (extendMult S k) (extendMult S l)) := by
  have h1 : ∑ κ ∈ box _ N, ∑ μ ∈ box _ N, F κ * G μ * average m N (f * weight false κ μ) =
      ∑ κ ∈ box _ (N + 1), ∑ μ ∈ box _ (N + 1),
        F κ * G μ * average m N (f * weight false κ μ) := by
    rw [← sum_subset (box_subset N.le_succ)]
    · refine sum_congr rfl fun κ _ => sum_subset (box_subset N.le_succ) fun μ _ hμ => ?_
      rw [average_weight_eq_zero false (.inr hμ), mul_zero]
    · intro κ _ hκ
      exact sum_eq_zero fun μ _ => by rw [average_weight_eq_zero false (.inl hκ), mul_zero]
  rw [h1, sum_box_eq_sum_extendMult]
  refine sum_congr rfl fun S _ => sum_congr rfl fun k _ => ?_
  rw [sum_box_eq_sum_extendMult, sum_eq_single S]
  · intro S' _ hS
    exact sum_eq_zero fun l _ => by
      rw [weight_extendMult_of_ne hS.symm, mul_zero, map_zero, mul_zero]
  · simp

/-- **The mixed expectation** as a sum over multiplicities. -/
theorem coeff_mul_sum_formalIntegral (f g : Fin m.d → ℕ → ℂ) {obs : ℕ → MvPolynomial m.Var ℂ}
    (hobs : IsCoherent m obs) (k : ℕ) :
    PowerSeries.coeff k (-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) *
      ∑ S : Finset (Fin m.d) with S.Nonempty,
        (-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹)) ^ (S.card - 1) *
          m.formalIntegral fun K => TwoMatrixModel.mixedTrace m f g S K * obs K) =
      ∑ κ ∈ box _ (2 * k), ∑ μ ∈ box _ (2 * k),
        multDifference (saddle m false) (fun i => PowerSeries.mk (f i)) κ *
          multDifference (saddle m true) (fun i => PowerSeries.mk (g i)) μ *
            average m (2 * k) (scale (obs (2 * k)) * weight false κ μ) := by
  rw [sum_box_weight, mul_sum, map_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with hS
  · have h1 (F : PowerSeries ℂ) : -(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) *
        ((-(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹)) ^ (S.card - 1) * F) =
          PowerSeries.C ((-(m.size : ℂ)⁻¹) ^ S.card) * (PowerSeries.X ^ S.card * F) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hS.card_pos,
        show -(PowerSeries.X * PowerSeries.C (m.size : ℂ)⁻¹) =
          PowerSeries.C (-(m.size : ℂ)⁻¹) * PowerSeries.X by rw [map_neg]; ring, mul_pow, map_pow,
        mul_assoc]
    have h2 : PowerSeries.coeff k (PowerSeries.X ^ S.card *
        m.formalIntegral fun K => TwoMatrixModel.mixedTrace m f g S K * obs K) =
        average m (2 * k) (PowerSeries.X ^ (2 * S.card) *
          scale (TwoMatrixModel.mixedTrace m f g S (2 * k) * obs (2 * k))) := by
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hk
      · rw [coeff_formalIntegral ((isCoherent_mixedTrace f g S).mul hobs)
          (show 2 * (k - S.card) ≤ 2 * k by omega), average_X_pow_mul (by omega),
          show 2 * k - 2 * S.card = 2 * (k - S.card) by omega]
      · rw [average_X_pow_mul_of_lt (by omega)]
    rw [h1, PowerSeries.coeff_C_mul, h2, mixedTrace_eq, map_mul scale, map_sum, Finset.sum_mul,
      Finset.mul_sum, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [weight_extendMult, map_smul, smul_mul_assoc, mul_smul_comm, map_smul, mul_smul_comm,
      smul_eq_mul, mul_smul_comm, map_smul, smul_eq_mul]
    exact congrArg _ (congrArg _ (congrArg _ (by ring)))
  · have h1 (κ : S → ℕ) : extendMult S κ = 0 := by
      ext i
      exact dif_neg fun h => hS ⟨i, h⟩
    symm
    exact sum_eq_zero fun κ _ => sum_eq_zero fun μ _ => by
      rw [h1 κ, multDifference_zero, zero_mul, zero_mul]

end model

end ComplementaryLemmas.TwoMatrix
