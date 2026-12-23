/-
Stable symmetric families as combinations of stable Macdonald polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular
import Canon.Lemmas.DAHA.TypeA.Stable.StableOperators
import Canon.Lemmas.DAHA.TypeA.Stable.StableValues
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Expansion in stable Macdonald polynomials

The coefficients of the Macdonald polynomials of degree `d` at the partitions of `d` form a
unitriangular matrix that does not depend on the rank, so a stable symmetric family of degree `d`
is a combination of them with coefficients free of the rank.

## Main results

* `DAHA.TypeA.exists_macdonald_expansion`: the expansion.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- A member of the span of the monomials of total degree `d` has no other exponents. -/
theorem sum_eq_of_mem_degreePart {f : Laurent K n} {d : ℤ} (hf : f ∈ degreePart K n d)
    {a : Exponent n} (ha : f.coeff a ≠ 0) : ∑ j, a j = d := by
  classical
  by_contra hne
  refine ha ?_
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    simp only [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact if_neg fun hab => hne (by subst hab; exact hb)
  | zero => simp
  | add x y _ _ hx hy =>
    simp [Classical.byContradiction fun h : ¬ x.coeff a = 0 => h (hx h),
      Classical.byContradiction fun h : ¬ y.coeff a = 0 => h (hy h)]
  | smul c x _ hx => simp [Classical.byContradiction fun h : ¬ x.coeff a = 0 => h (hx h)]

/-- An exponent without negative entries is a permutation of a partition. -/
theorem exists_partitionExponent_eq_comp {a : Exponent n} (ha : ∀ j, 0 ≤ a j) :
    ∃ (μ : YoungDiagram) (σ : Equiv.Perm (Fin (n + 1))), μ.colLen 0 ≤ n + 1 ∧
      partitionExponent n μ = a ∘ σ ∧ (μ.card : ℤ) = ∑ j, a j := by
  set σ := Fin.revPerm.trans (Tuple.sort a) with hσ
  have hanti : Antitone (a ∘ σ) := fun i j hij =>
    Tuple.monotone_sort a (Fin.rev_le_rev.2 hij)
  have hw : (List.ofFn fun j => (a (σ j)).toNat).SortedGE := by
    rw [List.sortedGE_ofFn_iff]
    exact fun i j hij => Int.toNat_le_toNat (hanti hij)
  refine ⟨YoungDiagram.ofRowLens _ hw, σ, ?_, ?_, ?_⟩
  · by_contra h
    have := (YoungDiagram.mem_iff_lt_colLen (μ := YoungDiagram.ofRowLens _ hw) (i := n + 1)
      (j := 0)).2 (not_le.1 h)
    simp [YoungDiagram.mem_ofRowLens] at this
  · funext j
    have := YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨j, by rw [List.length_ofFn]; exact j.2⟩
    simp only [partitionExponent, Function.comp_apply]
    rw [this]
    simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.eta]
    exact Int.toNat_of_nonneg (ha _)
  · rw [← Equiv.sum_comp σ a, YoungDiagram.card_eq_sum (L := n + 1), Nat.cast_sum,
      ← Fin.sum_univ_eq_sum_range]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨j, by rw [List.length_ofFn]; exact j.2⟩]
      simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.eta]
      exact Int.toNat_of_nonneg (ha _)
    · by_contra h
      have := (YoungDiagram.mem_iff_lt_colLen (μ := YoungDiagram.ofRowLens _ hw) (i := n + 1)
        (j := 0)).2 (not_le.1 h)
      simp [YoungDiagram.mem_ofRowLens] at this

/-- A symmetric polynomial of degree `d` without negative exponents that has no coefficient at a
partition of `d` is zero. -/
theorem eq_zero_of_coeff_partition {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {d : ℕ}
    (hd : f ∈ degreePart K n d) (hnn : ∀ a, f.coeff a ≠ 0 → ∀ j, 0 ≤ a j)
    (h0 : ∀ μ : YoungDiagram, μ.card = d → μ.colLen 0 ≤ n + 1 →
      f.coeff (partitionExponent n μ) = 0) : f = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  by_contra ha
  obtain ⟨μ, σ, hl, hμ, hc⟩ := exists_partitionExponent_eq_comp (hnn a ha)
  rw [sum_eq_of_mem_degreePart hd ha] at hc
  refine ha ?_
  rw [← coeff_comp_perm hf a σ, ← hμ]
  exact h0 μ (by exact_mod_cast hc) hl

/-- A Macdonald polynomial is homogeneous of the size of its partition. -/
theorem IsMacdonaldPolynomial.sum_eq_card {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial q v μ P) {a : Exponent n} (ha : P.coeff a ≠ 0) :
    ∑ j, a j = μ.card := by
  rw [(hP.triangular a ha).2.2, partialSum, ← Nat.cast_sum, ← YoungDiagram.card_eq_sum hP.length_le]

/-- A coefficient at another partition has a smaller sum of squares. -/
theorem IsMacdonaldPolynomial.potential_lt (h : IndependentParameters q v) {μ ν : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial q v μ P)
    (hne : P.coeff (partitionExponent n ν) ≠ 0)
    (hμν : partitionExponent n ν ≠ partitionExponent n μ) :
    potential 0 (partitionExponent n ν) < potential 0 (partitionExponent n μ) := by
  have hP0 : P ≠ 0 := fun h0 => by simp [h0] at hne
  have he := hP.eigen
  rw [macdonaldEigenvalue_eq] at he
  have hM := (potential_le_of_eigen h hP.symmetric hP0 he 0).2
  rw [potential_comp_perm] at hM
  refine (hM _ hne).lt_of_ne fun heq => hμν ?_
  have := exponentEigenvalue_injective h
    (eigenvalue_of_extreme hP.symmetric he hne (heq.symm ▸ hM))
  rw [Tuple.unique_monotone (Tuple.monotone_sort _)
    (show Monotone (partitionExponent n ν ∘ Fin.revPerm) from fun i j hij =>
      Int.ofNat_le.2 (ν.rowLen_anti _ _ (Fin.rev_le_rev.2 hij)))] at this
  exact Fin.revPerm.surjective.injective_comp_right this.symm

/-- A partition is determined by its exponent in enough variables. -/
theorem partitionExponent_injective {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    (hν : ν.colLen 0 ≤ n + 1) (h : partitionExponent n μ = partitionExponent n ν) : μ = ν := by
  have hz : ∀ (κ : YoungDiagram) (j : ℕ), κ.colLen 0 ≤ j → κ.rowLen j = 0 := fun κ j hj => by
    by_contra h0
    have : (j, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
    rw [YoungDiagram.mem_iff_lt_colLen] at this
    omega
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  rcases Nat.lt_or_ge i (n + 1) with hi | hi
  · have := congrFun h ⟨i, hi⟩
    simp only [partitionExponent, Nat.cast_inj] at this
    rw [this]
  · rw [hz μ i (hμ.trans hi), hz ν i (hν.trans hi)]

/-- The partitions of `d` are finitely many. -/
theorem finite_partitions (d : ℕ) : Finite {μ : YoungDiagram // μ.card = d} := by
  have hc : ∀ μ : {μ : YoungDiagram // μ.card = d}, μ.1.colLen 0 ≤ d + 1 := fun μ => by
    have := μ.2
    rw [YoungDiagram.colLen_eq_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp_all)
  refine Finite.of_injective (fun μ (j : Fin (d + 1)) =>
    (⟨μ.1.rowLen j, ?_⟩ : Fin (d + 1))) fun μ ν h => Subtype.ext ?_
  · have := μ.2
    have hle : μ.1.rowLen j ≤ μ.1.card :=
      μ.1.rowLen_eq_card.trans_le (Finset.card_le_card (Finset.filter_subset _ _))
    omega
  · refine partitionExponent_injective (n := d) (hc μ) (hc ν) (funext fun j => ?_)
    exact congrArg (fun i : Fin (d + 1) => (i.val : ℤ)) (congrFun h j)

/-- A stable symmetric family of one degree is a combination of stable Macdonald polynomials
with coefficients free of the rank. -/
theorem exists_macdonald_expansion (h : IndependentParameters q v) (P : YoungDiagram → Family K)
    (hP : ∀ μ n, μ.colLen 0 ≤ n + 1 → IsMacdonaldPolynomial (n := n) q v μ (P μ n))
    (hS : ∀ μ, IsStable ⊤ v (μ.colLen 0) 0 (P μ)) (F : Family K) (ℓ d : ℕ)
    (hF : IsStable ⊤ v ℓ 0 F) (hdeg : ∀ n, ℓ ≤ n + 1 → F n ∈ degreePart K n d) :
    ∃ θ : YoungDiagram →₀ K, (∀ κ ∈ θ.support, κ.card = d) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → F n = θ.sum fun κ x => x • P κ n := by
  classical
  have := finite_partitions d
  let ι := {μ : YoungDiagram // μ.card = d}
  have : Fintype ι := Fintype.ofFinite ι
  have hlen : ∀ κ : ι, κ.1.colLen 0 ≤ d := fun κ => by
    conv_rhs => rw [← κ.2]
    rw [YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hmac : ∀ (κ : ι) n, d ≤ n → IsMacdonaldPolynomial (n := n) q v κ.1 (P κ.1 n) :=
    fun κ n hn => hP κ.1 n (by have := hlen κ; omega)
  let L : (ι → K) →ₗ[K] ι → K := Matrix.mulVecLin (Matrix.of fun ν κ : ι =>
    (P κ.1 d).coeff (partitionExponent d ν.1))
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro θ hθ
    by_contra hne
    obtain ⟨κ₀, hκ₀⟩ := Function.ne_iff.1 hne
    obtain ⟨κ, hκ, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun κ : ι => θ κ ≠ 0)
      (fun κ => potential 0 (partitionExponent d κ.1)) ⟨κ₀, by simpa using hκ₀⟩
    refine (Finset.mem_filter.1 hκ).2 ?_
    have h0 := congrFun hθ κ
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at h0
    rw [Finset.sum_eq_single κ, (hmac κ d le_rfl).monic, one_mul] at h0
    · exact h0
    · intro ν _ hν
      by_contra hne'
      refine lt_irrefl _ (((hmac ν d le_rfl).potential_lt h (left_ne_zero_of_mul hne')
        fun e => hν (Subtype.ext (partitionExponent_injective
          ((hlen ν).trans (Nat.le_succ d)) ((hlen κ).trans (Nat.le_succ d)) e.symm))).trans_le
        (hmax ν (Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hne'⟩)))
    · simp
  obtain ⟨θ, hθ⟩ := LinearMap.injective_iff_surjective.1 hinj
    fun ν => (F (max ℓ d)).coeff (partitionExponent (max ℓ d) ν.1)
  refine ⟨(Finsupp.equivFunOnFinite.symm θ).embDomain (Function.Embedding.subtype _),
    fun κ hκ => ?_, max ℓ d, fun n hn => ?_⟩
  · rw [Finsupp.support_embDomain, Finset.mem_map] at hκ
    obtain ⟨μ, -, rfl⟩ := hκ
    exact μ.2
  rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun κ => by simp]
  simp only [Function.Embedding.coe_subtype, Finsupp.coe_equivFunOnFinite_symm]
  have hnℓ : ℓ ≤ n + 1 := by omega
  have hsym : ∀ i : Fin n, simpleSwap i (F n) = F n := fun i => by
    obtain ⟨ψ, hψ, hFψ⟩ := hF
    rw [hFψ n hnℓ]
    exact simpleSwap_of_mem_stableFamilies hψ i (Nat.zero_le _)
  refine sub_eq_zero.1 (eq_zero_of_coeff_partition (d := d) (fun i => ?_) ?_ ?_ ?_)
  · rw [map_sub, map_sum, hsym]
    simp only [map_smul, (hmac _ n (by omega)).symmetric]
  · refine sub_mem (hdeg n hnℓ) (Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ ?_)
    rw [← AddMonoidAlgebra.sum_coeff_single (P κ.1 n)]
    refine Submodule.sum_mem _ fun a ha => ?_
    show (AddMonoidAlgebra.single a ((P κ.1 n).coeff a) : Laurent K n) ∈ degreePart K n d
    rw [show (AddMonoidAlgebra.single a ((P κ.1 n).coeff a) : Laurent K n) =
      (P κ.1 n).coeff a • mon a by simp [mon, AddMonoidAlgebra.smul_single]]
    refine Submodule.smul_mem _ _ (mon_mem_degreePart ?_)
    rw [(hmac κ n (by omega)).sum_eq_card (Finsupp.mem_support_iff.1 ha), κ.2]
  · intro a ha j
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at ha
    by_cases hFa : (F n).coeff a = 0
    · rw [hFa, zero_sub, neg_ne_zero, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at ha
      obtain ⟨κ, -, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      refine ((hmac κ n (by omega)).triangular a ?_).1 j
      simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hκ
      exact right_ne_zero_of_mul hκ
    · exact (hF.nonneg_and_coeff_mem (by trivial) hnℓ a).2 hFa j
  · intro μ hμ _
    have hl := hlen ⟨μ, hμ⟩
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, sub_eq_zero]
    have hpad : ∀ {N : ℕ}, d ≤ N + 1 → partitionExponent n μ =
        padExponent n (partitionExponent N μ) := fun {N} hN =>
      (padExponent_partitionExponent n (hl.trans hN)).symm
    rw [hpad (N := max ℓ d) (by omega),
      hF.coeff_padExponent (by omega) hn (Nat.zero_le _)]
    refine (congrFun hθ ⟨μ, hμ⟩).symm.trans ?_
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm,
      ← hpad (N := max ℓ d) (by omega), hpad (N := d) (by omega),
      (hS κ.1).coeff_padExponent (by have := hlen κ; omega) (by omega) (Nat.zero_le _)]

end DAHA.TypeA
