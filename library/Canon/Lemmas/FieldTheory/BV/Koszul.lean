/-
Koszul signs of permutations, and symmetry and degree of functionals on smooth arrays.
-/
import Canon.Lemmas.FieldTheory.BV.Product
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign

/-!
# Koszul signs

The Koszul sign is a cocycle, so permuting the factors is an action; the sign of a permutation
that keeps two blocks is the product of the signs on the blocks.  A symmetric functional with
compact support is invariant on all smooth arrays, and the shuffle product of symmetric
functionals is symmetric.

## Main results

* `BVTheory.koszulSign_mul`, `BVTheory.reindex_reindex`, `BVTheory.koszulSign_blockPerm`
* `BVTheory.existsUnique_shuffle`, `BVTheory.sum_shuffles_comp`
* `BVTheory.IsSymmetric.shuffleProduct`, `BVTheory.IsOfDegree.shuffleProduct`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ}

/-! ### The cocycle -/

/-- The sign of passing the letters `a` and `b` past one another. -/
def letterSign (E : FieldBundle n M) (a b : Fin E.size) : ℝ := (-1 : ℝ) ^ (E.degree a * E.degree b)

/-- The sign of passing two letters is symmetric. -/
theorem letterSign_comm (a b : Fin E.size) : letterSign E a b = letterSign E b a := by
  rw [letterSign, letterSign, mul_comm]

/-- The sign of passing two letters is an involution. -/
theorem letterSign_mul_self (a b : Fin E.size) : letterSign E a b * letterSign E a b = 1 := by
  rw [letterSign, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-- The Koszul sign as a product over pairs. -/
theorem koszulSign_eq_prod (π : Equiv.Perm (Fin k)) (α : Fin k → Fin E.size) :
    koszulSign π α = ∏ p ∈ Equiv.Perm.finPairsLT k,
      if π p.1 < π p.2 then letterSign E (α (π p.1)) (α (π p.2)) else 1 := by
  rw [koszulSign, Finset.prod_comm]
  simp only [Equiv.Perm.finPairsLT, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun j _ => ?_
  symm
  refine Finset.prod_subset_one_on_sdiff (Finset.subset_univ _) (fun i hi => if_neg fun h => ?_)
    fun i hi => ?_
  · exact (Finset.mem_sdiff.1 hi).2
      (Finset.mem_attachFin _ |>.2 (Finset.mem_range.2 (Fin.lt_def.1 h.1)))
  · rw [Finset.mem_attachFin, Finset.mem_range, ← Fin.lt_def] at hi
    simp only [hi, true_and]
    split_ifs
    · rw [letterSign, mul_comm]
    · rfl

/-- **The Koszul sign is a cocycle.** -/
theorem koszulSign_mul (π ρ : Equiv.Perm (Fin k)) (α : Fin k → Fin E.size) :
    koszulSign (π * ρ) α = koszulSign π α * koszulSign ρ (α ∘ π) := by
  rw [koszulSign_eq_prod, koszulSign_eq_prod π, koszulSign_eq_prod ρ]
  have e : (∏ p ∈ Equiv.Perm.finPairsLT k,
      if π p.1 < π p.2 then letterSign E (α (π p.1)) (α (π p.2)) else 1) =
      ∏ p ∈ Equiv.Perm.finPairsLT k,
        if π (Equiv.Perm.signBijAux ρ p).1 < π (Equiv.Perm.signBijAux ρ p).2 then
          letterSign E (α (π (Equiv.Perm.signBijAux ρ p).1)) (α (π (Equiv.Perm.signBijAux ρ p).2))
        else 1 :=
    (Finset.prod_nbij (Equiv.Perm.signBijAux ρ) Equiv.Perm.signBijAux_mem
      Equiv.Perm.signBijAux_injOn Equiv.Perm.signBijAux_surj fun p _ => rfl).symm
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨a, b⟩ := p
  have hab : b < a := Equiv.Perm.mem_finPairsLT.1 hp
  have key : ∀ c e : Fin k, c ≠ e →
      (if π c < π e then letterSign E (α (π c)) (α (π e)) else 1) =
        (if π e < π c then letterSign E (α (π e)) (α (π c)) else 1) *
          letterSign E (α (π c)) (α (π e)) := fun c e hce => by
    rcases lt_or_gt_of_ne (π.injective.ne hce) with h | h
    · rw [if_pos h, if_neg h.not_gt, one_mul]
    · rw [if_neg h.not_gt, if_pos h, letterSign_comm, letterSign_mul_self]
  simp only [Equiv.Perm.signBijAux, Equiv.Perm.mul_apply, Function.comp_apply]
  by_cases hρ : ρ b < ρ a
  · simp only [dif_pos hρ, if_neg hρ.not_gt, mul_one]
    rfl
  · have hρ' : ρ a < ρ b := lt_of_le_of_ne (not_lt.1 hρ) (ρ.injective.ne hab.ne')
    simp only [dif_neg hρ, if_pos hρ']
    exact key _ _ hρ'.ne

/-- Permuting the factors twice is permuting them by the composite. -/
theorem reindex_reindex (π ρ : Equiv.Perm (Fin k)) (s : Kernel E k) :
    reindex π (reindex ρ s) = reindex (π * ρ) s := by
  funext x α
  simp only [reindex, koszulSign_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc]
  ring

/-- The trivial permutation has sign one. -/
theorem koszulSign_one (α : Fin k → Fin E.size) : koszulSign (1 : Equiv.Perm (Fin k)) α = 1 :=
  Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ =>
    if_neg fun h => lt_asymm h.1 h.2

/-- The trivial permutation changes nothing. -/
theorem reindex_one (s : Kernel E k) : reindex (1 : Equiv.Perm (Fin k)) s = s := by
  funext x α
  simp [reindex, koszulSign_one]

/-! ### Permutations of two blocks -/

/-- A permutation of each of two blocks as one permutation. -/
def blockPerm (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) : Equiv.Perm (Fin (k + l)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

/-- A block permutation on the first block. -/
@[simp]
theorem blockPerm_castAdd (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) (i : Fin k) :
    blockPerm σ τ (Fin.castAdd l i) = Fin.castAdd l (σ i) := by
  simp [blockPerm, Equiv.permCongr_apply]

/-- A block permutation on the second block. -/
@[simp]
theorem blockPerm_natAdd (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) (i : Fin l) :
    blockPerm σ τ (Fin.natAdd k i) = Fin.natAdd k (τ i) := by
  simp [blockPerm, Equiv.permCongr_apply]

/-- Appended tuples under a block permutation. -/
theorem append_comp_blockPerm {A : Type*} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (x : Fin k → A) (y : Fin l → A) :
    Fin.append x y ∘ blockPerm σ τ = Fin.append (x ∘ σ) (y ∘ τ) :=
  funext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i

/-- The sign of a block permutation is the product of the signs of the blocks. -/
theorem koszulSign_blockPerm (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    koszulSign (blockPerm σ τ) (Fin.append α β) = koszulSign σ α * koszulSign τ β := by
  have hcc : ∀ i j : Fin k, (Fin.castAdd l i < Fin.castAdd l j) ↔ i < j := fun i j => Iff.rfl
  have hnn : ∀ i j : Fin l, (Fin.natAdd k i < Fin.natAdd k j) ↔ i < j := fun i j =>
    ⟨fun h => by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega,
      fun h => by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega⟩
  have hcn : ∀ (i : Fin k) (j : Fin l), Fin.castAdd l i < Fin.natAdd k j := fun i j => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  simp only [koszulSign, Fin.prod_univ_add, blockPerm_castAdd, blockPerm_natAdd, Fin.append_left,
    Fin.append_right, hcc, hnn]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_eq_left₀]
    · exact Finset.prod_eq_one fun j _ => if_neg fun h => lt_asymm h.2 (hcn _ _)
    · exact Finset.prod_ne_zero_iff.2 fun j _ => by split_ifs <;> positivity
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_eq_right₀]
    · exact Finset.prod_eq_one fun j _ => if_neg fun h => lt_asymm h.1 (hcn _ _)
    · exact Finset.prod_ne_zero_iff.2 fun j _ => by split_ifs <;> positivity

/-- The degree of a word is unchanged by permuting it. -/
theorem wordDegree_comp_perm (α : Fin k → Fin E.size) (σ : Equiv.Perm (Fin k)) :
    E.wordDegree (α ∘ σ) = E.wordDegree α :=
  Equiv.sum_comp σ fun i => E.degree (α i)

/-- The slices of an array permuted within the blocks. -/
theorem tensorSlice_reindex_blockPerm (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (s : Kernel E (k + l)) (x : Fin k → M) (α : Fin k → Fin E.size) :
    tensorSlice x α (reindex (blockPerm σ τ) s) =
      koszulSign σ α • reindex τ (tensorSlice (x ∘ σ) (α ∘ σ) s) := by
  funext y β
  simp only [tensorSlice, reindex, Pi.smul_apply, smul_eq_mul, append_comp_blockPerm,
    koszulSign_blockPerm, wordDegree_comp_perm]
  ring

/-- Every permutation is a block permutation after a unique shuffle. -/
theorem existsUnique_shuffle (ρ : Equiv.Perm (Fin (k + l))) :
    ∃! π : Equiv.Perm (Fin (k + l)), π ∈ shuffles k l ∧ ∃ σ τ, ρ = blockPerm σ τ * π := by
  classical
  let σ := Tuple.sort (ρ.symm ∘ Fin.castAdd l)
  let τ := Tuple.sort (ρ.symm ∘ Fin.natAdd k)
  have hsort : ∀ {m : ℕ} (f : Fin m → Fin (k + l)), Function.Injective f →
      StrictMono (f ∘ Tuple.sort f) := fun f hf =>
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  refine ⟨(blockPerm σ τ)⁻¹ * ρ, ⟨?_, σ, τ, (mul_inv_cancel_left _ _).symm⟩, ?_⟩
  · simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · convert hsort (ρ.symm ∘ Fin.castAdd l) (ρ.symm.injective.comp (Fin.castAdd_injective _ _))
        using 1
      funext i
      simp [σ, Equiv.Perm.mul_def, Equiv.Perm.inv_def]
    · convert hsort (ρ.symm ∘ Fin.natAdd k) (ρ.symm.injective.comp (Fin.natAdd_injective _ _))
        using 1
      funext i
      simp [τ, Equiv.Perm.mul_def, Equiv.Perm.inv_def]
  · rintro π ⟨hπ, σ', τ', hρ⟩
    simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    obtain ⟨h1, h2⟩ := hπ
    have e1 : ρ.symm ∘ Fin.castAdd l ∘ σ' = π.symm ∘ Fin.castAdd l := funext fun i => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq,
        hρ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, blockPerm_castAdd]
    have e2 : ρ.symm ∘ Fin.natAdd k ∘ τ' = π.symm ∘ Fin.natAdd k := funext fun i => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_eq,
        hρ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, blockPerm_natAdd]
    have hσ : σ' = σ := by
      have := (hsort (ρ.symm ∘ Fin.castAdd l)
        (ρ.symm.injective.comp (Fin.castAdd_injective _ _))).range_inj
        (g := (ρ.symm ∘ Fin.castAdd l) ∘ σ') (by rw [Function.comp_assoc, e1]; exact h1)
      exact Equiv.ext fun i => (ρ.symm.injective.comp (Fin.castAdd_injective _ _))
        (congrFun (this.1 (by simp [σ'.surjective.range_comp])).symm i)
    have hτ : τ' = τ := by
      have := (hsort (ρ.symm ∘ Fin.natAdd k)
        (ρ.symm.injective.comp (Fin.natAdd_injective _ _))).range_inj
        (g := (ρ.symm ∘ Fin.natAdd k) ∘ τ') (by rw [Function.comp_assoc, e2]; exact h2)
      exact Equiv.ext fun i => (ρ.symm.injective.comp (Fin.natAdd_injective _ _))
        (congrFun (this.1 (by simp [τ'.surjective.range_comp])).symm i)
    rw [hρ, hσ, hτ, inv_mul_cancel_left]

/-- A function on permutations invariant under block permutations has the same sum over shuffles
after composing with any permutation. -/
theorem sum_shuffles_comp {A : Type*} [AddCommMonoid A] (f : Equiv.Perm (Fin (k + l)) → A)
    (hf : ∀ σ τ ρ, f (blockPerm σ τ * ρ) = f ρ) (θ : Equiv.Perm (Fin (k + l))) :
    ∑ π ∈ shuffles k l, f (π * θ) = ∑ π ∈ shuffles k l, f π := by
  classical
  choose c hc hcu using fun ρ => existsUnique_shuffle (k := k) (l := l) ρ
  refine Finset.sum_bij (fun π _ => c (π * θ)) (fun π _ => (hc _).1) (fun π₁ h₁ π₂ h₂ he => ?_)
    (fun π hπ => ⟨c (π * θ⁻¹), (hc _).1, ?_⟩) (fun π _ => ?_)
  · obtain ⟨σ₁, τ₁, e₁⟩ := (hc (π₁ * θ)).2
    obtain ⟨σ₂, τ₂, e₂⟩ := (hc (π₂ * θ)).2
    have e : π₁ = blockPerm σ₁ τ₁ * (blockPerm σ₂ τ₂)⁻¹ * π₂ := by
      apply mul_right_cancel (b := θ)
      rw [e₁, mul_assoc _ π₂, e₂, he, mul_assoc, inv_mul_cancel_left]
    have hb : ∃ σ τ, π₁ = blockPerm σ τ * π₂ := ⟨σ₁ * σ₂⁻¹, τ₁ * τ₂⁻¹, by
      rw [e]
      congr 1
      rw [mul_inv_eq_iff_eq_mul]
      exact Equiv.ext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i⟩
    have hid : ∃ σ τ, π₁ = blockPerm σ τ * π₁ := ⟨1, 1, by
      rw [show blockPerm (1 : Equiv.Perm (Fin k)) (1 : Equiv.Perm (Fin l)) = 1 from
        Equiv.ext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i, one_mul]⟩
    exact ((existsUnique_shuffle π₁).unique ⟨h₁, hid⟩ ⟨h₂, hb⟩)
  · obtain ⟨σ, τ, e⟩ := (hc (π * θ⁻¹)).2
    refine (existsUnique_shuffle (c (π * θ⁻¹) * θ)).unique (hc _) ⟨hπ, σ⁻¹, τ⁻¹, ?_⟩
    have hbi : blockPerm σ⁻¹ τ⁻¹ = (blockPerm σ τ)⁻¹ := eq_inv_of_mul_eq_one_left <|
      Equiv.ext fun i => Fin.addCases (fun j => by simp) (fun j => by simp) i
    rw [hbi, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e, inv_mul_cancel_right]
  · obtain ⟨σ, τ, e⟩ := (hc (π * θ)).2
    exact (congrArg f e).trans (hf σ τ _)

/-! ### Symmetry and degree on smooth arrays -/

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A symmetric functional with compact support is invariant on all smooth arrays. -/
theorem IsSymmetric.apply_reindex {F : Functional E k} (h : IsSymmetric F)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (π : Equiv.Perm (Fin k))
    {s : Kernel E k} (hs : IsSmoothKernel s) : F (reindex π s) = F s := by
  classical
  obtain ⟨h1, h2⟩ := hF.reindex_spec hFc π
    (H := fun s => if IsSmoothKernel s then F (reindex π s) else 0) (fun s hs => if_pos hs)
    (fun s hs => if_neg hs)
  have hc := (hFc.image (continuous_pi fun i => continuous_apply (π i))).of_isClosed_subset
    (isClosed_distSupport _) h2
  have e := h1.ext_testKernel hF hc hFc fun t ht => (if_pos ht.1).trans (h π t ht)
  exact (if_pos hs).symm.trans (congrFun e s)

/-- A functional with compact support of degree `d` vanishes on every smooth array without
components of degree `-d`. -/
theorem IsOfDegree.apply_eq_zero {F : Functional E k} {d : ℤ} (h : IsOfDegree F d)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) {s : Kernel E k}
    (hs : IsSmoothKernel s) (h0 : ∀ x α, E.wordDegree α + d = 0 → s x α = 0) : F s = 0 := by
  obtain ⟨χ, hχ, hc, -, h1⟩ := exists_pow_cutoff (n := n) hFc isOpen_univ (subset_univ _)
  rw [← hF.apply_mul_fun hFc hχ h1 hs]
  exact h _ (hs.isTestKernel_mul_fun hχ hc) fun x α hd => by simp [h0 x α hd]

/-- The tensor product of symmetric functionals is invariant under the permutations that keep the
two blocks. -/
theorem tensor_reindex_blockPerm {F : Functional E k} {G : Functional E l}
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) (hFs : IsSymmetric F) (hGs : IsSymmetric G)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) {s : Kernel E (k + l)}
    (hs : IsSmoothKernel s) : tensor F G (reindex (blockPerm σ τ) s) = tensor F G s := by
  have hsl := isSmoothKernel_apply_tensorSlice hG hGc hs
  rw [tensor_apply, tensor_apply,
    ← hFs.apply_reindex hF hFc σ (s := fun x α => G (tensorSlice x α s)) hsl]
  congr 1
  funext x α
  rw [tensorSlice_reindex_blockPerm,
    hG.map_smul _ _ ((isAdmissible_iff hGc).2 ((hs.tensorSlice _ _).reindex τ)),
    hGs.apply_reindex hG hGc τ (hs.tensorSlice _ _)]
  rfl

/-- **The shuffle product of symmetric functionals is symmetric.** -/
theorem IsSymmetric.shuffleProduct {F : Functional E k} {G : Functional E l}
    (hFs : IsSymmetric F) (hGs : IsSymmetric G) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {H : Functional E (k + l)}
    (hH : ∀ s, IsSmoothKernel s → H s = BVTheory.shuffleProduct F G s) : IsSymmetric H := by
  intro θ s hs
  rw [hH _ (hs.1.reindex θ), hH _ hs.1]
  simp only [BVTheory.shuffleProduct, reindex_reindex]
  exact sum_shuffles_comp (fun π => tensor F G (reindex π s)) (fun σ τ ρ => by
    rw [← reindex_reindex]
    exact tensor_reindex_blockPerm hF hFc hG hGc hFs hGs σ τ (hs.1.reindex ρ)) θ

/-- **The shuffle product adds degrees.** -/
theorem IsOfDegree.shuffleProduct {F : Functional E k} {G : Functional E l} {d e : ℤ}
    (hFd : IsOfDegree F d) (hGe : IsOfDegree G e) (hF : IsDistribution F)
    (hFc : IsCompact (distSupport F)) (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    {H : Functional E (k + l)}
    (hH : ∀ s, IsSmoothKernel s → H s = BVTheory.shuffleProduct F G s) :
    IsOfDegree H (d + e) := by
  intro s hs h0
  rw [hH _ hs.1]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [tensor_apply]
  refine hFd.apply_eq_zero hF hFc (isSmoothKernel_apply_tensorSlice hG hGc (hs.1.reindex π))
    fun x α hα => hGe.apply_eq_zero hG hGc ((hs.1.reindex π).tensorSlice x α) fun y β hβ => ?_
  have hdeg : E.wordDegree (Fin.append α β ∘ π) + (d + e) = 0 := by
    rw [wordDegree_comp_perm, wordDegree_append]
    omega
  simp [tensorSlice, reindex, h0 _ _ hdeg]

end BVTheory
