/-
An insertion beside a function of one more point.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Front
import Canon.Lemmas.FieldTheory.BV.Insertion.Separate

/-!
# An insertion beside the first place

The shuffles that put the first place into the second block are those of the other places followed
by the permutation that puts the first place behind the first block.  On a function of that point
times an array, an insertion then gives the function times its value, up to the sign of passing.

## Main results

* `BVTheory.mem_shuffles_frontFlip_iff`, `BVTheory.exists_frontFlip_of_mem_shuffles`
* `BVTheory.IsInsertion.applyFirst_frontFlip_firstTensor`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {a b : ℕ}

/-- The permutation that a permutation of the places behind the first one makes with the first
place in front of the second block. -/
def behindPerm (τ : Equiv.Perm (Fin (a + b))) : Equiv.Perm (Fin (a + (1 + b))) :=
  frontFlip a b * (finCongr (one_add_add_eq a b)).permCongr (blockPerm 1 τ)

/-- It puts the first place in front of the second block. -/
theorem behindPerm_apply_zero (τ : Equiv.Perm (Fin (a + b))) :
    behindPerm τ (Fin.cast (one_add_add_eq a b) (Fin.castAdd (a + b) 0)) =
      Fin.natAdd a (Fin.castAdd b 0) := by
  rw [behindPerm, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  simp [frontFlip_apply_zero]

/-- Its inverse on the first block. -/
theorem behindPerm_symm_castAdd (τ : Equiv.Perm (Fin (a + b))) (j : Fin a) :
    (behindPerm τ).symm (Fin.castAdd (1 + b) j) =
      Fin.cast (one_add_add_eq a b) (Fin.natAdd 1 (τ.symm (Fin.castAdd b j))) := by
  rw [Equiv.symm_apply_eq, behindPerm, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  have e : (finCongr (Nat.add_assoc a 1 b)).symm
      (Fin.cast (one_add_add_eq a b) (Fin.natAdd 1 (Fin.castAdd b j))) =
      Fin.castAdd b (Fin.cast (Nat.add_comm 1 a) (Fin.natAdd 1 j)) := Fin.ext rfl
  simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, blockPerm_natAdd,
    Equiv.apply_symm_apply]
  rw [frontFlip, Equiv.permCongr_apply, e, blockPerm_castAdd, flipPerm_cast_natAdd]
  exact Fin.ext rfl

/-- Its inverse on the rest of the second block. -/
theorem behindPerm_symm_natAdd (τ : Equiv.Perm (Fin (a + b))) (j : Fin b) :
    (behindPerm τ).symm (Fin.natAdd a (Fin.natAdd 1 j)) =
      Fin.cast (one_add_add_eq a b) (Fin.natAdd 1 (τ.symm (Fin.natAdd a j))) := by
  rw [Equiv.symm_apply_eq, behindPerm, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
  have e : (finCongr (Nat.add_assoc a 1 b)).symm
      (Fin.cast (one_add_add_eq a b) (Fin.natAdd 1 (Fin.natAdd a j))) = Fin.natAdd (a + 1) j :=
    Fin.ext (by simp; omega)
  simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, blockPerm_natAdd,
    Equiv.apply_symm_apply]
  rw [frontFlip, Equiv.permCongr_apply, e, blockPerm_natAdd]
  exact Fin.ext (by simp; omega)

/-- It is a shuffle exactly when the permutation of the other places is one. -/
theorem mem_shuffles_frontFlip_iff (τ : Equiv.Perm (Fin (a + b))) :
    behindPerm τ ∈ shuffles a (1 + b) ↔ τ ∈ shuffles a b := by
  have h0 : (behindPerm τ).symm (Fin.natAdd a (Fin.castAdd b 0)) =
      Fin.cast (one_add_add_eq a b) (Fin.castAdd (a + b) 0) := by
    rw [Equiv.symm_apply_eq, behindPerm_apply_zero]
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
    ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
  · have := h hij
    simp only [Function.comp_apply, behindPerm_symm_castAdd, Fin.lt_def] at this ⊢
    simpa using this
  · simp only [Function.comp_apply, behindPerm_symm_castAdd, Fin.lt_def]
    simpa using h hij
  · have := h (show Fin.natAdd 1 i < Fin.natAdd 1 j by simpa using hij)
    simp only [Function.comp_apply, behindPerm_symm_natAdd, Fin.lt_def] at this ⊢
    simpa using this
  · induction i using Fin.addCases with
    | left i =>
      rw [Subsingleton.elim i 0] at hij ⊢
      induction j using Fin.addCases with
      | left j => simp [Subsingleton.elim j 0] at hij
      | right j =>
        simp only [Function.comp_apply, h0, behindPerm_symm_natAdd, Fin.lt_def]
        simp
    | right i =>
      induction j using Fin.addCases with
      | left j => simp [Fin.lt_def] at hij
      | right j =>
        simp only [Function.comp_apply, behindPerm_symm_natAdd, Fin.lt_def]
        simpa using h (show i < j by simpa using hij)

/-- Distinct permutations of the other places give distinct ones. -/
theorem behindPerm_injective : Function.Injective (behindPerm (a := a) (b := b)) := fun τ τ' h =>
  Equiv.ext fun i => by
    have := congrArg (fun π : Equiv.Perm (Fin (a + (1 + b))) =>
      (frontFlip a b)⁻¹ (π (Fin.cast (one_add_add_eq a b) (Fin.natAdd 1 i)))) h
    simpa [behindPerm, Equiv.permCongr_apply] using this

/-- Every shuffle that puts the first place into the second block is of this form. -/
theorem exists_frontFlip_of_mem_shuffles {π : Equiv.Perm (Fin (a + (1 + b)))}
    (hπ : π ∈ shuffles a (1 + b))
    (h0 : ¬(π (Fin.cast (one_add_add_eq a b) (Fin.castAdd (a + b) 0)) : ℕ) < a) :
    ∃ τ ∈ shuffles a b, behindPerm τ = π := by
  set p₀ := Fin.cast (one_add_add_eq a b) (Fin.castAdd (a + b) 0)
  have hp₀ : π p₀ = Fin.natAdd a (Fin.castAdd b 0) := by
    obtain ⟨j, hj⟩ : ∃ j, π p₀ = Fin.natAdd a j := by
      generalize hq : π p₀ = q at h0
      induction q using Fin.addCases with
      | left i => simp at h0
      | right j => exact ⟨j, rfl⟩
    have hle : (Fin.castAdd b 0 : Fin (1 + b)) ≤ j := Nat.zero_le _
    have hm := (Finset.mem_filter.1 hπ).2.2.monotone hle
    rw [Function.comp_apply, Function.comp_apply, ← hj, Equiv.symm_apply_apply] at hm
    have : π.symm (Fin.natAdd a (Fin.castAdd b 0)) = p₀ := le_antisymm hm (Nat.zero_le _)
    rw [← (Equiv.symm_apply_eq π).1 this]
  obtain ⟨τ, hτ⟩ := exists_blockPerm_of_apply_eq_self
    (θ := (finCongr (one_add_add_eq a b).symm).permCongr ((frontFlip a b)⁻¹ * π)) (by
      rw [Equiv.permCongr_apply]
      show Fin.cast (one_add_add_eq a b).symm ((frontFlip a b)⁻¹ (π p₀)) = _
      rw [hp₀, ← frontFlip_apply_zero]
      simp)
  have e : behindPerm τ = π := by
    rw [behindPerm, ← hτ]
    exact Equiv.ext fun i => by simp [Equiv.permCongr_apply]
  exact ⟨τ, (mem_shuffles_frontFlip_iff τ).1 (e ▸ hπ), e⟩

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- A twist of a function of the first point times an array. -/
theorem degreeTwist_firstTensor (d : ℤ) (f : M → ℝ) (c : Fin E.size) {k : ℕ} (w : Kernel E k) :
    degreeTwist d (firstTensor f c w) =
      (-1 : ℝ) ^ (d * E.degree c) • firstTensor f c (degreeTwist d w) := by
  funext y α
  simp only [Pi.smul_apply, smul_eq_mul, degreeTwist, firstTensor]
  split_ifs with h
  · rw [show E.wordDegree α = E.degree c + E.wordDegree (α ∘ Fin.natAdd 1) by
      simp [FieldBundle.wordDegree, Fin.sum_univ_add, ← h], mul_add, ← neg_one_zpow_mul]
    ring
  · simp

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **An insertion beside a function of one more point.** -/
theorem IsInsertion.applyFirst_frontFlip_firstTensor {B : MultiOp E a} {e : ℤ}
    (hB : IsInsertion e B) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size)
    {u : Kernel E (a + b)} (hu : IsSmoothKernel u) :
    applyFirst B (reindex (frontFlip a b) (castKernel (one_add_add_eq a b) (firstTensor f c u))) =
      (-1 : ℝ) ^ (e * E.degree c) •
        reindex (frontFlip 1 b) (castKernel (one_add_add_eq 1 b) (firstTensor f c (applyFirst B u))) := by
  classical
  funext p μ
  obtain ⟨y, p, rfl⟩ : ∃ (y : Fin 1 → M) (q : Fin (1 + b) → M), p = Fin.append y q :=
    ⟨p ∘ Fin.castAdd _, p ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := p)).symm⟩
  obtain ⟨z, r, rfl⟩ : ∃ (z : Fin 1 → M) (r : Fin b → M), p = Fin.append z r :=
    ⟨p ∘ Fin.castAdd _, p ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := p)).symm⟩
  obtain ⟨γ, μ, rfl⟩ : ∃ (γ : Fin 1 → Fin E.size) (q : Fin (1 + b) → Fin E.size),
      μ = Fin.append γ q :=
    ⟨μ ∘ Fin.castAdd _, μ ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := μ)).symm⟩
  obtain ⟨γ', δ, rfl⟩ : ∃ (γ' : Fin 1 → Fin E.size) (δ : Fin b → Fin E.size),
      μ = Fin.append γ' δ :=
    ⟨μ ∘ Fin.castAdd _, μ ∘ Fin.natAdd 1, (Fin.append_castAdd_natAdd (f := μ)).symm⟩
  have hn : ∀ {j : ℕ} (p : Fin 1 → M) (q : Fin j → M), Fin.append p q ∘ Fin.natAdd 1 = q :=
    fun p q => funext fun i => Fin.append_right p q i
  have hn' : ∀ {j : ℕ} (p : Fin 1 → Fin E.size) (q : Fin j → Fin E.size),
      Fin.append p q ∘ Fin.natAdd 1 = q :=
    fun p q => funext fun i => Fin.append_right p q i
  set X := reindex (frontFlip a b) (castKernel (one_add_add_eq a b) (firstTensor f c u))
  have hX : IsSmoothKernel (firstSlice (Fin.append z r) (Fin.append γ' δ) X) :=
    (((isSmoothKernel_firstTensor hf c hu).castKernel _).reindex _).firstSlice _ _
  have hv := hu.firstSlice r δ
  set κ : ℝ := (-1 : ℝ) ^ ((E.degree (γ 0) - e) * E.degree c) *
    (if γ' 0 = c then f (z 0) else 0)
  have hF := hB.isDistribution (y 0) (γ 0)
  have hFc := hB.isCompact_distSupport (y 0) (γ 0)
  have h : evalFunctional B (y 0) (γ 0) (firstSlice (Fin.append z r) (Fin.append γ' δ) X) =
      κ * evalFunctional B (y 0) (γ 0) (firstSlice r δ u) := by
    rw [← hF.map_smul _ _ ((isAdmissible_iff hFc).2 hv)]
    refine (hB.isOfDegree _ _).apply_congr hF hFc hX (hv.const_smul _) fun x α hα => ?_
    simp only [X, firstSlice, reindex_frontFlip_apply, firstTensor, Fin.append_left, hn, hn',
      Pi.smul_apply, smul_eq_mul, κ]
    split_ifs with hc
    · rw [show E.wordDegree α = E.degree (γ 0) - e by omega,
        show E.wordDegree γ' = E.degree c by simp [FieldBundle.wordDegree, hc]]
      ring
    · simp
  simp only [evalFunctional, onSmooth_apply _ hX, onSmooth_apply _ hv] at h
  show applyFirst B X _ _ = _ * reindex (frontFlip 1 b) (castKernel (one_add_add_eq 1 b) _)
    (Fin.append y (Fin.append z r)) (Fin.append γ (Fin.append γ' δ))
  rw [applyFirst_eq, hn, hn', Fin.append_left, Fin.append_left, h, reindex_frontFlip_apply]
  simp only [firstTensor, Fin.append_left, hn, hn', applyFirst_eq, κ]
  split_ifs with hc
  · rw [show E.wordDegree γ = E.degree (γ 0) by simp [FieldBundle.wordDegree],
      show E.wordDegree γ' = E.degree c by simp [FieldBundle.wordDegree, hc],
      show (-1 : ℝ) ^ ((E.degree (γ 0) - e) * E.degree c) =
        (-1 : ℝ) ^ (e * E.degree c) * (-1 : ℝ) ^ (E.degree (γ 0) * E.degree c) from by
          rw [neg_one_zpow_mul]
          refine neg_one_zpow_congr ?_
          push_cast
          generalize (E.degree (γ 0) : ZMod 2) = g
          generalize (e : ZMod 2) = i
          generalize (E.degree c : ZMod 2) = d
          revert g i d
          decide]
    ring
  · simp

end BVTheory
