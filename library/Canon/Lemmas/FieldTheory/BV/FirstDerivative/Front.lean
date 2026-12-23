/-
The terms of a shuffle product with the first place in one of the factors.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Family
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.PermSum

/-!
# The first place in a shuffle product

A shuffle product is the sum of the terms in which the first place goes to the first factor and,
up to the sign of exchanging the factors, those of the exchanged product.  On a function of the
first point times an array of the others the former are the integral of the function against the
shuffle product of the derivative with the other factor.

## Main results

* `BVTheory.mem_shuffles_permCongr_blockPerm_iff`: shuffles that fix the first place.
* `BVTheory.shuffleProduct_eq_frontSum_add`: the two parts.
* `BVTheory.IsFirstDerivative.frontSum_firstTensor`: the value of the first part.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {k a b l : ℕ}

/-- A permutation of the places behind the first one is a shuffle exactly when it makes one with
the first place in front of the first block. -/
theorem mem_shuffles_permCongr_blockPerm_iff (h : 1 + (k + b) = 1 + k + b)
    (τ : Equiv.Perm (Fin (k + b))) :
    (finCongr h).permCongr (blockPerm 1 τ) ∈ shuffles (1 + k) b ↔ τ ∈ shuffles k b := by
  set π := (finCongr h).permCongr (blockPerm 1 τ) with hπ
  have h0 : π.symm (Fin.castAdd b (Fin.castAdd k 0)) = Fin.cast h (Fin.castAdd (k + b) 0) := by
    rw [Equiv.symm_apply_eq, hπ, Equiv.permCongr_apply]
    exact Fin.ext (by simp)
  have h1 : ∀ j, π.symm (Fin.castAdd b (Fin.natAdd 1 j)) =
      Fin.cast h (Fin.natAdd 1 (τ.symm (Fin.castAdd b j))) := fun j => by
    rw [Equiv.symm_apply_eq, hπ, Equiv.permCongr_apply]
    exact Fin.ext (by simp)
  have h2 : ∀ j, π.symm (Fin.natAdd (1 + k) j) =
      Fin.cast h (Fin.natAdd 1 (τ.symm (Fin.natAdd k j))) := fun j => by
    rw [Equiv.symm_apply_eq, hπ, Equiv.permCongr_apply]
    exact Fin.ext (by simp; omega)
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · refine fun hm => ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have := hm.1 (show Fin.natAdd 1 i < Fin.natAdd 1 j by simpa using hij)
      rw [Function.comp_apply, Function.comp_apply, h1, h1, Fin.lt_def] at this
      rw [Function.comp_apply, Function.comp_apply, Fin.lt_def]
      simpa using this
    · have := hm.2 hij
      rw [Function.comp_apply, Function.comp_apply, h2, h2, Fin.lt_def] at this
      rw [Function.comp_apply, Function.comp_apply, Fin.lt_def]
      simpa using this
  · refine fun hm => ⟨fun i j h' => ?_, fun i j hij => ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, Fin.lt_def]
      rw [Fin.lt_def] at h'
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j => simp [Subsingleton.elim i j] at h'
        | right j =>
          rw [Subsingleton.elim i 0, h0, h1]
          simp
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp [Subsingleton.elim j 0] at h'
        | right j =>
          rw [h1, h1]
          simp only [Fin.val_natAdd] at h'
          simpa using hm.1 (show i < j by rw [Fin.lt_def]; omega)
    · rw [Function.comp_apply, Function.comp_apply, h2, h2, Fin.lt_def]
      simpa using hm.2 hij

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The terms of the shuffle product in which the first place goes to the first factor. -/
def frontSum (h : 1 + l = a + b) (F : Functional E a) (G : Functional E b)
    (s : Kernel E (1 + l)) : ℝ :=
  ∑ π ∈ (shuffles a b).filter (fun π => (π (Fin.cast h (Fin.castAdd l 0)) : ℕ) < a),
    tensor F G (reindex π (castKernel h s))

/-- A factor of degree zero never gets the first place. -/
theorem frontSum_zero (h : 1 + l = 0 + b) (F : Functional E 0) (G : Functional E b)
    (s : Kernel E (1 + l)) : frontSum h F G s = 0 := by
  simp [frontSum]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The two parts of a shuffle product**: the first place goes to the first factor, or it goes
to the first factor of the exchanged product. -/
theorem shuffleProduct_eq_frontSum_add (h : 1 + l = a + b) (h' : 1 + l = b + a)
    {F : Functional E a} {G : Functional E b} {d e : ℤ} (hFd : IsOfDegree F d)
    (hGe : IsOfDegree G e) (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (hG : IsDistribution G) (hGc : IsCompact (distSupport G)) {s : Kernel E (1 + l)}
    (hs : IsSmoothKernel s) :
    shuffleProduct F G (castKernel h s) =
      frontSum h F G s + (-1 : ℝ) ^ (d * e) * frontSum h' G F s := by
  rw [shuffleProduct, ← Finset.sum_filter_add_sum_filter_not (shuffles a b)
    (fun π => (π (Fin.cast h (Fin.castAdd l 0)) : ℕ) < a)]
  refine congrArg (_ + ·) ?_
  rw [frontSum, Finset.mul_sum]
  refine Finset.sum_equiv ((finCongr (Nat.add_comm a b)).permCongr.trans
    (Equiv.mulLeft (flipPerm a b))) (fun π => ?_) fun π _ => ?_
  · have hv : ∀ j : Fin (a + b), (flipPerm a b (Fin.cast (Nat.add_comm a b) j) : ℕ) < b ↔
        ¬(j : ℕ) < a := fun j => by
      induction j using Fin.addCases with
      | left i => simp [flipPerm_cast_castAdd]
      | right i =>
        rw [flipPerm_cast_natAdd]
        simp
    simp only [Finset.mem_filter, Equiv.trans_apply, Equiv.coe_mulLeft,
      flipPerm_mul_mem_shuffles_iff, Equiv.Perm.mul_apply, Equiv.permCongr_apply]
    rw [and_congr_right_iff]
    intro _
    rw [finCongr_apply, hv]
    exact Iff.rfl
  · have e : castKernel h' s = castKernel (Nat.add_comm a b) (castKernel h s) := rfl
    rw [Equiv.trans_apply, Equiv.coe_mulLeft, ← reindex_reindex, e, reindex_castKernel,
      tensor_comm hFd hGe hF hFc hG hGc ((hs.castKernel h).reindex π), ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {C : Set M}

/-- **The first part on a function of the first point times an array.** -/
theorem IsFirstDerivative.frontSum_firstTensor (hμ : IsSmoothPositiveDensity n μ)
    {F : Functional E (1 + k)} {δ : M → Fin E.size → Functional E k} (hF : IsDistribution F)
    (hC : IsCompact C) (hFC : distSupport F ⊆ univ.pi fun _ => C) (hδ : IsFirstDerivative μ F δ)
    {G : Functional E b} {q : ℤ} (hG : IsDistribution G) (hGc : IsCompact (distSupport G))
    (hGq : IsOfDegree G q) (hkb : k + b = l) (h : 1 + l = 1 + k + b) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size) {w : Kernel E l}
    (hw : IsSmoothKernel w) :
    frontSum h F G (firstTensor f c w) =
      (-1 : ℝ) ^ (E.degree c * q) * ∫ x, f x * mulTerm l (δ x c) G w ∂μ := by
  subst hkb
  have hval : ∀ x, mulTerm (k + b) (δ x c) G w =
      ∑ τ ∈ shuffles k b, tensor (δ x c) G (reindex τ w) := fun x => by
    rw [mulTerm_add, onSmooth_apply _ hw, shuffleProduct]
  have hterm : ∀ τ : Equiv.Perm (Fin (k + b)),
      tensor F G (reindex ((finCongr h).permCongr (blockPerm 1 τ))
        (castKernel h (firstTensor f c w))) =
      (-1 : ℝ) ^ (E.degree c * q) * ∫ x, f x * tensor (δ x c) G (reindex τ w) ∂μ := by
    intro τ
    set u := reindex τ w
    have hu : IsSmoothKernel u := hw.reindex τ
    set v : Kernel E k := fun z β => G (tensorSlice z β u)
    have hv : IsSmoothKernel v := isSmoothKernel_apply_tensorSlice hG hGc hu
    rw [reindex_castKernel, ← firstTensor_reindex, tensor_apply]
    have e : (fun x α => G (tensorSlice x α (castKernel h (firstTensor f c u))) :
        Kernel E (1 + k)) = firstTensor f c ((-1 : ℝ) ^ (E.degree c * q) • v) := by
      funext x α
      have hx : ∀ {X : Type u} (x : Fin (1 + k) → X) (y : Fin b → X),
          (Fin.append x y ∘ Fin.cast h) (Fin.castAdd (k + b) 0) = x (Fin.castAdd k 0) ∧
            (Fin.append x y ∘ Fin.cast h) ∘ Fin.natAdd 1 = Fin.append (x ∘ Fin.natAdd 1) y := by
        refine fun x y => ⟨?_, funext fun i => ?_⟩
        · rw [Function.comp_apply, show Fin.cast h (Fin.castAdd (k + b) 0) =
            Fin.castAdd b (Fin.castAdd k 0) from Fin.ext rfl, Fin.append_left]
        · induction i using Fin.addCases with
          | left j =>
            rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.natAdd 1
              (Fin.castAdd b j)) = Fin.castAdd b (Fin.natAdd 1 j) from Fin.ext rfl]
            simp
          | right j =>
            rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.natAdd 1
              (Fin.natAdd k j)) = Fin.natAdd (1 + k) j from Fin.ext (by simp; omega)]
            simp
      have hα : ∀ (α : Fin (1 + k) → Fin E.size) (ν : Fin b → Fin E.size),
          (Fin.append α ν ∘ Fin.cast h) (Fin.castAdd (k + b) 0) = α (Fin.castAdd k 0) ∧
            (Fin.append α ν ∘ Fin.cast h) ∘ Fin.natAdd 1 = Fin.append (α ∘ Fin.natAdd 1) ν := by
        refine fun x y => ⟨?_, funext fun i => ?_⟩
        · rw [Function.comp_apply, show Fin.cast h (Fin.castAdd (k + b) 0) =
            Fin.castAdd b (Fin.castAdd k 0) from Fin.ext rfl, Fin.append_left]
        · induction i using Fin.addCases with
          | left j =>
            rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.natAdd 1
              (Fin.castAdd b j)) = Fin.castAdd b (Fin.natAdd 1 j) from Fin.ext rfl]
            simp
          | right j =>
            rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.natAdd 1
              (Fin.natAdd k j)) = Fin.natAdd (1 + k) j from Fin.ext (by simp; omega)]
            simp
      have hs : tensorSlice x α (castKernel h (firstTensor f c u)) =
          (if α (Fin.castAdd k 0) = c then f (x (Fin.castAdd k 0)) else 0) •
            fun y ν => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree ν) *
              u (Fin.append (x ∘ Fin.natAdd 1) y) (Fin.append (α ∘ Fin.natAdd 1) ν) := by
        funext y ν
        simp only [tensorSlice, castKernel, firstTensor, (hα α ν).1, (hα α ν).2, (hx x y).1,
          (hx x y).2, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> ring
      have hs' : IsSmoothKernel (fun y ν => (-1 : ℝ) ^ (E.wordDegree α * E.wordDegree ν) *
          u (Fin.append (x ∘ Fin.natAdd 1) y) (Fin.append (α ∘ Fin.natAdd 1) ν) : Kernel E b) :=
        contMDiff_pi_space.2 fun ν => contMDiff_const.mul ((contMDiff_pi_space.1 hu _).comp
          (contMDiff_append.comp (contMDiff_const.prodMk contMDiff_id)))
      rw [hs, hG.map_smul _ _ ((isAdmissible_iff hGc).2 hs'), firstTensor]
      by_cases hc : α (Fin.castAdd k 0) = c
      · simp only [hc, if_true, Pi.smul_apply, smul_eq_mul, v]
        rw [← hG.map_smul _ _ ((isAdmissible_iff hGc).2 (hu.tensorSlice _ _))]
        refine congrArg (_ * ·) (hGq.apply_congr hG hGc hs' ((hu.tensorSlice _ _).const_smul _)
          fun y ν hν => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, tensorSlice]
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        refine congrArg (· * _) ?_
        have hw' : E.wordDegree α = E.degree c + E.wordDegree (α ∘ Fin.natAdd 1) := by
          simp [FieldBundle.wordDegree, Fin.sum_univ_add, hc]
        rw [hw', show E.wordDegree ν = -q by omega, add_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
          mul_neg, mul_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one,
          ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      · simp [hc]
    rw [e, hδ.apply_firstTensor_of_isSmoothKernel hC hFC hμ hF hf c (hv.const_smul _),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [(hδ.isDistribution x c).map_smul _ _ ((isAdmissible_iff
      (hδ.isCompact_distSupport hC hFC hμ hF x c)).2 hv), tensor_apply]
    ring
  have hint : ∀ τ : Equiv.Perm (Fin (k + b)),
      Integrable (fun x => f x * tensor (δ x c) G (reindex τ w)) μ := fun τ => by
    simp only [tensor_apply]
    exact (hδ.isSmoothFamily hC hFC hμ hF).integrable_apply hC hμ c
      (fun _ => fun z β => G (tensorSlice z β (reindex τ w)))
      ((isSmoothKernel_apply_tensorSlice hG hGc (hw.reindex τ)).comp contMDiff_snd) hf.continuous
  simp only [hval, Finset.mul_sum]
  rw [integral_finsetSum _ fun τ _ => hint τ, Finset.mul_sum, frontSum]
  refine (Finset.sum_bij (fun τ _ => (finCongr h).permCongr (blockPerm 1 τ)) (fun τ hτ => ?_)
    (fun τ _ τ' _ e => ?_) (fun π hπ => ?_) fun τ _ => (hterm τ).symm).symm
  · refine Finset.mem_filter.2 ⟨(mem_shuffles_permCongr_blockPerm_iff h τ).2 hτ, ?_⟩
    simp [Equiv.permCongr_apply]
  · refine Equiv.ext fun i => ?_
    simpa [Equiv.permCongr_apply, Fin.ext_iff] using
      congrArg (fun π : Equiv.Perm (Fin (1 + k + b)) => π (Fin.cast h (Fin.natAdd 1 i))) e
  · obtain ⟨hπs, hπ0⟩ := Finset.mem_filter.1 hπ
    have hp : π (Fin.cast h (Fin.castAdd (k + b) 0)) =
        Fin.castAdd b ⟨_, hπ0⟩ := rfl
    have hle : π.symm (Fin.castAdd b (Fin.castAdd k 0)) = Fin.cast h (Fin.castAdd (k + b) 0) := by
      have hm := (Finset.mem_filter.1 hπs).2.1.monotone
        (show Fin.castAdd k (0 : Fin 1) ≤ ⟨_, hπ0⟩ from Nat.zero_le _)
      rw [Function.comp_apply, Function.comp_apply, ← hp, Equiv.symm_apply_apply] at hm
      exact Fin.ext (Nat.le_zero.1 hm)
    obtain ⟨τ, hτ⟩ := exists_blockPerm_of_apply_eq_self (θ := (finCongr h.symm).permCongr π) (by
      rw [Equiv.permCongr_apply]
      show Fin.cast h.symm (π (Fin.cast h (Fin.castAdd (k + b) 0))) = _
      rw [← hle, Equiv.apply_symm_apply]
      exact Fin.ext rfl)
    have e : (finCongr h).permCongr (blockPerm 1 τ) = π := by
      rw [← hτ]
      exact Equiv.ext fun i => by simp [Equiv.permCongr_apply]
    exact ⟨τ, (mem_shuffles_permCongr_blockPerm_iff h τ).1 (by rwa [e]), e⟩

end BVTheory
