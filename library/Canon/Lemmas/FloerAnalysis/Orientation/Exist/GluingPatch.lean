/-
Patching the inverses of bordered operators into one of a joint border.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.AugmentedOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Patching bordered operators

Finitely many bordered operators with a bound on their inverses, and partitions of unity of the two
spaces that almost commute with the operators and almost keep the vectors of their own borders
and lose those of the others, give an inverse of the operator bordered by all their borders at
once, the matrix being block diagonal.  Its inverse is bounded uniformly and is close to the
patched one.

## Main definitions

* `FloerAnalysis.Orientation.blockCoordinates`: coordinates in blocks.

## Main results

* `FloerAnalysis.Orientation.exists_inverse_bordered_patching`: the patched inverse.
* `FloerAnalysis.Orientation.exists_inverse_bordered_patching_moved`: the same for pieces moved
  by isometries.
-/

open Set
open scoped Matrix

noncomputable section

namespace FloerAnalysis.Orientation

variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {μ : ℕ} {pos : ∀ i, Fin (m i) → Fin μ}

/-- The coordinates in `ℝ^μ` read in blocks. -/
def blockCoordinates (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2) :
    (Fin μ → ℝ) ≃ₗᵢ[ℝ] ((i : ι) → Fin (m i) → ℝ) where
  toFun q i j := q (pos i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p k := p ((Equiv.ofBijective _ h).symm k).1 ((Equiv.ofBijective _ h).symm k).2
  left_inv q := funext fun k => congrArg q ((Equiv.ofBijective _ h).apply_symm_apply k)
  right_inv p := funext fun i => funext fun j =>
    congrArg (fun x : Σ i, Fin (m i) => p x.1 x.2) ((Equiv.ofBijective _ h).symm_apply_apply ⟨i, j⟩)
  norm_map' q := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm q (pos i j))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
    obtain ⟨⟨i, j⟩, rfl⟩ := h.2 k
    exact (norm_le_pi_norm (fun j => q (pos i j)) j).trans
      (norm_le_pi_norm (fun i j => q (pos i j)) i)

/-- The value of the coordinates in blocks. -/
theorem blockCoordinates_apply (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2)
    (q : Fin μ → ℝ) (i : ι) (j : Fin (m i)) : blockCoordinates h q i j = q (pos i j) :=
  rfl

/-- A sum over all coordinates, block by block. -/
theorem sum_blockCoordinates {M : Type*} [AddCommMonoid M]
    (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2) (g : Fin μ → M) :
    ∑ k, g k = ∑ i, ∑ j, g (pos i j) := by
  rw [← Fintype.sum_sigma' fun i j => g (pos i j)]
  exact (Fintype.sum_bijective _ h _ g fun _ => rfl).symm

/-- The block `i` as coordinates in `ℝ^μ`. -/
def blockInclusion [DecidableEq ι] (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2)
    (i : ι) : (Fin (m i) → ℝ) →L[ℝ] (Fin μ → ℝ) :=
  ((blockCoordinates h).symm.toContinuousLinearEquiv :
      ((i : ι) → Fin (m i) → ℝ) →L[ℝ] (Fin μ → ℝ)).comp
    (ContinuousLinearMap.single ℝ (fun i => Fin (m i) → ℝ) i)

/-- The blocks of an included block. -/
theorem blockCoordinates_blockInclusion [DecidableEq ι]
    (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2) (i : ι) (p : Fin (m i) → ℝ) :
    blockCoordinates h (blockInclusion h i p) = Pi.single i p :=
  (blockCoordinates h).apply_symm_apply _

/-- An included block keeps the norm at most. -/
theorem norm_blockInclusion_le [DecidableEq ι]
    (h : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2) (i : ι) (p : Fin (m i) → ℝ) :
    ‖blockInclusion h i p‖ ≤ ‖p‖ := by
  rw [← (blockCoordinates h).norm_map, blockCoordinates_blockInclusion]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj, norm_zero]
    exact norm_nonneg _

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Patched inverse of a bordered operator.** -/
theorem exists_inverse_bordered_patching [DecidableEq ι] {n : ι → ℕ} {ν : ℕ}
    {posn : ∀ i, Fin (n i) → Fin ν}
    (hm : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2)
    (hn : Function.Bijective fun x : Σ i, Fin (n i) => posn x.1 x.2)
    {L : W →L[ℝ] E} {eG : Fin μ → E} {ℓG : Fin ν → W →L[ℝ] ℝ}
    {MG : Matrix (Fin ν) (Fin μ) ℝ} {L' : ι → W →L[ℝ] E} {e' : ∀ i, Fin (m i) → E}
    {ℓ' : ∀ i, Fin (n i) → W →L[ℝ] ℝ} {M' : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℝ}
    (he : ∀ i j, eG (pos i j) = e' i j) (hℓ : ∀ i j, ℓG (posn i j) = ℓ' i j)
    (hMG : ∀ i j l, MG (posn i j) (pos i l) = M' i j l)
    (hMG0 : ∀ i k j l, i ≠ k → MG (posn i j) (pos k l) = 0)
    (a : ∀ i, (W × (Fin (m i) → ℝ)) ≃L[ℝ] E × (Fin (n i) → ℝ))
    (ha : ∀ i x, a i x = bordered (L' i) (e' i) (ℓ' i) (M' i) x)
    (cutW resW : ι → W →L[ℝ] W) (cutE resE : ι → E →L[ℝ] E) {c M₀ η δ : ℝ} (hc : 1 ≤ c)
    (hM₀ : 0 ≤ M₀) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hW : ∀ w, ∑ i, cutW i (resW i w) = w) (hE : ∀ y, ∑ i, cutE i (resE i y) = y)
    (haM : ∀ i, ‖((a i).symm : E × (Fin (n i) → ℝ) →L[ℝ] W × (Fin (m i) → ℝ))‖ ≤ M₀)
    (hcW : ∀ i, ‖cutW i‖ ≤ c) (hrE : ∀ i, ‖resE i‖ ≤ c)
    (hins : ∀ i w, ‖L (cutW i w) - cutE i (L' i w)‖ ≤ η * ‖w‖)
    (hres : ∀ i w, ‖resE i (L w) - L' i (resW i w)‖ ≤ η * ‖w‖)
    (hcute : ∀ i j, ‖cutE i (e' i j) - e' i j‖ ≤ δ)
    (hrese : ∀ i j, ‖resE i (e' i j) - e' i j‖ ≤ δ)
    (hrese0 : ∀ i k j, i ≠ k → ‖resE i (e' k j)‖ ≤ δ)
    (hℓcut : ∀ i j w, ℓ' i j (cutW i w) = ℓ' i j w)
    (hℓcut0 : ∀ i k j w, i ≠ k → ℓ' k j (cutW i w) = 0)
    (hℓres : ∀ i j w, ℓ' i j (resW i w) = ℓ' i j w)
    (hsmall : Fintype.card ι * c * M₀ * (η + μ * δ) ≤ 1 / 2) :
    ∃ A : (W × (Fin μ → ℝ)) ≃L[ℝ] E × (Fin ν → ℝ), (∀ x, A x = bordered L eG ℓG MG x) ∧
      ‖(A.symm : E × (Fin ν → ℝ) →L[ℝ] W × (Fin μ → ℝ))‖ ≤ 2 * Fintype.card ι * c * c * M₀ ∧
      ∀ i x, ‖A (cutW i x.1, blockInclusion hm i x.2) -
        (cutE i (a i x).1, blockInclusion hn i (a i x).2)‖ ≤ (η + μ * δ) * ‖x‖ := by
  set B := bordered L eG ℓG MG
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  -- the two parts of the value
  have hfst : ∀ (w : W) (q : Fin μ → ℝ), (B (w, q)).1 =
      L w + ∑ k, ∑ j, blockCoordinates hm q k j • e' k j := fun w q => by
    simp only [B, bordered_apply, sum_blockCoordinates hm, blockCoordinates_apply, he]
  have hsnd : ∀ (w : W) (q : Fin μ → ℝ) k j, (B (w, q)).2 (posn k j) =
      ℓ' k j w + (M' k *ᵥ blockCoordinates hm q k) j := by
    intro w q k j
    simp only [B, bordered_apply, Pi.add_apply, hℓ, Matrix.mulVec, dotProduct,
      sum_blockCoordinates hm, blockCoordinates_apply]
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hMG0 k i _ _ hi.symm])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp only [hMG]
  have hcard : ∑ i, (m i : ℝ) = μ := by
    have h := sum_blockCoordinates hm fun _ => (1 : ℝ)
    simpa using h.symm
  let insW : ∀ i, W × (Fin (m i) → ℝ) →L[ℝ] W × (Fin μ → ℝ) := fun i =>
    (cutW i).prodMap (blockInclusion hm i)
  let rW : ∀ i, W × (Fin μ → ℝ) →L[ℝ] W × (Fin (m i) → ℝ) := fun i =>
    (resW i).prodMap ((ContinuousLinearMap.proj i).comp
      ((blockCoordinates hm).toContinuousLinearEquiv :
        (Fin μ → ℝ) →L[ℝ] ((i : ι) → Fin (m i) → ℝ)))
  let insE : ∀ i, E × (Fin (n i) → ℝ) →L[ℝ] E × (Fin ν → ℝ) := fun i =>
    (cutE i).prodMap (blockInclusion hn i)
  let rE : ∀ i, E × (Fin ν → ℝ) →L[ℝ] E × (Fin (n i) → ℝ) := fun i =>
    (resE i).prodMap ((ContinuousLinearMap.proj i).comp
      ((blockCoordinates hn).toContinuousLinearEquiv :
        (Fin ν → ℝ) →L[ℝ] ((i : ι) → Fin (n i) → ℝ)))
  have hsum : ∀ x, ∑ i, insW i (rW i x) = x := fun x => by
    refine Prod.ext ((Prod.fst_sum).trans (hW x.1)) ((Prod.snd_sum).trans ?_)
    refine (blockCoordinates hm).injective ?_
    rw [map_sum]
    simp only [insW, rW, ContinuousLinearMap.coe_prodMap', Prod.map,
      blockCoordinates_blockInclusion]
    exact Finset.univ_sum_single _
  have hsumE : ∀ y, ∑ i, insE i (rE i y) = y := fun y => by
    refine Prod.ext ((Prod.fst_sum).trans (hE y.1)) ((Prod.snd_sum).trans ?_)
    refine (blockCoordinates hn).injective ?_
    rw [map_sum]
    simp only [insE, rE, ContinuousLinearMap.coe_prodMap', Prod.map,
      blockCoordinates_blockInclusion]
    exact Finset.univ_sum_single _
  have hiW : ∀ i, ‖insW i‖ ≤ c := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_
    simp only [insW, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.norm_def]
    exact max_le (((cutW i).le_of_opNorm_le (hcW i) _).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0))
      ((norm_blockInclusion_le hm i _).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_left (by positivity) hc)))
  have hrEn : ∀ i, ‖rE i‖ ≤ c := fun i => by
    refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun y => ?_
    simp only [rE, ContinuousLinearMap.coe_prodMap', Prod.map, Prod.norm_def]
    exact max_le (((resE i).le_of_opNorm_le (hrE i) _).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0))
      (((norm_le_pi_norm (blockCoordinates hn y.2) i).trans
        ((blockCoordinates hn).norm_map y.2).le).trans ((le_max_right _ _).trans
          (le_mul_of_one_le_left (by positivity) hc)))
  have hI : ∀ i x, ‖B (insW i x) - insE i (a i x)‖ ≤ (η + μ * δ) * ‖x‖ := by
    intro i x
    have h2 : (B (insW i x)).2 = (insE i (a i x)).2 := by
      refine (blockCoordinates hn).injective (funext fun k => funext fun j => ?_)
      show (B (cutW i x.1, blockInclusion hm i x.2)).2 (posn k j) =
        blockCoordinates hn (blockInclusion hn i (a i x).2) k j
      rw [hsnd, blockCoordinates_blockInclusion, blockCoordinates_blockInclusion, ha,
        bordered_apply]
      rcases eq_or_ne k i with rfl | hk
      · simp [hℓcut]
      · simp [Pi.single_eq_of_ne hk, hℓcut0 i k j x.1 hk.symm]
    have h1 : (B (insW i x)).1 - (insE i (a i x)).1 =
        (L (cutW i x.1) - cutE i (L' i x.1)) + ∑ j, x.2 j • (e' i j - cutE i (e' i j)) := by
      show (B (cutW i x.1, blockInclusion hm i x.2)).1 - cutE i (a i x).1 = _
      rw [hfst, blockCoordinates_blockInclusion, ha, bordered_apply,
        Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
          (fun h => absurd (Finset.mem_univ i) h)]
      simp only [Pi.single_eq_same, map_add, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, h2, sub_self, norm_zero, max_eq_left (norm_nonneg _), h1]
    refine (norm_add_le _ _).trans (add_le_add ((hins i x.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le x) hη)) ((norm_sum_le _ _).trans ?_) |>.trans_eq
        (add_mul _ _ _).symm)
    refine (Finset.sum_le_sum fun j _ => ?_ : _ ≤ ∑ _j : Fin (m i), δ * ‖x‖).trans ?_
    · rw [norm_smul, norm_sub_rev, mul_comm δ]
      exact mul_le_mul ((norm_le_pi_norm x.2 j).trans (norm_snd_le x)) (hcute i j)
        (norm_nonneg _) (norm_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ) (norm_nonneg _)
      rw [← hcard]
      exact Finset.single_le_sum (f := fun k => (m k : ℝ)) (fun k _ => Nat.cast_nonneg _) (Finset.mem_univ i)
  have hR : ∀ i x, ‖rE i (B x) - a i (rW i x)‖ ≤ (η + μ * δ) * ‖x‖ := by
    intro i x
    obtain ⟨w, q⟩ := x
    have h2 : (rE i (B (w, q))).2 = (a i (rW i (w, q))).2 := by
      funext j
      show (B (w, q)).2 (posn i j) = (a i (resW i w, blockCoordinates hm q i)).2 j
      rw [hsnd, ha, bordered_apply]
      simp [hℓres]
    have h1 : (rE i (B (w, q))).1 - (a i (rW i (w, q))).1 =
        (resE i (L w) - L' i (resW i w)) + ∑ k, ∑ j, blockCoordinates hm q k j •
          (resE i (e' k j) - if k = i then e' k j else 0) := by
      show resE i (B (w, q)).1 - (a i (resW i w, blockCoordinates hm q i)).1 = _
      rw [hfst, ha, bordered_apply]
      simp only [map_add, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      rw [show ∑ k, ∑ j, blockCoordinates hm q k j • (if k = i then e' k j else 0) =
          ∑ j, blockCoordinates hm q i j • e' i j from
        (Finset.sum_eq_single i (fun k _ hk => by simp [hk])
          (fun h => absurd (Finset.mem_univ i) h)).trans (by simp)]
      abel
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, h2, sub_self, norm_zero, max_eq_left (norm_nonneg _), h1]
    refine (norm_add_le _ _).trans (add_le_add ((hres i w).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le ((w, q) : W × (Fin μ → ℝ))) hη)) ?_) |>.trans_eq
        (add_mul _ _ _).symm
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_ : _ ≤ ∑ _j : Fin (m k), δ * ‖(w, q)‖))).trans ?_)
    · rw [norm_smul, mul_comm δ]
      refine mul_le_mul ((norm_le_pi_norm q (pos k j)).trans (norm_snd_le (w, q))) ?_
        (norm_nonneg _) (norm_nonneg _)
      split
      · next h => subst h; exact hrese k j
      · next h => rw [sub_zero]; exact hrese0 i k j (Ne.symm h)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hcard, mul_assoc, le_refl]
  obtain ⟨A, hA, hAn⟩ := GLUB.exists_inverse_of_patching (W := W × (Fin μ → ℝ))
    (E := E × (Fin ν → ℝ)) B a insW rW insE rE hc0 hM₀ (by positivity) hsum hsumE haM hiW hrEn
    hI hR hsmall
  refine ⟨A, fun x => congrArg (fun f => f x) hA, hAn, fun i x => ?_⟩
  rw [show A (cutW i x.1, blockInclusion hm i x.2) = B (insW i x) from
    congrArg (fun f => f (insW i x)) hA]
  exact hI i x

/-- **Patched inverse for moved pieces.**  The pieces are carried into place by isometries of the
two spaces, which keep the bound on their inverses. -/
theorem exists_inverse_bordered_patching_moved [DecidableEq ι] {n : ι → ℕ} {ν : ℕ}
    {posn : ∀ i, Fin (n i) → Fin ν}
    (hm : Function.Bijective fun x : Σ i, Fin (m i) => pos x.1 x.2)
    (hn : Function.Bijective fun x : Σ i, Fin (n i) => posn x.1 x.2)
    {L : W →L[ℝ] E} {eG : Fin μ → E} {ℓG : Fin ν → W →L[ℝ] ℝ}
    {MG : Matrix (Fin ν) (Fin μ) ℝ} {L₀ L' : ι → W →L[ℝ] E} {e : ∀ i, Fin (m i) → E}
    {ℓ : ∀ i, Fin (n i) → W →L[ℝ] ℝ} {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℝ}
    (τW : ι → W ≃ₗᵢ[ℝ] W) (τE : ι → E ≃ₗᵢ[ℝ] E)
    (hconj : ∀ i v, L' i (τW i v) = τE i (L₀ i v))
    (he : ∀ i j, eG (pos i j) = τE i (e i j))
    (hℓ : ∀ i j v, ℓG (posn i j) (τW i v) = ℓ i j v)
    (hMG : ∀ i j l, MG (posn i j) (pos i l) = M i j l)
    (hMG0 : ∀ i k j l, i ≠ k → MG (posn i j) (pos k l) = 0)
    (a : ∀ i, (W × (Fin (m i) → ℝ)) ≃L[ℝ] E × (Fin (n i) → ℝ))
    (ha : ∀ i x, a i x = bordered (L₀ i) (e i) (ℓ i) (M i) x)
    (cutW resW : ι → W →L[ℝ] W) (cutE resE : ι → E →L[ℝ] E) {c M₀ η δ : ℝ} (hc : 1 ≤ c)
    (hM₀ : 0 ≤ M₀) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hW : ∀ w, ∑ i, cutW i (resW i w) = w) (hE : ∀ y, ∑ i, cutE i (resE i y) = y)
    (haM : ∀ i, ‖((a i).symm : E × (Fin (n i) → ℝ) →L[ℝ] W × (Fin (m i) → ℝ))‖ ≤ M₀)
    (hcW : ∀ i, ‖cutW i‖ ≤ c) (hrE : ∀ i, ‖resE i‖ ≤ c)
    (hins : ∀ i w, ‖L (cutW i w) - cutE i (L' i w)‖ ≤ η * ‖w‖)
    (hres : ∀ i w, ‖resE i (L w) - L' i (resW i w)‖ ≤ η * ‖w‖)
    (hcute : ∀ i j, ‖cutE i (τE i (e i j)) - τE i (e i j)‖ ≤ δ)
    (hrese : ∀ i j, ‖resE i (τE i (e i j)) - τE i (e i j)‖ ≤ δ)
    (hrese0 : ∀ i k j, i ≠ k → ‖resE i (τE k (e k j))‖ ≤ δ)
    (hℓcut : ∀ i j w, ℓG (posn i j) (cutW i w) = ℓG (posn i j) w)
    (hℓcut0 : ∀ i k j w, i ≠ k → ℓG (posn k j) (cutW i w) = 0)
    (hℓres : ∀ i j w, ℓG (posn i j) (resW i w) = ℓG (posn i j) w)
    (hsmall : Fintype.card ι * c * M₀ * (η + μ * δ) ≤ 1 / 2) :
    ∃ A : (W × (Fin μ → ℝ)) ≃L[ℝ] E × (Fin ν → ℝ), (∀ x, A x = bordered L eG ℓG MG x) ∧
      ‖(A.symm : E × (Fin ν → ℝ) →L[ℝ] W × (Fin μ → ℝ))‖ ≤ 2 * Fintype.card ι * c * c * M₀ ∧
      ∀ i x, ‖A (cutW i (τW i x.1), blockInclusion hm i x.2) -
        (cutE i (τE i (a i x).1), blockInclusion hn i (a i x).2)‖ ≤ (η + μ * δ) * ‖x‖ := by
  let a' : ∀ i, (W × (Fin (m i) → ℝ)) ≃L[ℝ] E × (Fin (n i) → ℝ) := fun i =>
    (((τW i).symm.toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin (m i) → ℝ))).trans (a i)).trans
        ((τE i).toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin (n i) → ℝ)))
  have key : ∀ i z, a' i z = (τE i (a i ((τW i).symm z.1, z.2)).1,
      (a i ((τW i).symm z.1, z.2)).2) := fun i z => rfl
  have ha' : ∀ i z, a' i z =
      bordered (L' i) (fun j => τE i (e i j)) (fun j => ℓG (posn i j)) (M i) z := fun i z => by
    have h1 := hconj i ((τW i).symm z.1)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    have h2 : ∀ j, ℓG (posn i j) z.1 = ℓ i j ((τW i).symm z.1) := fun j => by
      rw [← hℓ i j, LinearIsometryEquiv.apply_symm_apply]
    rw [key, ha, bordered_apply, bordered_apply, h1]
    simp [map_add, map_sum, map_smul, h2]
  have haM' : ∀ i, ‖((a' i).symm : E × (Fin (n i) → ℝ) →L[ℝ] W × (Fin (m i) → ℝ))‖ ≤ M₀ := fun i =>
    ContinuousLinearMap.opNorm_le_bound _ hM₀ fun y => by
      have h := ((a i).symm : E × (Fin (n i) → ℝ) →L[ℝ] W × (Fin (m i) → ℝ)).le_of_opNorm_le
        (haM i) ((τE i).symm y.1, y.2)
      simpa [a', Prod.norm_def] using h
  obtain ⟨A, hA, hAn, hAi⟩ := exists_inverse_bordered_patching hm hn he (fun _ _ => rfl) hMG hMG0
    a' ha' cutW resW cutE resE hc hM₀ hη hδ hW hE haM' hcW hrE hins hres hcute hrese
    hrese0 hℓcut hℓcut0 hℓres hsmall
  refine ⟨A, hA, hAn, fun i x => ?_⟩
  have h := hAi i (τW i x.1, x.2)
  rw [key, LinearIsometryEquiv.symm_apply_apply] at h
  simpa [Prod.norm_def] using h

end FloerAnalysis.Orientation
