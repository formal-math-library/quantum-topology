/-
Means of the derivative of a smooth map in all orders of a scale.
-/
import Canon.Lemmas.Analysis.PartialMean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Means of the derivative in a scale

Let `q` be a map on the smooth vectors of a scale of Hilbert spaces that has smooth lifts to every
order from the second, with symmetric derivatives.  The means of its derivatives on the segments
that change one part of a vector are symmetric operators on the smooth vectors, with lifts that
depend smoothly on the vector.  The derivative of these means has a formal adjoint with such lifts.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsSmoothGradient hT q D`: smooth maps with symmetric derivatives.
* `FurtherProofs.MonopoleKnot.IsMeanTerm hT P q M N N'`: the means `M`, their derivatives `N` and
  the formal adjoints `N'`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_end_of_lifts`: operators from their lifts.
* `FurtherProofs.MonopoleKnot.IsSmoothGradient.exists_isMeanTerm`: the means.
-/

open Module UniformSpace
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open scoped ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- **Operators in all orders** that agree with each other come from an operator on the vectors. -/
theorem exists_end_of_lifts {hT : SolvableOperator T} (hc : HasSmoothCore hT) (m : ℕ)
    {A : ℕ → Completion S →L[ℝ] Completion S} (h : ∀ n v,
      hT.inclusion (A (n + 1) (hT.embed (n + 1 + m) v)) = A n (hT.embed (n + m) v)) :
    ∃ K : End ℝ S, ∀ n v, A n (hT.embed (n + m) v) = hT.embed (n + m) (K v) := by
  have h1 (n : ℕ) (v : S) : (hT.inclusion ^ n) (A n (hT.embed (n + m) v)) =
      A 0 (hT.embed (0 + m) v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← h n, pow_succ, mul_apply_eq_comp]
  have h3 (n : ℕ) (x : Completion S) : (hT.inclusion ^ (n + m)) x =
      (hT.inclusion ^ m) ((hT.inclusion ^ n) x) := by
    rw [add_comm, pow_add, mul_apply_eq_comp]
  have h2 (v : S) : ∃ w : S, ∀ n, A n (hT.embed (n + m) v) = hT.embed (n + m) w := by
    obtain ⟨w, hw⟩ := hc ((hT.inclusion ^ m) (A 0 (hT.embed (0 + m) v))) fun n =>
      ⟨(hT.inclusion ^ m) (A n (hT.embed (n + m) v)), by
        rw [← h1 n, ← h3, pow_add, mul_apply_eq_comp]
        rfl⟩
    refine ⟨w, fun n => hT.injective_inclusion_pow (n + m) ?_⟩
    have h4 := hT.inclusion_pow_embed 0 (n + m) w
    rw [zero_add, hT.embed_zero] at h4
    rw [h4, hw, ← h1 n, h3]
  choose K hK using h2
  exact ⟨⟨⟨K, fun v w => hT.embed_injective (0 + m) (by simp only [map_add, ← hK])⟩,
    fun r v => hT.embed_injective (0 + m) (by simp only [map_smul, ← hK, RingHom.id_apply])⟩,
    fun n v => hK v n⟩

/-- The map `q` on the vectors has in every order from the second a smooth lift, whose derivative
lifts the symmetric operators `D x`. -/
structure IsSmoothGradient (hT : SolvableOperator T) (q : S → S) (D : S → End ℝ S) : Prop where
  isSymmetric (x : S) : (D x).IsSymmetric
  exists_lift (n : ℕ) : 2 ≤ n → ∃ Q : Completion S → Completion S, ContDiff ℝ ∞ Q ∧
    (∀ v, Q (hT.embed n v) = hT.embed n (q v)) ∧
      ∀ x v, fderiv ℝ Q (hT.embed n x) (hT.embed n v) = hT.embed n (D x v)

/-- The symmetric operators `M x` take the part `P x` of `x` to the increment of `q` on the segment
from `x - P x` to `x`.  They have lifts in every order from the second that depend smoothly on the
lift of `x`, and the derivative of `M` at `x` along `v` takes `k` to `N x k v`.  The formal adjoints
`N' x k` of the operators `N x k` have such lifts too. -/
structure IsMeanTerm (hT : SolvableOperator T) (P : End ℝ S) (q : S → S) (M : S → End ℝ S)
    (N N' : S → S → End ℝ S) : Prop where
  isSymmetric (x : S) : (M x).IsSymmetric
  apply_self (x : S) : M x (P x) = q x - q (x - P x)
  inner_eq (x k v w : S) : ⟪N x k v, w⟫ = ⟪v, N' x k w⟫
  exists_lift (n : ℕ) : 2 ≤ n → ∃ Λ : Completion S → Completion S →L[ℝ] Completion S,
    ContDiff ℝ ∞ Λ ∧ (∀ x v, Λ (hT.embed n x) (hT.embed n v) = hT.embed n (M x v)) ∧
      ∀ x k v, fderiv ℝ Λ (hT.embed n x) (hT.embed n v) (hT.embed n k) = hT.embed n (N x k v)
  exists_adjoint_lift (n : ℕ) : 2 ≤ n →
    ∃ Λ : Completion S → Completion S →L[ℝ] Completion S →L[ℝ] Completion S, ContDiff ℝ ∞ Λ ∧
      ∀ x k v, Λ (hT.embed n x) (hT.embed n k) (hT.embed n v) = hT.embed n (N' x k v)

variable {hT : SolvableOperator T} {P : End ℝ S} {q : S → S} {D : S → End ℝ S}

/-- **The means of the derivative** of a smooth map along the segments which change one part. -/
theorem IsSmoothGradient.exists_isMeanTerm (hq : IsSmoothGradient hT q D) (hc : HasSmoothCore hT)
    (hP : ∀ n, hT.IsScaleBounded n n P) (hPs : P.IsSymmetric) :
    ∃ M N N', IsMeanTerm hT P q M N N' := by
  choose Q hQ hQv hQd using fun n : ℕ => hq.exists_lift (n + 2) (by omega)
  let p (n : ℕ) : Completion S →L[ℝ] Completion S := SolvableOperator.scaleMap (hP (n + 2))
  have hp (n : ℕ) (v : S) : p n (hT.embed (n + 2) v) = hT.embed (n + 2) (P v) :=
    SolvableOperator.scaleMap_embed _ v
  -- the lifts agree with each other
  have hι (n : ℕ) (v : S) : hT.inclusion (hT.embed (n + 1 + 2) v) = hT.embed (n + 2) v :=
    hT.inclusion_embed (n + 2) v
  have hQι (n : ℕ) (w : Completion S) : hT.inclusion (Q (n + 1) w) = Q n (hT.inclusion w) := by
    refine congrFun ((hT.denseRange_embed (n + 1 + 2)).equalizer
      (hT.inclusion.continuous.comp (hQ (n + 1)).continuous)
      ((hQ n).continuous.comp hT.inclusion.continuous) (funext fun v => ?_)) w
    simp only [Function.comp_apply, hQv, hι]
  have hpι (n : ℕ) (w : Completion S) : hT.inclusion (p (n + 1) w) = p n (hT.inclusion w) := by
    refine congrFun ((hT.denseRange_embed (n + 1 + 2)).equalizer
      (hT.inclusion.continuous.comp (p (n + 1)).continuous)
      ((p n).continuous.comp hT.inclusion.continuous) (funext fun v => ?_)) w
    simp only [Function.comp_apply, hp, hι]
  -- the operators on the vectors
  have h1 (x : S) := exists_end_of_lifts hc 2
    (A := fun n => Hadamard.partMean (p n) (Q n) (hT.embed (n + 2) x)) fun n v => by
      rw [Hadamard.map_partMean (hQ (n + 1)) (hQ n) (hQι n) (hpι n), hι, hι]
  have h2 (x k : S) := exists_end_of_lifts hc 2
    (A := fun n => (fderiv ℝ (Hadamard.partMean (p n) (Q n)) (hT.embed (n + 2) x)).flip
      (hT.embed (n + 2) k)) fun n v => by
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
        Hadamard.map_fderiv_partMean (hQ (n + 1)) (hQ n) (hQι n) (hpι n), hι, hι, hι]
  have h3 (x k : S) := exists_end_of_lifts hc 2
    (A := fun n => Hadamard.partMeanAdjoint (p n) (Q n) (hT.embed (n + 2) x) (hT.embed (n + 2) k))
    fun n v => by
      rw [Hadamard.map_partMeanAdjoint (hQ (n + 1)) (hQ n) (hQι n) (hpι n), hι, hι, hι]
  choose M hM using h1
  choose N hN using h2
  choose N' hN' using h3
  -- the inner product in the second order
  have hR (v : S) : (hT.inclusion ^ 2) (hT.embed (0 + 2) v) = (v : Completion S) :=
    hT.inclusion_pow_embed 0 2 v
  have hs (w a b : Completion S) : ⟪(hT.inclusion ^ 2) (fderiv ℝ (Q 0) w a), (hT.inclusion ^ 2) b⟫ =
      ⟪(hT.inclusion ^ 2) a, (hT.inclusion ^ 2) (fderiv ℝ (Q 0) w b)⟫ := by
    have h4 : Continuous (fderiv ℝ (Q 0)) := (hQ 0).continuous_fderiv (by simp)
    refine (hT.denseRange_embed (0 + 2)).induction_on₃ (isClosed_eq (by fun_prop) (by fun_prop))
      (fun w a b => ?_) w a b
    simp only [hQd, hR, Completion.inner_coe, hq.isSymmetric w a b]
  have hps (a b : Completion S) : ⟪(hT.inclusion ^ 2) (p 0 a), (hT.inclusion ^ 2) b⟫ =
      ⟪(hT.inclusion ^ 2) a, (hT.inclusion ^ 2) (p 0 b)⟫ := by
    refine (hT.denseRange_embed (0 + 2)).induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop))
      (fun a b => ?_) a b
    simp only [hp, hR, Completion.inner_coe, hPs a b]
  refine ⟨M, N, N', fun x v w => ?_, fun x => ?_, fun x k v w => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · have h4 := Hadamard.inner_partMean (P := p 0) (hQ 0) hs (hT.embed (0 + 2) x)
      (hT.embed (0 + 2) v) (hT.embed (0 + 2) w)
    simpa only [hM, hR, Completion.inner_coe] using h4
  · refine hT.embed_injective (0 + 2) ?_
    rw [← hM, ← hp, Hadamard.partMean_apply_self (hQ 0), hp, ← map_sub, hQv, hQv, map_sub]
  · have h4 := Hadamard.inner_fderiv_partMean (hQ 0) hs hps (hT.embed (0 + 2) x)
      (hT.embed (0 + 2) v) (hT.embed (0 + 2) k) (hT.embed (0 + 2) w)
    have h5 := hN x k 0 v
    rw [ContinuousLinearMap.flip_apply] at h5
    simpa only [h5, hN', hR, Completion.inner_coe] using h4
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨_, Hadamard.contDiff_partMean (P := p n) (hQ n), fun x v => hM x n v,
      fun x k v => hN x k n v⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨_, Hadamard.contDiff_partMeanAdjoint (P := p n) (hQ n), fun x k v => hN' x k n v⟩

end FurtherProofs.MonopoleKnot
