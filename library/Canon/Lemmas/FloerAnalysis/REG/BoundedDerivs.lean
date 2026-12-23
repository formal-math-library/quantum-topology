/-
Closure properties of the families with uniformly bounded derivatives.
-/
import Canon.Lemmas.FloerAnalysis.REG.EdgeFamily
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Families with uniformly bounded derivatives

`HasUniformDerivBounds n f s` is kept by linear maps, pairs, sums, bilinear operations,
composition and differentiation, and holds for one smooth function near a compact set.  The
constants never depend on the index of the family.
-/

open Set
open scoped ContDiff Topology

namespace FloerAnalysis

namespace HasUniformDerivBounds

variable {ι X Y Z G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n m : ℕ∞} {f g : ι → X → Y} {s : Set X}

/-- The bounds depend only on the values on the set. -/
theorem congr (h : HasUniformDerivBounds n f s) (heq : ∀ i, EqOn (g i) (f i) s) :
    HasUniformDerivBounds n g s :=
  ⟨fun i => (h.1 i).congr (heq i), fun k hk => (h.2 k hk).imp fun C hC i x hx => by
    rw [iteratedFDerivWithin_congr (heq i) hx]
    exact hC i x hx⟩

/-- One constant bounds the derivatives of every order up to a given one. -/
theorem exists_forall_le (h : HasUniformDerivBounds n f s) (k : ℕ) (hk : (k : ℕ∞) ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ k, ∀ i, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (f i) s x‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := h.2 0 hk
    refine ⟨max C 1, le_max_right _ _, fun j hj i x hx => ?_⟩
    obtain rfl : j = 0 := by omega
    exact (hC i x hx).trans (le_max_left _ _)
  | succ k ih =>
    obtain ⟨C, hC1, hC⟩ := ih ((by exact_mod_cast k.le_succ : (k : ℕ∞) ≤ (k + 1 : ℕ)).trans hk)
    obtain ⟨D, hD⟩ := h.2 (k + 1) hk
    refine ⟨max C D, hC1.trans (le_max_left _ _), fun j hj i x hx => ?_⟩
    rcases hj.lt_or_eq with hlt | rfl
    · exact (hC j (by omega) i x hx).trans (le_max_left _ _)
    · exact (hD i x hx).trans (le_max_right _ _)

/-- A bounded family of constants has bounded derivatives of all orders. -/
theorem of_const {c : ι → Y} {C : ℝ} (hc : ∀ i, ‖c i‖ ≤ C) :
    HasUniformDerivBounds n (fun i _ => c i) s := by
  refine ⟨fun i => contDiffOn_const, fun k _ => ⟨max C 0, fun i x _ => ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_iteratedFDerivWithin_zero]
    exact (hc i).trans (le_max_left _ _)
  · rw [iteratedFDerivWithin_const_of_ne hk]
    simp

/-- A fixed linear map keeps the bounds. -/
theorem clm_comp (h : HasUniformDerivBounds n f s) (L : Y →L[ℝ] Z) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun i x => L (f i x)) s := by
  refine ⟨fun i => L.contDiff.comp_contDiffOn (h.1 i), fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.2 k hk
  refine ⟨‖L‖ * C, fun i x hx => ?_⟩
  exact (L.norm_iteratedFDerivWithin_comp_left ((h.1 i).contDiffWithinAt hx) hs hx
    (by exact_mod_cast hk)).trans (mul_le_mul_of_nonneg_left (hC i x hx) (norm_nonneg _))

/-- A sum keeps the bounds. -/
theorem add (hf : HasUniformDerivBounds n f s) (hg : HasUniformDerivBounds n g s)
    (hs : UniqueDiffOn ℝ s) : HasUniformDerivBounds n (fun i x => f i x + g i x) s := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k hk
  obtain ⟨D, hD⟩ := hg.2 k hk
  refine ⟨C + D, fun i x hx => ?_⟩
  rw [fun_iteratedFDerivWithin_add_apply (((hf.1 i).of_le (by exact_mod_cast hk)).contDiffWithinAt hx)
    (((hg.1 i).of_le (by exact_mod_cast hk)).contDiffWithinAt hx) hs hx]
  exact (norm_add_le _ _).trans (add_le_add (hC i x hx) (hD i x hx))

/-- The opposite family has the same bounds. -/
theorem neg (hf : HasUniformDerivBounds n f s) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun i x => -f i x) s := by
  refine ⟨fun i => (hf.1 i).neg, fun k hk => (hf.2 k hk).imp fun C hC i x hx => ?_⟩
  change ‖iteratedFDerivWithin ℝ k (-f i) s x‖ ≤ C
  rw [iteratedFDerivWithin_neg_apply hs hx, norm_neg]
  exact hC i x hx

/-- A difference keeps the bounds. -/
theorem sub (hf : HasUniformDerivBounds n f s) (hg : HasUniformDerivBounds n g s)
    (hs : UniqueDiffOn ℝ s) : HasUniformDerivBounds n (fun i x => f i x - g i x) s :=
  (hf.add (hg.neg hs) hs).congr fun _ _ _ => sub_eq_add_neg _ _

/-- A pair of families has bounds. -/
theorem prodMk {g : ι → X → Z} (hf : HasUniformDerivBounds n f s)
    (hg : HasUniformDerivBounds n g s) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun i x => (f i x, g i x)) s :=
  ((hf.clm_comp (ContinuousLinearMap.inl ℝ Y Z) hs).add
    (hg.clm_comp (ContinuousLinearMap.inr ℝ Y Z) hs) hs).congr fun i x _ => by simp

/-- A bilinear operation keeps the bounds. -/
theorem bilinear {g : ι → X → Z} (hf : HasUniformDerivBounds n f s)
    (hg : HasUniformDerivBounds n g s) (b : Y →L[ℝ] Z →L[ℝ] G) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun i x => b (f i x) (g i x)) s := by
  refine ⟨fun i => ((b.contDiff.comp_contDiffOn (hf.1 i)).clm_apply (hg.1 i)), fun k hk => ?_⟩
  obtain ⟨C, hC1, hC⟩ := hf.exists_forall_le k hk
  obtain ⟨D, hD1, hD⟩ := hg.exists_forall_le k hk
  refine ⟨‖b‖ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C * D, fun i x hx => ?_⟩
  refine (b.norm_iteratedFDerivWithin_le_of_bilinear (hf.1 i) (hg.1 i) hs hx
    (by exact_mod_cast hk)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (norm_nonneg b))
  have hjk : j ≤ k := by
    have := Finset.mem_range.1 hj
    omega
  gcongr
  · exact hC j hjk i x hx
  · exact hD (k - j) (Nat.sub_le k j) i x hx

/-- Applying a family of operators to a family of vectors keeps the bounds. -/
theorem clm_apply {L : ι → X → Y →L[ℝ] Z} (hL : HasUniformDerivBounds n L s)
    (hf : HasUniformDerivBounds n f s) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun i x => L i x (f i x)) s :=
  hL.bilinear hf (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z)) hs

/-- A composition with an inner family whose values lie in the set of the outer one has bounds. -/
theorem comp {φ : ι → Y → Z} {t : Set Y} (hφ : HasUniformDerivBounds n φ t)
    (hf : HasUniformDerivBounds n f s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hst : ∀ i, MapsTo (f i) s t) : HasUniformDerivBounds n (fun i x => φ i (f i x)) s := by
  refine ⟨fun i => (hφ.1 i).comp (hf.1 i) (hst i), fun k hk => ?_⟩
  obtain ⟨C, hC1, hC⟩ := hφ.exists_forall_le k hk
  obtain ⟨D, hD1, hD⟩ := hf.exists_forall_le k hk
  refine ⟨k.factorial * C * D ^ k, fun i x hx => ?_⟩
  exact norm_iteratedFDerivWithin_comp_le (hφ.1 i) (hf.1 i) (by exact_mod_cast hk) ht hs (hst i)
    hx (fun j hj => hC j hj i _ (hst i hx))
    fun j hj₁ hj => (hD j hj i x hx).trans (le_self_pow₀ hD1 (by omega))

/-- The derivative has bounds of one order less. -/
theorem fderivWithin (h : HasUniformDerivBounds n f s) (hs : UniqueDiffOn ℝ s)
    (hm : m + 1 ≤ n) :
    HasUniformDerivBounds m (fun i => _root_.fderivWithin ℝ (f i) s) s := by
  refine ⟨fun i => (h.1 i).fderivWithin hs (by exact_mod_cast hm), fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (k + 1) (le_trans (by push_cast; gcongr) hm)
  exact ⟨C, fun i x hx => (norm_iteratedFDerivWithin_fderivWithin hs hx).trans_le (hC i x hx)⟩

/-- A bounded family of differentiable maps whose derivatives have bounds of order `n` has bounds
of order `n + 1`. -/
theorem of_fderivWithin (hs : UniqueDiffOn ℝ s) {C : ℝ} (hC : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ C)
    (hd : ∀ i, DifferentiableOn ℝ (f i) s)
    (h : HasUniformDerivBounds n (fun i => _root_.fderivWithin ℝ (f i) s) s) :
    HasUniformDerivBounds (n + 1) f s := by
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · push_cast
    exact (contDiffOn_succ_iff_fderivWithin hs).2 ⟨hd i, by simp, h.1 i⟩
  · cases k with
    | zero => exact ⟨C, fun i x hx => norm_iteratedFDerivWithin_zero.trans_le (hC i x hx)⟩
    | succ k =>
      obtain ⟨D, hD⟩ := h.2 k (by simpa using hk)
      exact ⟨D, fun i x hx =>
        (norm_iteratedFDerivWithin_fderivWithin hs hx).symm.trans_le (hD i x hx)⟩

/-- A linear map on a bounded set has bounded derivatives of all orders. -/
theorem of_clm (L : X →L[ℝ] Y) (hb : Bornology.IsBounded s) (hs : UniqueDiffOn ℝ s) :
    HasUniformDerivBounds n (fun _ : ι => (L : X → Y)) s := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have h : HasUniformDerivBounds ⊤ (fun _ : ι => _root_.fderivWithin ℝ (L : X → Y) s) s :=
    (of_const (c := fun _ : ι => L) (C := ‖L‖) fun _ => le_rfl).congr
      fun _ x hx => L.fderivWithin (hs x hx)
  refine (of_fderivWithin hs (C := ‖L‖ * C) (fun _ x hx => ?_)
    (fun _ => L.differentiable.differentiableOn) h).of_le le_top
  exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _))

/-- A smooth map has bounded derivatives on a set inside a compact subset of its domain. -/
theorem of_contDiffOn_isCompact {φ : X → Y} {t K : Set X} (hφ : ContDiffOn ℝ n φ t)
    (ht : UniqueDiffOn ℝ t) (hK : IsCompact K) (hKt : K ⊆ t) (hsK : s ⊆ K)
    (hs : UniqueDiffOn ℝ s) : HasUniformDerivBounds n (fun _ : ι => φ) s := by
  have h : ∀ i : ι, ContDiffOn ℝ n φ s := fun _ => hφ.mono (hsK.trans hKt)
  refine ⟨h, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hφ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hk) ht).mono hKt)
  refine ⟨C, fun _ x hx => ?_⟩
  rw [iteratedFDerivWithin_subset (hsK.trans hKt) hs ht (hφ.of_le (by exact_mod_cast hk)) hx]
  exact hC x (hsK hx)

end HasUniformDerivBounds

end FloerAnalysis
