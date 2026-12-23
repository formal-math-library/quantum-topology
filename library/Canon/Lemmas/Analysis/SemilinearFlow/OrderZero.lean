/-
The linearised equation along a flow line, in order zero.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.Analysis.SemilinearFlow.FormalAdjoint
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyEquation

/-!
# The linearised equation in order zero

Let the derivatives of a vector field on the scale of a solvable operator have formal adjoints in
every order, which depend smoothly on the point.  Then the term of the linearised equation along a
flow line between hyperbolic points is bounded in order zero, it converges exponentially at both
ends there, its limits have no imaginary eigenvalues, and its adjoint is bounded in every order with
all derivatives in the time.

## Main results

* `SemilinearFlow.IsScaleField.inclusion_pow_fderiv`: the derivatives in the orders.
* `SemilinearFlow.IsScaleField.exists_orderZero`: **the linearised equation in order zero**.
-/

open Filter Function Topology Set UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (HasSmoothCore IsDiagonal IsEigenvalueAt)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SemilinearFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : Module.End ℝ V}
  {ι : Type*} {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion V)} {lam : ι → ℝ}

/-- The inclusions of the orders are diagonal in a basis of eigenvectors. -/
theorem exists_inner_inclusion_pow (hb : ∀ k, ∃ v : V, b k = v ∧ T v = -lam k • v) (n : ℕ) :
    ∃ ρ : ι → ℝ, ∀ k x, ⟪b k, (hT.inclusion ^ n) x⟫ = ρ k * ⟪b k, x⟫ := by
  have h1 (k : ι) (x : Completion V) := inner_inclusion_basis (hT := hT) hb k x
  have h2 (k : ι) : -lam k - hT.shiftConst ≠ 0 := fun h0 => by
    have h3 := h1 k (b k)
    rw [h0, zero_mul, real_inner_self_eq_norm_sq, b.orthonormal.1] at h3
    norm_num at h3
  induction n with
  | zero => exact ⟨1, fun k x => (one_mul _).symm⟩
  | succ n ih =>
    obtain ⟨ρ, hρ⟩ := ih
    refine ⟨fun k => ρ k * (-lam k - hT.shiftConst)⁻¹, fun k x => ?_⟩
    rw [pow_succ, mul_apply_eq_comp, hρ, ← h1 k x, mul_assoc, inv_mul_cancel_left₀ (h2 k)]

namespace IsScaleField

variable {U : Set (Completion V)} {N : ℕ → Completion V → Completion V}

/-- The derivatives of the vector field in the orders. -/
theorem inclusion_pow_fderiv (h : IsScaleField hT b lam U N) (n : ℕ) {x : Completion V}
    (hx : x ∈ U) (y : Completion V) :
    (hT.inclusion ^ n) (fderiv ℝ (N n) x y) =
      fderiv ℝ (N 0) ((hT.inclusion ^ n) x) ((hT.inclusion ^ n) y) := by
  have h1 (n : ℕ) (x : Completion V) : (hT.inclusion ^ n) x ∈ U ↔ x ∈ U := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, h.inclusion_mem_iff, ih]
  have h2 (n : ℕ) {x : Completion V} (hx : x ∈ U) :
      (hT.inclusion ^ n) (N n x) = N 0 ((hT.inclusion ^ n) x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, h.inclusion_apply n hx, ih ((h.inclusion_mem_iff x).2 hx),
        mul_apply_eq_comp]
  have h3 (n : ℕ) {x : Completion V} (hx : x ∈ U) : HasFDerivAt (N n) (fderiv ℝ (N n) x) x :=
    (((h.contDiffOn n).differentiableOn (by simp)).differentiableAt
      (h.isOpen.mem_nhds hx)).hasFDerivAt
  exact DFunLike.congr_fun (((hT.inclusion ^ n).hasFDerivAt.comp x (h3 n hx)).unique
    (((h3 0 ((h1 n x).2 hx)).comp x (hT.inclusion ^ n).hasFDerivAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (h.isOpen.mem_nhds hx) fun z hz => h2 n hz))) y

variable (h : IsScaleField hT b lam U N) {m : ℕ} {v : ℝ → V} {x x' : Completion V}
  (hv : IsFlowLine b lam (N 0) x x' fun t => hT.embed m (v t)) (hU : ∀ t, hT.embed m (v t) ∈ U)
  (hx : x ∈ U) (hx' : x' ∈ U) {J : Completion V →L[ℝ] Completion V}
  (hJ : ∀ x, J (hT.inclusion x) = hT.inclusion (J x))
  (hA : ∀ n, ∃ G : Completion V × Completion V → Completion V →L[ℝ] Completion V,
    ContDiffOn ℝ ∞ G (U ×ˢ univ) ∧ ∀ v, hT.embed (m + n) v ∈ U →
      IsFormalAdjoint (hT.inclusion ^ (m + n)) (fderiv ℝ (N n) (hT.embed (m + n) v))
        (G (hT.embed (m + n) v, hT.embed (m + n + 1) v)))

include h hJ hA hv hU hx hx'

/-- The linearised equation in an order, and its formal adjoint. -/
theorem exists_isFormalAdjoint (n : ℕ) : ∃ L A : V → Completion V →L[ℝ] Completion V,
    (∀ w, hT.embed (m + n) w ∈ U → IsFormalAdjoint (hT.inclusion ^ (m + n)) (L w) (A w)) ∧
    (∀ w, hT.embed (m + n) w ∈ U → ∀ y, (hT.inclusion ^ n) (L w y) =
      linearTerm J (N 0) (hT.embed m w) ((hT.inclusion ^ n) y)) ∧
    ∀ j, IsBddSmooth j fun t => A (v t) := by
  obtain ⟨G, hG, hGA⟩ := hA n
  have hJn (n : ℕ) (x : Completion V) : J ((hT.inclusion ^ n) x) = (hT.inclusion ^ n) (J x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, hJ, ih, mul_apply_eq_comp]
  let R := hT.inclusion ^ (m + n)
  let z (w : V) : Completion V := J (hT.embed (m + (m + (m + n))) w)
  have hJe (k n : ℕ) (w : V) :
      (hT.inclusion ^ n) (J (hT.embed (k + n) w)) = J (hT.embed k w) := by
    rw [← hJn, hT.inclusion_pow_embed]
  have hz (w : V) (y : Completion V) :
      ⟪R (z w), R y⟫ = ⟪J (hT.embed m w), (hT.inclusion ^ n) y⟫ := by
    have h1 : R y = (hT.inclusion ^ m) ((hT.inclusion ^ n) y) := by
      rw [← mul_apply_eq_comp, ← pow_add]
    rw [h1, ← inner_inclusion_pow, ← mul_apply_eq_comp, ← pow_add, hJe]
  refine ⟨fun w => fderiv ℝ (N n) (hT.embed (m + n) w) +
    (innerSL ℝ (R (z w)) ∘L R).smulRight (J (hT.embed (m + n) w)),
    fun w => G (hT.embed (m + n) w, hT.embed (m + n + 1) w) +
      (innerSL ℝ (R (J (hT.embed (m + n) w))) ∘L R).smulRight (z w),
    fun w hw => (hGA w hw).add (.smulRight R _ _), fun w hw y => ?_, fun j => ?_⟩
  · rw [add_apply, map_add, h.inclusion_pow_fderiv n hw, hT.inclusion_pow_embed,
      ContinuousLinearMap.smulRight_apply, map_smul, hJe]
    exact congrArg (fun r => _ + r • _) (hz w y)
  · have hp := h.isBddFieldPath hv hU hx hx'
    obtain ⟨K, hKU, hK, hvK⟩ := h.exists_isCompact hv hU hx hx' n
    obtain ⟨K', -, hK', hvK'⟩ := h.exists_isCompact hv hU hx hx' (n + 1)
    refine (isBddSmooth_comp_of_isCompact (h.isOpen.prod isOpen_univ) (hK.prod hK')
      (prod_mono hKU (subset_univ _)) hG (fun t => ⟨hvK t, hvK' t⟩) ?_).add ?_
    · simpa using ((hp (m + n) j).map (.inl ℝ _ (Completion V))).add
        ((hp (m + n + 1) j).map (.inr ℝ (Completion V) _))
    · exact ((hp (m + n) j).map J).bilinear ((hp _ j).map J)
        (ContinuousLinearMap.smulRightL ℝ _ _ ∘L
          (ContinuousLinearMap.compL ℝ _ _ ℝ).flip R ∘L innerSL ℝ ∘L R)

/-- **The linearised equation in order zero** along a flow line, if the derivatives of the vector
field have formal adjoints. -/
theorem exists_orderZero (hc : HasSmoothCore hT)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) (h₀ : IsHyperbolicAt b lam J (N 0) x)
    (h₁ : IsHyperbolicAt b lam J (N 0) x') {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ t ≤ 0, ‖hT.embed m (v t) - x‖ ≤ C * Real.exp (-δ * |t|))
    (hC' : ∀ t, 0 ≤ t → ‖hT.embed m (v t) - x'‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ (B : ℝ →ᵇ (Completion V →L[ℝ] Completion V)) (B₀ B₁ : Completion V →L[ℝ] Completion V)
      (C δ : ℝ), 0 < δ ∧
      (∀ t x, (hT.inclusion ^ m) (linearTerm J (N 0) (hT.embed m (v t)) x) =
        B t ((hT.inclusion ^ m) x)) ∧
      (∀ t ≤ 0, ‖B t - B₀‖ ≤ C * Real.exp (-δ * |t|)) ∧
      (∀ t, 0 ≤ t → ‖B t - B₁‖ ≤ C * Real.exp (-δ * |t|)) ∧
      (∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ) ∧ (∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) ∧
      ∀ n, m ≤ n → ∃ A : ℝ → Completion V →L[ℝ] Completion V, (∀ j, IsBddSmooth j A) ∧
        ∀ t x, (hT.inclusion ^ n) (A t x) =
          ContinuousLinearMap.adjoint (B t) ((hT.inclusion ^ n) x) := by
  have hR := hT.injective_inclusion_pow m
  have hRd (n : ℕ) : DenseRange (hT.inclusion ^ n) := (hT.denseRange_embed 0).mono (by
    rintro _ ⟨w, rfl⟩
    exact ⟨hT.embed (0 + n) w, hT.inclusion_pow_embed 0 n w⟩)
  obtain ⟨L, A, hLA, hLJ, hA0⟩ := h.exists_isFormalAdjoint hv hU hx hx' hJ hA 0
  have hL (w : V) (hw : hT.embed m w ∈ U) : L w = linearTerm J (N 0) (hT.embed m w) :=
    ContinuousLinearMap.ext (hLJ w hw)
  have hB (w : V) (hw : hT.embed m w ∈ U) := (hLA w hw).exists_extension hR (hRd m)
  choose! B hB hB' using hB
  have hBB {w w' : V} (hw : hT.embed m w ∈ U) (hw' : hT.embed m w' ∈ U) :
      ‖B w - B w'‖ ^ 2 ≤ ‖linearTerm J (N 0) (hT.embed m w) - linearTerm J (N 0) (hT.embed m w')‖ *
        ‖A w - A w'‖ := by
    rw [← hL w hw, ← hL w' hw']
    exact IsFormalAdjoint.norm_sub_sq_le hR (hRd m) (hLA w hw) (hLA w' hw') (hB w hw) (hB w' hw')
  obtain ⟨Q, hQ, -⟩ := hv.exists_termPath (J := J) h.isOpen (h.contDiffOn 0) hU hx hx'
  have hBc : Continuous fun t => B (v t) := continuous_iff_continuousAt.2 fun r => by
    have h2 : Tendsto (fun t => ‖Q t - Q r‖ * ‖A (v t) - A (v r)‖) (𝓝 r) (𝓝 0) :=
      ((Q.continuous.sub continuous_const).norm.mul
        ((hA0 0).continuous.sub continuous_const).norm).tendsto' r 0 (by simp)
    have h3 := squeeze_zero (fun t => sq_nonneg ‖B (v t) - B (v r)‖)
      (fun t => (hBB (hU t) (hU r)).trans_eq (by rw [hQ, hQ])) h2
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simpa [Real.sqrt_sq] using h3.sqrt
  obtain ⟨w₀, w₁, rfl, rfl, -⟩ := h.exists_limits hv hU hx hx' hc
  obtain ⟨E, hE, hE'⟩ : ∃ D, (∀ t ≤ 0, ‖B (v t) - B w₀‖ ≤ D * Real.exp (-(δ / 2) * |t|)) ∧
      ∀ t, 0 ≤ t → ‖B (v t) - B w₁‖ ≤ D * Real.exp (-(δ / 2) * |t|) := by
    obtain ⟨K, hKU, hK, hvK⟩ := h.exists_isCompact hv hU hx hx' 0
    obtain ⟨l, hl⟩ : ∃ l, LipschitzOnWith l (linearTerm J (N 0)) K :=
      LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun a ha => by
        have h2 : ContDiffAt ℝ ∞ (linearTerm J (N 0)) a :=
          (((h.contDiffOn 0).contDiffAt (h.isOpen.mem_nhds (hKU ha))).fderiv_right (m := ∞)
            (by simp)).add ((isBoundedBilinearMap_smulRight (𝕜 := ℝ)).contDiff.comp
              (((innerSL ℝ).contDiff.comp J.contDiff).prodMk J.contDiff)).contDiffAt
        obtain ⟨l, s, hs, hl⟩ := (h2.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
        exact ⟨l, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
    obtain ⟨M, hM⟩ := (hA0 0).exists_bound
    have h2 {w : V} (hw : hT.embed m w ∈ K) {t : ℝ}
        (ht : ‖hT.embed m (v t) - hT.embed m w‖ ≤ C * Real.exp (-δ * |t|)) :
        ‖B (v t) - B w‖ ≤ √(l * C * (M + ‖A w‖)) * Real.exp (-(δ / 2) * |t|) := by
      have h3 : Real.exp (-(δ / 2) * |t|) ^ 2 = Real.exp (-δ * |t|) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      rw [← Real.sqrt_sq (norm_nonneg (B (v t) - B w)), ← Real.sqrt_sq (Real.exp_pos _).le, h3,
        ← Real.sqrt_mul' _ (Real.exp_pos _).le]
      refine Real.sqrt_le_sqrt ((hBB (hU t) (hKU hw)).trans ?_)
      calc _ ≤ l * (C * Real.exp (-δ * |t|)) * (M + ‖A w‖) := mul_le_mul
            ((hl.norm_sub_le (hvK t) hw).trans (mul_le_mul_of_nonneg_left ht l.2))
            ((norm_sub_le _ _).trans (add_le_add_left (hM t) _)) (norm_nonneg _) ?_
        _ = _ := by ring
      exact mul_nonneg l.2 ((norm_nonneg _).trans ht)
    refine ⟨√(l * C * (M + ‖A w₀‖)) + √(l * C * (M + ‖A w₁‖)), fun t ht => ?_, fun t ht => ?_⟩
    · exact (h2 (hK.isClosed.mem_of_tendsto hv.tendsto_atBot (.of_forall hvK)) (hC t ht)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (Real.exp_pos _).le)
    · exact (h2 (hK.isClosed.mem_of_tendsto hv.tendsto_atTop (.of_forall hvK)) (hC' t ht)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Real.sqrt_nonneg _))
          (Real.exp_pos _).le)
  obtain ⟨D, hD⟩ : ∃ D, ∀ t, ‖B (v t)‖ ≤ D := by
    refine ⟨|E| + (‖B w₀‖ + ‖B w₁‖), fun t => ?_⟩
    have h2 : E * Real.exp (-(δ / 2) * |t|) ≤ |E| := (mul_le_mul_of_nonneg_right (le_abs_self E)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg E) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg t))))
    obtain ht | ht := le_total t 0
    · linarith [hE t ht, norm_le_norm_sub_add (B (v t)) (B w₀), norm_nonneg (B w₁)]
    · linarith [hE' t ht, norm_le_norm_sub_add (B (v t)) (B w₁), norm_nonneg (B w₀)]
  obtain ⟨ρ, hρ⟩ := exists_inner_inclusion_pow h.exists_eigenvector m
  refine ⟨.ofNormedAddCommGroup (fun t => B (v t)) hBc D hD, B w₀, B w₁, E, δ / 2, half_pos hδ,
    fun t y => ?_, hE, hE', (hLA w₀ hx).not_isEigenvalueAt hfin hR (hRd m) hρ (hB w₀ hx) ?_,
    (hLA w₁ hx').not_isEigenvalueAt hfin hR (hRd m) hρ (hB w₁ hx') ?_, fun n hn => ?_⟩
  · rw [← hL _ (hU t)]
    exact hB _ (hU t) y
  · rw [hL w₀ hx]
    exact h₀.2.2
  · rw [hL w₁ hx']
    exact h₁.2.2
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨L', A', hLA', hLJ', hA'⟩ := h.exists_isFormalAdjoint hv hU hx hx' hJ hA n
    refine ⟨fun t => A' (v t), hA', fun t y => (hRd (m + n)).eq_of_inner_right ℝ fun z => ?_⟩
    obtain ⟨-, -, -, -, -, -, hw, -⟩ := h.isFlowLine hv hU hx hx' n
    have h2 (x : Completion V) : (hT.inclusion ^ (m + n)) x =
        (hT.inclusion ^ m) ((hT.inclusion ^ n) x) := by rw [pow_add, mul_apply_eq_comp]
    have h3 : (hT.inclusion ^ (m + n)) (L' (v t) z) = B (v t) ((hT.inclusion ^ (m + n)) z) := by
      rw [h2, hLJ' _ (hw t), ← hL _ (hU t), h2]
      exact hB _ (hU t) _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (hLA' _ (hw t) z y).symm.trans (congrArg (⟪·, _⟫) h3)

end IsScaleField

end SemilinearFlow
