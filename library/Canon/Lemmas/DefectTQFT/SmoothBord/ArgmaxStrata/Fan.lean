/-
Standard neighbourhoods in the strata of the largest functions.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Manifold
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.TopManifold.NhdsChart

/-!
# Standard neighbourhoods in the strata of the largest functions

Around each point of an oriented manifold of dimension `n` the strata of the largest functions look
like those of the functions `0, s x₀, …, s x_{k-1}` on `ℝ^n`, for some `k ≤ n` and one of the two
orientations of `ℝ^n`.

## Main definition

* `OrientedStratified.fanStrata`: the strata of the functions `0, s x₀, …, s x_{k-1}`.

## Main result

* `OrientedStratified.exists_isOrientedIsoAt_fan`
-/

open Set Filter Topology SignedModel MaximalAtlas
open scoped ContDiff Manifold

noncomputable section

universe u v

namespace OrientedStratified

variable {n k : ℕ} {s : ℤˣ}

/-- The functions `0, s x₀, …, s x_{k-1}` on `ℝ^n`, for `k ≤ n`. -/
def fan (s : ℤˣ) (n k : ℕ) (x : Euc n) : Fin (k + 1) → ℝ :=
  Fin.cons 0 fun i : Fin k => if h : (i : ℕ) < n then sign s * x ⟨i, h⟩ else 0

/-- The functions of the fan as linear functions. -/
def fanLinear (s : ℤˣ) (n k : ℕ) : Fin (k + 1) → Euc n →L[ℝ] ℝ :=
  Fin.cons 0 fun i : Fin k =>
    if h : (i : ℕ) < n then sign s • (EuclideanSpace.proj ⟨i, h⟩ : Euc n →L[ℝ] ℝ) else 0

theorem fanLinear_apply (x : Euc n) (i : Fin (k + 1)) : fanLinear s n k i x = fan s n k x i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [fan, fanLinear, Fin.cons_succ]
    split_ifs <;> rfl

theorem affineIndependent_fanLinear (s : ℤˣ) (hk : k ≤ n) :
    AffineIndependent ℝ (fanLinear s n k) := by
  refine affineIndependent_iff.2 fun t w hw h => ?_
  have h1 : ∀ i : Fin k, i.succ ∈ t → w i.succ = 0 := fun i hi => by
    have h2 := congrArg (fun L : Euc n →L[ℝ] ℝ => L (EuclideanSpace.single ⟨i, by omega⟩ 1)) h
    rw [sum_apply, Finset.sum_eq_single_of_mem _ hi fun j _ hj => ?_] at h2
    · simpa [fanLinear, i.2.trans_le hk, left_ne_zero_of_mul_eq_one (sign_mul_self s)] using h2
    · induction j using Fin.cases with
      | zero => simp [fanLinear]
      | succ j =>
        have : (j : ℕ) ≠ i := fun e => hj (congrArg Fin.succ (Fin.ext e))
        simp [fanLinear, j.2.trans_le hk, this]
  intro i hi
  induction i using Fin.cases with
  | zero =>
    rwa [Finset.sum_eq_single_of_mem _ hi fun j hj hj0 => ?_] at hw
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj0
    exact h1 j hj
  | succ i => exact h1 i hi

theorem isTransverseAt_fan (hk : k ≤ n) (o : Manifold.Orientation (𝓡 n) (Euc n)) (x : Euc n) :
    IsTransverseAt (ofOrientation o) (fan s n k) x := by
  have hd : ∀ i, (fun y => fan s n k y i) = fanLinear s n k i := fun i =>
    funext fun y => (fanLinear_apply y i).symm
  refine isTransverseAt_ofOrientation o (.of_forall fun y => ?_) ?_
  · exact contMDiffAt_pi_space.2 fun i => by
      rw [hd]
      exact (fanLinear s n k i).contDiff.contMDiff.contMDiffAt
  · refine (congrArg (AffineIndependent ℝ) (funext fun i => ?_)).mpr
      ((affineIndependent_fanLinear s hk).comp_embedding (Function.Embedding.subtype _))
    rw [hd, mfderiv_eq_fderiv]
    exact (fanLinear s n k i).fderiv

/-- The stratification of `ℝ^n` by the largest ones among the functions `0, s x₀, …, s x_{k-1}`,
with the standard orientation of `ℝ^n` or, if `σ = -1`, with the opposite one. -/
def fanStrata (s : ℤˣ) (hk : k ≤ n) (σ : ℤˣ) : Stratification fullSpace n (Euc n) :=
  .ofLargest s (ofOrientation (signedEuclidean n σ)) (fan s n k) (isTransverseAt_fan hk _)

/-- Mathlib's diffeomorphism from `ℝ^n` onto a ball, as a signed chart. -/
theorem univBall_mem_manifoldCharts (σ : ℤˣ) (c : Euc n) {r : ℝ} (hr : 0 < r) :
    OpenPartialHomeomorph.univBall c r ≫ₕ (sheet n σ).symm ∈
      manifoldCharts (signedEuclidean n σ) := by
  let B := OpenPartialHomeomorph.univBall c r
  have hB : ∀ y, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ B y := fun y =>
    ⟨{ toPartialEquiv := B.toPartialEquiv
       open_source := B.open_source
       open_target := B.open_target
       contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
       contMDiffOn_invFun := ContDiffOn.contMDiffOn (by
        rw [OpenPartialHomeomorph.univBall_target c hr]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm) },
      by simp [B], fun _ _ => rfl⟩
  have h0 : (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n) B
      0 := by
    refine Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 ?_
    have h1 : ⇑B = fun y => OpenPartialHomeomorph.univBall (0 : Euc n) r y + c := by
      funext y
      rw [TopManifold.univBall_apply_eq c hr, TopManifold.univBall_apply_eq 0 hr, add_zero]
    rw [h1, fderiv_add_const]
    exact Manifold.det_fderiv_univBall_pos hr
  have h1 : ∀ y, (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n)
      B y := by
    rcases (Manifold.Orientation.euclidean n).forall_preservesAt_or_forall_neg
      (Manifold.Orientation.euclidean n) (by simp) isPreconnected_univ fun y _ => hB y with h | h
    · exact fun y => h y trivial
    · exact absurd (h 0 trivial) h0.not_neg
  intro y _
  refine ⟨hB y, ?_⟩
  change (signedEuclidean n σ).PreservesAt (signedEuclidean n σ) B y
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa [signedEuclidean] using h1 y
  · simpa [signedEuclidean] using (h1 y).neg_neg

/-- Functions with positive multiples of the differences have the same largest members. -/
theorem largest_eq_image {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] {b : V → ℝ}
    {b' : W → ℝ} {e : V → W} (he : ∀ w ∈ largest b', w ∈ range e) {ν : ℝ} (hν : 0 < ν)
    (h : ∀ v v', b' (e v) - b' (e v') = ν * (b v - b v')) : largest b' = (largest b).image e := by
  have h1 : ∀ v v', b' (e v') ≤ b' (e v) ↔ b v' ≤ b v := fun v v' => by
    rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_left hν, sub_nonneg]
  ext w
  rw [Finset.mem_image]
  constructor
  · intro hw
    obtain ⟨v, rfl⟩ := he w hw
    exact ⟨v, mem_largest.2 fun v' => (h1 v v').1 (mem_largest.1 hw _), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have : Nonempty W := ⟨e v⟩
    obtain ⟨w₀, hw₀⟩ := largest_nonempty b'
    obtain ⟨v₀, rfl⟩ := he w₀ hw₀
    exact mem_largest.2 fun w => (mem_largest.1 hw₀ w).trans ((h1 v v₀).2 (mem_largest.1 hv v₀))

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  {a : MaximalAtlas (smoothGroupoid (fullSpace n)) M} {V : Type v} [Fintype V] [LinearOrder V]
  {l : M → V → ℝ}

/-- Each point has a neighbourhood isomorphic to a fan. -/
theorem exists_isOrientedIsoAt_fan (h : ∀ x, IsTransverseAt a l x) (x : M) :
    ∃ (k : ℕ) (hk : k ≤ n) (σ : ℤˣ) (f : Euc n → M), IsOpenEmbedding f ∧ f 0 = x ∧
      ∀ y, (fanStrata s hk σ).IsOrientedIsoAt (Stratification.ofLargest s a l h) f y := by
  obtain ⟨k, hk, j, rfl, c, hc, hxc, -, e, μ, he, h1⟩ := (h x).exists_isAdapted s
  have := (h x).1
  let σ := (c x).1
  let z₀ : Euc (k + j) := WithLp.toLp 2 (c x).2.1
  obtain ⟨r, hr, hrc⟩ := Metric.isOpen_iff.1
    ((sheet (k + j) σ).symm.isOpen_inter_preimage c.open_target) z₀ ⟨trivial, c.map_source hxc⟩
  let B := OpenPartialHomeomorph.univBall z₀ r
  let F := B ≫ₕ (sheet (k + j) σ).symm ≫ₕ c.symm
  have hB : ∀ y, (sheet (k + j) σ).symm (B y) ∈ c.target := fun y =>
    (hrc (OpenPartialHomeomorph.univBall_target z₀ hr ▸ B.map_source (by simp [B]))).2
  have hF : F.source = univ := eq_univ_of_forall fun y => ⟨by simp [B], trivial, hB y⟩
  have hcF : ∀ y, c (F y) = (sheet (k + j) σ).symm (B y) := fun y => c.right_inv (hB y)
  have hFc : ∀ y, F y ∈ c.source := fun y => c.map_target (hB y)
  refine ⟨k, by omega, σ, F, F.isOpenEmbedding hF, ?_, fun y => ?_⟩
  · change c.symm ((sheet (k + j) σ).symm (B 0)) = x
    rw [show B 0 = z₀ from OpenPartialHomeomorph.univBall_apply_zero _ _]
    exact c.left_inv hxc
  simp only [Nat.add_sub_cancel] at he h1
  have hex : ∀ i ≤ k, e i ∈ largest (l x) := by
    have hl x := (h x).card_largest_le
    have h2 := mem_stratumOf_iff_of_isAdapted (n := k + j) (j := j) (e := e) hl (by omega)
      (by simpa using he) (y := x) (by simpa using (h1 x hxc).2.2.1)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.1 ((mem_stratumOf_largestSkeleton (hl x)).2 (by omega))
  -- the differences of the functions in the chart
  have hd : ∀ y (i : Fin (k + 1)), l (F y) (e i) - l (F y) (e 0) =
      r * (√(1 + ‖y‖ ^ 2))⁻¹ * (μ (F y))⁻¹ * fan s (k + j) k y i := fun y i => by
    induction i using Fin.cases with
    | zero => simp [fan]
    | succ i =>
      have h2 := (h1 _ (hFc y)).2.2.2 (Fin.castAdd j i) (by simp)
      have h3 := (h1 x hxc).2.2.2 (Fin.castAdd j i) (by simp)
      simp only [Fin.val_castAdd] at h2 h3
      rw [(mem_largest.1 (hex (i + 1) (by omega)) _).antisymm (mem_largest.1 (hex 0 (by omega)) _),
        sub_self, mul_zero, mul_zero] at h3
      have h4 : B y (Fin.castAdd j i) =
          r * (√(1 + ‖y‖ ^ 2))⁻¹ * y (Fin.castAdd j i) + z₀ (Fin.castAdd j i) := by
        simp only [B, TopManifold.univBall_apply_eq z₀ hr]
        simp [mul_assoc]
      rw [show z₀ (Fin.castAdd j i) = 0 from h3, add_zero] at h4
      have h5 : B y (Fin.castAdd j i) = _ := (congrArg (fun p : SignedModel (fullSpace (k + j)) =>
        (p.2 : Fin (k + j) → ℝ) (Fin.castAdd j i)) (hcF y)).symm.trans h2
      have h6 : fan s (k + j) k y i.succ = sign s * y (Fin.castAdd j i) := by
        simp only [fan, Fin.cons_succ, dif_pos (show (i : ℕ) < k + j by omega)]
        rfl
      have h7 := congrArg (sign s * ·) h5
      have := (h1 _ (hFc y)).2.1.ne'
      rw [h6, Fin.val_succ]
      simp only [h4, ← mul_assoc, sign_mul_self, one_mul] at h7
      field_simp at h7 ⊢
      linarith
  have hν : ∀ y, 0 < r * (√(1 + ‖y‖ ^ 2))⁻¹ * (μ (F y))⁻¹ := fun y =>
    mul_pos (mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity))))
      (inv_pos.2 (h1 _ (hFc y)).2.1)
  have hdd : ∀ y (i i' : Fin (k + 1)), l (F y) (e i) - l (F y) (e i') =
      r * (√(1 + ‖y‖ ^ 2))⁻¹ * (μ (F y))⁻¹ * (fan s (k + j) k y i - fan s (k + j) k y i') :=
    fun y i i' => by rw [mul_sub, ← hd, ← hd, sub_sub_sub_cancel_right]
  refine isOrientedIsoAt_ofLargest (e := fun i : Fin (k + 1) => e i)
    (isTransverseAt_fan (by omega) _) h
    ⟨B ≫ₕ (sheet (k + j) σ).symm, subset_generate _ _ (univBall_mem_manifoldCharts σ z₀ hr), c, hc,
      ⟨by simp [B], trivial⟩, fun y _ => hFc y, fun y _ => hcF y⟩
    (fun i _ i' _ hi => he (by simp; omega) (by simp; omega) hi)
    (largest_eq_image (fun v hv => ?_) (hν y) (hdd y)) (.of_forall fun y => ⟨?_, hν y,
      fun i _ i' _ => hdd y i i'⟩)
  · obtain ⟨i, hi, rfl⟩ := (h1 _ (hFc y)).2.2.1 v hv
    exact ⟨⟨i, by omega⟩, rfl⟩
  · have h2 : ContinuousAt F y := F.continuousAt (hF ▸ trivial)
    have h3 : √(1 + ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    exact ((continuousAt_const.mul ((by fun_prop : ContinuousAt (fun y : Euc (k + j) =>
      √(1 + ‖y‖ ^ 2)) y).inv₀ h3)).mul (((h1 _ (hFc y)).1.comp h2).inv₀ (h1 _ (hFc y)).2.1.ne'))

end OrientedStratified

end
