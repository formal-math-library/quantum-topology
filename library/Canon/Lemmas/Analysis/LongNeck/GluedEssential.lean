/-
The gap of a glued operator on a manifold with ends.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedGap
import Canon.Lemmas.SpectralFlow.SpectralGap.Fredholm

/-!
# The gap of a glued operator

On a manifold with ends and longer and longer necks the glued operators are self-adjoint with some
gap about zero, which may shrink with the necks.  A window of the pieces shows that it does not:
off finitely many test functionals the glued operator is bounded below beyond the window.  So the
glued operators have eventually one gap, a quarter of that of the pieces and the necks, and the
flows on long necks add without a hypothesis on it.

## Main results

* `SpectralFlow.GapResolvent.exists_of_weakSolution`: a gap gives self-adjointness.
* `LongNeck.IsGluedWindow.gapResolvent`: the gap from one window.
* `LongNeck.eventually_gapResolvent_glued`: one gap on long necks.
* `LongNeck.eventually_segmentFlow_glued_of_ends`: the flows add on manifolds with ends.
-/

open Module Set Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

/-- Weak solutions are solutions. -/
theorem SpectralFlow.GapResolvent.exists_of_weakSolution {X 𝓗 : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {g : ℝ}
    (h : SpectralFlow.GapResolvent j T g) (hg : 0 < g) (v w : 𝓗)
    (hv : ∀ b, ⟪v, T b⟫ = ⟪w, j b⟫) : ∃ a, j a = v ∧ T a = w := by
  obtain ⟨c, ⟨hc1, hc2⟩, hinj⟩ :=
    h.exists_injective_Ioo (x := -g) (y := g) le_rfl le_rfl (by linarith)
  have hb := h.bijective_of_injective c (abs_lt.2 ⟨hc1, hc2⟩) hinj
  obtain ⟨a, ha⟩ := hb.2 (w - c • v)
  rw [_root_.sub_apply, _root_.smul_apply] at ha
  have h0 : ∀ b, ⟪v - j a, (T - c • j) b⟫ = 0 := fun b => by
    have h1 := h.symm_sub_smul c a b
    simp only [_root_.sub_apply, _root_.smul_apply, ha] at h1
    rw [inner_sub_left, _root_.sub_apply, _root_.smul_apply, ← h1, inner_sub_right, hv,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right, sub_self]
  obtain ⟨b, hb'⟩ := hb.2 (v - j a)
  have h2 := h0 b
  rw [hb', inner_self_eq_zero, sub_eq_zero] at h2
  refine ⟨a, h2.symm, ?_⟩
  rw [h2] at ha
  exact sub_left_inj.1 ha

namespace LongNeck

open SpectralFlow (GapResolvent HasWindow)

section Window

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*} [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)] {k t : ∀ i, Z i →ₗ[ℝ] M i}
  {glue : ∀ i, Z i →ₗ[ℝ] X} {cut : ∀ i, X →ₗ[ℝ] Z i} {neck : X →ₗ[ℝ] X} {r η ε g : ℝ}
  {W : ∀ i, Submodule ℝ (Z i)}

/-- **The gap of a glued operator from one window**, for any small gap to begin with. -/
theorem IsGluedWindow.gapResolvent (h : IsGluedWindow j T k t glue cut neck 0 r η ε W)
    (hT : GapResolvent j T g) (hg : 0 < g) (hcut : ∀ i a, ‖k i (cut i a)‖ ≤ ‖j a‖) :
    GapResolvent j T r := by
  have := fun i => (h.window i).finite
  set P : X →ₗ[ℝ] ∀ i, (W i).map (k i) :=
    LinearMap.pi fun i =>
      (((W i).map (k i)).orthogonalProjectionOnto : M i →ₗ[ℝ] (W i).map (k i)) ∘ₗ
      k i ∘ₗ cut i
  have hPb : ∀ a, ‖P a‖ ≤ ‖j‖ * ‖a‖ := fun a =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      ((Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans (hcut i a)).trans
        (j.le_opNorm a)
  set Q : X →L[ℝ] LinearMap.range P :=
    P.rangeRestrict.mkContinuous ‖j‖ fun a => hPb a
  obtain ⟨S₀, hS₀⟩ := P.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 P.surjective_rangeRestrict)
  set S := LinearMap.toContinuousLinearMap S₀
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_le hg
  have hbelow : ∀ a, P a = 0 → r * ‖j a‖ ≤ ‖T a‖ := fun a ha => by
    have horth : ∀ i, k i (cut i a) ∈ ((W i).map (k i))ᗮ := fun i =>
      Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (congrFun ha i)
    have hr := h.margin_nonneg.trans h.margin_le
    have hrη : 0 ≤ r + η := add_nonneg hr h.margin_nonneg
    have h0 := h.cut_op a
    have hn := h.neck_gap a
    simp only [zero_smul, sub_zero] at h0 hn
    have h1 : ((r + η) * ((1 - ε) * ‖j a‖)) ^ 2 ≤ ((1 + ε) * ‖T a‖ + ε * ‖j a‖) ^ 2 :=
      calc ((r + η) * ((1 - ε) * ‖j a‖)) ^ 2
          ≤ (r + η) ^ 2 * ((∑ i, ‖k i (cut i a)‖ ^ 2) + ‖j (neck a)‖ ^ 2) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left (h.cut_norm a) (sq_nonneg _)
        _ ≤ (∑ i, ‖t i (cut i a)‖ ^ 2) + ‖T (neck a)‖ ^ 2 := by
            rw [mul_add, Finset.mul_sum, ← mul_pow]
            refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
              (pow_le_pow_left₀ (by positivity) hn 2)
            rw [← mul_pow]
            have h2 := (h.window i).le_outer _ (horth i)
            rw [zero_smul, sub_zero] at h2
            exact pow_le_pow_left₀ (by positivity) h2 2
        _ ≤ _ := h0
    have hε0 := h.error_nonneg
    have h2 := (sq_le_sq₀ (mul_nonneg hrη (mul_nonneg (sub_nonneg.2 h.error_lt_one.le)
      (norm_nonneg _))) (by positivity)).1 h1
    nlinarith [h.error_lt_margin, norm_nonneg (j a), norm_nonneg (T a)]
  refine GapResolvent.of_semiFredholm hT.injective hT.symm (hT.exists_of_weakSolution hg)
    fun μ hμ => ?_
  set D := T - μ • j
  have hd : 0 < r - |μ| := sub_pos.2 hμ
  set A := C * (1 + (|μ| + 1) / (r - |μ|))
  have hA : ∀ b, P b = 0 → ‖b‖ ≤ A * ‖D b‖ := fun b hb => by
    have h1 : ‖T b‖ ≤ ‖D b‖ + |μ| * ‖j b‖ := by
      have := norm_le_norm_sub_add (T b) (μ • j b)
      rwa [norm_smul, Real.norm_eq_abs] at this
    have h2 : ‖j b‖ ≤ ‖D b‖ / (r - |μ|) := by
      rw [le_div_iff₀ hd]
      linarith [hbelow b hb]
    calc ‖b‖ ≤ C * (‖T b‖ + ‖j b‖) := hC b
      _ ≤ C * (‖D b‖ + (|μ| + 1) * (‖D b‖ / (r - |μ|))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        linarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ |μ| + 1)]
      _ = A * ‖D b‖ := by ring
  have hA0 : 0 ≤ A := mul_nonneg hC0 (by positivity)
  refine FloerAnalysis.semiFredholm_of_norm_le D Q ?_ (C := A + (A * ‖D‖ + 1) * ‖S‖) fun a => ?_
  · refine ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, ?_⟩
    exact Q.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.closedBall_mem_nhds 0 one_pos)
  · set b := a - S (Q a)
    have hb : P b = 0 := by
      have h1 : P.rangeRestrict (S (Q a)) = P.rangeRestrict a :=
        LinearMap.congr_fun hS₀ (P.rangeRestrict a)
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val h1).symm
    have h1 : ‖D b‖ ≤ ‖D a‖ + ‖D‖ * (‖S‖ * ‖Q a‖) := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl
        ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _))))
    have h2 : ‖a‖ ≤ ‖b‖ + ‖S‖ * ‖Q a‖ := by
      have := norm_le_norm_sub_add a (S (Q a))
      linarith [S.le_opNorm (Q a)]
    nlinarith [hA b hb, mul_le_mul_of_nonneg_left h1 hA0, norm_nonneg (D a),
      mul_nonneg (mul_nonneg hA0 (norm_nonneg D)) (mul_nonneg (norm_nonneg S) (norm_nonneg (Q a))),
      mul_nonneg (norm_nonneg S) (norm_nonneg (Q a)),
      mul_nonneg (mul_nonneg (mul_nonneg hA0 (norm_nonneg D)) (norm_nonneg S)) (norm_nonneg (D a)),
      mul_nonneg hA0 (norm_nonneg (Q a)), mul_nonneg (norm_nonneg S) (norm_nonneg (D a))]

end Window

section Limit

variable {α : Type*} {l : Filter α} {X 𝓗 : α → Type*}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)]
  [∀ n, NormedAddCommGroup (𝓗 n)] [∀ n, InnerProductSpace ℝ (𝓗 n)] [∀ n, CompleteSpace (𝓗 n)]
  {j : ∀ n, X n →L[ℝ] 𝓗 n} {S : ∀ n, ℝ → X n →L[ℝ] 𝓗 n}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*}
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, CompleteSpace (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)] [∀ i, CompleteSpace (M i)]
  {k : ∀ i, Z i →L[ℝ] M i} {t : ℝ → ∀ i, Z i →L[ℝ] M i}
  {glue : ∀ n i, Z i →ₗ[ℝ] X n} {cut : ∀ n i, X n →ₗ[ℝ] Z i}
  {glueH : ∀ n i, M i →ₗ[ℝ] 𝓗 n} {cutH : ∀ n i, 𝓗 n →ₗ[ℝ] M i}
  {neck : ∀ n, X n →ₗ[ℝ] X n} {neckH : ∀ n, 𝓗 n →ₗ[ℝ] 𝓗 n} {e : α → ℝ} {g : ℝ}
  (hg : 0 < g)
  (hcr : ∀ n, ∃ g' > 0, ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent (j n) (S n s) g')
  (ht : ∀ i, ContinuousOn (fun s => t s i) (Icc 0 1))
  (htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, GapResolvent (k i) (t s i) g)
  (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e l (𝓝 0))
  (hcomp : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1,
    IsNeckComparison (j n) (S n s) (fun i => (k i : Z i →ₗ[ℝ] M i))
      (fun i => (t s i : Z i →ₗ[ℝ] M i)) (glue n) (cut n) (glueH n) (cutH n) (neck n) (neckH n)
      (e n))
  (hneck : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
    g * ‖j n (neck n b)‖ ≤ ‖S n s (neck n b)‖)
  (hiso : ∀ i (V : Submodule ℝ (Z i)), FiniteDimensional ℝ V → ∀ θ > 0,
    ∀ᶠ n in l, ∀ z ∈ V, (1 - θ) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖)

include hg hcr ht htr he he0 hcomp hneck hiso in
/-- **One gap on long necks.** -/
theorem eventually_gapResolvent_glued :
    ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent (j n) (S n s) (g / 4) := by
  refine isCompact_Icc.induction_on
    (p := fun U => ∀ᶠ n in l, ∀ s ∈ U ∩ Icc (0 : ℝ) 1, GapResolvent (j n) (S n s) (g / 4))
    (Eventually.of_forall fun n s hs => hs.1.elim)
    (fun U U' hUU' h => h.mono fun n hn s hs => hn s ⟨hUU' hs.1, hs.2⟩)
    (fun U U' h h' => (h.and h').mono fun n hn s hs =>
      hs.1.elim (fun h1 => hn.1 s ⟨h1, hs.2⟩) fun h1 => hn.2 s ⟨h1, hs.2⟩)
    (fun s₀ hs₀ => ?_) |>.mono fun n hn s hs => hn s ⟨hs, hs⟩
  obtain ⟨U, a, η, W, hU, hsU, hη, ha, ⟨hga, hag⟩, hgood⟩ :=
    GapResolvent.exists_common_window hg ht htr hs₀
  refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hsU), ?_⟩
  set μ := min η a with hμd
  have hμ : 0 < μ := lt_min hη ha
  set ε := min (min (μ / (2 * (2 * a + μ + 1))) (μ * a / (2 * (2 * a ^ 2 + 1)))) (1 / 2) with hεd
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) one_half_pos
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  have hεη : ε * (2 * a + μ + 1) < μ := by
    have h1 : ε * (2 * (2 * a + μ + 1)) ≤ μ :=
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith
  have hεr : ε * (2 * a ^ 2 + 1) < μ * a := by
    have h1 : ε * (2 * (2 * a ^ 2 + 1)) ≤ μ * a :=
      (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _))
    nlinarith
  have hκ : Tendsto (fun n => (Fintype.card ι + 1 : ℝ) * e n) l (𝓝 0) := by
    simpa using he0.const_mul (Fintype.card ι + 1 : ℝ)
  have hsmall : ∀ᶠ n in l, 2 * a * ((Fintype.card ι + 1) * e n) +
      ((Fintype.card ι + 1) * e n) ^ 2 ≤ ε ∧
        (2 + |(0 : ℝ)|) * ((Fintype.card ι + 1) * e n) ≤ ε := by
    have h1 := (hκ.const_mul (2 * a)).add (hκ.pow 2)
    have h2 := hκ.const_mul (2 + |(0 : ℝ)|)
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1 h2
    exact (h1.eventually (ge_mem_nhds hε)).and (h2.eventually (ge_mem_nhds hε))
  have hnorm : ∀ᶠ n in l, ∀ i, ∀ z ∈ W i, (1 - ε) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖ :=
    eventually_all.2 fun i => hiso i _ ((hgood s₀ ⟨hsU, hs₀⟩ i).2).finite ε hε
  filter_upwards [hcomp, hneck, hsmall, hnorm] with n hc hnk ⟨hs1, hs2⟩ hn s hs
  obtain ⟨g', hg', hcr'⟩ := hcr n
  have hG := (hc s hs.2).isGluedWindow (fun i => ((hgood s hs i).2).mono (min_le_left η a))
    (c := 0) (fun b => le_trans (mul_le_mul_of_nonneg_right (by
      rw [abs_zero, zero_add]; linarith [min_le_left η a]) (norm_nonneg _)) (hnk s hs.2 b))
    hμ.le (min_le_right η a) (he n) hε1 hεη hεr hs1 hs2 hn
  refine (hG.gapResolvent (hcr' s hs.2) hg' fun i b => ?_).mono hga
  rw [(hc s hs.2).cut_incl]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [← (hc s hs.2).cut_sq (j n b)]
  exact (Finset.single_le_sum (f := fun i => ‖cutH n i (j n b)‖ ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right (sq_nonneg _))

include hg hcr ht htr he he0 hcomp hneck hiso in
/-- **The flows add on manifolds with ends.** -/
theorem eventually_segmentFlow_glued_of_ends (hS : ∀ n, ContinuousOn (S n) (Icc 0 1))
    (ht0 : ∀ i, Function.Injective (t 0 i)) (ht1 : ∀ i, Function.Injective (t 1 i)) :
    ∀ᶠ n in l, SpectralFlow.segmentFlow (j n) (S n) 0 1 =
      ∑ i, SpectralFlow.segmentFlow (k i) (fun s => t s i) 0 1 := by
  set G := {n | ∀ s ∈ Icc (0 : ℝ) 1, GapResolvent (j n) (S n s) (g / 4)}
  have hG : G ∈ l := eventually_gapResolvent_glued hg hcr ht htr he he0 hcomp hneck hiso
  set p : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one s
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, p s = s := fun s hs => by simp [p, projIcc_of_mem _ hs]
  have hl : ∀ s : ℝ, lineMap (0 : ℝ) 1 s = s := fun s => by simp [lineMap_apply_module]
  have hev : ∀ {P : α → Prop}, (∀ᶠ n in l, P n) → ∀ᶠ m : G in comap Subtype.val l, P m :=
    fun h => h.comap Subtype.val
  have hsub := eventually_segmentFlow_glued_of_gap (α := G) (l := comap Subtype.val l)
    (j := fun m => j m) (S := fun m s => S m (p s)) (x := fun _ => (0 : ℝ)) (y := fun _ => 1)
    (glue := fun m => glue m) (cut := fun m => cut m) (glueH := fun m => glueH m)
    (cutH := fun m => cutH m) (neck := fun m => neck m) (neckH := fun m => neckH m)
    (e := fun m => e m) (g := g / 4) (by linarith)
    (fun m => (hS m).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s => (projIcc 0 1 zero_le_one s).2)
    (fun m s => m.2 _ (projIcc 0 1 zero_le_one s).2) ht
    (fun s hs i => (htr s hs i).mono (by linarith)) ht0 ht1 (fun m => he m)
    (he0.comp tendsto_comap)
    ((hev hcomp).mono fun m hm s hs => by rw [hl, hp s hs]; exact hm s hs)
    ((hev hneck).mono fun m hm s hs b => by
      rw [hl, hp s hs]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (hm s hs b))
    (fun i V hV θ hθ => hev (hiso i V hV θ hθ))
  rw [eventually_comap] at hsub
  filter_upwards [hsub, hG] with n hn hnG
  rw [← hn ⟨n, hnG⟩ rfl]
  refine SpectralFlow.segmentFlow_eq (SpectralFlow.IsSpectralFlow.congr_family (fun s hs => ?_)
    (GapResolvent.isSpectralFlow_segmentFlow (C := Set.univ) convex_univ
      ((hS n).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s => (projIcc 0 1 zero_le_one s).2).continuousOn (g := g / 4) (by linarith)
      (fun s _ => hnG _ (projIcc 0 1 zero_le_one s).2) (mem_univ 0) (mem_univ 1)))
  simp [hl, projIcc_of_mem _ hs]

end Limit

end LongNeck
