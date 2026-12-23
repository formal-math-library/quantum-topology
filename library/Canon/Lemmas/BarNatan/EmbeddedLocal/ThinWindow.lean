/-
Windows that are thin about an axis.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Thin coordinates about an axis

Consider changes of a family of parallel planes `re z = s` inside a fixed ball.  The whole space may
be squeezed into any neighbourhood of a segment of the real axis so that each plane goes into itself
and the changed planes are isotopic to their images.  So a change of a surface near an arc that
crosses it may be made as close to the arc as one likes.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_thin_coordinates`: the thin coordinates.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The distance of a point from the real axis is multiplied by `c`, in a plane orthogonal to it. -/
def towardsAxis (c : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (q.1.re + c * q.1.im * Complex.I, c * q.2)

theorem towardsAxis_re (c : ℝ) (q : ℂ × ℝ) : (towardsAxis c q).1.re = q.1.re := by
  simp [towardsAxis]

theorem towardsAxis_im (c : ℝ) (q : ℂ × ℝ) : (towardsAxis c q).1.im = c * q.1.im := by
  simp [towardsAxis]

theorem towardsAxis_towardsAxis (c d : ℝ) (q : ℂ × ℝ) :
    towardsAxis c (towardsAxis d q) = towardsAxis (c * d) q := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [towardsAxis, mul_assoc]

theorem towardsAxis_one (q : ℂ × ℝ) : towardsAxis 1 q = q := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [towardsAxis]

/-- A ball is squeezed towards the real axis, in planes orthogonal to the axis. -/
theorem exists_squeeze_across (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily univ Θ ∧ (∀ q, ∃ c, Θ 1 q = towardsAxis c q) ∧
      ∀ q : ℂ × ℝ, |q.1.re| ≤ R → |q.1.im| ≤ R → |q.2| ≤ R →
        |(Θ 1 q).1.im| ≤ ε ∧ |(Θ 1 q).2| ≤ ε := by
  set K : Set (ℂ × ℝ) := (Icc (-R) R ×ℂ Icc (-R) R) ×ˢ Icc (-R) R
  have hK : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  have hmem : ∀ {q : ℂ × ℝ}, q ∈ K ↔ |q.1.re| ≤ R ∧ |q.1.im| ≤ R ∧ |q.2| ≤ R := fun {q} => by
    simp only [K, mem_prod, Complex.mem_reProdIm, mem_Icc, abs_le, and_assoc]
  obtain ⟨χ, hχ, hχc, -, hχ01, W, -, hW, hχ1⟩ :=
    DiracSystem.exists_cutoff hK isOpen_univ (subset_univ _)
  let G : ℝ → ℂ × ℝ → ℂ × ℝ := fun s q => (-(s * χ q)) • ((q.1.im : ℂ) * Complex.I, q.2)
  have hG : ∀ s q, q + G s q = towardsAxis (1 - s * χ q) q := fun s q => by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [G, towardsAxis] <;> ring
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_isSupportedFamily_add (O := univ) (G := G)
    (((contDiff_fst.mul (hχ.comp contDiff_snd)).neg).smul
      (((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp
        (contDiff_fst.comp contDiff_snd))).mul contDiff_const).prodMk
          (contDiff_snd.comp contDiff_snd))) (fun q => by simp [G]) hχc
    (subset_univ _) fun s q hq => by simp [G, image_eq_zero_of_notMem_tsupport hq]
  set s : ℝ := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  have hΘ := hsmall (fun t => s * Real.smoothTransition t)
    (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (Real.smoothTransition.nonneg t))]
      exact ((mul_le_of_le_one_right hs0.le (Real.smoothTransition.le_one t)).trans
        (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hs : 0 ≤ 1 - s := by linarith
  have key : ∀ n : ℕ, ∃ Φ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily univ Φ ∧
      (∀ q, ∃ c, Φ 1 q = towardsAxis c q) ∧
        ∀ q ∈ K, Φ 1 q = towardsAxis ((1 - s) ^ n) q := fun n => by
    induction n with
    | zero => exact ⟨fun _ q => q, .refl univ, fun q => ⟨1, (towardsAxis_one q).symm⟩,
        fun q _ => by rw [pow_zero, towardsAxis_one]⟩
    | succ n ih =>
      obtain ⟨Φ, hΦ, hc, hΦr⟩ := ih
      refine ⟨_, hΘ.comp hΦ, fun q => ?_, fun q hq => ?_⟩
      · obtain ⟨c, h⟩ := hc q
        exact ⟨_, by rw [hG, h, towardsAxis_towardsAxis]⟩
      · have h0 : 0 ≤ (1 - s) ^ n := pow_nonneg hs n
        have h1 : (1 - s) ^ n ≤ 1 := pow_le_one₀ hs (by linarith)
        have h2 : Φ 1 q ∈ K := by
          rw [hΦr q hq, hmem, towardsAxis_re, towardsAxis_im]
          obtain ⟨a, b, c⟩ := hmem.1 hq
          refine ⟨a, ?_, ?_⟩
          · rw [abs_mul, abs_of_nonneg h0]
            exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans b
          · show |(1 - s) ^ n * q.2| ≤ R
            rw [abs_mul, abs_of_nonneg h0]
            exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans c
        rw [hG, Real.smoothTransition.one, mul_one, hχ1 _ (hW h2), mul_one, hΦr q hq,
          towardsAxis_towardsAxis, pow_succ']
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < |R| + 1 by positivity))
    (show 1 - s < 1 by linarith)
  obtain ⟨Φ, hΦ, hc, hΦr⟩ := key n
  refine ⟨Φ, hΦ, hc, fun q h1 h2 h3 => ?_⟩
  have h0 : 0 ≤ (1 - s) ^ n := pow_nonneg hs n
  have h4 : ∀ x : ℝ, |x| ≤ R → |(1 - s) ^ n * x| ≤ ε := fun x hx => by
    rw [abs_mul, abs_of_nonneg h0]
    calc (1 - s) ^ n * |x| ≤ ε / (|R| + 1) * (|R| + 1) :=
          mul_le_mul hn.le (hx.trans ((le_abs_self R).trans (by linarith))) (abs_nonneg x)
            (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  rw [hΦr q (hmem.2 ⟨h1, h2, h3⟩), towardsAxis_im]
  exact ⟨h4 _ h2, h4 _ h3⟩

/-- **Thin coordinates.**  The space is squeezed into a neighbourhood `N` of a segment of the real
axis, the planes `re z = s` with `s` in the interval from `-r` to `r` go into themselves, and a
change of such planes in the ball of radius `r` is isotopic to its image. -/
theorem exists_thin_coordinates (r : ℝ) : ∃ R : ℝ, ∀ N : Set (ℂ × ℝ), IsOpen N →
    (∀ x : ℝ, |x| ≤ R → ((x : ℂ), (0 : ℝ)) ∈ N) → ∃ κ, IsWindow N κ ∧
      (∀ q (s : ℝ), |s| ≤ r → ((κ q).1.re = s ↔ q.1.re = s)) ∧
      (∀ x : ℝ, |x| ≤ r → κ ((x : ℂ), (0 : ℝ)) = ((x : ℂ), (0 : ℝ))) ∧
      ∀ (A : Set ℝ) (M : Set (ℂ × ℝ)), (∀ s ∈ A, |s| ≤ r) →
        (∀ q ∉ closedBall (0 : ℂ × ℝ) r, q ∈ M ↔ q.1.re ∈ A) →
          IsotopicIn univ M (implant κ {q | q.1.re ∈ A} M) := by
  set R : ℝ := |r| + 2
  obtain ⟨φ, hφ, hφd, hφR', hφr'⟩ := exists_increasing_embedding 0
    (by positivity : 0 < |r| + 1) (by linarith : |r| + 1 < R)
  have hφr : ∀ x, |x| ≤ r → φ x = x := fun x hx => hφr' x <| by
    rw [zero_sub, zero_add, mem_Icc, ← abs_le]
    linarith [le_abs_self r]
  have hφR : ∀ x, |φ x| ≤ R := fun x => by
    have h1 := hφR' x
    rw [zero_sub, zero_add, mem_Ioo, ← abs_lt] at h1
    exact h1.le
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hφs : ∀ {x s : ℝ}, |s| ≤ r → (φ x = s ↔ x = s) := fun {x s} hs => by
    rw [← hφm.injective.eq_iff (a := x), hφr s hs]
  refine ⟨R, fun N hN hR => ?_⟩
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ q : ℂ × ℝ, |q.1.re| ≤ R → |q.1.im| ≤ ε → |q.2| ≤ ε → q ∈ N := by
    have hK : IsCompact ((fun x : ℝ => ((x : ℂ), (0 : ℝ))) '' Icc (-R) R) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨ε, hε, h⟩ := hK.exists_cthickening_subset_open hN (by
      rintro _ ⟨x, hx, rfl⟩
      exact hR x (abs_le.2 hx))
    refine ⟨ε, hε, fun q h1 h2 h3 => h (mem_cthickening_of_dist_le q _ ε _
      (mem_image_of_mem _ (abs_le.1 h1)) ?_)⟩
    rw [dist_eq_norm, Prod.norm_def]
    refine max_le ?_ (by simpa using h3)
    have : q.1 - (q.1.re : ℂ) = q.1.im * Complex.I := by
      rw [sub_eq_iff_eq_add', Complex.re_add_im]
    simpa [this] using h2
  obtain ⟨Θ, hΘ, hΘc, hΘε⟩ := exists_squeeze_across R hε
  let τ : ℂ × ℝ → ℂ × ℝ := fun q => ((φ q.1.re : ℂ) + (φ q.1.im : ℂ) * Complex.I, φ q.2)
  have hτ1 : ∀ q, (τ q).1.re = φ q.1.re := fun q => by simp [τ]
  have hτ2 : ∀ q, (τ q).1.im = φ q.1.im := fun q => by simp [τ]
  have hτi : Injective τ := fun x y h => by
    refine Prod.ext (Complex.ext (hφm.injective ?_) (hφm.injective ?_))
      (hφm.injective (congrArg Prod.snd h))
    · rw [← hτ1, h, hτ1]
    · rw [← hτ2, h, hτ2]
  have hτr : ∀ q ∈ closedBall (0 : ℂ × ℝ) r, τ q = q := fun q hq => by
    rw [mem_closedBall_zero_iff] at hq
    have h1 := (norm_fst_le q).trans hq
    refine Prod.ext (Complex.ext ?_ ?_) (hφr _ ((norm_snd_le q).trans hq))
    · rw [hτ1, hφr _ ((Complex.abs_re_le_norm _).trans h1)]
    · rw [hτ2, hφr _ ((Complex.abs_im_le_norm _).trans h1)]
  have hre : ∀ q, (Θ 1 q).1.re = q.1.re := fun q => by
    obtain ⟨c, hc⟩ := hΘc q
    rw [hc, towardsAxis_re]
  have hκre : ∀ q, (Θ 1 (τ q)).1.re = φ q.1.re := fun q => by rw [hre, hτ1]
  have hτs : ContDiff ℝ ∞ τ := by
    have h1 : ∀ L : ℂ × ℝ →L[ℝ] ℝ, ContDiff ℝ ∞ fun q => φ (L q) := fun L => hφ.comp L.contDiff
    exact ((Complex.ofRealCLM.contDiff.comp (h1 (Complex.reCLM.comp (.fst ℝ ℂ ℝ)))).add
      ((Complex.ofRealCLM.contDiff.comp (h1 (Complex.imCLM.comp (.fst ℝ ℂ ℝ)))).mul
        contDiff_const)).prodMk (h1 (.snd ℝ ℂ ℝ))
  have hτd : ∀ q, Bijective (fderiv ℝ τ q) := fun q => by
    have hL : ∀ L : ℂ × ℝ →L[ℝ] ℝ, (∀ q, L (τ q) = φ (L q)) →
        ∀ v, fderiv ℝ τ q v = 0 → L v = 0 := by
      intro L h v hv
      have h1 := L.hasFDerivAt.comp q (hτs.differentiable (by simp) q).hasFDerivAt
      have h2 := (hφ.differentiable (by simp) (L q)).hasDerivAt.comp_hasFDerivAt q L.hasFDerivAt
      have h3 := congrArg (fun T : ℂ × ℝ →L[ℝ] ℝ => T v) (h1.unique (h2.congr_of_eventuallyEq
        (.of_forall h)))
      simpa [hv, (hφd (L q)).ne'] using h3.symm
    have hi : Injective (fderiv ℝ τ q) := (injective_iff_map_eq_zero _).2 fun v hv => by
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      exacts [hL (Complex.reCLM.comp (.fst ℝ ℂ ℝ)) hτ1 v hv,
        hL (Complex.imCLM.comp (.fst ℝ ℂ ℝ)) hτ2 v hv, hL (.snd ℝ ℂ ℝ) (fun _ => rfl) v hv]
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  refine ⟨fun q => Θ 1 (τ q), ⟨(hΘ.contDiff 1).comp hτs, (hΘ.bijective 1).1.comp hτi, fun q => ?_,
    ?_⟩, fun q s hs => by rw [hκre, hφs hs], fun x hx => ?_, fun A M hA hM => ⟨Θ, hΘ, fun x => ?_⟩⟩
  · have h1 : HasFDerivAt (fun q => Θ 1 (τ q)) _ q :=
      ((hΘ.contDiff 1).differentiable (by simp) (τ q)).hasFDerivAt.comp q
        (hτs.differentiable (by simp) q).hasFDerivAt
    rw [h1.fderiv]
    exact (hΘ.bijective_fderiv 1 (τ q)).comp (hτd q)
  · rintro _ ⟨q, rfl⟩
    have h1 := hΘε (τ q) (by rw [hτ1]; exact hφR _) (by rw [hτ2]; exact hφR _) (hφR _)
    exact hεN _ (by rw [hκre]; exact hφR _) h1.1 h1.2
  · have h0 : τ ((x : ℂ), (0 : ℝ)) = ((x : ℂ), (0 : ℝ)) := hτr _ (by simpa [Prod.norm_def] using hx)
    obtain ⟨c, hc⟩ := hΘc ((x : ℂ), (0 : ℝ))
    show Θ 1 (τ _) = _
    rw [h0, hc]
    simp [towardsAxis]
  · have hφA : ∀ x, φ x ∈ A ↔ x ∈ A := fun x => by
      constructor
      · intro h
        rwa [← (hφs (hA _ h)).1 rfl] at h
      · intro h
        rwa [hφr x (hA x h)]
    by_cases hx : x ∈ range τ
    · obtain ⟨y, rfl⟩ := hx
      have h1 : Θ 1 (τ y) ∈ implant (fun q => Θ 1 (τ q)) {q | q.1.re ∈ A} M ↔ y ∈ M :=
        mem_implant ((hΘ.bijective 1).1.comp hτi)
      rw [h1]
      by_cases hy : y ∈ closedBall (0 : ℂ × ℝ) r
      · rw [hτr y hy]
      · have hy' : τ y ∉ closedBall (0 : ℂ × ℝ) r := fun h => hy (by rwa [← hτi (hτr _ h)])
        rw [hM y hy, hM _ hy', hτ1, hφA]
    · have hx' : x ∉ closedBall (0 : ℂ × ℝ) r := fun h => hx ⟨x, hτr x h⟩
      rw [mem_implant_of_notMem, hM x hx']
      · show (Θ 1 x).1.re ∈ A ↔ _
        rw [hre]
      · rintro ⟨y, hy⟩
        exact hx ⟨y, (hΘ.bijective 1).1 hy⟩

end RefinedNotions.EmbeddedLocal
