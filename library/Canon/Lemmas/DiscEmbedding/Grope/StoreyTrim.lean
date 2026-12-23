/-
Storeys less collars of their rims.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Trimmed storeys

Let a storey stand on framed circles `C`. For small `ε` the points `C (s, t)`, `s` real and
`0 ≤ t ≤ ε`, form collars of its rims, and the storey less these collars is a storey on the
circles shifted by `ε` along their normal rays, in the union with the collars. Only the discs of
the lowest stage are reparametrised, by a push of the unit disc which is the identity away from
its circle; the tori, and all that stands on them, are untouched.

## Main definitions

* `DiscEmbedding.RimPush`: pushes of the unit disc off its circle.
* `DiscEmbedding.shiftCircle`, `DiscEmbedding.rimCollar`: shifted circles and collars.
* `DiscEmbedding.PlumbedDiscs.trim`, `DiscEmbedding.TubedDiscs.trim`: reparametrised discs.

## Main results

* `DiscEmbedding.IsStorey.exists_trim`: the trimmed storey.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- A push of the unit disc: the identity where it meets `ball 0 c`, the circles near the unit
circle going in by `ε`. -/
structure RimPush (c ε : ℝ) where
  /-- The push. -/
  toFun : ℂ → ℂ
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- It has bijective differential near the disc. -/
  bijective_fderiv : ∀ x ∈ ball (0 : ℂ) 2, Bijective (fderiv ℝ toFun x)
  /-- It is injective on the disc. -/
  injOn : InjOn toFun (closedBall 0 1)
  /-- It does not increase norms near the disc. -/
  norm_le : ∀ x ∈ ball (0 : ℂ) 2, ‖toFun x‖ ≤ ‖x‖
  /-- It fixes the points near the centre. -/
  eq_self : ∀ x, ‖x‖ < c ∨ ‖toFun x‖ < c → toFun x = x
  /-- The open disc goes inside the circle of radius `1 - ε`. -/
  norm_lt : ∀ x, ‖x‖ < 1 → ‖toFun x‖ < 1 - ε
  /-- The disc of radius `1 - ε` is covered. -/
  surjOn : ∀ y : ℂ, ‖y‖ ≤ 1 - ε → ∃ x ∈ closedBall (0 : ℂ) 1, toFun x = y
  /-- Near the circle it is the translation along the radii. -/
  exists_eq_near : ∃ δ > 0, ∀ (ρ : ℝ) (e : ℂ), |ρ| < δ → ‖e‖ = 1 →
    toFun ((1 - ρ : ℝ) * e) = (1 - ρ - ε : ℝ) * e

theorem RimPush.apply_of_norm_eq_one {c ε : ℝ} (φ : RimPush c ε) {x : ℂ} (hx : ‖x‖ = 1) :
    φ.toFun x = (1 - ε : ℝ) * x := by
  obtain ⟨δ, hδ, h⟩ := φ.exists_eq_near
  simpa using h 0 x (by simpa using hδ) hx

theorem RimPush.norm_le_sub {c ε : ℝ} (φ : RimPush c ε) (hε1 : ε ≤ 1) {x : ℂ}
    (hx : x ∈ closedBall (0 : ℂ) 1) : ‖φ.toFun x‖ ≤ 1 - ε := by
  rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
  · exact (φ.norm_lt x h).le
  · rw [φ.apply_of_norm_eq_one h, norm_mul, h, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hε1)]

/-- There are small pushes. -/
theorem exists_rimPush {c : ℝ} (hc : c < 1) :
    ∃ ε₀ > 0, ε₀ < 1 - c ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, Nonempty (RimPush c ε) := by
  classical
  set a : ℝ := (1 + max c 0) / 2 with ha
  have hm : max c 0 < 1 := max_lt hc one_pos
  have hca : max c 0 < a := by rw [ha]; linarith
  have ha0 : 0 < a := (le_max_right c 0).trans_lt hca
  have ha1 : a < 1 := by rw [ha]; linarith
  set b : ℝ := (1 + a) / 2 with hb
  have hab : a < b := by rw [hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  set χ : ℝ → ℝ := fun r => Real.smoothTransition ((r - a) / (b - a)) with hχ
  have hχ0 : ∀ r ≤ a, χ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ r, b ≤ r → χ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  set u : ℂ → ℂ := fun x => (χ ‖x‖ * ‖x‖⁻¹) • x with hu
  have hu0 : ∀ x : ℂ, ‖x‖ ≤ a → u x = 0 := fun x hx => by simp [hu, hχ0 _ hx]
  have hus : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) ha0] with y hy
      exact hu0 y (mem_ball_zero_iff.1 hy).le
    · have hn := contDiffAt_norm ℝ hx (n := ∞)
      exact ((Real.smoothTransition.contDiffAt.comp x
        ((hn.sub contDiffAt_const).div_const _)).mul (hn.inv (norm_ne_zero_iff.2 hx))).smul
        contDiffAt_id
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (hus.continuous_fderiv (by simp)).continuousOn
  set K : ℝ := max L 0 + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (min (a - max c 0) (1 - b)) K⁻¹, lt_min (lt_min (by linarith) (by linarith))
    (inv_pos.2 hK0), ((min_le_left _ _).trans (min_le_right _ _)).trans_lt
      (by linarith [le_max_left c 0]), fun ε hε => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hε
  obtain ⟨hε0, ⟨hεa, hεb⟩, hεK⟩ := hε
  have hεK' : ε * K < 1 := by
    have := (mul_lt_mul_iff_of_pos_right hK0).2 hεK
    rwa [inv_mul_cancel₀ hK0.ne'] at this
  have hεa' : ε < a := hεa.trans_le (by linarith [le_max_right c 0])
  set f : ℂ → ℂ := fun x => x - ε • u x with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_id.sub (hus.const_smul ε)
  have hsmall : ∀ x ∈ closedBall (0 : ℂ) 2, ‖fderiv ℝ u x‖ ≤ K := fun x hx =>
    (hL x hx).trans ((le_max_left L 0).trans (by linarith))
  have hnorm : ∀ x : ℂ, a ≤ ‖x‖ → ‖f x‖ = ‖x‖ - ε * χ ‖x‖ ∧
      f x = ((1 - ε * χ ‖x‖ * ‖x‖⁻¹ : ℝ) : ℂ) * x := fun x hx => by
    have hx0 : 0 < ‖x‖ := ha0.trans_le hx
    have he : f x = ((1 - ε * χ ‖x‖ * ‖x‖⁻¹ : ℝ) : ℂ) * x := by
      simp only [hf, hu, Complex.real_smul]
      push_cast
      ring
    refine ⟨?_, he⟩
    have hχle : χ ‖x‖ ≤ 1 := Real.smoothTransition.le_one _
    rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ?_]
    · field_simp
    · rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hx0]
      nlinarith [Real.smoothTransition.nonneg ((‖x‖ - a) / (b - a))]
  have hself : ∀ x : ℂ, ‖x‖ ≤ a → f x = x := fun x hx => by simp [hf, hu0 x hx]
  have hinj : InjOn f (closedBall 0 2) := fun x hx y hy hxy => by
    have h1 := (convex_closedBall (0 : ℂ) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hus.differentiable (by simp)) z) hsmall hy hx
    have h2 : x - y = ε • (u x - u y) := by
      simp only [hf] at hxy
      rw [smul_sub]
      linear_combination hxy
    have h3 : ‖x - y‖ ≤ ε * K * ‖x - y‖ := by
      calc ‖x - y‖ = ε * ‖u x - u y‖ := by rw [h2, norm_smul, Real.norm_of_nonneg hε0.le]
        _ ≤ ε * (K * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 hε0.le
        _ = _ := by ring
    have h4 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hone : ∀ e : ℂ, ‖e‖ = 1 → ∀ r : ℝ, b ≤ r → f ((r : ℂ) * e) = ((r - ε : ℝ) : ℂ) * e :=
    fun e he r hr => by
    have hr0 : 0 < r := by linarith
    have hn : ‖(r : ℂ) * e‖ = r := by
      rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    obtain ⟨-, h⟩ := hnorm ((r : ℂ) * e) (hn.symm ▸ by linarith)
    rw [h, hn, hχ1 r hr, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
  -- along each ray the push covers the radii up to `1 - ε`
  have hray : ∀ e : ℂ, ‖e‖ = 1 → ∀ r ∈ Icc (0 : ℝ) (1 - ε),
      ∃ t ∈ Icc (0 : ℝ) 1, f ((t : ℂ) * e) = (r : ℂ) * e := fun e he r hr => by
    set g : ℝ → ℝ := fun t => t - ε * χ t with hg
    have hgc : Continuous g := by
      simp only [hg, hχ]
      exact continuous_id.sub (continuous_const.mul (Real.smoothTransition.continuous.comp
        (by fun_prop)))
    obtain ⟨t, ht, htr⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
      (show r ∈ Icc (g 0) (g 1) by simpa [hg, hχ0 0 ha0.le, hχ1 1 hb1.le] using hr)
    refine ⟨t, ht, ?_⟩
    have hn : ‖(t : ℂ) * e‖ = t := by
      rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg ht.1]
    rcases le_total t a with h | h
    · rw [hself _ (hn.trans_le h)]
      simp [← htr, hg, hχ0 t h]
    · obtain ⟨-, hv⟩ := hnorm ((t : ℂ) * e) (hn.symm ▸ h)
      rw [hv, hn, ← mul_assoc, ← Complex.ofReal_mul, ← htr]
      congr 2
      have : t ≠ 0 := by linarith
      simp only [hg]
      field_simp
  refine ⟨⟨f, hfs, fun x hx => ?_, hinj.mono (closedBall_subset_closedBall one_le_two),
    fun x hx => ?_, fun x hx => hself x ?_, fun x hx => ?_, fun y hy => ?_,
    1 - b, by linarith, fun ρ e hρ he => hone e he (1 - ρ) (by linarith [le_abs_self ρ])⟩⟩
  · have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ ℂ - ε • fderiv ℝ u x) x :=
      (hasFDerivAt_id x).sub (((hus.differentiable (by simp)) x).hasFDerivAt.const_smul ε)
    rw [hd.fderiv]
    have hi : Injective (ContinuousLinearMap.id ℝ ℂ - ε • fderiv ℝ u x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : ‖v‖ = ε * ‖fderiv ℝ u x v‖ := by
        have : v = ε • fderiv ℝ u x v := by simpa [sub_eq_zero] using hv
        calc ‖v‖ = ‖ε • fderiv ℝ u x v‖ := congrArg _ this
          _ = _ := by rw [norm_smul, Real.norm_of_nonneg hε0.le]
      have h2 : ‖fderiv ℝ u x v‖ ≤ K * ‖v‖ := ((fderiv ℝ u x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hsmall x (ball_subset_closedBall hx)) (norm_nonneg v))
      have h4 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.1 h4
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (ContinuousLinearMap.id ℝ ℂ - ε • fderiv ℝ u x).toLinearMap) rfl).1 hi⟩
  · rcases le_total ‖x‖ a with h | h
    · rw [hself x h]
    · rw [(hnorm x h).1]
      nlinarith [Real.smoothTransition.nonneg ((‖x‖ - a) / (b - a))]
  · rcases le_total ‖x‖ a with h | h
    · exact h
    · rcases hx with hx | hx
      · linarith [le_max_left c 0]
      · rw [(hnorm x h).1] at hx
        nlinarith [le_max_left c 0, Real.smoothTransition.le_one ((‖x‖ - a) / (b - a))]
  · by_contra hge
    rw [not_lt] at hge
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hself 0 (by simpa using ha0.le)] at hge
      simp at hge
      linarith
    set e : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) * x with he
    have hen : ‖e‖ = 1 := by
      rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
    have hxe : x = ((‖x‖ : ℝ) : ℂ) * e := by
      rw [he, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0)]
      simp
    have hxa : a ≤ ‖x‖ := by
      by_contra h
      rw [hself x (le_of_not_ge h)] at hge
      linarith
    obtain ⟨r', hr', hr'e⟩ : ∃ r' ∈ Icc (0 : ℝ) ‖x‖, r' - ε * χ r' = 1 - ε := by
      have hgc : Continuous fun t : ℝ => t - ε * χ t := by
        simp only [hχ]
        exact continuous_id.sub (continuous_const.mul (Real.smoothTransition.continuous.comp
          (by fun_prop)))
      refine intermediate_value_Icc (norm_nonneg x) hgc.continuousOn ⟨?_, ?_⟩
      · simp [hχ0 0 ha0.le]
        linarith
      · rw [← (hnorm x hxa).1]
        exact hge
    have hr'a : a ≤ r' := by
      by_contra h
      rw [hχ0 r' (le_of_not_ge h)] at hr'e
      linarith
    have hr'n : ‖(r' : ℂ) * e‖ = r' := by
      rw [norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg (ha0.le.trans hr'a)]
    have h1 : f ((r' : ℂ) * e) = f ((1 : ℂ) * e) := by
      rw [(hnorm _ (hr'n.symm ▸ hr'a)).2, hr'n, ← mul_assoc, ← Complex.ofReal_mul,
        show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, hone e hen 1 hb1.le]
      congr 2
      have : r' ≠ 0 := by linarith
      field_simp
      linarith
    have h2 := congrArg norm (hinj
      (mem_closedBall_zero_iff.2 (hr'n.trans_le ((hr'.2.trans hx.le).trans one_le_two)))
      (mem_closedBall_zero_iff.2 (by simp [hen])) h1)
    rw [hr'n, one_mul, hen] at h2
    linarith [hr'.2]
  · rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by simp, hself 0 (by simpa using ha0.le)⟩
    set e : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ) * y with he
    have hen : ‖e‖ = 1 := by
      rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
    obtain ⟨t, ht, hte⟩ := hray e hen ‖y‖ ⟨norm_nonneg y, hy⟩
    refine ⟨(t : ℂ) * e, ?_, hte.trans ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, hen, mul_one, norm_real,
        Real.norm_of_nonneg ht.1]
      exact ht.2
    · rw [he, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0)]
      simp

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The framed circle shifted by `ε` along its normal ray. -/
def shiftCircle (C : ℂ × ℂ → M) (ε : ℝ) : ℂ × ℂ → M := fun p => C (p.1, p.2 + ε)

/-- The collar of width `ε` on the normal ray of the framed circle. -/
def rimCollar (C : ℂ × ℂ → M) (ε : ℝ) : Set M :=
  {y | ∃ s : ℝ, ∃ t ∈ Icc (0 : ℝ) ε, C ((s : ℂ), (t : ℂ)) = y}

/-- A shifted circle is a framed circle. -/
theorem IsTube.shiftCircle {Λ : AddSubgroup ℂ} {C : ℂ × ℂ → M} (h : IsTube J Λ C) (ε : ℝ) :
    IsTube J Λ (DiscEmbedding.shiftCircle C ε) where
  contMDiff := h.contMDiff.comp
    ((contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff)
  bijective_mfderiv p := by
    have hd : HasFDerivAt (fun q : ℂ × ℂ => (q.1, q.2 + (ε : ℂ)))
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const _)
    have hc := ((h.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hd.hasMFDerivAt
    rw [show DiscEmbedding.shiftCircle C ε = C ∘ fun q : ℂ × ℂ => (q.1, q.2 + (ε : ℂ)) from rfl,
      hc.mfderiv]
    exact (h.bijective_mfderiv _).comp bijective_id
  mem_interior p := h.mem_interior _
  eq_iff p q := by simpa [DiscEmbedding.shiftCircle] using h.eq_iff (p.1, p.2 + ε) (q.1, q.2 + ε)

namespace PlumbedDiscs

variable {ι : Type*} (D : PlumbedDiscs J M ι) {c ε : ℝ}

/-- The discs reparametrised by a push. -/
def trim (φ : RimPush c ε) (hc : ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c) :
    PlumbedDiscs J M ι where
  toFun i p := D.toFun i (φ.toFun p.1, p.2)
  radius := D.radius
  pairs := D.pairs
  sign := D.sign
  radius_pos := D.radius_pos
  contMDiffOn i := (D.contMDiffOn i).comp
    ((φ.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn fun p hp =>
      ⟨mem_ball_zero_iff.2 ((φ.norm_le _ hp.1).trans_lt (mem_ball_zero_iff.1 hp.1)), hp.2⟩
  bijective_mfderiv i p hp := by
    have hp' : (φ.toFun p.1, p.2) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
      ⟨mem_ball_zero_iff.2 ((φ.norm_le _ hp.1).trans_lt (mem_ball_zero_iff.1 hp.1)), hp.2⟩
    have hd : HasFDerivAt (fun q : ℂ × ℂ => (φ.toFun q.1, q.2))
        ((fderiv ℝ φ.toFun p.1).prodMap (ContinuousLinearMap.id ℝ ℂ)) p :=
      ((φ.contDiff.differentiable (by simp)) p.1).hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    have hc := (((D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp'))
      |>.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hd.hasMFDerivAt
    rw [show (fun q : ℂ × ℂ => D.toFun i (φ.toFun q.1, q.2)) =
      D.toFun i ∘ fun q : ℂ × ℂ => (φ.toFun q.1, q.2) from rfl, hc.mfderiv]
    exact (D.bijective_mfderiv i _ hp').comp
      ((φ.bijective_fderiv _ hp.1).prodMap bijective_id)
  mem_interior i p hp := D.mem_interior i _
    ⟨mem_ball_zero_iff.2 ((φ.norm_le _ hp.1).trans_lt (mem_ball_zero_iff.1 hp.1)), hp.2⟩
  norm_pairs := D.norm_pairs
  separated := D.separated
  plumbed pq h a b ha hb := by
    rw [φ.eq_self (pq.1.2 + a) (Or.inl ((norm_add_le _ _).trans_lt (by linarith [(hc pq h).1]))),
      φ.eq_self (pq.2.2 + _) (Or.inl ((norm_add_le _ _).trans_lt (by
        rw [norm_sheetFlip]; linarith [(hc pq h).2])))]
    exact D.plumbed pq h a b ha hb
  eq_imp i j x hx y hy v w hv hw he := by
    have hmem : ∀ {x : ℂ}, x ∈ closedBall (0 : ℂ) 1 → φ.toFun x ∈ closedBall (0 : ℂ) 1 :=
      fun {x} hx => mem_closedBall_zero_iff.2 ((φ.norm_le x
        (closedBall_subset_ball one_lt_two hx)).trans (mem_closedBall_zero_iff.1 hx))
    have hfix : ∀ {z q : ℂ}, ‖φ.toFun z - q‖ < D.radius → ‖q‖ + D.radius ≤ c →
        φ.toFun z = z := fun {z q} hz hq =>
      φ.eq_self z (Or.inr (by linarith [norm_le_norm_add_norm_sub' (φ.toFun z) q]))
    obtain ⟨rfl, h, rfl⟩ | ⟨pq, h, ⟨h1, h2, hxp, hyp⟩ | ⟨h1, h2, hxp, hyp⟩⟩ :=
      D.eq_imp i j _ (hmem hx) _ (hmem hy) v w hv hw he
    · exact Or.inl ⟨rfl, φ.injOn hx hy h, rfl⟩
    · refine Or.inr ⟨pq, h, Or.inl ⟨h1, h2, ?_, ?_⟩⟩
      · rwa [hfix hxp (hc pq h).1] at hxp
      · rwa [hfix hyp (hc pq h).2] at hyp
    · refine Or.inr ⟨pq, h, Or.inr ⟨h1, h2, ?_, ?_⟩⟩
      · rwa [hfix hxp (hc pq h).2] at hxp
      · rwa [hfix hyp (hc pq h).1] at hyp

/-- A point of a disc in the collar. -/
theorem HasCollar.rimCollar_eq {k : ι} {C : ℂ × ℂ → M} {δ : ℝ}
    (h : ∀ (s ρ : ℝ) (v : ℂ), |ρ| < δ → ‖v‖ < δ →
      D.toFun k ((1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
        C (⟨s, v.re⟩, ⟨ρ, v.im⟩)) {ε : ℝ} (hε : ε < δ) (hε1 : ε ≤ 1) (hε0 : 0 ≤ ε) :
    rimCollar C ε = (fun y => D.toFun k (y, 0)) '' {y : ℂ | 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1} := by
  have key : ∀ (s t : ℝ), t ∈ Icc 0 ε →
      D.toFun k ((1 - t : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
        C ((s : ℂ), (t : ℂ)) := fun s t ht =>
    (h s t 0 (by rw [abs_of_nonneg ht.1]; linarith [ht.2]) (by
      rw [norm_zero]; linarith)).trans (congrArg C (Prod.ext (Complex.ext rfl rfl)
        (Complex.ext rfl rfl)))
  ext y
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    refine ⟨_, ?_, key s t ht⟩
    rw [mem_ofPred_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by linarith [ht.2])]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨z.arg / (2 * Real.pi), 1 - ‖z‖, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← key _ _ ⟨by linarith, by linarith⟩, sub_sub_cancel,
      mul_div_cancel₀ _ (by positivity), norm_mul_exp_arg_mul_I]

variable {D}

/-- The reparametrised discs leave the shifted circle. -/
theorem HasCollar.trim {φ : RimPush c ε}
    {hc : ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c} {k : ι}
    {C : ℂ × ℂ → M} {δ : ℝ} (hε : ε < δ) (hε0 : 0 ≤ ε)
    (h : ∀ (s ρ : ℝ) (v : ℂ), |ρ| < δ → ‖v‖ < δ →
      D.toFun k ((1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
        C (⟨s, v.re⟩, ⟨ρ, v.im⟩)) :
    (D.trim φ hc).HasCollar k (shiftCircle C ε) := by
  obtain ⟨δ', hδ', hφ⟩ := φ.exists_eq_near
  refine ⟨min (δ - ε) δ', lt_min (sub_pos.2 hε) hδ', fun s ρ v hρ hv => ?_⟩
  have hρ' := hρ.trans_le (min_le_left _ _)
  show D.toFun k (φ.toFun _, v) = C (_, _ + _)
  rw [hφ ρ _ (hρ.trans_le (min_le_right _ _)) (norm_exp_ofReal_mul_I _),
    sub_sub, h s (ρ + ε) v (by linarith [abs_add_le ρ ε, abs_of_nonneg hε0])
      ((hv.trans_le (min_le_left _ _)).trans_le (by linarith))]
  exact congrArg C (Prod.ext rfl (Complex.ext (by simp) (by simp)))

/-- A point of the outer annulus is on no other point of the discs. -/
theorem eq_of_mem_annulus (hc : ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c)
    {i k : ι} {x y v : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1) (hy : y ∈ closedBall (0 : ℂ) 1)
    (hyc : c ≤ ‖y‖) (hv : ‖v‖ < D.radius) (he : D.toFun i (x, v) = D.toFun k (y, 0)) :
    i = k ∧ x = y ∧ v = 0 := by
  obtain h | ⟨pq, h, ⟨-, -, -, hyp⟩ | ⟨-, -, -, hyp⟩⟩ :=
    D.eq_imp i k x hx y hy v 0 hv (by simpa using D.radius_pos) he
  · exact h
  · linarith [norm_le_norm_add_norm_sub' y pq.2.2, (hc pq h).2]
  · linarith [norm_le_norm_add_norm_sub' y pq.1.2, (hc pq h).1]

/-- A reparametrised point lies in the set with the collars just when it is on the circle, as
soon as the point it comes from lies in the set only if on the circle. -/
theorem trim_mem_iff {φ : RimPush c ε}
    {hc : ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c} {X : Set M}
    (hε0 : 0 < ε) (hεc : ε < 1 - c) (hε1 : ε ≤ 1) {C : ι → ℂ × ℂ → M}
    (hcol : ∀ k, rimCollar (C k) ε =
      (fun y => D.toFun k (y, 0)) '' {y : ℂ | 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1})
    {i : ι} {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1)
    (hX : D.toFun i (φ.toFun x, 0) ∈ X → ‖φ.toFun x‖ = 1) :
    (D.trim φ hc).toFun i (x, 0) ∈ X ∪ ⋃ k, rimCollar (C k) ε ↔ ‖x‖ = 1 := by
  show D.toFun i (φ.toFun x, 0) ∈ _ ↔ _
  have hle := φ.norm_le_sub hε1 hx
  have hmem : φ.toFun x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
  refine ⟨fun h => ?_, fun h => Or.inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
  · rcases h with h | h
    · linarith [hX h]
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rw [hcol k] at hk
      obtain ⟨y, hy, he⟩ := hk
      obtain ⟨-, hxy, -⟩ := eq_of_mem_annulus hc hmem (mem_closedBall_zero_iff.2 hy.2)
        (by linarith [hy.1]) (by simpa using D.radius_pos) he.symm
      by_contra hne
      have := φ.norm_lt x ((mem_closedBall_zero_iff.1 hx).lt_of_ne hne)
      rw [hxy] at this
      linarith [hy.1]
  · rw [hcol i]
    refine ⟨φ.toFun x, ?_, rfl⟩
    have he : ‖φ.toFun x‖ = 1 - ε := by
      rw [φ.apply_of_norm_eq_one h, norm_mul, h, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith)]
    exact ⟨he.ge, by linarith⟩

/-- The reparametrised discs are attached to the set with the collars. -/
theorem AttachedTo.trim {φ : RimPush c ε}
    {hc : ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c} {X : Set M}
    (hX : D.AttachedTo X) (hε0 : 0 < ε) (hεc : ε < 1 - c) (hε1 : ε ≤ 1) {C : ι → ℂ × ℂ → M}
    (hcol : ∀ k, rimCollar (C k) ε =
      (fun y => D.toFun k (y, 0)) '' {y : ℂ | 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1}) :
    (D.trim φ hc).AttachedTo (X ∪ ⋃ k, rimCollar (C k) ε) := fun i x hx =>
  trim_mem_iff hε0 hεc hε1 hcol hx (hX i _ (mem_closedBall_zero_iff.2
    ((φ.norm_le_sub hε1 hx).trans (by linarith)))).1

end PlumbedDiscs

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {c ε : ℝ}

/-- The tubed discs reparametrised by a push, with the same tori. -/
def trim (φ : RimPush c ε) (hc : ∀ pq ∈ T.pairs, ‖pq.1.2‖ + T.radius ≤ c ∧ ‖pq.2.2‖ + T.radius ≤ c) :
    TubedDiscs J M ι where
  toPlumbedDiscs := T.toPlumbedDiscs.trim φ hc
  torus := T.torus
  height := T.height
  tubeRadius := T.tubeRadius
  height_pos := T.height_pos
  tubeRadius_pos := T.tubeRadius_pos
  isTube_torus := T.isTube_torus
  torus_eq pq h a b ha hb := by
    show _ = T.toFun _ (φ.toFun _, _)
    rw [φ.eq_self _ (Or.inl ((norm_add_le _ _).trans_lt (by
      linarith [(hc pq h).1, T.tubeRadius_lt_radius])))]
    exact T.torus_eq pq h a b ha hb
  torus_mem pq h z hz := T.torus_mem pq h z (by
    obtain ⟨i, x, hx, he⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, φ.toFun x, mem_closedBall_zero_iff.2
      ((φ.norm_le x (closedBall_subset_ball one_lt_two hx)).trans (mem_closedBall_zero_iff.1 hx)),
      he⟩)
  torus_mem_tube pq h pq' h' z a t ht ha he := T.torus_mem_tube pq h pq' h' z a t ht ha (by
    rw [show T.toFun pq'.1.1 (pq'.1.2 + a, (t : ℂ)) = _ from rfl]
    refine he.trans ?_
    show T.toFun _ (φ.toFun _, _) = _
    rw [φ.eq_self _ (Or.inl ((norm_add_le _ _).trans_lt (by
      linarith [(hc pq' h').1, T.tubeRadius_lt_radius])))])
  torus_disjoint := T.torus_disjoint

variable {T}

/-- The tubes of the reparametrised discs are the tubes. -/
theorem tube_trim (φ : RimPush c ε)
    (hc : ∀ pq ∈ T.pairs, ‖pq.1.2‖ + T.radius ≤ c ∧ ‖pq.2.2‖ + T.radius ≤ c)
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) : (T.trim φ hc).tube pq = T.tube pq := by
  refine image_congr fun p hp => ?_
  show T.toFun _ (φ.toFun _, _) = _
  rw [φ.eq_self _ (Or.inl ((norm_add_le _ _).trans_lt (by
    linarith [(hc pq h).1, T.tubeRadius_lt_radius, mem_sphere_zero_iff_norm.1 hp.1,
      show (T.trim φ hc).tubeRadius = T.tubeRadius from rfl])))]

/-- The push takes kept points to kept points. -/
theorem toFun_mem_kept (φ : RimPush c ε)
    (hc : ∀ pq ∈ T.pairs, ‖pq.1.2‖ + T.radius ≤ c ∧ ‖pq.2.2‖ + T.radius ≤ c) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) {i : ι} {x : ℂ} (hx : x ∈ (T.trim φ hc).kept i) : φ.toFun x ∈ T.kept i := by
  refine ⟨by linarith [φ.norm_le_sub hε1 (mem_closedBall_zero_iff.2 hx.1)], fun pq h hi => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  rw [φ.eq_self x (Or.inr (by linarith [norm_le_norm_add_norm_sub' (φ.toFun x) pq.1.2, (hc pq h).1,
    T.tubeRadius_lt_radius]))] at hlt
  exact absurd hlt (not_lt.2 (hx.2 pq h hi))

/-- The reparametrised stages are attached to the set with the collars. -/
theorem StagesAttachedTo.trim {φ : RimPush c ε}
    {hc : ∀ pq ∈ T.pairs, ‖pq.1.2‖ + T.radius ≤ c ∧ ‖pq.2.2‖ + T.radius ≤ c} {X : Set M}
    (hX : T.StagesAttachedTo X) (hε0 : 0 < ε) (hεc : ε < 1 - c) (hε1 : ε ≤ 1)
    {C : ι → ℂ × ℂ → M} (hcol : ∀ k, rimCollar (C k) ε =
      (fun y => T.toFun k (y, 0)) '' {y : ℂ | 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1}) :
    (T.trim φ hc).StagesAttachedTo (X ∪ ⋃ k, rimCollar (C k) ε) := fun i x hx =>
  PlumbedDiscs.trim_mem_iff (φ := φ) (hc := hc) hε0 hεc hε1 hcol (mem_closedBall_zero_iff.2 hx.1)
    (hX i _ (toFun_mem_kept φ hc hε0.le hε1 hx)).1

/-- The stages are the reparametrised stages and the annuli. -/
theorem iUnion_stage_eq (φ : RimPush c ε)
    (hc : ∀ pq ∈ T.pairs, ‖pq.1.2‖ + T.radius ≤ c ∧ ‖pq.2.2‖ + T.radius ≤ c) (hε1 : ε ≤ 1)
    (hεc : ε < 1 - c) (hε0 : 0 ≤ ε) :
    (⋃ k, T.stage k) = (⋃ k, (T.trim φ hc).stage k) ∪
      ⋃ k, (fun y => T.toFun k (y, 0)) '' {y : ℂ | 1 - ε ≤ ‖y‖ ∧ ‖y‖ ≤ 1} := by
  have hann : ∀ {k : ι} {y : ℂ}, 1 - ε ≤ ‖y‖ → ‖y‖ ≤ 1 → y ∈ T.kept k := fun {k y} h1 h2 =>
    ⟨h2, fun pq h _ => by
      linarith [norm_le_norm_add_norm_sub' y pq.1.2, (hc pq h).1, T.tubeRadius_lt_radius]⟩
  ext y
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨k, ⟨z, hz, rfl⟩ | h⟩
    · by_cases hzn : 1 - ε ≤ ‖z‖
      · exact Or.inr ⟨k, z, ⟨hzn, hz.1⟩, rfl⟩
      · obtain ⟨x, hx, hxz⟩ := φ.surjOn z (le_of_not_ge hzn)
        refine Or.inl ⟨k, Or.inl ⟨x, ⟨mem_closedBall_zero_iff.1 hx, fun pq h hi => ?_⟩, ?_⟩⟩
        · by_contra hlt
          rw [not_le] at hlt
          have hxx : φ.toFun x = x := φ.eq_self x (Or.inl (by
            linarith [norm_le_norm_add_norm_sub' x pq.1.2, (hc pq h).1, T.tubeRadius_lt_radius,
              show (T.trim φ hc).tubeRadius = T.tubeRadius from rfl]))
          exact absurd hlt (not_lt.2 ((hxx ▸ hxz : x = z) ▸ hz.2 pq h hi))
        · show T.toFun k (φ.toFun x, 0) = _
          rw [hxz]
    · obtain ⟨pq, hpq, hi, h⟩ := by simpa only [mem_iUnion] using h
      refine Or.inl ⟨k, Or.inr (mem_iUnion₂.2 ⟨pq, hpq, mem_iUnion.2 ⟨hi, ?_⟩⟩)⟩
      exact h.imp_left fun h => (tube_trim φ hc hpq).symm ▸ h
  · rintro (⟨k, ⟨x, hx, rfl⟩ | h⟩ | ⟨k, z, hz, rfl⟩)
    · exact ⟨k, Or.inl ⟨φ.toFun x, toFun_mem_kept φ hc hε0 hε1 hx, rfl⟩⟩
    · obtain ⟨pq, hpq, hi, h⟩ := by simpa only [mem_iUnion] using h
      refine ⟨k, Or.inr (mem_iUnion₂.2 ⟨pq, hpq, mem_iUnion.2 ⟨hi, ?_⟩⟩)⟩
      exact h.imp_left fun h => tube_trim φ hc hpq ▸ h
    · exact ⟨k, Or.inl ⟨z, hann hz.1 hz.2, rfl⟩⟩

end TubedDiscs

universe u

/-- The open caps of a storey over `X` miss `X`. -/
theorem IsStorey.toFun_cap_notMem {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {S : Set M} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (h : IsStorey J X C n P S) :
    ∀ d ∈ P, ∀ i, ∀ x ∈ ball (0 : ℂ) 1, d.2.toFun i (x, 0) ∉ X := by
  induction h with
  | caps D hX _ _ =>
    intro d hd i x hx hmem
    rw [mem_singleton_iff] at hd
    subst hd
    exact (mem_ball_zero_iff.1 hx).ne ((hX i x (ball_subset_closedBall hx)).1 hmem)
  | stage T _ _ _ _ _ _ ihA ihB =>
    rintro d (hd | hd) i x hx hmem
    · exact ihA d hd i x hx (Or.inl hmem)
    · exact ihB d hd i x hx (Or.inl (Or.inl hmem))

/-- **Trimmed storeys.** For small `ε` a storey less the collars of its rims is a storey on the
shifted circles, in the union with the collars. In positive height the caps are the old ones and
the body loses just the collars. -/
theorem IsStorey.exists_trim {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ} {S : Set M}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (h : IsStorey J X C n P S) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∃ P' S',
      IsStorey J (X ∪ ⋃ k, rimCollar (C k) ε) (fun k => shiftCircle (C k) ε) n P' S' ∧
        S = S' ∪ (⋃ k, rimCollar (C k) ε) ∧
        (0 < n → P' = P ∧ storeyBody P S = storeyBody P S' ∪ ⋃ k, rimCollar (C k) ε) := by
  classical
  have setup : ∀ {ι : Type u} [Finite ι] (D : PlumbedDiscs J M ι) {C : ι → ℂ × ℂ → M},
      (∀ k, D.HasCollar k (C k)) → ∃ c < (1 : ℝ),
        (∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c) ∧
        ∃ ε₀ > 0, ε₀ < 1 - c ∧ ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, Nonempty (RimPush c ε) ∧
          ∀ k, ∃ δ, ε < δ ∧ ∀ (s ρ : ℝ) (v : ℂ), |ρ| < δ → ‖v‖ < δ →
            D.toFun k ((1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
              C k (⟨s, v.re⟩, ⟨ρ, v.im⟩) := by
    intro ι _ D C hC
    obtain ⟨c, hc1, hc⟩ : ∃ c < (1 : ℝ),
        ∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ c ∧ ‖pq.2.2‖ + D.radius ≤ c := by
      have hne : (insert 0 (D.pairs.image fun pq =>
          max (‖pq.1.2‖ + D.radius) (‖pq.2.2‖ + D.radius))).Nonempty := Finset.insert_nonempty _ _
      refine ⟨Finset.max' _ hne, (Finset.max'_lt_iff _ _).2 ?_, fun pq h => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact one_pos
        · obtain ⟨pq, h, rfl⟩ := Finset.mem_image.1 hx
          exact max_lt (D.norm_pairs pq h).1 (D.norm_pairs pq h).2
      · have := Finset.le_max' _ _ (Finset.mem_insert_of_mem (b := (0 : ℝ))
          (Finset.mem_image_of_mem (fun pq => max (‖pq.1.2‖ + D.radius) (‖pq.2.2‖ + D.radius)) h))
        exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
    choose δ hδ hcol using hC
    obtain ⟨ε₁, hε₁, hε₁c, hpush⟩ := exists_rimPush hc1
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ k, ε < δ k) ∧ ε < 1 :=
      (eventually_all.2 fun k => Iio_mem_nhds (hδ k)).and (Iio_mem_nhds one_pos)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨c, hc1, hc, min (min ε₁ r) 1, lt_min (lt_min hε₁ hr) one_pos,
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hε₁c, min_le_right _ _,
      fun ε hε => ?_⟩
    simp only [mem_Ioo, lt_min_iff] at hε
    refine ⟨hpush ε ⟨hε.1, hε.2.1.1⟩, fun k => ⟨δ k, ?_, hcol k⟩⟩
    exact (hball (by simpa [abs_of_pos hε.1] using hε.2.1.2)).1 k
  cases h with
  | caps D hX hC hD =>
    obtain ⟨c, -, hc, ε₀, hε₀, hε₀c, hε₀1, hε⟩ := setup D hC
    refine ⟨ε₀, hε₀, fun ε he => ?_⟩
    obtain ⟨⟨φ⟩, hk⟩ := hε ε he
    choose δ hδ hcol using hk
    have hcolEq := fun k => PlumbedDiscs.HasCollar.rimCollar_eq D (hcol k) (hδ k)
      (he.2.le.trans hε₀1) he.1.le
    refine ⟨_, _, .caps (D.trim φ hc)
      (hX.trim he.1 (he.2.trans hε₀c) (he.2.le.trans hε₀1) hcolEq)
      (fun k => PlumbedDiscs.HasCollar.trim (hδ k) he.1.le (hcol k)) hD, ?_, by simp⟩
    ext y
    simp only [PlumbedDiscs.support, PlumbedDiscs.disc, hcolEq, mem_union, mem_iUnion, mem_image]
    constructor
    · rintro ⟨k, z, hz, rfl⟩
      by_cases hzn : 1 - ε ≤ ‖z‖
      · exact Or.inr ⟨k, z, ⟨hzn, mem_closedBall_zero_iff.1 hz⟩, rfl⟩
      · obtain ⟨x, hx, hxz⟩ := φ.surjOn z (le_of_not_ge hzn)
        exact Or.inl ⟨k, x, hx, hxz ▸ rfl⟩
    · rintro (⟨k, x, hx, rfl⟩ | ⟨k, z, hz, rfl⟩)
      · exact ⟨k, φ.toFun x, mem_closedBall_zero_iff.2
          ((φ.norm_le x (closedBall_subset_ball one_lt_two hx)).trans
            (mem_closedBall_zero_iff.1 hx)), rfl⟩
      · exact ⟨k, z, mem_closedBall_zero_iff.2 hz.2, rfl⟩
  | @stage _ _ _ _ n A B PA PB T hX hC hoff hself hA hB =>
    obtain ⟨c, -, hc, ε₀, hε₀, hε₀c, hε₀1, hε⟩ := setup T.toPlumbedDiscs hC
    refine ⟨ε₀, hε₀, fun ε he => ?_⟩
    obtain ⟨⟨φ⟩, hk⟩ := hε ε he
    choose δ hδ hcol using hk
    have hε1 := he.2.le.trans hε₀1
    have hεc := he.2.trans hε₀c
    have hcolEq := fun k => PlumbedDiscs.HasCollar.rimCollar_eq T.toPlumbedDiscs (hcol k) (hδ k)
      hε1 he.1.le
    have hst := TubedDiscs.iUnion_stage_eq φ hc hε1 hεc he.1.le
    simp only [← hcolEq] at hst
    have hX' : X ∪ (⋃ k, T.stage k) =
        (X ∪ ⋃ k, rimCollar (C k) ε) ∪ ⋃ k, (T.trim φ hc).stage k := by
      rw [hst, union_assoc, union_comm (⋃ k, (T.trim φ hc).stage k)]
    refine ⟨_, _, .stage (T.trim φ hc)
      (hX.trim (hc := hc) he.1 hεc hε1 hcolEq)
      (fun k => PlumbedDiscs.HasCollar.trim (hc := hc) (hδ k) he.1.le (hcol k)) (fun pq h => ?_)
      hself (hX' ▸ hA) (hX' ▸ hB), ?_, fun _ => ⟨rfl, ?_⟩⟩
    · rw [TubedDiscs.tube_trim φ hc h]
      refine disjoint_left.2 fun y hy hy' => ?_
      rcases hy' with hy' | hy'
      · exact disjoint_left.1 (hoff pq h) hy hy'
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
      rw [hcolEq k] at hk
      obtain ⟨z, ⟨hz1, hz2⟩, hze⟩ := hk
      rcases hy with ⟨⟨a, t⟩, ⟨ha, ht⟩, hae⟩ | ⟨w, hw, hwe⟩
      · have han := (mem_sphere_zero_iff_norm.1 ha).trans_lt T.tubeRadius_lt_radius
        obtain ⟨-, hza, -⟩ := PlumbedDiscs.eq_of_mem_annulus hc
          (PlumbedDiscs.add_mem_closedBall_fst h han) (mem_closedBall_zero_iff.2 hz2) (by linarith)
          (T.norm_ofReal_lt_radius ht) (hae.trans hze.symm)
        have := congrArg norm hza
        linarith [norm_add_le pq.1.2 a, (hc pq h).1]
      · have hl := T.torus_mem pq h w (mem_iUnion.2 ⟨k, z, mem_closedBall_zero_iff.2 hz2,
          hze.trans hwe.symm⟩)
        have := hw w hl
        rw [sub_self, norm_zero] at this
        linarith [show (T.trim φ hc).tubeRadius = T.tubeRadius from rfl, T.tubeRadius_pos.1]
    · rw [hst]
      ac_rfl
    · have hoff' : ∀ y ∈ ⋃ k, rimCollar (C k) ε, y ∉
          ⋃ d ∈ PA ∪ PB, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 := by
        intro y hy hcap
        have hyX : y ∈ X ∪ ⋃ k, T.stage k := Or.inr (hst ▸ Or.inr hy)
        simp only [mem_iUnion, mem_image] at hcap
        obtain ⟨d, hd | hd, i, x, hx, rfl⟩ := hcap
        · exact hA.toFun_cap_notMem d hd i x hx hyX
        · exact hB.toFun_cap_notMem d hd i x hx (Or.inl hyX)
      simp only [storeyBody]
      conv_rhs => arg 2; rw [← (disjoint_left.2 hoff').sdiff_eq_left]
      rw [← union_sdiff_distrib, hst]
      ac_rfl

end DiscEmbedding
