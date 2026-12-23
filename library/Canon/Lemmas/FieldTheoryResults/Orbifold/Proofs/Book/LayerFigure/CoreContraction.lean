/-
The contraction of the core of a band of heights and slides of its sides.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Isotopy
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReferenceDisc
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelMove

/-!
# The contraction of the core

The profile of the outer circle of the rounded handlebody, read through the disc map, does not
increase along the rays from the middle of the slots.  So scaling about the middle by a factor that
is small where this profile exceeds the square of a level by `η`, and one where the excess is at
most `η / 2` or the height is outside a band, is a motion of space with compact support.  Read in
any chart of the inside of the quadrilateral it is a motion of the cube that keeps heights.  A
second motion of the cube shifts an interval of places across by a constant.

## Main definitions

* `FieldTheoryResults.Orbifold.rimProfile`: the profile of the outer circle on the quadrilateral.

## Main results

* `FieldTheoryResults.Orbifold.fderiv_rimProfile_ray_nonpos`: it does not increase along the rays.
* `FieldTheoryResults.Orbifold.exists_conjMotion`: a motion read in a chart.
* `FieldTheoryResults.Orbifold.exists_coreContraction`: the contraction.
* `FieldTheoryResults.Orbifold.exists_sideSlide`: the slide.
-/

open Set Filter Topology Function RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Cell
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (contDiff_straightPoint)
open Canon.HandlebodyProfile (bump edge)
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ}

/-! ### The profile of the outer circle -/

/-- **The profile of the outer circle**, at the image of a straight point in the disc. -/
def rimProfile (g N : ℕ) (z : ℂ) : ℝ :=
  edge - bump (1 - 2 * (discRadius g ^ 2 - ‖discMap g N z‖ ^ 2))

/-- The profile of the outer circle is smooth. -/
theorem contDiff_rimProfile (g N : ℕ) : ContDiff ℝ ∞ (rimProfile g N) :=
  contDiff_const.sub (Canon.HandlebodyProfile.contDiff_bump.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_const.sub ((contDiff_discMap g N).1.norm_sq ℝ)))))

/-- A point of the quadrilateral where the profile of the outer circle is positive is inside. -/
theorem inside_of_rimProfile_pos {z : ℂ} (hz : z ∈ referenceQuad g) (h : 0 < rimProfile g N z) :
    |quadAcross g z| + |quadUp g z| < 1 := by
  refine (norm_discMap (N := N) hz).2.1 ?_
  by_contra hge
  push Not at hge
  have h2 : discRadius g ^ 2 ≤ ‖discMap g N z‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith [discMiddle_lt g]) hge 2
  have := Canon.HandlebodyProfile.monotone_bump
    (show (1 : ℝ) ≤ 1 - 2 * (discRadius g ^ 2 - ‖discMap g N z‖ ^ 2) by linarith)
  change edge ≤ _ at this
  unfold rimProfile at h
  linarith

/-- **Along the rays from the middle of the slots the profile of the outer circle does not
increase.** -/
theorem fderiv_rimProfile_ray_nonpos {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1) :
    fderiv ℝ (rimProfile g N) z (z - regionMiddle g) ≤ 0 := by
  set w := z - (regionMiddle g : ℂ) with hw
  set p := discMiddle g
  set s := discScale g N z
  have hsd := (contDiff_discMap g N).2.differentiable (by simp) z
  have hW : HasFDerivAt (discMap g N) (s • ContinuousLinearMap.id ℝ ℂ +
      (fderiv ℝ (discScale g N) z).smulRight w) z :=
    ((hsd.hasFDerivAt.smul ((hasFDerivAt_id z).sub_const (regionMiddle g : ℂ))).const_add
      (p : ℂ))
  have hb := ((Canon.HandlebodyProfile.contDiff_bump.differentiable (by simp))
    (1 - 2 * (discRadius g ^ 2 - ‖discMap g N z‖ ^ 2))).hasDerivAt
  have hR : HasFDerivAt (rimProfile g N) _ z :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := bump) (f := fun x => 1 - 2 * (discRadius g ^ 2 -
        ‖discMap g N x‖ ^ 2)) z hb
      (((hW.norm_sq.const_sub (discRadius g ^ 2)).const_mul 2).const_sub 1)).const_sub edge
  rw [hR.fderiv]
  set k := s + fderiv ℝ (discScale g N) z w with hk
  have hk0 : 0 < k := discScale_add_deriv_pos (N := N) hz
  set v := 1 - 2 * (discRadius g ^ 2 - ‖discMap g N z‖ ^ 2) with hv
  have he : innerSL ℝ (discMap g N z) ((s • ContinuousLinearMap.id ℝ ℂ +
      (fderiv ℝ (discScale g N) z).smulRight w) w) =
      k * (p * w.re + s * (w.re ^ 2 + w.im ^ 2)) := by
    simp [discMap, hk, ← hw, Complex.inner, p, s]
    ring
  suffices h : 0 ≤ deriv bump v * (k * (p * w.re + s * (w.re ^ 2 + w.im ^ 2))) by
    simp only [neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.comp_apply, neg_le, neg_zero, mul_neg, neg_neg, he]
    nlinarith
  rcases le_or_gt v 0 with hv0 | hv0
  · have hmin : IsLocalMin bump v := Eventually.of_forall fun x => by
      rw [Canon.HandlebodyProfile.bump_of_nonpos hv0]
      exact Canon.HandlebodyProfile.bump_nonneg x
    rw [hmin.deriv_eq_zero, zero_mul]
  · refine mul_nonneg Canon.HandlebodyProfile.monotone_bump.deriv_nonneg (mul_nonneg hk0.le ?_)
    have hs : 0 < s := discScale_pos (N := N) (show z ∈ referenceQuad g from hz.le)
    have hg : (0 : ℝ) ≤ g := g.cast_nonneg
    have hn : ‖discMap g N z‖ ^ 2 = (p + s * w.re) ^ 2 + (s * w.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [discMap, ← hw, p, s]
      ring
    have hp : p ^ 2 ≤ discRadius g ^ 2 - 1 / 2 := by
      simp only [p, discMiddle, discRadius]
      nlinarith
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos hs hs, sq_nonneg w.re, sq_nonneg w.im]

/-! ### Motions read in charts -/

/-- **A motion read in a chart.**  An orientation preserving chart of an open set of space carries
a family of diffeomorphisms supported in a compact part of the set to one supported in its
image. -/
theorem exists_conjMotion {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : ContDiffOn ℝ ∞ φ O) (hφi : InjOn φ O)
    (hφd : ∀ x ∈ O, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
      (fderiv ℝ φ x (0, 0, 1)))
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (hK : IsCompact K) (hKO : K ⊆ O)
    (h0 : ∀ x, H 0 x = x) (hid : ∀ t, ∀ x ∉ K, H t x = x) (hinj : ∀ t, Injective (H t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (H t) x (1, 0, 0)) (fderiv ℝ (H t) x (0, 1, 0))
      (fderiv ℝ (H t) x (0, 0, 1))) :
    ∃ G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧
      IsCompact (φ '' K) ∧ (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ φ '' K, G t x = x) ∧
      (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      ∀ t, ∀ x ∈ O, G t (φ x) = φ (H t x) := by
  classical
  have hbij : ∀ x ∈ O, Bijective (fderiv ℝ φ x) := fun x hx =>
    ⟨injective_of_det3_pos _ (hφd x hx), LinearMap.surjective_of_injective
      (f := (fderiv ℝ φ x).toLinearMap) (injective_of_det3_pos _ (hφd x hx))⟩
  obtain ⟨hR, hψ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hO hφ hφi hbij
  set ψ := invFunOn φ O
  have hψφ : ∀ x ∈ O, ψ (φ x) = x := fun x hx => hφi.leftInvOn_invFunOn hx
  have hmaps : ∀ t x, x ∈ O → H t x ∈ O := fun t x hx => by
    by_contra h
    exact h ((hinj t (hid t _ fun h' => h (hKO h'))).symm ▸ hx)
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t y => if y ∈ φ '' O then φ (H t (ψ y)) else y
  have hGφ : ∀ t, ∀ x ∈ O, G t (φ x) = φ (H t x) := fun t x hx => by
    simp only [G, if_pos (mem_image_of_mem φ hx), hψφ x hx]
  have hφK : IsCompact (φ '' K) := hK.image_of_continuousOn (hφ.continuousOn.mono hKO)
  have hout : ∀ t, ∀ y ∉ φ '' K, G t y = y := fun t y hy => by
    by_cases h : y ∈ φ '' O
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hGφ t x hx, hid t x fun h' => hy (mem_image_of_mem φ h')]
    · simp only [G, if_neg h]
  have hsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2 :=
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z.2 ∈ φ '' O
      · have hψz : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => ψ z.2) z :=
          ContDiffAt.comp (g := ψ) z (hψ.contDiffAt (hR.mem_nhds hz)) contDiffAt_snd
        have hHz : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 (ψ z.2)) z :=
          hH.contDiffAt.comp z (contDiffAt_fst.prodMk hψz)
        refine (ContDiffAt.comp (g := φ) z
          (hφ.contDiffAt (hO.mem_nhds (hmaps z.1 _ (invFunOn_mem hz)))) hHz).congr_of_eventuallyEq
            ?_
        filter_upwards [(hR.preimage continuous_snd).mem_nhds hz] with w hw
        simp only [G, Function.comp_apply, if_pos (show w.2 ∈ φ '' O from hw)]
      · refine contDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [(hφK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
          fun h => hz (image_mono hKO h)] with w hw
        exact hout w.1 w.2 hw
  refine ⟨G, hsm, hφK, fun y => ?_, hout, fun t y y' e => ?_, fun t y => ?_, hGφ⟩
  · by_cases h : y ∈ φ '' O
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hGφ 0 x hx, h0]
    · simp only [G, if_neg h]
  · by_cases hy : y ∈ φ '' O <;> by_cases hy' : y' ∈ φ '' O
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨x', hx', rfl⟩ := hy'
      rw [hGφ t x hx, hGφ t x' hx'] at e
      rw [hinj t (hφi (hmaps t x hx) (hmaps t x' hx') e)]
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hGφ t x hx, hout t y' fun h => hy' (image_mono hKO h)] at e
      exact absurd ⟨_, hmaps t x hx, e⟩ hy'
    · obtain ⟨x', hx', rfl⟩ := hy'
      rw [hGφ t x' hx', hout t y fun h => hy (image_mono hKO h)] at e
      exact absurd ⟨_, hmaps t x' hx', e.symm⟩ hy
    · rwa [hout t y fun h => hy (image_mono hKO h),
        hout t y' fun h => hy' (image_mono hKO h)] at e
  · by_cases hy : y ∈ φ '' O
    · obtain ⟨x, hx, rfl⟩ := hy
      have hGd : DifferentiableAt ℝ (G t) (φ x) :=
        (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
      have hd : ∀ y ∈ O, HasFDerivAt φ (fderiv ℝ φ y) y := fun y hy =>
        ((hφ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      have hHd : HasFDerivAt (H t) (fderiv ℝ (H t) x) x :=
        ((hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt
      have key : ∀ v, fderiv ℝ (G t) (φ x) (fderiv ℝ φ x v) =
          fderiv ℝ φ (H t x) (fderiv ℝ (H t) x v) := fun v => DFunLike.congr_fun
        ((hGd.hasFDerivAt.comp x (hd x hx)).unique (((hd _ (hmaps t x hx)).comp x
          hHd).congr_of_eventuallyEq (by
            filter_upwards [hO.mem_nhds hx] with w hw using hGφ t w hw))) v
      have h := det3_map (fderiv ℝ (G t) (φ x)) (fderiv ℝ φ x (1, 0, 0))
        (fderiv ℝ φ x (0, 1, 0)) (fderiv ℝ φ x (0, 0, 1))
      rw [key, key, key, det3_map _ (fderiv ℝ (H t) x (1, 0, 0))] at h
      exact pos_of_mul_pos_left (lt_of_lt_of_eq (mul_pos (hφd _ (hmaps t x hx)) (hdet t x)) h)
        (hφd x hx).le
    · have hid' : G t =ᶠ[𝓝 y] id := by
        filter_upwards [hφK.isClosed.isOpen_compl.mem_nhds fun h => hy (image_mono hKO h)]
          with w hw
        exact hout t w hw
      rw [hid'.fderiv_eq, fderiv_id]
      norm_num [det3]

/-! ### The contraction -/

/-- **Scaling about a vertical line** by a factor that, on every horizontal ray from the line,
times the distance grows, is a motion of space that keeps heights. -/
theorem exists_radialMotion (m : ℝ) {μ : ℝ × ℝ × ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    {K : Set (ℝ × ℝ × ℝ)} (hout : ∀ p ∉ K, μ p = 1) (hpos : ∀ p, 0 < μ p)
    (hray : ∀ p : ℝ × ℝ × ℝ, 0 < μ p + fderiv ℝ μ p (p.1 - m, p.2.1, 0)) :
    ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ t, ∀ x ∉ K, H t x = x) ∧ (∀ t, Injective (H t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (H t) x (1, 0, 0)) (fderiv ℝ (H t) x (0, 1, 0))
        (fderiv ℝ (H t) x (0, 0, 1))) ∧
      (∀ t x, (H t x).2.2 = x.2.2) ∧
      ∀ x, H 1 x = (m + μ x * (x.1 - m), μ x * x.2.1, x.2.2) := by
  set f : ℝ → ℝ × ℝ × ℝ → ℝ := fun t p => 1 + Real.smoothTransition t * (μ p - 1)
  set H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t p =>
    (m + f t p * (p.1 - m), f t p * p.2.1, p.2.2)
  have hs : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hf : ∀ t, ContDiff ℝ ∞ (f t) := fun t =>
    contDiff_const.add (contDiff_const.mul (hμ.sub contDiff_const))
  have hfd : ∀ t p v, fderiv ℝ (f t) p v = Real.smoothTransition t * fderiv ℝ μ p v :=
      fun t p v => by
    rw [((((hμ.differentiable (by simp) p).hasFDerivAt.sub_const 1).const_mul
      (Real.smoothTransition t)).const_add 1 : HasFDerivAt (f t) _ p).fderiv]
    rfl
  have hfpos : ∀ t p, 0 < f t p := fun t p => by
    rcases (hs t).2.eq_or_lt with h | h
    · simp only [f, h]; linarith [hpos p]
    · nlinarith [mul_nonneg (hs t).1 (hpos p).le]
  have hfray : ∀ t (p : ℝ × ℝ × ℝ), 0 < f t p + fderiv ℝ (f t) p (p.1 - m, p.2.1, 0) :=
    fun t p => by
    rw [hfd]
    rcases (hs t).2.eq_or_lt with h | h
    · simp only [f, h]; linarith [hray p]
    · nlinarith [mul_nonneg (hs t).1 (hray p).le]
  have hsm : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2 := by
    have hf' : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => f z.1 z.2 :=
      contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hμ.comp contDiff_snd).sub contDiff_const))
    exact (contDiff_const.add (hf'.mul (contDiff_snd.fst.sub contDiff_const))).prodMk
      ((hf'.mul contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd)
  refine ⟨H, hsm, fun x => by simp [H, f, Real.smoothTransition.zero], fun t x hx => ?_,
    fun t p q e => ?_, fun t p => ?_, fun t x => rfl, fun x => by
      simp [H, f, Real.smoothTransition.one]⟩
  · simp [H, f, hout x hx]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    obtain ⟨x, y, z⟩ := p
    obtain ⟨x', y', z'⟩ := q
    obtain rfl : z = z' := e₃
    simp only [add_right_inj] at e₁
    have hq := hfpos t (x', y', z)
    set c := f t (x, y, z) / f t (x', y', z)
    have hx : x' - m = c * (x - m) := by
      rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
      linarith
    have hy : y' = c * y := by
      rw [div_mul_eq_mul_div, eq_div_iff hq.ne']
      linarith
    have hmono : StrictMono fun r => r * f t (m + r * (x - m), r * y, z) :=
      strictMono_of_hasDerivAt_pos (f' := fun r => 1 * f t (m + r * (x - m), r * y, z) +
          r * fderiv ℝ (f t) (m + r * (x - m), r * y, z) (1 * (x - m), 1 * y, 0))
        (fun r => (hasDerivAt_id r).mul (HasFDerivAt.comp_hasDerivAt (l := f t)
          (f := fun r => (m + r * (x - m), r * y, z)) r
          ((hf t).differentiable (by simp) _).hasFDerivAt
          ((((hasDerivAt_id r).mul_const (x - m)).const_add m).prodMk
            (((hasDerivAt_id r).mul_const y).prodMk (hasDerivAt_const r z)))))
        fun r => by
          have h := hfray t (m + r * (x - m), r * y, z)
          simp only [add_sub_cancel_left] at h
          rw [show ((r * (x - m), r * y, 0) : ℝ × ℝ × ℝ) = r • (x - m, y, 0) by simp,
            map_smul, smul_eq_mul] at h
          simpa using h
    have hc : c = 1 := hmono.injective (by
      show c * f t (m + c * (x - m), c * y, z) = 1 * f t (m + 1 * (x - m), 1 * y, z)
      rw [← hx, ← hy, one_mul, one_mul, one_mul, add_sub_cancel, add_sub_cancel,
        div_mul_cancel₀ _ hq.ne'])
    rw [hc, one_mul] at hx hy
    exact Prod.ext (sub_left_inj.1 hx).symm (Prod.ext hy.symm rfl)
  · have hL := ((hf t).differentiable (by simp) p).hasFDerivAt
    have hH : HasFDerivAt (H t) _ p :=
      ((hL.mul (hasFDerivAt_fst.sub_const m)).const_add m).prodMk
        ((hL.mul hasFDerivAt_snd.fst).prodMk hasFDerivAt_snd.snd)
    rw [hH.fderiv]
    simp [det3]
    have key := mul_pos (hfpos t p) (hfray t p)
    rw [show ((p.1 - m, p.2.1, 0) : ℝ × ℝ × ℝ) = (p.1 - m) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      p.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at key
    linarith

/-- **The contraction of the core.**  In a chart `Φ` of the inside of the quadrilateral, at the
heights of a band, the straight points are scaled about the middle of the slots: by `δ` where the
profile of the outer circle exceeds `z T ^ 2` by `η` over the smaller band, not at all where the
excess is at most `η / 2` or outside the band.  This is a motion of the cube that keeps heights. -/
theorem exists_coreContraction (g N : ℕ) {δ η a' a b b' : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hη : 0 < η) (ha0 : 0 ≤ a') (ha : a' < a) (hb : b < b') (hb1 : b' ≤ 1) {z : ℝ → ℝ}
    (hz : ContDiff ℝ ∞ z) {Φ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ {x | |quadAcross g ⟨x.1, x.2⟩| + |quadUp g ⟨x.1, x.2⟩| < 1})
    (hΦi : InjOn Φ {x | |quadAcross g ⟨x.1, x.2⟩| + |quadUp g ⟨x.1, x.2⟩| < 1})
    (hΦm : MapsTo Φ {x | |quadAcross g ⟨x.1, x.2⟩| + |quadUp g ⟨x.1, x.2⟩| < 1} openSquare)
    (hΦd : ∀ x : ℝ × ℝ, |quadAcross g ⟨x.1, x.2⟩| + |quadUp g ⟨x.1, x.2⟩| < 1 →
      0 < (fderiv ℝ Φ x).det) :
    ∃ (μ : ℝ × ℝ × ℝ → ℝ) (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, (G t x).2.2 = x.2.2) ∧ (∀ t x v, (fderiv ℝ (G t) x v).2.2 = v.2.2) ∧
      ContDiff ℝ ∞ μ ∧ (∀ p, μ p ∈ Icc δ 1) ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.2 ∉ Ioo a' b' → μ p = 1) ∧
      (∀ p : ℝ × ℝ × ℝ, rimProfile g N (straightPoint p) - z p.2.2 ^ 2 ≤ η / 2 → μ p = 1) ∧
      (∀ p : ℝ × ℝ × ℝ, straightPoint p ∈ referenceQuad g → p.2.2 ∈ Icc a b →
        η ≤ rimProfile g N (straightPoint p) - z p.2.2 ^ 2 → μ p = δ) ∧
      ∀ p : ℝ × ℝ × ℝ, |quadAcross g (straightPoint p)| + |quadUp g (straightPoint p)| < 1 →
        G 1 (planeLift Φ p) = planeLift Φ
          (regionMiddle g + μ p * (p.1 - regionMiddle g), μ p * p.2.1, p.2.2) := by
  classical
  set m := regionMiddle g
  set Q := {x : ℝ × ℝ | |quadAcross g ⟨x.1, x.2⟩| + |quadUp g ⟨x.1, x.2⟩| < 1}
  have hQ : IsOpen Q := isOpen_lt ((continuous_quad g).comp
    Complex.equivRealProdCLM.symm.continuous) continuous_const
  set O := {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ Q}
  have hO : IsOpen O := hQ.preimage (by fun_prop)
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := Icc a b) (t := Icc ((a' + a) / 2) ((b + b') / 2)) isClosed_Icc
    (by rw [interior_Icc]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  set q : ℝ × ℝ × ℝ → ℝ := fun p => rimProfile g N (straightPoint p) - z p.2.2 ^ 2 with hqdef
  have hq : ContDiff ℝ ∞ q := ((contDiff_rimProfile g N).comp contDiff_straightPoint).sub
    ((hz.comp contDiff_snd.snd).pow 2)
  set k : ℝ × ℝ × ℝ → ℝ := fun p =>
    χ p.2.2 * Real.smoothTransition ((q p - η / 2) / (η / 2))
  have hk : ContDiff ℝ ∞ k := (hχ.comp contDiff_snd.snd).mul
    (Real.smoothTransition.contDiff.comp ((hq.sub contDiff_const).div_const _))
  have hk01 : ∀ p, k p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (hχ01 _).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hχ01 _).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  -- the compact part where the factor is not one
  set K₀ := {p : ℝ × ℝ × ℝ | straightPoint p ∈ referenceQuad g ∧
    p.2.2 ∈ Icc ((a' + a) / 2) ((b + b') / 2) ∧ η / 2 ≤ q p}
  have hK₀ : IsCompact K₀ := by
    have hc := ((isCompact_referenceQuad g).prod (isCompact_Icc (a := (a' + a) / 2)
      (b := (b + b') / 2))).image (f := fun z : ℂ × ℝ => (z.1.re, z.1.im, z.2)) (by fun_prop)
    refine hc.of_isClosed_subset ?_ fun p hp => ⟨(straightPoint p, p.2.2), ⟨hp.1, hp.2.1⟩, rfl⟩
    exact ((isCompact_referenceQuad g).isClosed.preimage contDiff_straightPoint.continuous).inter
      ((isClosed_Icc.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2)).inter
        (isClosed_le continuous_const hq.continuous))
  have hK₀O : K₀ ⊆ O := fun p hp => inside_of_rimProfile_pos (N := N) hp.1 (by
    have h := hp.2.2
    simp only [hqdef] at h
    change 0 < rimProfile g N (straightPoint p)
    linarith [sq_nonneg (z p.2.2)])
  set μ : ℝ × ℝ × ℝ → ℝ := fun p => if p ∈ O then 1 - (1 - δ) * k p else 1
  have hμout : ∀ p ∉ K₀, μ p = 1 := fun p hp => by
    simp only [μ]
    split
    · next hpO =>
      suffices k p = 0 by rw [this]; ring
      by_cases h : p.2.2 ∈ Icc ((a' + a) / 2) ((b + b') / 2)
      · have hlt : q p < η / 2 := not_le.1 fun h' =>
          hp ⟨le_of_lt (show _ < (1 : ℝ) from hpO), h, h'⟩
        have e := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 hlt.le) (show (0 : ℝ) ≤ η / 2 by linarith))
        simp only [k, e, mul_zero]
      · simp only [k, hχ0 _ h, zero_mul]
    · rfl
  have hμO : ∀ p ∈ O, μ =ᶠ[𝓝 p] fun p => 1 - (1 - δ) * k p := fun p hp => by
    filter_upwards [hO.mem_nhds hp] with x hx
    simp only [μ, if_pos hx]
  have hμnot : ∀ p ∉ O, μ =ᶠ[𝓝 p] fun _ => 1 := fun p hp =>
    eventually_of_mem (hK₀.isClosed.isOpen_compl.mem_nhds fun h => hp (hK₀O h)) hμout
  have hμ : ContDiff ℝ ∞ μ := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact (contDiff_const.sub (contDiff_const.mul hk)).contDiffAt.congr_of_eventuallyEq
        (hμO p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (hμnot p hp)
  have hμI : ∀ p, μ p ∈ Icc δ 1 := fun p => by
    simp only [μ]
    obtain ⟨h₁, h₂⟩ := hk01 p
    split
    · constructor <;> nlinarith
    · exact ⟨hδ1, le_rfl⟩
  have hray : ∀ p : ℝ × ℝ × ℝ, 0 ≤ fderiv ℝ μ p (p.1 - m, p.2.1, 0) := fun p => by
    by_cases hp : p ∈ O
    · rw [(hμO p hp).fderiv_eq]
      set v : ℝ × ℝ × ℝ := (p.1 - m, p.2.1, 0)
      have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hzd : HasDerivAt (fun r : ℝ => straightPoint (p + r • v))
          (straightPoint p - (m : ℂ)) 0 := by
        rw [show straightPoint p - (m : ℂ) = straightPoint v from
          Complex.ext (by simp [straightPoint, v]) (by simp [straightPoint, v]),
          show (fun r : ℝ => straightPoint (p + r • v)) = fun r : ℝ =>
            straightPoint p + r • straightPoint v from funext fun r =>
              Complex.ext (by simp [straightPoint]) (by simp [straightPoint])]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (straightPoint v)).const_add
          (straightPoint p)
      have hq' : HasDerivAt (fun r : ℝ => q (p + r • v))
          (fderiv ℝ (rimProfile g N) (straightPoint p) (straightPoint p - (m : ℂ))) 0 := by
        have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (l := rimProfile g N) 0
          ((contDiff_rimProfile g N).differentiable (by simp) (straightPoint p)).hasFDerivAt hzd
          (by simp)
        refine (h₁.sub_const (z p.2.2 ^ 2)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
        simp [q, v]
      have hS := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((q p - η / 2) / (η / 2))).hasDerivAt
      have hall : HasDerivAt (fun r : ℝ => 1 - (1 - δ) * k (p + r • v))
          (-((1 - δ) * (χ p.2.2 * (deriv Real.smoothTransition ((q p - η / 2) / (η / 2)) *
            (fderiv ℝ (rimProfile g N) (straightPoint p) (straightPoint p - (m : ℂ)) /
              (η / 2)))))) 0 := by
        refine (((((hS.comp_of_eq (0 : ℝ) ((hq'.sub_const (η / 2)).div_const (η / 2))
          (by simp)).const_mul (χ p.2.2)).const_mul (1 - δ)).const_sub 1)).congr_of_eventuallyEq
            (Eventually.of_forall fun r => ?_)
        simp [k, v]
      rw [((HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((contDiff_const.sub (contDiff_const.mul hk)).differentiable (by simp)) p).hasFDerivAt
        hline (by simp)).unique hall)]
      refine neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (hχ01 _).1 (mul_nonpos_of_nonneg_of_nonpos
          Real.smoothTransition.monotone.deriv_nonneg
          (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)))))
      exact fderiv_rimProfile_ray_nonpos (N := N) hp
    · rw [(hμnot p hp).fderiv_eq]
      simp
  have hμpos : ∀ p, 0 < μ p := fun p => hδ.trans_le (hμI p).1
  obtain ⟨H, hH, hH0, hHid, hHinj, hHdet, hHh, hH1⟩ := exists_radialMotion m hμ hμout hμpos
    fun p => by linarith [hμpos p, hray p]
  have hφd : ∀ p ∈ O, HasFDerivAt (planeLift Φ) (liftPlane (fderiv ℝ Φ (p.1, p.2.1))) p :=
    fun p hp => by
      have h := ((hΦ.contDiffAt (hQ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p
        (hasFDerivAt_fst.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst)
      exact (h.fst.prodMk (h.snd.prodMk hasFDerivAt_snd.snd)).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [liftPlane_apply])
  have hΦs : ContDiffOn ℝ ∞ (planeLift Φ) O := by
    have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Φ (p.1, p.2.1)) O :=
      hΦ.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn fun p hp => hp
    exact h.fst.prodMk (h.snd.prodMk contDiffOn_snd.snd)
  have hφi : InjOn (planeLift Φ) O := fun p hp p' hp' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hΦi hp hp' (Prod.ext e₁ e₂))
    exact Prod.ext h₁ (Prod.ext h₂ e₃)
  obtain ⟨G, hG, hGK, hG0, hGid, hGinj, hGdet, hGφ⟩ := exists_conjMotion hO hΦs hφi
    (fun p hp => by
      rw [(hφd p hp).fderiv, det3_liftPlane]
      exact mul_pos (hΦd _ hp) (by norm_num [det3]))
    hH hK₀ hK₀O hH0 hHid hHinj hHdet
  have hKc : planeLift Φ '' K₀ ⊆ openCube := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hΦm (hK₀O hp), show 0 < p.2.2 by linarith [hp.2.1.1],
      show p.2.2 < 1 by linarith [hp.2.1.2]⟩
  have hGh : ∀ t x, (G t x).2.2 = x.2.2 := fun t x => by
    by_cases hx : x ∈ planeLift Φ '' K₀
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hGφ t p (hK₀O hp)]
      exact hHh t p
    · rw [hGid t x hx]
  refine ⟨μ, G, _, hG, hGK, hKc, hG0, hGid, hGinj, hGdet, hGh, fun t x v => ?_, hμ, hμI,
    fun p hp => hμout p fun h => hp ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
    fun p hp => ?_, fun p hp hT hη' => ?_, fun p hp => ?_⟩
  · have h : HasFDerivAt (fun y => (G t y).2.2) _ x :=
      ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt.snd.snd
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_snd.snd.congr_of_eventuallyEq
      (Eventually.of_forall (hGh t)))) v
  · simp only [μ, k, hqdef]
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hp) (by linarith))]
    simp
  · have hrim : 0 < rimProfile g N (straightPoint p) := by linarith [sq_nonneg (z p.2.2)]
    have hO' : p ∈ O := inside_of_rimProfile_pos (N := N) hp hrim
    simp only [μ, if_pos hO', k, hqdef, hχ1.self_of_nhdsSet _ hT]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div₀ (by linarith)).2 (by linarith))]
    ring
  · rw [hGφ 1 p hp, hH1]

/-! ### The slide of a side -/

/-- **The slide of a side.**  Over a band of heights and a room of depths the places across
between `l` and `r` are shifted by `Δ`, those outside `(L, R)` rest; a motion of the cube that
keeps depths and heights. -/
theorem exists_sideSlide {d' d₁ d₂ d'' L l r R Δ a' a b b' : ℝ} (hd0 : 0 ≤ d') (hd : d' < d₁)
    (hd' : d₂ < d'') (hd1 : d'' ≤ 1) (hL : 0 < L) (hLl : L < l) (hlr : l ≤ r) (hrR : r < R)
    (hR : R < 1) (hLΔ : L < l + Δ) (hΔR : r + Δ < R) (ha0 : 0 ≤ a') (ha : a' < a) (hb : b < b')
    (hb1 : b' ≤ 1) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, (G t x).1 = x.1 ∧ (G t x).2.2 = x.2.2) ∧
      (∀ t x v, (fderiv ℝ (G t) x v).2.2 = v.2.2) ∧
      (∀ t (x : ℝ × ℝ × ℝ),
        x.1 ∉ Ioo d' d'' ∨ x.2.1 ∉ Ioo L R ∨ x.2.2 ∉ Ioo a' b' → G t x = x) ∧
      ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Icc d₁ d₂ → x.2.1 ∈ Icc l r → x.2.2 ∈ Icc a b →
        G 1 x = (x.1, x.2.1 + Δ, x.2.2) := by
  obtain ⟨f₁, hf₁, hf₁', hf₁l, hf₁r⟩ := exists_smooth_increasing_glue contDiff_id
    (contDiff_id.add contDiff_const (n := ∞) (g := fun _ : ℝ => Δ)) (fun _ => by simp)
    (fun _ => by simp) hLl hLΔ
  obtain ⟨f, hf, hf', hfl, hfr⟩ := exists_smooth_increasing_glue hf₁ contDiff_id hf₁'
    (fun _ => by simp) hrR (show f₁ r < R by rw [hf₁r r hlr]; exact hΔR)
  have hf0 : ∀ u, u ∉ Ioo L R → f u = u := fun u hu => by
    rcases not_and_or.1 hu with h | h
    · rw [hfl u (by linarith [not_lt.1 h]), hf₁l u (not_lt.1 h)]
      rfl
    · exact hfr u (not_lt.1 h)
  obtain ⟨κ, hκ, hκ01, hκ1, hκ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := Icc d₁ d₂) (t := Icc ((d' + d₁) / 2) ((d₂ + d'') / 2)) isClosed_Icc
    (by rw [interior_Icc]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := Icc a b) (t := Icc ((a' + a) / 2) ((b + b') / 2)) isClosed_Icc
    (by rw [interior_Icc]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  set w : ℝ → ℝ × ℝ × ℝ → ℝ := fun t x => Real.smoothTransition t * (κ x.1 * χ x.2.2)
  have hw : ∀ t x, w t x ∈ Icc (0 : ℝ) 1 := fun t x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg t) (mul_nonneg (hκ01 _).1 (hχ01 _).1),
      mul_le_one₀ (Real.smoothTransition.le_one t) (mul_nonneg (hκ01 _).1 (hχ01 _).1)
        (mul_le_one₀ (hκ01 _).2 (hχ01 _).1 (hχ01 _).2)⟩
  set G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x =>
    (x.1, x.2.1 + w t x * (f x.2.1 - x.2.1), x.2.2)
  have hws : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => w z.1 z.2 :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hκ.comp contDiff_snd.fst).mul (hχ.comp contDiff_snd.snd.snd))
  have hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2 :=
    contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add (hws.mul
      ((hf.comp contDiff_snd.snd.fst).sub contDiff_snd.snd.fst))).prodMk contDiff_snd.snd.snd)
  have hline : ∀ t (x : ℝ × ℝ × ℝ) u, ∃ D > 0,
      HasDerivAt (fun y => y + w t x * (f y - y)) D u := fun t x u => by
    refine ⟨_, ?_, (hasDerivAt_id' u).add ((((hf.differentiable (by simp)) u).hasDerivAt.sub
      (hasDerivAt_id' u)).const_mul (w t x))⟩
    obtain ⟨h₁, h₂⟩ := hw t x
    rcases h₂.eq_or_lt with h | h
    · rw [h]; linarith [hf' u]
    · nlinarith [mul_nonneg h₁ (hf' u).le]
  set K := Icc ((d' + d₁) / 2) ((d₂ + d'') / 2) ×ˢ Icc L R ×ˢ
    Icc ((a' + a) / 2) ((b + b') / 2) with hKdef
  have hout : ∀ t, ∀ x ∉ K, G t x = x := fun t x hx => by
    simp only [hKdef, mem_prod, not_and_or] at hx
    rcases hx with h | h | h
    · simp [G, w, hκ0 _ h]
    · simp [G, hf0 _ fun h' => h ⟨h'.1.le, h'.2.le⟩]
    · simp [G, w, hχ0 _ h]
  refine ⟨G, K, hG, isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_, fun x => ?_,
    hout, fun t x y e => ?_, fun t x => ?_, fun t x => ⟨rfl, rfl⟩, fun t x v => ?_,
    fun t x hx => ?_, fun x hx₁ hx₂ hx₃ => ?_⟩
  · rintro x ⟨h₁, h₂, h₃⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;>
      linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  · simp [G, w, Real.smoothTransition.zero]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    obtain ⟨x₁, x₂, x₃⟩ := x
    obtain ⟨y₁, y₂, y₃⟩ := y
    obtain rfl : x₁ = y₁ := e₁
    obtain rfl : x₃ = y₃ := e₃
    choose D hD hder using hline t (x₁, x₂, x₃)
    obtain rfl : x₂ = y₂ := (strictMono_of_hasDerivAt_pos hder hD).injective e₂
    rfl
  · obtain ⟨x₁, x₂, x₃⟩ := x
    obtain ⟨D, hD, hder⟩ := hline t (x₁, x₂, x₃) x₂
    have hd := ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      (x₁, x₂, x₃) : DifferentiableAt ℝ (G t) (x₁, x₂, x₃)).hasFDerivAt
    change HasFDerivAt (G t) (fderiv ℝ (G t) (x₁, x₂, x₃)) (x₁, x₂, x₃) at hd
    set A := fderiv ℝ (G t) (x₁, x₂, x₃)
    have e₁ : ∀ v, (A v).1 = v.1 := fun v => DFunLike.congr_fun
      (hd.fst.unique hasFDerivAt_fst) v
    have e₃ : ∀ v, (A v).2.2 = v.2.2 := fun v => DFunLike.congr_fun
      (hd.snd.snd.unique (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).snd) v
    have e₂ : (A (0, 1, 0)).2.1 = D :=
      (HasFDerivAt.comp_hasDerivAt (l := fun p => (G t p).2.1) (f := fun y => (x₁, y, x₃)) x₂
        hd.snd.fst ((hasDerivAt_const x₂ x₁).prodMk ((hasDerivAt_id x₂).prodMk
          (hasDerivAt_const x₂ x₃)))).unique hder
    simp only [det3, e₁, e₃, e₂]
    linarith
  · have hd : HasFDerivAt (G t) (fderiv ℝ (G t) x) x :=
      ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun
      (hd.snd.snd.unique (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).snd) v
  · rcases hx with h | h | h
    · simp [G, w, hκ0 x.1 fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩]
    · simp [G, hf0 _ h]
    · simp [G, w, hχ0 x.2.2 fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩]
  · simp only [G, w, Real.smoothTransition.one, hκ1.self_of_nhdsSet _ hx₁,
      hχ1.self_of_nhdsSet _ hx₃]
    rw [hfl _ hx₂.2, hf₁r _ hx₂.1]
    simp

end FieldTheoryResults.Orbifold

end
