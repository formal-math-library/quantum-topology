/-
Bands framed along the fibres of a projection to a surface reach germs without vertical points.
-/
import Canon.Lemmas.Skein.Fibred.DiagramMap

/-!
# Bands framed along the fibres

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface and `b` a family of
bands whose cores have regular shadows and whose transverse derivative along each core is killed
by the differential of `p`.  Tilting the bands about their cores by the slope `1` in a thickening
gives band germs which are nowhere vertical, so their half-twist number is `0`.

## Main results

* `Export.exists_isGermFamily_slope`: the family which tilts bands in thickenings.
* `Export.exists_reaches_of_vertical`: bands along the fibres reach a regular germ with the
  half-twist number `0`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I M} {p : M → F}

omit [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A band germ with thickenings of positive determinant is joined, without moving its cores,
to a band germ which near the cores is the slice of slope `1` of the thickenings. -/
theorem exists_isGermFamily_slope (hp : IsFibred o p) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandGerm I b) {Φ : Fin n → ℝ × ℝ × ℝ → M} {δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i)
    (hΦsm : ∀ i (x : ℝ × ℝ × ℝ), |x.2.1| < δ i → |x.2.2| < δ i →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Φ i) x)
    (hΦper : ∀ i s t r, Φ i (s + 1, t, r) = Φ i (s, t, r))
    (hΦzero : ∀ i s t, |t| < δ i → Φ i (s, t, 0) = b i (s, t))
    (hΦdet : ∀ i s e ψ, IsFibreChart o p e ψ → b i (s, 0) ∈ range ψ →
      0 < tripleDet (fun x => fibreInv ψ (Φ i x)) (s, 0, 0)) :
    ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ G 0 = b ∧
      (∀ u i s, G u i (s, 0) = b i (s, 0)) ∧ IsBandGerm I (G 1) ∧
      ∀ i s, G 1 i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, 1 * q.2) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hb
  choose τ hτsm hτlt hτid using fun i => Skein.exists_contDiff_retract_ball (P := ℝ) (hδ i)
  have hτlt' : ∀ i t, |τ i t| < δ i := fun i t => by
    have := hτlt i t
    rwa [Real.norm_eq_abs] at this
  have hτid' : ∀ i t, |t| ≤ δ i / 3 → τ i t = t := fun i t ht =>
    hτid i t (by rwa [Real.norm_eq_abs])
  have hτ0 : ∀ i, τ i 0 = 0 := fun i => hτid' i 0 (by
    rw [abs_zero]
    exact (div_pos (hδ i) (by norm_num)).le)
  have h0δ : ∀ i, |(0 : ℝ)| < δ i := fun i => by simpa using hδ i
  have hΦc : ∀ i s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Φ i) (s, 0, 0) := fun i s =>
    hΦsm i (s, 0, 0) (h0δ i) (h0δ i)
  have hΦcore : ∀ i s, Φ i (s, 0, 0) = b i (s, 0) := fun i s => hΦzero i s 0 (h0δ i)
  have hnear : ∀ i s, {q : ℝ × ℝ | |q.2| ≤ δ i / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
    intro i s
    have h1 : {q : ℝ × ℝ | |q.2| < δ i / 3} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using div_pos (hδ i) (by norm_num : (0 : ℝ) < 3))
    exact mem_of_superset h1 fun q (hq : |q.2| < δ i / 3) => (le_of_lt hq : |q.2| ≤ δ i / 3)
  set μ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u) with hμ
  set lam : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2) with hlam
  have hμsm : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hlamsm : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hμ1 : ∀ u, 1 / 3 ≤ u → μ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hlam0 : ∀ u, u ≤ 2 / 3 → lam u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hlam01 : ∀ u, 0 ≤ lam u ∧ lam u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hΦτ : ∀ i s t, Φ i (s, τ i t, 0) = b i (s, τ i t) := fun i s t =>
    hΦzero i s (τ i t) (hτlt' i t)
  set G : ℝ → Fin n → ℝ × ℝ → M := fun u i q =>
    if u < 1 / 2 then b i (q.1, (1 - μ u) * q.2 + μ u * τ i q.2)
    else Φ i (q.1, τ i q.2, lam u * τ i q.2) with hG
  have hG1 : ∀ u i q, u < 2 / 3 → G u i q = b i (q.1, (1 - μ u) * q.2 + μ u * τ i q.2) := by
    intro u i q hu
    by_cases hu2 : u < 1 / 2
    · simp only [hG, if_pos hu2]
    · simp only [hG, if_neg hu2]
      rw [hlam0 u hu.le, hμ1 u (by linarith), zero_mul, hΦτ]
      simp
  have hG2 : ∀ u i q, 1 / 3 < u → G u i q = Φ i (q.1, τ i q.2, lam u * τ i q.2) := by
    intro u i q hu
    by_cases hu2 : u < 1 / 2
    · simp only [hG, if_pos hu2]
      rw [hlam0 u (by linarith), hμ1 u hu.le, zero_mul, hΦτ]
      simp
    · simp only [hG, if_neg hu2]
  have hGcore : ∀ u i s, G u i (s, 0) = b i (s, 0) := by
    intro u i s
    by_cases hu2 : u < 1 / 2
    · simp only [hG, if_pos hu2]
      rw [hτ0]
      simp
    · simp only [hG, if_neg hu2]
      rw [hτ0, mul_zero, hΦcore]
  have hGsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => G x.1 i x.2 := by
    intro i x
    by_cases hu : x.1 < 2 / 3
    · have hev : (fun x : ℝ × ℝ × ℝ => G x.1 i x.2) =ᶠ[𝓝 x] fun x : ℝ × ℝ × ℝ =>
          b i (x.2.1, (1 - μ x.1) * x.2.2 + μ x.1 * τ i x.2.2) := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hu] with y hy
        exact hG1 y.1 i y.2 hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
          ((x.2.1, (1 - μ x.1) * x.2.2 + μ x.1 * τ i x.2.2) : ℝ × ℝ) :=
        contDiff_snd.fst.prodMk
          (((contDiff_const.sub (hμsm.comp contDiff_fst)).mul contDiff_snd.snd).add
            ((hμsm.comp contDiff_fst).mul ((hτsm i).comp contDiff_snd.snd)))
      exact ((hsm i).comp h1.contMDiff).contMDiffAt
    · have hu' : 1 / 3 < x.1 := by linarith [not_lt.1 hu]
      have hev : (fun x : ℝ × ℝ × ℝ => G x.1 i x.2) =ᶠ[𝓝 x] fun x : ℝ × ℝ × ℝ =>
          Φ i (x.2.1, τ i x.2.2, lam x.1 * τ i x.2.2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hu'] with y hy
        exact hG2 y.1 i y.2 hy
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
          ((x.2.1, τ i x.2.2, lam x.1 * τ i x.2.2) : ℝ × ℝ × ℝ) :=
        contDiff_snd.fst.prodMk (((hτsm i).comp contDiff_snd.snd).prodMk
          ((hlamsm.comp contDiff_fst).mul ((hτsm i).comp contDiff_snd.snd)))
      have h2 : |lam x.1 * τ i x.2.2| < δ i := by
        rw [abs_mul, abs_of_nonneg (hlam01 x.1).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hlam01 x.1).2) (hτlt' i _)
      exact ContMDiffAt.comp (g := Φ i) x (hΦsm i _ (hτlt' i _) h2) h1.contMDiff.contMDiffAt
  have hGslice : ∀ u i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G u i) := fun u i =>
    (hGsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hGshear : ∀ u i s, 1 / 3 < u →
      G u i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, lam u * q.2) := by
    intro u i s hu
    filter_upwards [hnear i s] with q hq
    rw [hG2 u i q hu, hτid' i q.2 hq]
  have hGband : ∀ u, IsBandGerm I (G u) := by
    intro u
    refine ⟨hGslice u, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
    · simp only [hG]
      rw [hper, hΦper]
    · by_cases hu : u < 1 / 2
      · have hev : G u i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] b i := by
          filter_upwards [hnear i s] with q hq
          rw [hG1 u i q (by linarith), hτid' i q.2 hq]
          congr 1
          ext
          · rfl
          · simp
            ring
        rw [hev.mfderiv_eq]
        exact hinj i s
      · obtain ⟨e, ψ, hch, hsrc⟩ := hp (b i (s, 0)) (hint i s)
        have hmem := hch.mem_range _ (hint i s) hsrc
        exact hch.injective_mfderiv_of_shear (hΦc i s) (by rwa [hΦcore])
          (hΦdet i s _ _ hch hmem).ne' (ϑ := fun _ => lam u) (differentiableAt_const _)
          (hGslice u i).contMDiffAt (hGshear u i s (by linarith [not_lt.1 hu]))
    · rw [hGcore, hGcore] at h
      exact hsep i j s s' h
    · rw [hGcore]
      exact hint i s
  refine ⟨G, ⟨hGsm, fun u _ => hGband u⟩, ?_, hGcore, hGband 1, fun i s => ?_⟩
  · funext i q
    have h0 : μ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    rw [hG1 0 i q (by norm_num), h0]
    simp
  · have hlam1 : lam 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have := hGshear 1 i s (by norm_num)
    rwa [hlam1] at this

omit [IsManifold I ∞ M] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The twist function of a band framed along the fibres vanishes. -/
theorem twistDet_eq_zero_of_vertical (hsm : ContMDiff I (𝓡∂ 2) ∞ p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i : Fin n}
    {s : ℝ} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i))
    (hv : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b i q)) (s, 0) ((0, 1) : ℝ × ℝ) = 0)
    (hs : p (b i (s, 0)) ∈ e.source) : twistDet p e b i s = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b i q)) (s, 0) :=
    (hsm.comp hb).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (p (b i (s, 0))) :=
    (he.isLocalDiffeomorphAt hs).mdifferentiableAt (by simp)
  have h3 : HasFDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id 0) |>.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => e (p (b i (s, t)))) 0
      ((mfderiv (𝓡∂ 2) (𝓡 2) e (p (b i (s, 0)))).comp
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b i q)) (s, 0)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ))) :=
    h2.hasMFDerivAt.comp (x := (0 : ℝ)) (h1.hasMFDerivAt.comp (x := (0 : ℝ))
      h3.hasMFDerivAt)
  have h5 : deriv (fun t : ℝ => e (p (b i (s, t)))) 0 = 0 := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, h4.mfderiv]
    exact (congrArg (mfderiv (𝓡∂ 2) (𝓡 2) e (p (b i (s, 0)))) hv).trans
      (ContinuousLinearMap.map_zero _)
  simp only [twistDet, Diagram.planeDet, h5, PiLp.zero_apply, mul_zero, sub_zero]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Bands along the fibres reach a germ without vertical points.** -/
theorem exists_reaches_of_vertical (hp : IsSmoothlyFibred o p)
    (hsm : ContMDiff I (𝓡∂ 2) ∞ p) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hreg : IsRegularOver o p (fun i s => b i (s, 0)) univ)
    (hv : ∀ i s, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (b i q)) (s, 0) ((0, 1) : ℝ × ℝ) = 0)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ g : Fin n → ℝ × ℝ → M, Reaches I L g ∧ IsRegularGerm o p g ∧
      (∀ i s, g i (s, 0) = b i (s, 0)) ∧ IsHalfTwistNumber o p g 0 := by
  have hg := hb.isBandGerm
  choose Φ δ hδ hΦsm hΦper hΦzero hΦdet using fun i =>
    exists_thickening hp.1 (hg.1 i) (hg.2.1 i) (hg.2.2.1 i) (hg.2.2.2.2 i)
  obtain ⟨G, hG, hG0, hcore, hG1, hev⟩ :=
    exists_isGermFamily_slope hp.1 hg hδ hΦsm hΦper hΦzero hΦdet
  have hne : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (G 1 i (s, 0)) ∈ e.source →
      twistDet p e (G 1) i s ≠ 0 := by
    intro e ψ h i s hs
    rw [hcore] at hs
    have hmem := h.mem_range _ (hg.2.2.2.2 i s) hs
    have h0δ : |(0 : ℝ)| < δ i := by simpa using hδ i
    have hΦc := hΦsm i (s, 0, 0) h0δ h0δ
    have hΦs : Φ i (s, 0, 0) ∈ range ψ := by rwa [hΦzero i s 0 h0δ]
    have e1 := h.twistDet_eq_twistCoeff hG1.1 i hΦc hΦs (ϑ := fun _ => (1 : ℝ))
      (differentiableAt_const _) (hev i s)
    have hb0 : b i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, 0 * q.2) := by
      have h1 : {q : ℝ × ℝ | |q.2| < δ i} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
          (by simpa using hδ i)
      filter_upwards [h1] with q hq
      rw [zero_mul, hΦzero i q.1 q.2 hq]
    have e0 := h.twistDet_eq_twistCoeff hg.1 i hΦc hΦs (ϑ := fun _ => (0 : ℝ))
      (differentiableAt_const _) hb0
    rw [twistDet_eq_zero_of_vertical hsm (hp.2 e ψ h) (hg.1 i) (hv i s) hs, zero_mul,
      add_zero] at e0
    rw [e1, ← e0, zero_add, one_mul]
    refine (twistCoeff_ne_zero_or (hΦdet i s e ψ h hmem).ne' ?_).resolve_left fun h' => h' e0.symm
    rw [h.shadowL_fderiv_thickening (hg.1 i) (hδ i) (hΦzero i) hΦc hmem]
    exact hreg.1 e ψ h i s (mem_univ _) ((h.mem_range_iff (hg.2.2.2.2 i s)).1 hmem)
  refine ⟨G 1, ⟨G, hG, hG0 ▸ hb, hG0 ▸ hL, rfl⟩, ⟨hG1, ?_,
    fun e ψ h i s hs h0 => absurd h0 (hne e ψ h i s hs)⟩, hcore 1, ∅, fun _ => 0, fun x => ?_,
    fun x hx => absurd hx (Finset.notMem_empty x), by simp⟩
  · rwa [show (fun i s => G 1 i (s, 0)) = fun i s => b i (s, 0) from
      funext fun i => funext fun s => hcore 1 i s]
  · refine ⟨fun hx => absurd hx (Finset.notMem_empty x), ?_⟩
    rintro ⟨-, e, ψ, h, hs, h0⟩
    exact absurd h0 (hne e ψ h x.1 x.2 hs)

end Export
