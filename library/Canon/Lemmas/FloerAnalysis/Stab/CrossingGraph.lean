/-
A circle crossing the core of a band is a graph over the height near the crossing.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Crossings of a band

Let `G` be band coordinates about a core and `e` a smooth chart at a point of the core, with
inverse smooth as well, in which a set `A` is the real axis and the core runs in the imaginary
axis.  In the coordinates `(s, t)` the set `A` is, near the crossing, the graph of a smooth
function `s = f t`.

## Main result

* `FloerAnalysis.Stab.exists_crossingGraph`.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **Crossings are graphs.**  If the band `G` is a local diffeomorphism at `(s₀, 0)` and near
that crossing the chart `e` has `A` as its real axis and the core in its imaginary axis, then
near `(s₀, 0)` the set `A` is the graph `s = s₀ + f t` of a smooth function with `f 0 = 0`. -/
theorem exists_crossingGraph {G : ℝ × ℝ → S} {s₀ : ℝ}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G)
    (hGd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s₀, 0)))
    {e : OpenPartialHomeomorph S ℂ} (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target)
    (hp : G (s₀, 0) ∈ e.source) {A : Set S} (hA : ∀ x ∈ e.source, x ∈ A ↔ (e x).im = 0)
    (h0 : G (s₀, 0) ∈ A) (hcore : ∀ s, G (s, 0) ∈ e.source → (e (G (s, 0))).re = 0) :
    ∃ (f : ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ 0 < η ∧
      ∀ s t : ℝ, |s - s₀| < η → |t| < η → (G (s, t) ∈ A ↔ s = s₀ + f t) := by
  set q : ℝ × ℝ → ℂ := fun u => e (G u) with hq
  set O : Set (ℝ × ℝ) := G ⁻¹' e.source with hO
  have hOo : IsOpen O := e.open_source.preimage hG.continuous
  have hqO : ContDiffOn ℝ ∞ q O := ContMDiffOn.contDiffOn
    (he.comp hG.contMDiffOn subset_rfl)
  have hqs : ContDiffAt ℝ ∞ q (s₀, 0) := hqO.contDiffAt (hOo.mem_nhds hp)
  set dq : ℝ × ℝ →L[ℝ] ℂ := fderiv ℝ q (s₀, 0) with hdq
  have hqd : HasFDerivAt q dq (s₀, 0) := (hqs.differentiableAt (by simp)).hasFDerivAt
  have hdinj : Injective dq := by
    have hm := mfderiv_comp (s₀, (0 : ℝ))
      ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp) (x := (s₀, (0 : ℝ))))
    have hj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (G (s₀, 0))) := by
      have hev : (e.symm ∘ e) =ᶠ[𝓝 (G (s₀, 0))] id := by
        filter_upwards [e.open_source.mem_nhds hp] with x hx using e.left_inv hx
      have hc := mfderiv_comp (G (s₀, 0))
        ((he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt (by simp))
        ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      refine Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e (G (s₀, 0)))) ?_
      rw [← ContinuousLinearMap.coe_comp, ← hc]
      exact fun _ _ h => h
    rw [mfderiv_eq_fderiv] at hm
    rw [hdq, show q = e ∘ G from rfl, hm]
    exact hj.comp hGd
  have hre : (dq (1, 0)).re = 0 := by
    have hline : HasFDerivAt (fun s : ℝ => (s, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) s₀ :=
      hasFDerivAt_prodMk_left s₀ 0
    have h1 : HasFDerivAt (fun s : ℝ => (q (s, 0)).re)
        (Complex.reCLM.comp (dq.comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) s₀ :=
      Complex.reCLM.hasFDerivAt.comp s₀ (hqd.comp (f := fun s : ℝ => (s, (0 : ℝ))) s₀ hline)
    have h2 : HasFDerivAt (fun s : ℝ => (q (s, 0)).re) (0 : ℝ →L[ℝ] ℝ) s₀ := by
      refine (hasFDerivAt_const (0 : ℝ) s₀).congr_of_eventuallyEq ?_
      filter_upwards [hline.continuousAt.preimage_mem_nhds (hOo.mem_nhds hp)] with s hs
      exact hcore s hs
    have := congrArg (fun M : ℝ →L[ℝ] ℝ => M 1) (h1.unique h2)
    simpa using this
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (Complex.imCLM.comp dq).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    obtain ⟨hi, hb⟩ : (dq (a, b)).im = 0 ∧ b = 0 := by simpa [hL] using hab
    subst hb
    have hsm : ((a, 0) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) := by simp
    have hz : dq (a, 0) = 0 := Complex.ext
      (by rw [hsm, map_smul, Complex.smul_re, hre]; simp) (by simpa using hi)
    exact hdinj (hz.trans (map_zero dq).symm)
  let L' : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hLinj,
      LinearMap.injective_iff_surjective.1 hLinj⟩).toContinuousLinearEquiv
  set P : ℝ × ℝ → ℝ × ℝ := fun u => ((q u).im, u.2) with hP
  have hPs : ContDiffAt ℝ ∞ P (s₀, 0) :=
    (Complex.imCLM.contDiff.contDiffAt.comp _ hqs).prodMk contDiffAt_snd
  have hPd : HasFDerivAt P (L' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (s₀, 0) :=
    ((Complex.imCLM.hasFDerivAt.comp _ hqd).prodMk hasFDerivAt_snd).congr_fderiv (by rfl)
  set Φ := hPs.toOpenPartialHomeomorph P hPd (by simp) with hΦ
  have hΦP : ⇑Φ = P := hPs.toOpenPartialHomeomorph_coe hPd (by simp)
  have hmemΦ : (s₀, (0 : ℝ)) ∈ Φ.source :=
    hPs.mem_toOpenPartialHomeomorph_source hPd (by simp)
  have hP0 : P (s₀, 0) = (0, 0) := by
    rw [hP]
    simp only [Prod.mk.injEq, and_true]
    exact (hA _ hp).1 h0
  have hinv : ContDiffAt ℝ ∞ Φ.symm (0, 0) := by
    have h := hPs.to_localInverse hPd (by simp)
    rw [hP0] at h
    exact h
  have h00 : Φ.symm (0, 0) = (s₀, 0) := by
    rw [← hP0, ← hΦP, Φ.left_inv hmemΦ]
  set σ : ℝ → ℝ := fun t => (Φ.symm (0, t)).1 - s₀ with hσ
  have hσs : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ σ t ∧ ((0 : ℝ), t) ∈ Φ.target := by
    have hline : ContinuousAt (fun t : ℝ => ((0 : ℝ), t)) 0 := by fun_prop
    have h1 : ∀ᶠ v in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ ∞ Φ.symm v := by
      have hopen : IsOpen (Φ.source ∩ O) := Φ.open_source.inter hOo
      have hbij : ∀ᶠ u in 𝓝 (s₀, (0 : ℝ)), Bijective (fderiv ℝ P u) := by
        have hc : ContinuousAt (fderiv ℝ P) (s₀, 0) :=
          (hPs.fderiv_right (m := 0) (by simp)).continuousAt
        have hopenE : IsOpen (range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) → (ℝ × ℝ →L[ℝ] ℝ × ℝ))) :=
          ContinuousLinearEquiv.isOpen
        filter_upwards [hc.preimage_mem_nhds
          (hopenE.mem_nhds ⟨L', hPd.fderiv.symm⟩)] with u ⟨E, hE⟩
        rw [← hE]
        exact E.bijective
      have hback : Tendsto Φ.symm (𝓝 (0, 0)) (𝓝 (s₀, 0)) := h00 ▸ hinv.continuousAt
      filter_upwards [hback.eventually (hbij.and (hopen.mem_nhds ⟨hmemΦ, hp⟩)),
        Φ.open_target.mem_nhds (hP0 ▸ hΦP ▸ Φ.map_source hmemΦ)] with v ⟨hv, hvO⟩ hvt
      have hPv : ContDiffAt ℝ ∞ P (Φ.symm v) :=
        (Complex.imCLM.contDiff.contDiffAt.comp _ (hqO.contDiffAt (hOo.mem_nhds hvO.2))).prodMk
          contDiffAt_snd
      let E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
        (LinearEquiv.ofBijective (fderiv ℝ P (Φ.symm v)).toLinearMap hv).toContinuousLinearEquiv
      refine Φ.contDiffAt_symm hvt (f₀' := E) ?_ (by rw [hΦP]; exact hPv)
      rw [hΦP]
      exact (hPv.differentiableAt (by simp)).hasFDerivAt.congr_fderiv (by rfl)
    filter_upwards [hline.eventually h1,
      hline.preimage_mem_nhds (Φ.open_target.mem_nhds (hP0 ▸ hΦP ▸ Φ.map_source hmemΦ))]
      with t ht ht'
    exact ⟨((contDiffAt_fst.comp _ ht).comp t (contDiffAt_const.prodMk contDiffAt_id)).sub
      contDiffAt_const, ht'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hσs
  let ζ : ContDiffBump (0 : ℝ) := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  have hσ0 : σ 0 = 0 := by rw [hσ]; simp [h00]
  have hf : ContDiff ℝ ∞ fun t => ζ t * σ t := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t ∈ ball (0 : ℝ) ε
    · exact ζ.contDiffAt.mul (hball t ht).1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have htn : t ∉ tsupport ζ := by
        rw [ζ.tsupport_eq]
        exact fun h => ht (closedBall_subset_ball (show ε / 2 < ε by linarith) h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds htn] with u hu
      rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
    ((Φ.open_source.inter hOo).mem_nhds ⟨hmemΦ, hp⟩)
  refine ⟨fun t => ζ t * σ t, min η (ε / 3), hf, by simp [hσ0], lt_min hη (by positivity),
    fun s t hs ht => ?_⟩
  have ht3 : |t| ≤ ε / 3 := ht.le.trans (min_le_right _ _)
  have hone : ζ t = 1 := ζ.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right])
  have htar : ((0 : ℝ), t) ∈ Φ.target :=
    (hball t (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)).2
  obtain ⟨hsrc, hmO⟩ : (s, t) ∈ Φ.source ∩ O := hsub (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hs.trans_le (min_le_left _ _), ht.trans_le (min_le_left _ _)⟩)
  show _ ↔ s = s₀ + ζ t * σ t
  rw [hA _ hmO, hone, one_mul, hσ]
  simp only [add_sub_cancel]
  constructor
  · intro him
    have hPst : Φ (s, t) = (0, t) := by rw [hΦP, hP]; exact Prod.ext him rfl
    rw [← hPst, Φ.left_inv hsrc]
  · intro hst
    have h2 : (Φ.symm (0, t)).2 = t := by
      have h := Φ.right_inv htar
      rw [hΦP, hP] at h
      exact congrArg Prod.snd h
    have h1 : Φ.symm (0, t) = (s, t) := Prod.ext hst.symm h2
    have h := Φ.right_inv htar
    rw [h1, hΦP, hP] at h
    exact congrArg Prod.fst h

end FloerAnalysis.Stab

end
