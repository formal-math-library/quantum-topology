/-
A strand of a curve family across a band as a continuously differentiable graph over the height.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The strand through a crossing

A continuously differentiable simple curve that crosses the core of a band transversally is, near
the crossing, the graph `s = σ t` of a function with a continuous derivative, the only part of the
curve there, and along it the band coordinates of the curve move with velocities along `(σ' t, 1)`.

## Main result

* `FloerAnalysis.HS.exists_strand`.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The strand through a crossing.**  It lies over the heights below `r` within `ε` of the
crossing and is the whole curve in that box. -/
theorem exists_strand {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {a b : Circle → S}
    (hinj : Injective a)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ))
    (hb1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ))
    (hb : ∀ s : ℝ, b (Circle.exp s) = G (s, 0)) {θ₀ s₀ : ℝ}
    (h₀ : a (Circle.exp θ₀) = G (s₀, 0))
    (htr : (conj (velocity a (Circle.exp θ₀)) * velocity b (Circle.exp s₀)).im ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ∃ ε ∈ Ioc 0 δ, ∃ r ∈ Ioc (0 : ℝ) 1, ∃ Ls : ℝ, σ 0 = s₀ ∧
      (∀ t ∈ Ioo (-r) r, |σ t - s₀| < ε ∧ DifferentiableAt ℝ σ t ∧ |deriv σ t| ≤ Ls ∧
        G (σ t, t) ∈ range a) ∧
      ContinuousOn (deriv σ) (Ioo (-r) r) ∧
      (∀ p : ℝ × ℝ, |p.1 - s₀| < ε → |p.2| < r → G p ∈ range a → p.1 = σ p.2) ∧
      ∀ t ∈ Ioo (-r) r, ∀ u : Circle, a u = G (σ t, t) → ∃ q : ℝ → ℝ × ℝ, ∃ μ : ℝ, μ ≠ 0 ∧
        HasDerivAt q (μ * deriv σ t, μ) 0 ∧ q 0 = (σ t, t) ∧
        (fun φ => a (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ q := by
  set P := a (Circle.exp θ₀) with hP
  obtain ⟨Φ, hΦ0, hΦG⟩ := hG.isLocalDiffeomorphAt (s₀, 0) (by simp)
  have hPt : P ∈ Φ.target := by
    rw [h₀, hΦG hΦ0]
    exact Φ.map_source hΦ0
  set L : ℝ → ℝ × ℝ := fun θ => Φ.invFun (a (Circle.exp θ)) with hL
  have hL0 : L θ₀ = (s₀, 0) := by
    simp only [hL]
    rw [← hP, h₀, hΦG hΦ0]
    exact Φ.left_inv hΦ0
  set U : Set ℝ := (fun θ : ℝ => a (Circle.exp θ)) ⁻¹' Φ.target with hU
  have hUo : IsOpen U := Φ.open_target.preimage ha.continuous
  have hθ₀ : θ₀ ∈ U := hPt
  have hLd : ContDiffOn ℝ 1 L U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (Φ.contMDiffOn_invFun.of_le (by simp)).comp ha.contMDiffOn subset_rfl
  have hLder : ∀ θ ∈ U, HasDerivAt L (deriv L θ) θ := fun θ hθ =>
    ((hLd.contDiffAt (hUo.mem_nhds hθ)).differentiableAt one_ne_zero).hasDerivAt
  have hDc : ContinuousOn (deriv L) U := hLd.continuousOn_deriv_of_isOpen hUo le_rfl
  have hGL : ∀ θ ∈ U, L θ ∈ Φ.source ∧ G (L θ) = a (Circle.exp θ) := fun θ hθ =>
    ⟨Φ.map_target hθ, (hΦG (Φ.map_target hθ)).trans (Φ.right_inv hθ)⟩
  -- the height has a non-zero derivative at the crossing
  have hslope : (deriv L θ₀).2 ≠ 0 := by
    intro hzero
    have hva : velocity a (Circle.exp θ₀) = Isotopy.bandDeriv G (L θ₀) (deriv L θ₀) :=
      hG.velocity_eq ha (hLder θ₀ hθ₀) (by
        filter_upwards [hUo.mem_nhds hθ₀] with θ hθ using (hGL θ hθ).2.symm)
    have hvb : velocity b (Circle.exp s₀) = Isotopy.bandDeriv G (s₀, 0) (1, 0) :=
      hG.velocity_eq hb1 (q := fun s => (s, 0))
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))) (Eventually.of_forall hb)
    rw [hL0] at hva
    apply htr
    have hmul : deriv L θ₀ = (deriv L θ₀).1 • ((1 : ℝ), (0 : ℝ)) :=
      Prod.ext (by simp) (by simp [hzero])
    rw [hva, hvb, hmul, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.im_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, mul_zero]
  -- the height as a chart of the line
  set H : ℝ → ℝ := fun θ => (L θ).2 with hH
  have hHd : ∀ θ ∈ U, HasDerivAt H (deriv L θ).2 θ := fun θ hθ =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ (hLder θ hθ)
  have hHc : ContDiffAt ℝ 1 H θ₀ :=
    contDiffAt_snd.comp θ₀ (hLd.contDiffAt (hUo.mem_nhds hθ₀))
  set f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hslope)
  have hH' : HasFDerivAt H (f' : ℝ →L[ℝ] ℝ) θ₀ := by
    refine (hHd θ₀ hθ₀).hasFDerivAt.congr_fderiv ?_
    ext
    simp [f']
  set e := hHc.toOpenPartialHomeomorph H hH' one_ne_zero
  have he : (e : ℝ → ℝ) = H := hHc.toOpenPartialHomeomorph_coe hH' one_ne_zero
  have he0 : θ₀ ∈ e.source := hHc.mem_toOpenPartialHomeomorph_source hH' one_ne_zero
  have hH0 : H θ₀ = 0 := by simp [hH, hL0]
  have hT0 : e.symm 0 = θ₀ := by rw [← hH0, ← he, e.left_inv he0]
  have h0t : (0 : ℝ) ∈ e.target := by rw [← hH0, ← he]; exact e.map_source he0
  set T := e.symm with hT
  set σ : ℝ → ℝ := fun t => (L (T t)).1 with hσ
  -- a neighbourhood of the parameter on which everything is defined
  set W : Set ℝ := e.source ∩ {θ | θ ∈ U ∧ (deriv L θ).2 ≠ 0} with hW
  have hW₀ : W ∈ 𝓝 θ₀ := inter_mem (e.open_source.mem_nhds he0)
    ((hUo.eventually_mem hθ₀).and
      ((continuous_snd.continuousAt.comp (hDc.continuousAt (hUo.mem_nhds hθ₀))).eventually_ne
        hslope))
  -- the parameters of the points of the curve near the crossing
  have hA : IsEmbedding a :=
    ((isQuotientMap_exp.continuous_iff.2 ha.continuous).isClosedEmbedding hinj).isEmbedding
  have hN : Circle.exp '' W ∈ 𝓝 (Circle.exp θ₀) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.image_mem_nhds hW₀
  rw [hA.nhds_eq_comap, mem_comap] at hN
  obtain ⟨V, hV, hVW⟩ := hN
  have hbox : ∀ᶠ p in 𝓝 (s₀, (0 : ℝ)), G p ∈ V ∧ p ∈ Φ.source :=
    (hG.contMDiff.continuous.continuousAt.eventually_mem (by rw [← h₀]; exact hV)).and
      (Φ.open_source.mem_nhds hΦ0)
  obtain ⟨ε₀, hε₀, hbox⟩ := Metric.eventually_nhds_iff.1 hbox
  set ε := min δ ε₀
  have hε : 0 < ε := lt_min hδ hε₀
  set C := |(deriv L θ₀).1 / (deriv L θ₀).2| + 1
  have hTc : ContinuousAt T 0 := e.continuousAt_symm h0t
  have hdc : ∀ θ ∈ W, ContinuousAt (fun θ => (deriv L θ).1 / (deriv L θ).2) θ := fun θ hθ =>
    have hd := hDc.continuousAt (hUo.mem_nhds hθ.2.1)
    (continuous_fst.continuousAt.comp hd).div (continuous_snd.continuousAt.comp hd) hθ.2.2
  have hW₀' : θ₀ ∈ W := mem_of_mem_nhds hW₀
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ e.target ∧ T t ∈ W ∧ |σ t - s₀| < ε ∧ |t| < ε ∧
      |(deriv L (T t)).1 / (deriv L (T t)).2| < C := by
    refine (e.open_target.eventually_mem h0t).and
      (((hTc.tendsto.eventually_mem (hT0.symm ▸ hW₀))).and (?_ : ∀ᶠ t in 𝓝 (0 : ℝ), _))
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine ContinuousAt.eventually_lt ?_ continuousAt_const
        (by simp [hσ, hT0, hL0, hε])
      exact ((continuous_fst.continuousAt.comp
        (ContinuousAt.comp_of_eq (hLder θ₀ hθ₀).continuousAt hTc hT0)).sub
          continuousAt_const).abs
    · exact continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
    · refine ContinuousAt.eventually_lt ?_ continuousAt_const (by simp [hT0, C])
      exact (ContinuousAt.comp_of_eq (hdc θ₀ hW₀') hTc hT0).abs
  obtain ⟨r₀, hr₀, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have hmem : ∀ t ∈ Ioo (-min r₀ 1) (min r₀ 1), t ∈ e.target ∧ T t ∈ W ∧ |σ t - s₀| < ε ∧
      |t| < ε ∧ |(deriv L (T t)).1 / (deriv L (T t)).2| < C := fun t ht => hnear (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left r₀ 1])
  have hLT : ∀ t ∈ Ioo (-min r₀ 1) (min r₀ 1), L (T t) = (σ t, t) := fun t ht =>
    Prod.ext rfl (show H (T t) = t by rw [← he]; exact e.right_inv (hmem t ht).1)
  have hσd : ∀ t ∈ Ioo (-min r₀ 1) (min r₀ 1),
      HasDerivAt σ ((deriv L (T t)).1 / (deriv L (T t)).2) t := by
    intro t ht
    obtain ⟨htt, ⟨-, hU', hne⟩, -⟩ := hmem t ht
    have hd : HasDerivAt T ((deriv L (T t)).2)⁻¹ t :=
      e.hasDerivAt_symm htt hne (he ▸ hHd _ hU')
    have h1 : HasDerivAt (fun θ => (L θ).1) (deriv L (T t)).1 (T t) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ (hLder _ hU')
    simpa [hσ, div_eq_mul_inv, Function.comp_def] using h1.comp t hd
  refine ⟨σ, ε, ⟨hε, min_le_left _ _⟩, min r₀ 1, ⟨lt_min hr₀ one_pos, min_le_right _ _⟩, C,
    by simp [hσ, hT0, hL0], fun t ht => ?_, fun t ht => ?_, fun p hp1 hp2 hp => ?_,
    fun t ht u hu => ?_⟩
  · obtain ⟨-, ⟨-, hU', -⟩, h1, -, h2⟩ := hmem t ht
    refine ⟨h1, (hσd t ht).differentiableAt, by rw [(hσd t ht).deriv]; exact h2.le,
      Circle.exp (T t), ?_⟩
    rw [← hLT t ht, (hGL _ hU').2]
  · refine (ContinuousAt.congr
      (f := fun t => (deriv L (T t)).1 / (deriv L (T t)).2) ?_ ?_).continuousWithinAt
    · exact ContinuousAt.comp (g := fun θ => (deriv L θ).1 / (deriv L θ).2)
        (hdc _ (hmem t ht).2.1) (e.continuousAt_symm (hmem t ht).1)
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht' using (hσd t' ht').deriv.symm
  · have ht : p.2 ∈ Ioo (-min r₀ 1) (min r₀ 1) := abs_lt.1 hp2
    obtain ⟨hGV, hps⟩ := hbox (y := p) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (hp1.trans_le (min_le_right _ _))
        ((hmem _ ht).2.2.2.1.trans_le (min_le_right _ _)))
    obtain ⟨u, hu⟩ := hp
    obtain ⟨θ, ⟨hθs, hθU, -⟩, rfl⟩ := hVW (show a u ∈ V from hu.symm ▸ hGV)
    have ep : L θ = p := by
      simp only [hL, hu, hΦG hps]
      exact Φ.left_inv hps
    have e' : T p.2 = θ := by
      rw [← ep, show (L θ).2 = e θ from (congrFun he θ).symm]
      exact e.left_inv hθs
    simp only [hσ, e', ep]
  · obtain ⟨-, ⟨-, hU', hne⟩, -⟩ := hmem t ht
    obtain rfl : Circle.exp (T t) = u := hinj (by rw [hu, ← hLT t ht, (hGL _ hU').2])
    refine ⟨fun φ => L (T t + φ), (deriv L (T t)).2, hne, ?_, by simp [hLT t ht], ?_⟩
    · rw [(hσd t ht).deriv, mul_div_cancel₀ _ hne]
      have h1 := hLder _ hU'
      rw [show T t = T t + 0 from (add_zero _).symm] at h1
      simpa using HasDerivAt.comp_const_add (T t) 0 h1
    · have hc : ContinuousAt (fun φ : ℝ => T t + φ) 0 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (by simpa using hUo.mem_nhds hU')] with φ hφ
      rw [← Circle.exp_add]
      exact (hGL _ hφ).2.symm

end FloerAnalysis.HS
