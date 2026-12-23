/-
A height function on a Riemann surface with prescribed zero set and exactly quadratic critical
points.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionMorse
import Canon.Lemmas.FloerAnalysis.IND.RegionQuadratic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Height functions

A non-negative smooth function on a compact Riemann surface without critical points near its
zero set, the zeros apart, agrees near that set with one that has finitely many further critical
points, at each of which it is exactly a constant plus or minus two squares in a chart.

## Main results

* `FloerAnalysis.RegionIndex.exists_height`.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The signs of the squares in the three normal forms. -/
def IsSignPair (ε₁ ε₂ : ℝ) : Prop :=
  (ε₁, ε₂) = (1, 1) ∨ (ε₁, ε₂) = (-1, -1) ∨ (ε₁, ε₂) = (1, -1)

/-- A chart in which the function is a constant plus or minus two squares about the point. -/
def IsQuadraticAt (f : S → ℝ) (p : S) (ψ : OpenPartialHomeomorph S ℂ) (ε₁ ε₂ : ℝ) : Prop :=
  ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ ψ.source ∧ ψ p = 0 ∧ IsSignPair ε₁ ε₂ ∧
    ∀ x ∈ ψ.source, f x = f p + ε₁ * (ψ x).re ^ 2 + ε₂ * (ψ x).im ^ 2

omit [RiemannSurface S] in
/-- A function subtracted inside finitely many disjoint compact discs leaves the outside
unchanged, and subtracts a smooth function. -/
theorem contMDiff_sub_indicator [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {p : S} {e : ℂ → ℝ}
    {c : ℂ} {r : ℝ} (hball : closedBall c r ⊆ (chartAt ℂ p).target)
    {U : Set ℂ} (hU : IsOpen U) (hUball : closedBall c r ⊆ U) (he : ContDiffOn ℝ ∞ e U)
    (hzero : ∀ z, r ≤ dist z c → e z = 0) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      ((chartAt ℂ p).source.indicator fun x => e (chartAt ℂ p x)) := by
  set φ := chartAt ℂ p with hφ
  intro x
  by_cases hx : x ∈ φ.source ∧ φ x ∈ closedBall c r
  · have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (e ∘ φ) x :=
      (he.contDiffAt (hU.mem_nhds (hUball hx.2))).contMDiffAt.comp x
        ((contMDiffOn_chart (x := p)).contMDiffAt (φ.open_source.mem_nhds hx.1))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx.1] with y hy
    simp [indicator_of_mem hy]
  · have hK : IsClosed (φ.symm '' closedBall c r) :=
      ((isCompact_closedBall c r).image_of_continuousOn (φ.continuousOn_symm.mono hball)).isClosed
    have hxK : x ∉ φ.symm '' closedBall c r := by
      rintro ⟨z, hz, rfl⟩
      exact hx ⟨φ.map_target (hball hz), by rwa [φ.right_inv (hball hz)]⟩
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hys : y ∈ φ.source
    · rw [indicator_of_mem hys]
      exact hzero _ (le_of_not_gt fun hlt => hy ⟨φ y, hlt.le, φ.left_inv hys⟩)
    · rw [indicator_of_notMem hys]

/-- **The height function.** -/
theorem exists_height [CompactSpace S] {g : S → ℝ} (hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g)
    (hg0 : ∀ x, 0 ≤ g x) {K : Set S} (hK : ∀ x, g x = 0 ↔ x ∈ K) {N : Set S} (hN : IsOpen N)
    (hKN : K ⊆ N) (hcrit : ∀ x ∈ N, x ∉ K → chartGradient g x ≠ 0) :
    ∃ (W : Set S) (f : S → ℝ) (C : Finset S) (ψ : S → OpenPartialHomeomorph S ℂ)
      (ε₁ ε₂ : S → ℝ), IsOpen W ∧ K ⊆ W ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ W, f x = g x) ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, f x = 0 ↔ x ∈ K) ∧ (∀ p ∈ C, p ∉ K) ∧
      (∀ x ∉ K, chartGradient f x = 0 ↔ x ∈ C) ∧
      ∀ p ∈ C, IsQuadraticAt f p (ψ p) (ε₁ p) (ε₂ p) := by
  classical
  have hKc : IsClosed K := by
    have : K = g ⁻¹' {0} := by ext x; simp [hK]
    rw [this]
    exact isClosed_singleton.preimage hg.continuous
  obtain ⟨W, f, hW, hKW, hf, hfg, hf0, hfK, hfW, hreg⟩ := exists_morse hg hg0 hK hN hKN hcrit
  obtain ⟨W', hW', hKW', hW'W⟩ := normal_exists_closure_subset hKc hW hKW
  have hfin : {x ∈ W'ᶜ | chartGradient f x = 0}.Finite := finite_critical hf hW'.isClosed_compl
    fun x hx h0 => hreg x (fun h => hx (hKW' h)) h0
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ x ∉ K ∧ chartGradient f x = 0 := fun x => by
    rw [hfin.mem_toFinset]
    refine ⟨fun h => ⟨fun hx => h.1 (hKW' hx), h.2⟩, fun h => ⟨fun hx => ?_, h.2⟩⟩
    exact hfW x (hW'W (subset_closure hx)) h.1 h.2
  set C := hfin.toFinset with hC
  obtain ⟨O₁, hO₁, hO₁disj⟩ := Set.Finite.t2_separation C.finite_toSet
  -- the data at one critical point
  have hdata : ∀ p : S, p ∈ C → ∃ (r : ℝ) (β : ℂ → ℝ), 0 < r ∧ ContDiff ℝ ∞ β ∧
      (∀ z, dist z (chartAt ℂ p p) ≤ r / 2 → β z = 1) ∧
      (∀ z, r ≤ dist z (chartAt ℂ p p) → β z = 0) ∧
      (∀ z ∈ closedBall (chartAt ℂ p p) r, z ∈ (chartAt ℂ p).target ∧
        (chartAt ℂ p).symm z ∈ O₁ p ∧ (chartAt ℂ p).symm z ∉ closure W') ∧
      ∀ z ∈ closedBall (chartAt ℂ p p) r,
        0 < (f ∘ (chartAt ℂ p).symm) z -
          β z * higherTerms (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) z ∧
        (z ≠ chartAt ℂ p p → fderiv ℝ (fun w => (f ∘ (chartAt ℂ p).symm) w -
          β w * higherTerms (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) w) z ≠ 0) := by
    intro p hp
    obtain ⟨hpK, hp0⟩ := (hmem p).1 hp
    set φ := chartAt ℂ p with hφ
    have hps := mem_chart_source ℂ p
    have hpW : p ∉ closure W' := fun h => hfW p (hW'W h) hpK hp0
    set V := O₁ p ∩ (closure W')ᶜ with hV
    have hVo : IsOpen V := (hO₁ p).2.inter isClosed_closure.isOpen_compl
    have hGc := contDiffOn_comp_symm (n := ⊤) hf.contMDiffOn (U := V) (chartAt_mem p)
    have hmem' : φ p ∈ φ.target ∩ φ.symm ⁻¹' V :=
      ⟨φ.map_source hps, by rw [mem_preimage, φ.left_inv hps]; exact ⟨(hO₁ p).1, hpW⟩⟩
    have h1 : fderiv ℝ (f ∘ φ.symm) (φ p) = 0 := dualVector_eq_zero.1 hp0
    have hpos : 0 < (f ∘ φ.symm) (φ p) := by
      simp only [Function.comp_apply, φ.left_inv hps]
      exact (hf0 p).lt_of_ne fun h => hpK ((hfK p).1 h.symm)
    obtain ⟨r, ⟨β, hβ, hβ1, hβ0, hsub, hprop⟩, hr⟩ := ((eventually_cutOff
      (φ.isOpen_inter_preimage_symm hVo) hmem' hGc h1 (hreg p hpK hp0) hpos).and
        self_mem_nhdsWithin).exists
    exact ⟨r, β, hr, hβ, hβ1, hβ0,
      fun z hz => ⟨(hsub hz).1, (hsub hz).2.1, (hsub hz).2.2⟩, hprop⟩
  choose! r β hr hβ hβ1 hβ0 hsub hprop using hdata
  -- the correction at one point
  set term : S → S → ℝ := fun p => (chartAt ℂ p).source.indicator fun x =>
    β p (chartAt ℂ p x) * higherTerms (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) (chartAt ℂ p x)
    with hterm
  set F : S → ℝ := fun x => f x - ∑ p ∈ C, term p x with hF
  have hterm0 : ∀ p ∈ C, ∀ x, (x ∉ O₁ p ∨ x ∈ closure W') → term p x = 0 := by
    intro p hp x hx
    by_cases hxs : x ∈ (chartAt ℂ p).source
    · rw [hterm]
      simp only [indicator_of_mem hxs]
      rw [hβ0 p hp _ (le_of_not_gt fun hlt => ?_), zero_mul]
      have h := hsub p hp _ hlt.le
      rw [(chartAt ℂ p).left_inv hxs] at h
      exact hx.elim (fun h' => h' h.2.1) h.2.2
    · rw [hterm]; simp only [indicator_of_notMem hxs]
  have htermz : ∀ p ∈ C, ∀ x ∈ (chartAt ℂ p).source,
      r p ≤ dist (chartAt ℂ p x) (chartAt ℂ p p) → term p x = 0 := fun p hp x hxs h => by
    rw [hterm]; simp only [indicator_of_mem hxs]; rw [hβ0 p hp _ h, zero_mul]
  have hGdiff : ∀ p, ContDiffOn ℝ ∞ (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p).target := fun p =>
    (contDiffOn_comp_symm (n := ⊤) hf.contMDiffOn (U := univ) (chartAt_mem p)).mono
      fun z hz => ⟨hz, trivial⟩
  have hsm : ∀ p ∈ C, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (term p) := by
    intro p hp
    have he : ContDiffOn ℝ ∞ (fun z => β p z * higherTerms (f ∘ (chartAt ℂ p).symm)
        (chartAt ℂ p p) z) (chartAt ℂ p).target := by
      refine (hβ p hp).contDiffOn.mul (((hGdiff p).sub contDiffOn_const).sub ?_)
      have hs : ContDiff ℝ ∞ fun z : ℂ => z - chartAt ℂ p p := contDiff_id.sub contDiff_const
      exact (contDiff_const.mul (((contDiff_const (c := fderiv ℝ
        (fderiv ℝ (f ∘ (chartAt ℂ p).symm)) (chartAt ℂ p p))).clm_apply hs).clm_apply hs)).contDiffOn
    exact contMDiff_sub_indicator (e := fun z => β p z * higherTerms (f ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p p) z) (fun z hz => (hsub p hp z hz).1) (chartAt ℂ p).open_target
      (fun z hz => (hsub p hp z hz).1) he fun z hz => by simp [hβ0 p hp z hz]
  have hFsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F := hf.sub (contMDiff_finsetSum hsm)
  -- on one separating set only one term is not zero
  have hone : ∀ p ∈ C, ∀ x ∈ O₁ p, F x = f x - term p x := fun p hp x hx => by
    simp only [hF]
    rw [Finset.sum_eq_single_of_mem p hp fun q hq hqp => hterm0 q hq x (Or.inl fun hxq => ?_)]
    exact disjoint_left.1 (hO₁disj hq hp hqp) hxq hx
  -- the discs
  set D : S → Set S := fun p => (chartAt ℂ p).source ∩
    chartAt ℂ p ⁻¹' closedBall (chartAt ℂ p p) (r p) with hD
  have hDO : ∀ p ∈ C, D p ⊆ O₁ p := fun p hp x hx => by
    have h := (hsub p hp _ hx.2).2.1
    rwa [(chartAt ℂ p).left_inv hx.1] at h
  have houtside : ∀ x, (∀ p ∈ C, x ∉ D p) →
      ∀ᶠ y in 𝓝 x, ∑ p ∈ C, term p y = 0 := by
    intro x hx
    have hcl : ∀ p ∈ C, IsClosed (D p) := fun p hp => by
      have : D p = (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p) :=
        Subset.antisymm (fun y hy => ⟨_, hy.2, (chartAt ℂ p).left_inv hy.1⟩) (by
          rintro _ ⟨z, hz, rfl⟩
          have ht := (hsub p hp z hz).1
          exact ⟨(chartAt ℂ p).map_target ht, by rwa [mem_preimage, (chartAt ℂ p).right_inv ht]⟩)
      rw [this]
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt ℂ p).continuousOn_symm.mono fun z hz => (hsub p hp z hz).1)).isClosed
    have : ∀ᶠ y in 𝓝 x, ∀ p ∈ C, y ∉ D p :=
      C.eventually_all.2 fun p hp => (hcl p hp).isOpen_compl.mem_nhds (hx p hp)
    filter_upwards [this] with y hy
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hys : y ∈ (chartAt ℂ p).source
    · exact htermz p hp y hys (le_of_not_gt fun hlt => hy p hp ⟨hys, hlt.le⟩)
    · rw [hterm]; simp only [indicator_of_notMem hys]
  -- the properties inside and outside the discs
  have hin : ∀ p ∈ C, ∀ x ∈ D p, F x = (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) -
      β p (chartAt ℂ p x) * higherTerms (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)
        (chartAt ℂ p x) := fun p hp x hx => by
    rw [hone p hp x (hDO p hp hx), hterm]
    simp only [indicator_of_mem hx.1, Function.comp_apply, (chartAt ℂ p).left_inv hx.1]
  have hcenter : ∀ p ∈ C, F p = f p := fun p hp => by
    rw [hone p hp p (hO₁ p).1, hterm]
    simp [higherTerms]
  have hpos : ∀ x, 0 ≤ F x ∧ (F x = 0 ↔ x ∈ K) := by
    intro x
    by_cases hx : ∃ p ∈ C, x ∈ D p
    · obtain ⟨p, hp, hxD⟩ := hx
      have h := (hprop p hp _ hxD.2).1
      rw [← hin p hp x hxD] at h
      refine ⟨h.le, ⟨fun h0 => absurd h0 h.ne', fun hxK => absurd ?_ (hsub p hp _ hxD.2).2.2⟩⟩
      rw [(chartAt ℂ p).left_inv hxD.1]
      exact subset_closure (hKW' hxK)
    · push Not at hx
      rw [hF]
      simp only [(houtside x hx).self_of_nhds, sub_zero]
      exact ⟨hf0 x, hfK x⟩
  have hcritiff : ∀ x ∉ K, chartGradient F x = 0 ↔ x ∈ C := by
    intro x hxK
    by_cases hx : ∃ p ∈ C, x ∈ D p
    · obtain ⟨p, hp, hxD⟩ := hx
      set φ := chartAt ℂ p with hφ
      have hev : F ∘ φ.symm =ᶠ[𝓝 (φ x)] fun w => (f ∘ φ.symm) w -
          β p w * higherTerms (f ∘ φ.symm) (φ p) w := by
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hxD.1),
          (φ.continuousAt_symm (φ.map_source hxD.1)).preimage_mem_nhds
            ((hO₁ p).2.mem_nhds (by rw [φ.left_inv hxD.1]; exact hDO p hp hxD))] with w hw hwO
        simp only [Function.comp_apply, hone p hp _ hwO]
        rw [hterm]
        simp only [indicator_of_mem (show φ.symm w ∈ (chartAt ℂ p).source from φ.map_target hw)]
        rw [← hφ, φ.right_inv hw]
      have hd := differentiableAt_comp_symm ((hFsm x).of_le (by simp)) (chartAt_mem p) hxD.1
      rw [chartGradient_eq (chartAt_mem p) hxD.1 hd, mul_eq_zero, dualVector_eq_zero,
        hev.fderiv_eq, map_eq_zero, or_iff_right (toChart_ne_zero (chartAt_mem p) hxD.1)]
      constructor
      · intro h0
        have : φ x = φ p := by
          by_contra hne
          exact (hprop p hp _ hxD.2).2 hne h0
        rw [φ.injOn hxD.1 (mem_chart_source ℂ p) this]
        exact hp
      · intro hxC
        obtain rfl : x = p := by
          by_contra hne
          exact disjoint_left.1 (hO₁disj hxC hp hne) (hO₁ x).1 (hDO p hp hxD)
        have h1 : fderiv ℝ (f ∘ φ.symm) (φ x) = 0 := dualVector_eq_zero.1 ((hmem x).1 hp).2
        -- near the centre the function is the quadratic part
        have hq : (fun w => (f ∘ φ.symm) w - β x w * higherTerms (f ∘ φ.symm) (φ x) w) =ᶠ[𝓝 (φ x)]
            fun w => (f ∘ φ.symm) (φ x) +
              2⁻¹ * fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ x) (w - φ x) (w - φ x) := by
          filter_upwards [closedBall_mem_nhds (φ x) (half_pos (hr x hp))] with w hw
          rw [hβ1 x hp w hw, higherTerms]
          ring
        rw [hq.fderiv_eq]
        have hs : HasFDerivAt (fun w : ℂ => w - φ x) (ContinuousLinearMap.id ℝ ℂ) (φ x) :=
          (hasFDerivAt_id (φ x)).sub_const (φ x)
        have h := ((fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ x)).hasFDerivAt_of_bilinear hs hs).const_mul
          (2⁻¹ : ℝ) |>.const_add ((f ∘ φ.symm) (φ x))
        rw [h.fderiv]
        ext v
        simp
    · push Not at hx
      have hev : F =ᶠ[𝓝 x] f := (houtside x hx).mono fun y hy => by
        simp only [hF, hy, sub_zero]
      rw [chartGradient_congr hev, hmem]
      exact ⟨fun h => ⟨hxK, h⟩, And.right⟩
  -- the charts
  have hchart : ∀ p, ∃ (ψ : OpenPartialHomeomorph S ℂ) (ε₁ ε₂ : ℝ),
      p ∈ C → IsQuadraticAt F p ψ ε₁ ε₂ := by
    intro p
    by_cases hp : p ∈ C
    swap
    · exact ⟨chartAt ℂ p, 1, 1, fun h => absurd h hp⟩
    obtain ⟨hpK, hp0⟩ := (hmem p).1 hp
    set φ := chartAt ℂ p with hφ
    set G := f ∘ φ.symm with hG
    have hps := mem_chart_source ℂ p
    have hGc : ContDiffAt ℝ ∞ G (φ p) :=
      (hGdiff p).contDiffAt (φ.open_target.mem_nhds (φ.map_source hps))
    set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ G) (φ p) with hB
    have hsym : ∀ u v, B u v = B v u := fun u v => by
      simp only [hB, smul_apply, smul_eq_mul]
      rw [(hGc.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : ℕ∞ω) ≤ ∞))) u v]
    obtain ⟨L, ε₁, ε₂, hε, hL⟩ := exists_diagonal hsym fun u hu => by
      obtain ⟨v, hv⟩ := hreg p hpK hp0 u hu
      exact ⟨v, by simpa [hB] using hv⟩
    set T : ℂ ≃ₜ ℂ := (Homeomorph.subRight (φ p)).trans L.toHomeomorph with hT
    set ψ : OpenPartialHomeomorph S ℂ :=
      (φ.trans T.toOpenPartialHomeomorph).restrOpen
        (φ.source ∩ φ ⁻¹' ball (φ p) (r p / 2))
        (φ.isOpen_inter_preimage isOpen_ball) with hψ
    have hψsub : ψ.source ⊆ φ.source ∩ φ ⁻¹' ball (φ p) (r p / 2) := fun x hx => hx.2
    have hψmem : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := by
      refine ψ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · refine ContMDiffOn.comp (g := fun z : ℂ => L (z - φ p))
          ((L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn (s := univ))
          ((contMDiffOn_chart (x := p)).mono fun x hx => (hψsub hx).1) (fun _ _ => mem_univ _)
      · refine ContMDiffOn.comp (g := φ.symm) (contMDiffOn_chart_symm (x := p))
          (((L.symm.contDiff.add (contDiff_const (c := φ p)))).contMDiff.contMDiffOn) ?_
          |>.congr fun z hz => ?_
        · intro z hz
          have h := ψ.map_target hz
          have h2 : L.symm z + φ p ∈ φ.target := by
            have := hz.1.2
            simpa [hT] using this
          exact h2
        · simp [hψ, hT]
    refine ⟨ψ, ε₁, ε₂, fun _ => ⟨hψmem, ⟨⟨hps, mem_univ _⟩, hps, ?_⟩, ?_, hε, fun x hx => ?_⟩⟩
    · simp [half_pos (hr p hp)]
    · simp [hψ, hT]
    · obtain ⟨hxs, hxb⟩ := hψsub hx
      have hxD : x ∈ D p := ⟨hxs, le_trans (le_of_lt hxb) (half_le_self (hr p hp).le)⟩
      rw [hcenter p hp, hin p hp x hxD, hβ1 p hp _ (le_of_lt hxb)]
      have h := hL (φ x - φ p)
      simp only [hB, smul_apply, smul_eq_mul] at h
      have hψx : ψ x = L (φ x - φ p) := by simp [hψ, hT]
      rw [hψx]
      simp only [higherTerms, ← hφ, ← hG, one_mul]
      have hGp : G (φ p) = f p := by simp [hG, φ.left_inv hps]
      linarith
  choose ψ ε₁ ε₂ hquad using hchart
  refine ⟨W', F, C, ψ, ε₁, ε₂, hW', hKW', hFsm, fun x hx => ?_, fun x => (hpos x).1,
    fun x => (hpos x).2, fun p hp => ((hmem p).1 hp).1, hcritiff, fun p hp => hquad p hp⟩
  simp only [hF]
  rw [Finset.sum_eq_zero fun p hp => hterm0 p hp x (Or.inr (subset_closure hx)), sub_zero]
  exact hfg x (hW'W (subset_closure hx))

end RegionIndex

end FloerAnalysis

end
