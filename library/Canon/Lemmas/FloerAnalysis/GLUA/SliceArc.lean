/-
Arcs of constrained zeros and the charts of the orbit space that they give.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Slices of a moduli space of dimension two

Near a regular zero with a two-dimensional kernel, the zeros on which a functional not vanishing
on the kernel keeps its value form an arc.  When the zeros read the disks near a disk and the
functional is a centre, which nearby disks reach by exactly one small translation, this arc is a
slice of the translations and gives a chart of the orbit space.

## Main results

* `FloerAnalysis.GLUA.exists_constrained_arc`: the arc.
* `FloerAnalysis.GLUA.exists_slice`: the arc as a slice of an action of the real numbers.
* `FloerAnalysis.GLUA.exists_chart_of_regular`: the chart of the orbit space.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace FloerAnalysis.GLUA

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- The zeros near a regular zero with two-dimensional kernel that lie on the hyperplane of a
functional not vanishing on the kernel form an arc. -/
theorem exists_constrained_arc {U : Set W} (hU : IsOpen U) {N : W → L} (hN : ContDiffOn ℝ 1 N U)
    {ξ₀ : W} (hξ₀ : ξ₀ ∈ U) (h₀ : N ξ₀ = 0) (hsurj : Function.Surjective (fderiv ℝ N ξ₀))
    (hdim : Module.finrank ℝ (fderiv ℝ N ξ₀).ker = 2) {l : W →L[ℝ] ℝ} {k : W}
    (hk : fderiv ℝ N ξ₀ k = 0) (hl : l k ≠ 0) :
    ∃ γ : ℝ → W, ∃ a > 0, ContinuousOn γ (Icc (-a) a) ∧ γ 0 = ξ₀ ∧ InjOn γ (Icc (-a) a) ∧
      (∀ r ∈ Icc (-a) a, γ r ∈ U ∧ N (γ r) = 0 ∧ l (γ r - ξ₀) = 0) ∧
      ∀ δ > 0, ∀ᶠ x in 𝓝 ξ₀, N x = 0 → l (x - ξ₀) = 0 → ∃ r, |r| ≤ δ ∧ γ r = x := by
  set D := fderiv ℝ N ξ₀ with hD
  let F : W → L × ℝ := fun x => (N x, l (x - ξ₀))
  have hF : ContDiffOn ℝ 1 F U :=
    hN.prodMk ((l.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hd : fderiv ℝ F ξ₀ = D.prod l := by
    have h1 : HasFDerivAt N D ξ₀ :=
      ((hN.contDiffAt (hU.mem_nhds hξ₀)).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun x => l (x - ξ₀)) l ξ₀ := by
      simpa [Function.comp_def] using! l.hasFDerivAt.comp ξ₀ ((hasFDerivAt_id ξ₀).sub_const ξ₀)
    exact (h1.prodMk h2).fderiv
  have hrange : (fderiv ℝ F ξ₀).range = ⊤ := by
    rw [hd]
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨w, hw⟩ := hsurj y.1
    refine ⟨w + ((y.2 - l w) / l k) • k, Prod.ext ?_ ?_⟩
    · show D (w + _ • k) = y.1
      rw [map_add, map_smul, hk, smul_zero, add_zero, hw]
    · show l (w + _ • k) = y.2
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, add_sub_cancel]
  -- the kernel is a line
  set K := (fderiv ℝ F ξ₀).ker with hK
  have hKD : ∀ x, x ∈ K ↔ D x = 0 ∧ l x = 0 := fun x => by
    rw [hK, hd, LinearMap.mem_ker]
    exact Prod.mk_eq_zero
  have : Module.Finite ℝ D.ker := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let m : D.ker →ₗ[ℝ] ℝ := (l : W →ₗ[ℝ] ℝ).comp D.ker.subtype
  have hm : m.range = ⊤ := LinearMap.range_eq_top.2 fun y =>
    ⟨(y / l k) • ⟨k, hk⟩, by
      show l ((y / l k) • k) = y
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hl]⟩
  have hle : K ≤ D.ker := fun x hx => ((hKD x).1 hx).1
  have hm1 : Module.finrank ℝ m.ker = 1 := by
    have h := m.finrank_range_add_finrank_ker
    rw [hm, finrank_top, Module.finrank_self, hdim] at h
    omega
  have he : K.comap D.ker.subtype = m.ker := by
    ext x
    show (x : W) ∈ K ↔ m x = 0
    rw [hKD]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have hK1 : Module.finrank ℝ K = 1 := by
    rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, he, hm1]
  have : FiniteDimensional ℝ K := Module.finite_of_finrank_pos (by rw [hK1]; norm_num)
  obtain ⟨Φ, hξΦ, hsub, -, -, hfst, hΦ0, -⟩ := exists_straightening one_ne_zero hU hF hξ₀ hrange
    (Submodule.ClosedComplemented.of_finiteDimensional _)
  let e : K ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_self]; exact hK1)
  have hF0 : F ξ₀ = 0 := by simp [F, h₀]
  rw [hF0] at hΦ0
  let γ : ℝ → W := fun r => Φ.symm ((0 : L × ℝ), e.symm r)
  have hi : Continuous fun r : ℝ => ((0 : L × ℝ), e.symm r) := by fun_prop
  have h0t : ((0 : L × ℝ), e.symm 0) ∈ Φ.target := by
    rw [map_zero, ← hΦ0]; exact Φ.map_source hξΦ
  have hT : (fun r : ℝ => ((0 : L × ℝ), e.symm r)) ⁻¹' Φ.target ∈ 𝓝 (0 : ℝ) :=
    hi.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds h0t)
  obtain ⟨a, ha, hsubT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsubT
  refine ⟨γ, a, ha, Φ.continuousOn_symm.comp hi.continuousOn hsubT, ?_, ?_, fun r hr => ?_, ?_⟩
  · show Φ.symm ((0 : L × ℝ), e.symm 0) = ξ₀
    rw [map_zero, ← hΦ0, Φ.left_inv hξΦ]
  · intro r hr r' hr' h
    exact e.symm.injective (congrArg Prod.snd (Φ.symm.injOn (hsubT hr) (hsubT hr') h))
  · have hs : γ r ∈ Φ.source := Φ.map_target (hsubT hr)
    have h := hfst _ hs
    rw [Φ.right_inv (hsubT hr)] at h
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h.symm
    exact ⟨hsub hs, h1, h2⟩
  · intro δ hδ
    have hc : ContinuousAt (fun x => e (Φ x).2) ξ₀ :=
      e.continuous.continuousAt.comp (continuousAt_snd.comp (Φ.continuousAt hξΦ))
    have hz : e (Φ ξ₀).2 = 0 := by rw [hΦ0]; exact map_zero e
    have hball : (fun x => e (Φ x).2) ⁻¹' Metric.closedBall 0 δ ∈ 𝓝 ξ₀ :=
      hc.preimage_mem_nhds (by rw [hz]; exact Metric.closedBall_mem_nhds _ hδ)
    filter_upwards [Φ.open_source.mem_nhds hξΦ, hball] with x hx hxδ hNx hlx
    refine ⟨e (Φ x).2, by simpa [Real.norm_eq_abs] using hxδ, ?_⟩
    have hpair : Φ x = ((0 : L × ℝ), (Φ x).2) :=
      Prod.ext ((hfst x hx).trans (Prod.mk_eq_zero.2 ⟨hNx, hlx⟩)) rfl
    show Φ.symm ((0 : L × ℝ), e.symm (e (Φ x).2)) = x
    rw [e.symm_apply_apply, ← hpair, Φ.left_inv hx]

/-- The constrained arc as a slice of an action `tr` of the real numbers: `rd` reads the points
near `u₀` as zeros, `mk` realises zeros as points, and the constraint `c`, which is the functional
on the zeros, vanishes at exactly one small translate of every nearby point. -/
theorem exists_slice {U : Set W} (hU : IsOpen U) {N : W → L} (hN : ContDiffOn ℝ 1 N U)
    {ξ₀ : W} (hξ₀ : ξ₀ ∈ U) (h₀ : N ξ₀ = 0) (hsurj : Function.Surjective (fderiv ℝ N ξ₀))
    (hdim : Module.finrank ℝ (fderiv ℝ N ξ₀).ker = 2) {l : W →L[ℝ] ℝ} {k : W}
    (hk : fderiv ℝ N ξ₀ k = 0) (hl : l k ≠ 0)
    {A : Type*} [TopologicalSpace A] {tr : ℝ → A → A}
    (htr : Continuous fun p : ℝ × A => tr p.1 p.2) (htr0 : ∀ u, tr 0 u = u) {u₀ : A}
    {mk : W → A} (hmk : ContinuousOn mk {x | x ∈ U ∧ N x = 0}) (hmk₀ : mk ξ₀ = u₀)
    {rd : A → W} (hrd : Tendsto rd (𝓝 u₀) (𝓝 ξ₀))
    (hread : ∀ᶠ v in 𝓝 u₀, rd v ∈ U ∧ N (rd v) = 0 ∧ mk (rd v) = v)
    (hinj : InjOn mk {x | x ∈ U ∧ N x = 0})
    {c : A → ℝ} (hc : ∀ x ∈ U, N x = 0 → c (mk x) = l (x - ξ₀))
    (huniq : ∃ η > 0, ∀ᶠ v in 𝓝 u₀, ∀ τ, |τ| < η → c v = 0 → c (tr τ v) = 0 → τ = 0)
    (hexist : ∀ μ > 0, ∀ᶠ v in 𝓝 u₀, ∃ τ, |τ| < μ ∧ c (tr τ v) = 0) :
    ∃ g : ℝ → A, ∃ a > 0, ∃ η > 0, ContinuousOn g (Icc (-a) a) ∧ g 0 = u₀ ∧
      (∀ r ∈ Icc (-a) a, ∀ r' ∈ Icc (-a) a, ∀ τ, |τ| < η → tr τ (g r) = g r' → r = r') ∧
      ∀ δ > 0, ∀ᶠ w in 𝓝 u₀, ∃ r τ, |r| ≤ δ ∧ tr τ w = g r := by
  obtain ⟨γ, a, ha, hγ, hγ0, hγinj, hγZ, hγcover⟩ :=
    exists_constrained_arc hU hN hξ₀ h₀ hsurj hdim hk hl
  obtain ⟨η, hη, huv⟩ := huniq
  have hZ : MapsTo γ (Icc (-a) a) {x | x ∈ U ∧ N x = 0} :=
    fun r hr => ⟨(hγZ r hr).1, (hγZ r hr).2.1⟩
  have hg : ContinuousOn (mk ∘ γ) (Icc (-a) a) := hmk.comp hγ hZ
  have hg0 : (mk ∘ γ) 0 = u₀ := by simp [hγ0, hmk₀]
  have hzero : ∀ r ∈ Icc (-a) a, c (mk (γ r)) = 0 := fun r hr => by
    rw [hc _ (hγZ r hr).1 (hγZ r hr).2.1, (hγZ r hr).2.2]
  have h0a : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.2 ha, ha⟩
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ τ, |τ| < η → c ((mk ∘ γ) r) = 0 →
      c (tr τ ((mk ∘ γ) r)) = 0 → τ = 0 := by
    have h := hg.continuousAt (Icc_mem_nhds h0a.1 h0a.2)
    rw [ContinuousAt, hg0] at h
    exact h.eventually huv
  obtain ⟨b, hb, hbsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (Icc_mem_nhds h0a.1 h0a.2) hnear)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hbsub
  refine ⟨mk ∘ γ, b, hb, η, hη, hg.mono fun r hr => (hbsub hr).1, hg0,
    fun r hr r' hr' τ hτ he => ?_, fun δ hδ => ?_⟩
  · obtain rfl : τ = 0 := (hbsub hr).2 τ hτ (hzero r (hbsub hr).1) (by
      rw [he]; exact hzero r' (hbsub hr').1)
    rw [htr0] at he
    exact hγinj (hbsub hr).1 (hbsub hr').1 (hinj (hZ (hbsub hr).1) (hZ (hbsub hr').1) he)
  · -- small translates of nearby points are near
    have hnhds : ∀ᶠ v in 𝓝 u₀, rd v ∈ U ∧ N (rd v) = 0 ∧ mk (rd v) = v ∧
        (N (rd v) = 0 → l (rd v - ξ₀) = 0 → ∃ r, |r| ≤ δ ∧ γ r = rd v) := by
      filter_upwards [hread, hrd.eventually (hγcover δ hδ)] with v h1 h2
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    have hcont : Tendsto (fun p : ℝ × A => tr p.1 p.2) (𝓝 0 ×ˢ 𝓝 u₀) (𝓝 u₀) := by
      simpa [nhds_prod_eq, htr0] using htr.tendsto (0, u₀)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.mem_prod_iff.1 (hcont hnhds)
    obtain ⟨μ, hμ, hμP⟩ := Metric.mem_nhds_iff.1 hP
    filter_upwards [hexist μ hμ, hQ] with w ⟨τ, hτ, hcw⟩ hwQ
    obtain ⟨hvU, hvN, hvmk, hvcov⟩ := hPQ
      (mk_mem_prod (hμP (by simpa [Real.norm_eq_abs] using hτ)) hwQ)
    obtain ⟨r, hr, hγr⟩ := hvcov hvN (by rw [← hc _ hvU hvN, hvmk]; exact hcw)
    exact ⟨r, τ, hr, by rw [Function.comp_apply, hγr, hvmk]⟩

section Moduli

open HeegaardFloer (WhitneyClass moduliSpace)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [T2Space X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- A regular disk with two-dimensional kernel, read by zeros of `N` in which a centre is the
functional `l`, has a chart of the orbit space at its orbit. -/
theorem exists_chart_of_regular
    (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    {U : Set W} (hU : IsOpen U) {N : W → L} (hN : ContDiffOn ℝ 1 N U) {ξ₀ : W} (hξ₀ : ξ₀ ∈ U)
    (h₀ : N ξ₀ = 0) (hsurj : Function.Surjective (fderiv ℝ N ξ₀))
    (hdim : Module.finrank ℝ (fderiv ℝ N ξ₀).ker = 2) {l : W →L[ℝ] ℝ} {k : W}
    (hk : fderiv ℝ N ξ₀ k = 0) (hl : l k ≠ 0) {u₀ : moduliSpace I J Tα Tβ x y φ}
    {mk : W → moduliSpace I J Tα Tβ x y φ} (hmk : ContinuousOn mk {z | z ∈ U ∧ N z = 0})
    (hmk₀ : mk ξ₀ = u₀) {rd : moduliSpace I J Tα Tβ x y φ → W}
    (hrd : Tendsto rd (𝓝 u₀) (𝓝 ξ₀))
    (hread : ∀ᶠ v in 𝓝 u₀, rd v ∈ U ∧ N (rd v) = 0 ∧ mk (rd v) = v)
    (hinj : InjOn mk {z | z ∈ U ∧ N z = 0}) {c : moduliSpace I J Tα Tβ x y φ → ℝ}
    (hc : ∀ z ∈ U, N z = 0 → c (mk z) = l (z - ξ₀))
    (huniq : ∃ η > 0, ∀ᶠ v in 𝓝 u₀, ∀ τ, |τ| < η → c v = 0 →
      c ⟨translate τ v.1, translate_mem_moduliSpace v.2 τ⟩ = 0 → τ = 0)
    (hexist : ∀ μ > 0, ∀ᶠ v in 𝓝 u₀, ∃ τ, |τ| < μ ∧
      c ⟨translate τ v.1, translate_mem_moduliSpace v.2 τ⟩ = 0) :
    ∃ Φ : OpenPartialHomeomorph (UnparametrizedModuliSpace I J Tα Tβ x y φ) ℝ,
      UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u₀ ∈ Φ.source := by
  let tr : ℝ → moduliSpace I J Tα Tβ x y φ → moduliSpace I J Tα Tβ x y φ :=
    fun τ v => ⟨translate τ v.1, translate_mem_moduliSpace v.2 τ⟩
  have htr : Continuous fun p : ℝ × moduliSpace I J Tα Tβ x y φ => tr p.1 p.2 :=
    (continuous_comp_diskShift.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have htr0 : ∀ v, tr 0 v = v := fun v => Subtype.ext (by
    show translate 0 v.1 = v.1
    rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  obtain ⟨g, a, ha, η, hη, hg, hg0, hslice, hcover⟩ := exists_slice hU hN hξ₀ h₀ hsurj hdim hk hl
    htr htr0 hmk hmk₀ hrd hread hinj hc huniq hexist
  obtain ⟨Φ, hΦ⟩ := GLUB.exists_chart_of_slice (t := 0) hne ⟨neg_lt_zero.2 ha, ha⟩ hη hg
    (fun r hr r' hr' τ hτ he => hslice r hr r' hr' τ hτ (Subtype.ext he))
    (fun δ hδ => by
      rw [hg0]
      filter_upwards [hcover δ hδ] with w ⟨r, τ, hr, he⟩
      exact ⟨r, by rwa [sub_zero], (GLUB.mk_eq_mk_iff _ _).2
        (by rw [← he]; exact GLUB.isTranslate_translate τ w.1)⟩)
  exact ⟨Φ, hg0 ▸ hΦ⟩

end Moduli

end FloerAnalysis.GLUA
