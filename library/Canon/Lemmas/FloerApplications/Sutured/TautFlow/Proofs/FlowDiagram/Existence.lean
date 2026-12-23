/-
A balanced diagram read off a side flow.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Levelled
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Orbits
import Canon.Lemmas.Sutured.DiagramOfField.Admissible

/-!
# Diagrams of side flows

A balanced sutured manifold that copies a side with a flow has a balanced diagram read off the
flow: the discs at the zeros are transverse in the flow, so their traces on level zero of the
levelled height are, and their crossings are the orbits from one zero to another.

## Main results

* `FarFloer.Sutured.TautFlow.hasTransverseTraces_of_flow`
* `FarFloer.Sutured.TautFlow.exists_flowReading`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N} (F : SideFlow oN h s)

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- A coordinate that vanishes along a curve has no rate along it. -/
theorem coord_mfderiv_eq_zero {g : M → E3} {c : ℝ → M} {l : Fin 3}
    (hg : MDifferentiableAt (𝓡∂ 3) (𝓡 3) g (c 0))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0) (h0 : ∀ᶠ t in 𝓝 0, g (c t) l = 0) :
    (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) g (c 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ))) l = 0 := by
  obtain ⟨D, hD, hd⟩ : ∃ D : ℝ →L[ℝ] E3,
      D = (mfderiv (𝓡∂ 3) (𝓡 3) g (c 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0) ∧
      HasFDerivAt (fun t => g (c t)) D 0 :=
    ⟨_, rfl, hasMFDerivAt_iff_hasFDerivAt.1 (hg.hasMFDerivAt.comp 0 hc.hasMFDerivAt)⟩
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp (0 : ℝ) hd
  have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)
  have h3 : (EuclideanSpace.proj (𝕜 := ℝ) l) (D 1) = 0 := DFunLike.congr_fun h2 1
  rw [hD] at h3
  exact h3

/-- On level zero the traces of the discs at the zeros of a side flow are transverse. -/
theorem hasTransverseTraces_of_flow (hc : γ.IsSideCopy oN h s e) {U : Set N} {W : Set M}
    (hU : IsOpen U) (hW : IsClosed W) (hAW : γ.annuli ⊆ W) (hWU : e '' W ⊆ U)
    (hZU : ∀ x ∈ U, ∀ p, x ∉ unstableIn h F.field p ∪ stableIn h F.field p)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin F.size → M}
    (hgl : _root_.Sutured.IsGradientLike γ w f a b)
    (hw : ∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = F.field (e q))
    (hfa : ∀ i, -1 < f (a i)) (hfb : ∀ j, f (b j) < 1)
    (ha : ∀ i, e (a i) = F.low i) (hb : ∀ j, e (b j) = F.high j) :
    _root_.Sutured.HasTransverseTraces w f a b := by
  intro i j c c' hcA hcB hcd hcd' h0 hvel
  obtain ⟨-, hfs, -, hzero, hlz, huz, -, -, -⟩ := id hgl
  have hbdW : ∀ r, (𝓡∂ 3).IsBoundaryPoint r → |f r| < 1 → r ∈ W := fun r hr hlt => by
    obtain ⟨k, z, t, ht, rfl⟩ := hgl.mem_annulus_of_boundary hc.tori_eq hr hlt.ne
    exact hAW (mem_iUnion.2 ⟨k, (z, t), Ioo_subset_Icc_self ht, rfl⟩)
  have haW : a i ∉ W := fun hi₁ => hZU _ (hWU (mem_image_of_mem e hi₁)) _ (Or.inl (by
    rw [ha]
    exact (mem_unstableIn_self (F.low_zero i).1
      (Canon.IsLinearZero.field_eq_zero (F.low_zero i).2.1)).1))
  have hbW : b j ∉ W := fun hj => hZU _ (hWU (mem_image_of_mem e hj)) _ (Or.inl (by
    rw [hb]
    exact (mem_unstableIn_self (F.high_zero j).1
      (Canon.IsLinearZero.field_eq_zero (F.high_zero j).2.1)).1))
  have hA : ∀ t, e (c t) ∈ unstableIn h F.field (F.low i) := fun t => by
    obtain ⟨hi₀, h₀, -⟩ := hcA (mem_range_self t)
    rw [← ha]
    exact (mem_ascendingTrace_iff hc hU hW hWU hw hfs
      (fun c t hct => hgl.mfderiv_nonneg_of_curve hct) hbdW (hfa i) haW
      (fun x hx hx' => hZU x hx _ (Or.inl hx')) hi₀ h₀).1 (hcA (mem_range_self t))
  have hB : ∀ t, e (c' t) ∈ stableIn h F.field (F.high j) := fun t => by
    obtain ⟨hi₀, h₀, -⟩ := _root_.Sutured.mem_ascendingTrace_neg.1 (hcB (mem_range_self t))
    rw [← hb, ← unstableIn_neg]
    exact (mem_ascendingTrace_iff (X := fun y => -F.field y) (w := fun q => -w q)
      (f := fun q => -f q) hc hU hW hWU
      (fun q hq => (map_neg (mfderiv (𝓡∂ 3) (𝓡 3) e q) (w q)).trans
        (congrArg Neg.neg (hw q hq))) hfs.neg
      (fun c t hct => hgl.mfderiv_nonneg_of_curve_neg hct)
      (fun r hr hlt => hbdW r hr (by rwa [abs_neg] at hlt)) (neg_lt_neg (hfb j)) hbW
      (fun x hx hx' => hZU x hx _ (Or.inr (unstableIn_neg h F.field _ ▸ hx'))) hi₀
      (neg_eq_zero.2 h₀)).1 (hcB (mem_range_self t))
  set q := c 0
  have hq0 : f q = 0 := (hcA (mem_range_self 0)).2.1
  have hqB : e q ∈ stableIn h F.field (F.high j) := h0 ▸ hB 0
  have hqW : q ∉ W := fun hq => hZU _ (hWU (mem_image_of_mem e hq)) _ (Or.inl (hA 0))
  have hwq : w q ≠ 0 := fun h' => by
    rcases (hzero q).1 h' with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (hlz k).2.ne ((congrArg f hk).trans hq0)
    · exact (huz k).2.ne' ((congrArg f hk).trans hq0)
  obtain ⟨ψ, hψ, hxψ, -, -, hψX, hψiff⟩ := F.transverse i j (e q) ⟨hA 0, hqB⟩
  have hψd : ψ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩
  have hed : MDifferentiableAt (𝓡∂ 3) (𝓡 3) e q := (hc.contMDiff q).mdifferentiableAt (by simp)
  have hψe : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (ψ ∘ e) q :=
    (hψd.mdifferentiableAt hxψ).comp q hed
  obtain ⟨L, hL⟩ : ∃ L : E3 →L[ℝ] E3, L = mfderiv (𝓡∂ 3) (𝓡 3) (ψ ∘ e) q := ⟨_, rfl⟩
  have hLc : ∀ v : E3, L v = (show E3 from mfderiv (𝓡 3) (𝓡 3) ψ (e q)
      (mfderiv (𝓡∂ 3) (𝓡 3) e q v)) := fun v => by
    rw [hL, mfderiv_comp q (hψd.mdifferentiableAt hxψ) hed]
    rfl
  obtain ⟨u, hu⟩ : ∃ u : E3, u = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ) := ⟨_, rfl⟩
  obtain ⟨ωq, hω⟩ : ∃ ωq : E3, ωq = w q := ⟨_, rfl⟩
  have hsrc : ∀ {d : ℝ → M}, ContinuousAt d 0 → d 0 = q → ∀ᶠ t in 𝓝 (0 : ℝ), e (d t) ∈ ψ.source :=
    fun hd h' => (hc.contMDiff.continuous.continuousAt.comp hd).eventually_mem
      (ψ.open_source.mem_nhds (by simpa [h'] using hxψ))
  have hu1 : L u 1 = 0 := by
    rw [hL, hu]
    exact coord_mfderiv_eq_zero (l := 1) hψe hcd ((hsrc hcd.continuousAt rfl).mono fun t ht =>
      (hψiff _ ht).1.1 (hA t))
  have hu0 : L u 0 = 0 := by
    have hu' : u = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ) := hu.trans hvel
    rw [hL, hu']
    have hψe' : MDifferentiableAt (𝓡∂ 3) (𝓡 3) (ψ ∘ e) (c' 0) := h0 ▸ hψe
    have := coord_mfderiv_eq_zero (l := 0) hψe' hcd' ((hsrc hcd'.continuousAt h0.symm).mono
      fun t ht => (hψiff _ ht).2.1.1 (hB t))
    rwa [← h0] at this
  have hLw : L ωq = EuclideanSpace.single 2 (1 : ℝ) := by
    rw [hLc, hω]
    exact (congrArg (fun v => (show E3 from mfderiv (𝓡 3) (𝓡 3) ψ (e q) v)) (hw q hqW)).trans
      (hψX _ hxψ).2
  have hLi : Injective L := fun v v' hvv => by
    rw [hLc, hLc] at hvv
    exact hc.injective_mfderiv q (hψd.mfderiv_injective hxψ hvv)
  have huw : u = (L u 2) • ωq := hLi (by
    rw [map_smul, hLw]
    ext l
    fin_cases l <;> simp [hu0, hu1])
  have hfu : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q u) = 0 := by
    have h1 := Manifold.hasDerivAt_comp_of_hasMFDerivAt (v := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ))
      ((hfs q).mdifferentiableAt (by simp)) (hcd.hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm))
    have h2 : (fun t => f (c t)) = fun _ => (0 : ℝ) :=
      funext fun t => (hcA (mem_range_self t)).2.1
    rw [h2] at h1
    rw [hu]
    exact h1.unique (hasDerivAt_const _ _)
  have hlam : L u 2 = 0 := by
    have hpos := hgl.mfderiv_pos hwq (by rw [hq0]; norm_num)
    rw [huw] at hfu
    have h3 : L u 2 * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) = 0 := by
      rw [← hfu, hω]
      exact (map_smul (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q) _ _).symm
    exact (mul_eq_zero.1 h3).resolve_right hpos.ne'
  rw [← hvel]
  show (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)) = 0
  rw [← hu, huw, hlam, zero_smul]

/-- **The diagram of a side flow.**  A balanced sutured manifold that copies a side with a flow
has, on some copy of the side, a diagram read off the flow. -/
theorem exists_flowReading [CompactSpace N] [T2Space N] [Nonempty M] (hγ : γ.IsBalanced)
    (hc : γ.IsSideCopy oN h s e) (hh : Canon.Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) :
    ∃ e' : M → N, γ.IsSideCopy oN h s e' ∧ Nonempty (FlowReading γ F e') := by
  obtain ⟨U, hU, hSU, hZU⟩ := exists_chordRegion F hh hs
  obtain ⟨e', hc', hA⟩ := exists_narrow_copy F hc hh hs hU hSU
  obtain ⟨w, v, f, μ, Θ, a, b, W, α, β, hgl, hα, hβ, hla, hlb, hΘ, hv, hμ, hμpos, hμ1, hW, hAW,
    hWU, hw, ha, hb⟩ := exists_levelledFlowField F hγ hc' hh hU hZU hA
  obtain ⟨D, hD, hDw, hDf⟩ := hgl.exists_balancedDiagram hγ.tori_eq_empty hγ.2.2 hα hβ hla hlb
    (hasTransverseTraces_of_flow F hc' hU hW hAW hWU hZU hgl hw (fun i => hla i ▸ hα.1)
      (fun j => hlb j ▸ hβ.2) ha hb)
  obtain ⟨hra, hrb⟩ := D.range_zeros hgl hDw hDf
  obtain ⟨-, -, ⟨hDa, hDb, -⟩, -⟩ := id D.isGradientLike
  obtain ⟨-, -, ⟨hia, hib, -⟩, -⟩ := id hgl
  have key : ∀ {x : Fin D.size → M} {y : Fin F.size → M}, Injective x → Injective y →
      range x = range y → ∃ σ : Fin D.size ≃ Fin F.size, ∀ i, x i = y (σ i) := fun hx hy hxy => by
    choose k hk using fun i => (hxy.subset (mem_range_self i) : _ ∈ range _)
    refine ⟨Equiv.ofBijective k ⟨fun i i' hii => hx ?_, fun l => ?_⟩, fun i => (hk i).symm⟩
    · rw [← hk i, ← hk i', hii]
    · obtain ⟨i, hi⟩ := hxy.superset (mem_range_self l)
      exact ⟨i, hy ((hk i).trans hi)⟩
  obtain ⟨li, hli⟩ := key hDa hia hra
  obtain ⟨hi, hhi⟩ := key hDb hib hrb
  have : Nonempty (Fin γ.numAnnuli) := by
    obtain ⟨z⟩ := ‹Nonempty M›
    obtain ⟨x, -, hx⟩ := hγ.1 z
    obtain ⟨y, -, hy⟩ := hγ.2.2 x hx
    obtain ⟨i, -⟩ := mem_iUnion.1 hy
    exact ⟨i⟩
  subst hDw hDf
  exact ⟨e', hc', nonempty_flowReading F hc' hh.contMDiff.continuous hU hW hAW hWU hZU D hw hΘ hv
    hμ hμpos hμ1 li hi (fun i => (congrArg e' (hli i)).trans (ha _))
    fun j => (congrArg e' (hhi j)).trans (hb _)⟩

end FarFloer.Sutured.TautFlow

end
