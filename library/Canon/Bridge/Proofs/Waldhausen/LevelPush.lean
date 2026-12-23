/-
Moves of a three-manifold that keep a function, made in patches of its zero set.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Moves along a regular level

An isotopy of a plane patch of the zero set of `h` extends to a move of the manifold that keeps
every value of `h`: in coordinates in which `h` is the height it is applied in the horizontal
planes and damped away from height zero.  Such moves carry finitely many points of a connected
piece of the zero set into any open piece of it, and push a closed set off discs about points it
misses.

## Main results

* `WaldhausenSphere.IsLevelMove h O Φ`: a diffeomorphism keeping `h`, fixed off `O` and joined to
  the identity by such maps.
* `WaldhausenSphere.exists_levelMove_of_chart`, `WaldhausenSphere.exists_levelMove_of_patch`:
  the transplant of an isotopy of a patch.
* `WaldhausenSphere.exists_fingerMove`: finitely many points moved into an open piece.
* `WaldhausenSphere.exists_levelSqueeze`: a closed set pushed off discs.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A diffeomorphism that keeps every value of `h`, is fixed off `O`, and is joined to the
identity by maps with both properties. -/
def IsLevelMove (h : N → ℝ) (O : Set N) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) : Prop :=
  ∃ H : ℝ × N → N, Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = Φ x) ∧
    (∀ t x, h (H (t, x)) = h x) ∧ ∀ t, ∀ x ∉ O, H (t, x) = x

namespace IsLevelMove

variable {h : N → ℝ} {O O' : Set N} {Φ Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}

/-- A level move keeps the values of the function. -/
theorem apply_eq (hΦ : IsLevelMove h O Φ) (x : N) : h (Φ x) = h x := by
  obtain ⟨H, -, -, h1, hh, -⟩ := hΦ
  rw [← h1, hh]

/-- A level move fixes the points off its support. -/
theorem eq_self (hΦ : IsLevelMove h O Φ) {x : N} (hx : x ∉ O) : Φ x = x := by
  obtain ⟨H, -, -, h1, -, hO⟩ := hΦ
  rw [← h1, hO 1 x hx]

/-- A level move keeps its support. -/
theorem mem (hΦ : IsLevelMove h O Φ) {x : N} (hx : x ∈ O) : Φ x ∈ O := by
  by_contra hn
  exact hn ((Φ.injective (hΦ.eq_self hn)).symm ▸ hx)

/-- The identity is a level move. -/
theorem refl (h : N → ℝ) (O : Set N) : IsLevelMove h O (Diffeomorph.refl (𝓡 3) N ∞) :=
  ⟨Prod.snd, continuous_snd, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- A level move within a set is one within any larger set. -/
theorem mono (hΦ : IsLevelMove h O Φ) (hO : O ⊆ O') : IsLevelMove h O' Φ :=
  let ⟨H, hc, h0, h1, hh, hfix⟩ := hΦ
  ⟨H, hc, h0, h1, hh, fun t x hx => hfix t x fun hx' => hx (hO hx')⟩

/-- Level moves compose. -/
theorem trans (hΦ : IsLevelMove h O Φ) (hΨ : IsLevelMove h O Ψ) :
    IsLevelMove h O (Φ.trans Ψ) := by
  obtain ⟨H, hc, h0, h1, hh, hfix⟩ := hΦ
  obtain ⟨G, gc, g0, g1, gh, gfix⟩ := hΨ
  refine ⟨fun p => G (p.1, H p), gc.comp (continuous_fst.prodMk hc), fun x => ?_, fun x => ?_,
    fun t x => ?_, fun t x hx => ?_⟩
  · simp only [h0, g0]
  · simp only [h1, g1, Diffeomorph.coe_trans, comp_apply]
  · rw [gh, hh]
  · simp only [hfix t x hx, gfix t x hx]

/-- The inverse of a level move is a level move. -/
theorem symm (hΦ : IsLevelMove h O Φ) : IsLevelMove h O Φ.symm := by
  have hfixed : ∀ x ∉ O, Φ.symm x = x := fun x hx => by
    conv_lhs => rw [← hΦ.eq_self hx]
    exact Φ.symm_apply_apply x
  have hkeep : ∀ x, h (Φ.symm x) = h x := fun x => by
    rw [← hΦ.apply_eq (Φ.symm x), Φ.apply_symm_apply]
  obtain ⟨H, hc, h0, h1, hh, hfix⟩ := hΦ
  refine ⟨fun p => H (1 - p.1, Φ.symm p.2),
    hc.comp ((continuous_const.sub continuous_fst).prodMk
      (Φ.symm.continuous.comp continuous_snd)), fun x => ?_, fun x => ?_, fun t x => ?_,
    fun t x hx => ?_⟩
  · simp [h1]
  · simp [h0]
  · rw [hh, hkeep]
  · simp only [hfixed x hx, hfix _ x hx]

end IsLevelMove

variable {h : N → ℝ} {O : Set N}

/-- An isotopy of the plane fixed off a compact set `C`, transplanted along a chart in which `h`
is the height near `C`. -/
theorem exists_levelMove_of_chart [T2Space N] (e : OpenPartialHomeomorph (ℂ × ℝ) N)
    (he : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source)
    (he' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target) {C : Set ℂ} (hC : IsCompact C)
    {δ : ℝ} (hδ : 0 < δ) (hCs : C ×ˢ Icc (-δ) δ ⊆ e.source)
    (heh : ∀ p ∈ C ×ˢ Icc (-δ) δ, h (e p) = p.2) (hCO : e '' (C ×ˢ Icc (-δ) δ) ⊆ O)
    {ψ ψ' : ℝ → ℂ → ℂ} (hψ : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ p.1 p.2)
    (hψ' : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ' p.1 p.2) (h0 : ∀ z, ψ 0 z = z)
    (hl : ∀ t z, ψ' t (ψ t z) = z) (hr : ∀ t z, ψ t (ψ' t z) = z)
    (hfix : ∀ t, ∀ z ∉ C, ψ t z = z) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧
      (∀ z, (z, (0 : ℝ)) ∈ e.source → Φ (e (z, 0)) = e (ψ 1 z, 0)) ∧
      ∀ y ∉ e '' (C ×ˢ Icc (-δ) δ), Φ y = y := by
  let θ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  set B : Set (ℂ × ℝ) := C ×ˢ Icc (-δ) δ
  have hB : IsCompact B := hC.prod isCompact_Icc
  set g : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p => (ψ (s * θ p.2) p.1, p.2)
  set g' : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p => (ψ' (s * θ p.2) p.1, p.2)
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => g q.1 q.2 :=
    (hψ.comp ((contDiff_fst.mul (θ.contDiff.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hg' : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => g' q.1 q.2 :=
    (hψ'.comp ((contDiff_fst.mul (θ.contDiff.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hgl : ∀ s p, g' s (g s p) = p := fun s p => Prod.ext (hl _ _) rfl
  have hgr : ∀ s p, g s (g' s p) = p := fun s p => Prod.ext (hr _ _) rfl
  have hgB : ∀ s, ∀ p ∉ B, g s p = p := fun s p hp => by
    refine Prod.ext ?_ rfl
    by_cases hp1 : p.1 ∈ C
    · have ht : θ p.2 = 0 := θ.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact le_of_lt (not_le.1 fun hle => hp ⟨hp1, abs_le.1 hle⟩))
      simp only [g, ht, mul_zero, h0]
    · exact hfix _ _ hp1
  have hgB' : ∀ s, ∀ p ∉ B, g' s p = p := fun s p hp => by
    conv_lhs => rw [← hgB s p hp]
    exact hgl s p
  have hgmem : ∀ s p, p ∈ e.source → g s p ∈ e.source := fun s p hp =>
    Canon.apply_mem_source hCs (hgB' s) (hgl s) hp
  have hsmooth : ∀ s, ContDiff ℝ ∞ (g s) ∧ ContDiff ℝ ∞ (g' s) := fun s =>
    ⟨hg.comp (contDiff_const.prodMk contDiff_id), hg'.comp (contDiff_const.prodMk contDiff_id)⟩
  set H : ℝ × N → N := fun q => Canon.transplant e (g q.1) q.2
  have hclosed : IsClosed (e '' B) := (hB.image_of_continuousOn (e.continuousOn.mono hCs)).isClosed
  have hfixH : ∀ t, ∀ y ∉ e '' B, H (t, y) = y := fun t y hy =>
    Canon.transplant_of_notMem (hgB t) hy
  have hH : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ e.target
    · have h1 : ContinuousAt (fun q : ℝ × N => g q.1 (e.symm q.2)) (t, y) :=
        hg.continuous.continuousAt.comp
          (continuous_fst.continuousAt.prodMk
            ((e.continuousAt_symm hy).comp continuous_snd.continuousAt))
      refine ((e.continuousAt (hgmem t _ (e.map_target hy))).comp_of_eq h1 rfl).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem (e.open_target.mem_nhds hy)]
        with q hq
      exact (if_pos hq).symm
    · have hy' : y ∉ e '' B := fun ⟨p, hp, hpy⟩ => hy (hpy ▸ e.map_source (hCs hp))
      refine continuousAt_snd.congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hclosed.isOpen_compl.mem_nhds hy')] with q hq
      exact (hfixH q.1 q.2 hq).symm
  obtain ⟨hg1, hg1'⟩ := hsmooth 1
  let Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    ⟨⟨Canon.transplant e (g 1), Canon.transplant e (g' 1),
      Canon.transplant_transplant hCs (hgB' 1) (hgl 1),
      Canon.transplant_transplant hCs (hgB 1) (hgr 1)⟩,
      Canon.contMDiff_transplant he he' hg1 hB hCs (hgB 1) fun p hp => hgmem 1 p hp,
      Canon.contMDiff_transplant he he' hg1' hB hCs (hgB' 1) fun p hp =>
        Canon.apply_mem_source hCs (hgB 1) (hgr 1) hp⟩
  refine ⟨Φ, ⟨H, hH, fun y => ?_, fun y => rfl, fun t y => ?_, fun t y hy => ?_⟩,
    fun z hz => ?_, fun y hy => hfixH 1 y hy⟩
  · have hid : g 0 = id := funext fun p => Prod.ext (by simp [g, h0]) rfl
    simp only [H, Canon.transplant, hid, id]
    split_ifs with hy
    · exact e.right_inv hy
    · rfl
  · by_cases hy : y ∈ e '' B
    · obtain ⟨p, hp, rfl⟩ := hy
      have hgp : g t p ∈ B := by
        by_contra hn
        have h2 := hgB' t _ hn
        rw [hgl] at h2
        exact hn (h2 ▸ hp)
      simp only [H, Canon.transplant_apply (hCs hp)]
      rw [heh _ hgp, heh _ hp]
    · rw [hfixH t y hy]
  · exact hfixH t y fun hy' => hy (hCO hy')
  · show Canon.transplant e (g 1) (e (z, 0)) = _
    rw [Canon.transplant_apply hz]
    simp [g, θ.one_of_mem_closedBall (x := (0 : ℝ)) (mem_closedBall_self θ.rIn_pos.le)]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- An isotopy of a plane patch of the zero set, fixed off a compact part of the patch, extends
to a level move supported near the patch. -/
theorem exists_levelMove_of_patch (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {c : ℂ → N} {R : ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ c (ball 0 R)) (hinj : InjOn c (ball 0 R))
    (hleft : ∀ z ∈ ball (0 : ℂ) R, ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c z) ∧ ∀ᶠ v in 𝓝 z, P (c v) = v)
    (hc0 : ∀ z ∈ ball (0 : ℂ) R, h (c z) = 0) (hO : IsOpen O) {C : Set ℂ} (hC : IsCompact C)
    (hCR : C ⊆ ball 0 R) (hCO : c '' C ⊆ O) {ψ ψ' : ℝ → ℂ → ℂ}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ p.1 p.2)
    (hψ' : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ' p.1 p.2) (h0 : ∀ z, ψ 0 z = z)
    (hl : ∀ t z, ψ' t (ψ t z) = z) (hr : ∀ t z, ψ t (ψ' t z) = z)
    (hfix : ∀ t, ∀ z ∉ C, ψ t z = z) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧ (∀ z ∈ ball 0 R, Φ (c z) = c (ψ 1 z)) ∧
      ∀ y, h y = 0 → y ∉ c '' C → Φ y = y := by
  rcases C.eq_empty_or_nonempty with hCe | ⟨w, hw⟩
  · exact ⟨Diffeomorph.refl (𝓡 3) N ∞, IsLevelMove.refl h O,
      fun z _ => by rw [hfix 1 z (by simp [hCe])]; rfl, fun _ _ _ => rfl⟩
  have : Nonempty N := ⟨c w⟩
  obtain ⟨Φc, X, δ₀, Ω, hcol, hCΩ, -, hδ₀⟩ := Canon.exists_isFlowCollar isOpen_univ
    hh.contMDiffOn (hC.image_of_continuousOn (hc.continuousOn.mono hCR)) (subset_univ _)
    (by rintro _ ⟨z, hz, rfl⟩; exact hreg _ (hc0 z (hCR hz)))
    (by rintro _ ⟨z, hz, rfl⟩; exact hc0 z (hCR hz))
  set f : ℂ × ℝ → N := fun p => Φc p.2 (c p.1)
  set U : Set (ℂ × ℝ) := {p | p.1 ∈ ball (0 : ℂ) R}
  have hU : IsOpen U := isOpen_ball.preimage continuous_fst
  have hf : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f U :=
    hcol.contMDiff_flow.comp_contMDiffOn
      ((contDiff_snd.contMDiff.contMDiffOn).prodMk
        (hc.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp))
  obtain ⟨e, hKe, -, hef, hes, hes'⟩ := Canon.exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := f)
    (hC.prod (isCompact_singleton (x := (0 : ℝ)))) hU (fun p hp => hCR hp.1) hf
    (fun p hp q hq hpq => by
      obtain ⟨hp, hp0 : p.2 = 0⟩ := hp
      obtain ⟨hq, hq0 : q.2 = 0⟩ := hq
      simp only [f, hp0, hq0, hcol.zero] at hpq
      exact Prod.ext (hinj (hCR hp) (hCR hq) hpq) (hp0.trans hq0.symm))
    fun p hp => by
      obtain ⟨hp, hp0 : p.2 = 0⟩ := hp
      obtain ⟨P, hP, hPc⟩ := hleft p.1 (hCR hp)
      have hpΩ : c p.1 ∈ Ω := hCΩ (mem_image_of_mem c hp)
      refine ⟨fun y => (P (Canon.collarProjection h Φc y), h y), ?_, ?_⟩
      · rw [show f p = c p.1 by simp [f, hp0, hcol.zero]]
        refine ContMDiffAt.prodMk_space ?_ hh.contMDiffAt
        refine ContMDiffAt.comp (c p.1) ?_
          (hcol.contMDiffOn_projection.contMDiffAt (hcol.isOpen.mem_nhds hpΩ))
        rwa [hcol.projection_self (hc0 _ (hCR hp))]
      · have h1 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, c q.1 ∈ Ω :=
          (((hc.continuousOn.continuousAt (isOpen_ball.mem_nhds (hCR hp))).comp
            continuous_fst.continuousAt).eventually_mem (hcol.isOpen.mem_nhds hpΩ))
        have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, |q.2| < δ₀ :=
          (continuous_snd.abs.tendsto p).eventually_lt_const (by rw [hp0, abs_zero]; exact hδ₀)
        filter_upwards [h1, h2, (continuous_fst.tendsto p).eventually hPc,
          (continuous_fst.tendsto p).eventually_mem (isOpen_ball.mem_nhds (hCR hp))]
          with q hq1 hq2 hq3 hq4
        obtain ⟨-, h4, h5⟩ := hcol.flow_mem hq1 (hc0 _ hq4) hq2
        exact Prod.ext (by simp only [f, h5, hq3]) h4
  obtain ⟨δ₁, hδ₁, hsub⟩ : ∃ δ₁ > (0 : ℝ), ∀ t, |t| < δ₁ → ∀ z ∈ C,
      |t| < δ₀ ∧ (z, t) ∈ e.source ∧ e (z, t) ∈ O := by
    obtain ⟨δ₁, hδ₁, hP⟩ := Metric.eventually_nhds_iff.1
      (hC.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t z => |t| < δ₀ ∧ (z, t) ∈ e.source ∧ e (z, t) ∈ O) fun z hz => by
        have hswap := (continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), z)
        have hz0 : ((z, 0) : ℂ × ℝ) ∈ e.source := hKe ⟨hz, rfl⟩
        have hez : e (z, 0) ∈ O := by
          rw [hef, show f (z, 0) = c z from hcol.zero _]
          exact hCO (mem_image_of_mem c hz)
        filter_upwards [(continuous_fst.abs.tendsto ((0 : ℝ), z)).eventually_lt_const
            (show |(0 : ℝ)| < δ₀ by simpa using hδ₀),
          hswap.eventually_mem (e.open_source.mem_nhds hz0),
          ((e.continuousAt hz0).comp_of_eq hswap rfl).eventually_mem (hO.mem_nhds hez)]
          with q h1 h2 h3 using ⟨h1, h2, h3⟩)
    exact ⟨δ₁, hδ₁, fun t ht => hP (by simpa [Real.dist_eq] using ht)⟩
  have habs : ∀ t ∈ Icc (-(δ₁ / 2)) (δ₁ / 2), |t| < δ₁ := fun t ht =>
    lt_of_le_of_lt (abs_le.2 ht) (by linarith)
  obtain ⟨Φ, hΦ, hΦc, hΦf⟩ := exists_levelMove_of_chart (h := h) (O := O) e hes hes' hC
    (δ := δ₁ / 2) (by positivity) (fun p hp => (hsub p.2 (habs _ hp.2) p.1 hp.1).2.1)
    (fun p hp => by
      rw [hef]
      exact (hcol.flow_mem (hCΩ (mem_image_of_mem c hp.1)) (hc0 _ (hCR hp.1))
        (hsub p.2 (habs _ hp.2) p.1 hp.1).1).2.1)
    (by rintro _ ⟨p, hp, rfl⟩; exact (hsub p.2 (habs _ hp.2) p.1 hp.1).2.2)
    hψ hψ' h0 hl hr hfix
  have hoff : ∀ y, h y = 0 → y ∉ c '' C → Φ y = y := fun y hy hyC => by
    refine hΦf y ?_
    rintro ⟨p, hp, rfl⟩
    rw [hef] at hy hyC
    have h2 := (hcol.flow_mem (hCΩ (mem_image_of_mem c hp.1)) (hc0 _ (hCR hp.1))
      (hsub p.2 (habs _ hp.2) p.1 hp.1).1).2.1
    have h3 : p.2 = 0 := h2.symm.trans hy
    exact hyC ⟨p.1, hp.1, by simp [f, h3, hcol.zero]⟩
  refine ⟨Φ, hΦ, fun z hz => ?_, hoff⟩
  by_cases hzC : z ∈ C
  · have h1 := hΦc z (hKe ⟨hzC, rfl⟩)
    simpa [hef, f, hcol.zero] using h1
  · rw [hfix 1 z hzC]
    exact hoff _ (hc0 z hz) fun ⟨w', hw', e'⟩ => hzC (hinj (hCR hw') hz e' ▸ hw')

/-- The flow of a compactly supported field of the plane, with its values on any solution. -/
theorem exists_planeFlow {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V) {C : Set ℂ} (hC : IsCompact C)
    (hVC : ∀ z ∉ C, V z = 0) :
    ∃ ψ : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => ψ p.1 p.2) ∧ (∀ z, ψ 0 z = z) ∧
      (∀ t z, ψ (-t) (ψ t z) = z) ∧ (∀ t, ∀ z ∉ C, ψ t z = z) ∧
      ∀ (γ : ℝ → ℂ) (T : ℝ), 0 ≤ T → (∀ s ∈ Icc 0 T, HasDerivAt γ (V (γ s)) s) →
        ψ T (γ 0) = γ T := by
  have hsupp : HasCompactSupport V := HasCompactSupport.intro hC hVC
  obtain ⟨ψ, hψ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hV hsupp
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K V :=
    hV.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  refine ⟨ψ, hψ, h0, fun t z => by rw [← hadd, neg_add_cancel, h0],
    fun t z hz => hfix t z (hVC z hz), fun γ T hT hγ => ?_⟩
  exact ODE_solution_unique (v := fun _ => V) (fun _ => hK)
    (fun s _ => (hd s (γ 0)).continuousAt.continuousWithinAt)
    (fun s _ => (hd s (γ 0)).hasDerivWithinAt)
    (fun s hs => (hγ s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hγ s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (h0 _) ⟨hT, le_rfl⟩

/-- An open set of the plane contains an end of a segment from a given point that misses finitely
many other points. -/
private theorem exists_mem_segment_disjoint {z₀ : ℂ} {P : Set ℂ} (hP : P.Finite) (h₀ : z₀ ∉ P)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z₁ ∈ U, Disjoint (segment ℝ z₀ z₁) P := by
  induction P, hP using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨hne.some, hne.some_mem, disjoint_empty _⟩
  | @insert p P _ _ ih =>
    simp only [mem_insert_iff, not_or] at h₀
    set k : ℂ → ℝ := fun z => ((z - z₀) * (starRingEnd ℂ) (p - z₀)).im
    have hk : Continuous k := Complex.continuous_im.comp
      ((continuous_id.sub continuous_const).mul continuous_const)
    have hne' : (U ∩ {z | k z ≠ 0}).Nonempty := by
      obtain ⟨u, hu⟩ := hne
      have hq : p - z₀ ≠ 0 := sub_ne_zero.2 (Ne.symm h₀.1)
      by_cases hku : k u = 0
      · have hcont : Continuous fun ε : ℝ => u + (ε : ℂ) * (Complex.I * (p - z₀)) := by fun_prop
        have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), u + (ε : ℂ) * (Complex.I * (p - z₀)) ∈ U :=
          ((hcont.tendsto' 0 u (by simp)).mono_left nhdsWithin_le_nhds).eventually_mem
            (hU.mem_nhds hu)
        obtain ⟨ε, hεU, hε : (0 : ℝ) < ε⟩ := (hev.and self_mem_nhdsWithin).exists
        refine ⟨_, hεU, ?_⟩
        show k _ ≠ 0
        have he : k (u + (ε : ℂ) * (Complex.I * (p - z₀))) =
            k u + ε * Complex.normSq (p - z₀) := by
          simp [k, Complex.normSq_apply]
          ring
        rw [he, hku, zero_add]
        exact mul_ne_zero hε.ne' (Complex.normSq_pos.2 hq).ne'
      · exact ⟨u, hu, hku⟩
    obtain ⟨z₁, ⟨hzU, hzk⟩, hd⟩ := ih h₀.2 (hU.inter (isOpen_ne.preimage hk)) hne'
    refine ⟨z₁, hzU, disjoint_right.2 ?_⟩
    rintro q (rfl | hq) hseg
    · rw [segment_eq_image'] at hseg
      obtain ⟨a, -, ha : z₀ + a • (z₁ - z₀) = q⟩ := hseg
      refine hzk ?_
      show ((z₁ - z₀) * (starRingEnd ℂ) (q - z₀)).im = 0
      rw [← ha, add_sub_cancel_left, Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_left_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
    · exact disjoint_right.1 hd hq hseg

/-- A point of a patch is moved, fixing finitely many others, to some point of any open set
meeting the patch. -/
private theorem exists_patch_step (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O) {c : ℂ → N}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ c (ball 0 1)) (hinj : InjOn c (ball 0 1))
    (hleft : ∀ z ∈ ball (0 : ℂ) 1, ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c z) ∧ ∀ᶠ v in 𝓝 z, P (c v) = v)
    (hc0 : ∀ z ∈ ball (0 : ℂ) 1, h (c z) = 0) (hcO : c '' ball 0 1 ⊆ O) {y : N}
    (hy : y ∈ c '' ball 0 1) {F : Set N} (hF : F.Finite) (hyF : y ∉ F) {W : Set N}
    (hW : IsOpen W) (hne : (W ∩ c '' ball 0 1).Nonempty) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧ (∀ x ∈ F, h x = 0 → Φ x = x) ∧
      Φ y ∈ W ∩ c '' ball 0 1 ∧ Φ y ∉ F := by
  obtain ⟨z₀, hz₀, rfl⟩ := hy
  set Q : Set ℂ := ball (0 : ℂ) 1 ∩ c ⁻¹' F
  have hQ : Q.Finite := Set.Finite.of_finite_image
    (hF.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)) (hinj.mono inter_subset_left)
  obtain ⟨z₁, hz₁, hseg⟩ := exists_mem_segment_disjoint hQ (fun hz => hyF hz.2)
    (hc.continuousOn.isOpen_inter_preimage isOpen_ball hW)
    (by obtain ⟨_, hx, z, hz, rfl⟩ := hne; exact ⟨z, hz, hx⟩)
  set S := segment ℝ z₀ z₁
  have hS : IsCompact S := by
    rw [show S = _ from segment_eq_image' ℝ z₀ z₁]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr, hrsub⟩ := hS.exists_cthickening_subset_open
    (isOpen_ball.sdiff hQ.isClosed)
    fun z hz => ⟨(convex_ball (0 : ℂ) 1).segment_subset hz₀ hz₁.1 hz, disjoint_left.1 hseg hz⟩
  obtain ⟨χ, hχ, hχC, hχS⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z ∉ cthickening r S, χ z = 0) ∧ ∀ z ∈ S, χ z = 1 := by
    obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ)
      (n := (⊤ : ℕ∞)) (s := (thickening r S)ᶜ) (t := S) isOpen_thickening.isClosed_compl
      hS.isClosed (disjoint_left.2 fun z h1 h2 => h1 (self_subset_thickening hr S h2))
    exact ⟨χ, χ.contMDiff.contDiff,
      fun z hz => h0 fun hz' => hz (thickening_subset_cthickening r S hz'), fun z hz => h1 hz⟩
  obtain ⟨ψ, hψ, hψ0, hψl, hψfix, hψγ⟩ := exists_planeFlow
    (V := fun z => χ z • (z₁ - z₀)) (hχ.smul contDiff_const) hS.cthickening
    fun z hz => by simp [hχC z hz]
  have hmove : ψ 1 z₀ = z₁ := by
    have h1 := hψγ (fun s => z₀ + s • (z₁ - z₀)) 1 zero_le_one fun s hs => by
      have hs' : z₀ + s • (z₁ - z₀) ∈ S := by
        rw [show S = _ from segment_eq_image' ℝ z₀ z₁]
        exact ⟨s, hs, rfl⟩
      rw [hχS _ hs', one_smul]
      simpa using ((hasDerivAt_id s).smul_const (z₁ - z₀)).const_add z₀
    simpa using h1
  obtain ⟨Φ, hΦ, hΦc, hΦfix⟩ := exists_levelMove_of_patch hh hreg hc hinj hleft hc0 hO
    hS.cthickening (fun z hz => (hrsub hz).1)
    (fun _ ⟨z, hz, e⟩ => hcO ⟨z, (hrsub hz).1, e⟩) (ψ := ψ) (ψ' := fun t => ψ (-t)) hψ
    (hψ.comp ((contDiff_fst.neg).prodMk contDiff_snd)) hψ0 hψl
    (fun t z => by simpa using hψl (-t) z) hψfix
  rw [← hmove] at hz₁
  refine ⟨Φ, hΦ, fun x hx hx0 => hΦfix x hx0 ?_, ?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hrsub hz).2 ⟨(hrsub hz).1, hx⟩
  · rw [hΦc z₀ hz₀]
    exact ⟨hz₁.2, mem_image_of_mem c hz₁.1⟩
  · rw [hΦc z₀ hz₀, hmove]
    exact fun hF' => disjoint_left.1 hseg (right_mem_segment ℝ z₀ z₁) ⟨hmove ▸ hz₁.1, hF'⟩

omit [T2Space N] in
/-- Round every point of a regular zero set in an open set there is a patch in the open set that
is a neighbourhood of the point in the zero set. -/
private theorem exists_patch (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : N} (hx : h x = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ c : ℂ → N, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ c (ball 0 1) ∧ InjOn c (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ P : N → ℂ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c z) ∧ ∀ᶠ v in 𝓝 z, P (c v) = v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, h (c z) = 0) ∧ c '' ball 0 1 ⊆ O ∧
      ∃ G : Set N, IsOpen G ∧ x ∈ G ∧ G ∩ {y | h y = 0} ⊆ c '' ball 0 1 := by
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hreg (ContinuousLinearMap.ext hall)
  obtain ⟨e, hxe, heO, hes, he, he'⟩ :=
    Canon.Chartwise.exists_levelCoordinates hO hh.contMDiffOn hxO hv
  set w := (e x).1
  have hex : e x = (w, 0) := Prod.ext rfl ((hes x hxe).trans hx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hxe)
  set ι : ℂ → ℂ × ℝ := fun z => (w + ε • z, 0)
  have hι : ContDiff ℝ ∞ ι :=
    (contDiff_const.add (contDiff_id.const_smul ε)).prodMk contDiff_const
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, ι z ∈ e.target := fun z hz => by
    refine hball ?_
    rw [hex, mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, by simpa [ι] using hε⟩
    show dist (w + ε • z) w < ε
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hz)
  refine ⟨e.symm ∘ ι, he'.comp hι.contMDiff.contMDiffOn hmem, fun z hz u hu hzu => ?_,
    fun z hz => ?_, fun z hz => ?_, ?_, e.source ∩ e ⁻¹' ball (e x) ε,
    e.isOpen_inter_preimage isOpen_ball, ⟨hxe, mem_ball_self hε⟩, ?_⟩
  · have h1 := congrArg Prod.fst (e.symm.injOn (hmem z hz) (hmem u hu) hzu)
    simpa [ι, hε.ne'] using h1
  · refine ⟨fun y => ε⁻¹ • ((e y).1 - w), ?_, ?_⟩
    · exact ((contDiff_fst.sub contDiff_const).const_smul ε⁻¹).contMDiff.contMDiffAt.comp _
        (he.contMDiffAt (e.open_source.mem_nhds (e.map_target (hmem z hz))))
    · filter_upwards [isOpen_ball.mem_nhds hz] with u hu
      simp only [comp_apply]
      rw [e.right_inv (hmem u hu)]
      simp [ι, hε.ne']
  · show h (e.symm (ι z)) = 0
    rw [← hes _ (e.map_target (hmem z hz)), e.right_inv (hmem z hz)]
  · rintro _ ⟨z, hz, rfl⟩
    exact heO (e.map_target (hmem z hz))
  · rintro y ⟨⟨hye, hy : e y ∈ ball (e x) ε⟩, hy0⟩
    refine ⟨ε⁻¹ • ((e y).1 - w), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε,
        inv_mul_lt_one₀ hε, ← dist_eq_norm]
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy
      exact hy.1
    · show e.symm (ι _) = y
      rw [show ι (ε⁻¹ • ((e y).1 - w)) = e y from
        Prod.ext (by simp [ι, hε.ne']) ((hes y hye).trans hy0).symm, e.left_inv hye]

/-- **Finger move.**  Finitely many points of a connected piece of the zero set are carried into
any open set meeting the piece by a level move supported over the piece. -/
theorem exists_fingerMove (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O)
    (hconn : IsPreconnected ({x | h x = 0} ∩ O)) {P : Set N} (hP : P.Finite)
    (hPO : P ⊆ {x | h x = 0} ∩ O) {V : Set N} (hV : IsOpen V)
    (hne : (V ∩ ({x | h x = 0} ∩ O)).Nonempty) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧ Φ '' P ⊆ V := by
  set S : Set N := {x | h x = 0} ∩ O
  let Good : N → Prop := fun y => ∀ F : Set N, F.Finite → y ∉ F →
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧ (∀ x ∈ F, h x = 0 → Φ x = x) ∧ Φ y ∈ V
  let B : Set N := ⋃₀ {G : Set N | IsOpen G ∧ ∀ y ∈ G ∩ S, Good y}
  have hBgood : ∀ y ∈ B ∩ S, Good y := by
    rintro y ⟨⟨G, ⟨-, hG⟩, hyG⟩, hyS⟩
    exact hG y ⟨hyG, hyS⟩
  let D : Set N := {x | ∃ G : Set N, IsOpen G ∧ x ∈ G ∧ G ∩ S ∩ B = ∅}
  have hSBD : S ⊆ B ∪ D := fun x hx => by
    obtain ⟨c, hc, hinj, hleft, hc0, hcO, G, hG, hxG, hGc⟩ :=
      exists_patch hh hx.1 (hreg x hx.1) hO hx.2
    by_cases hGB : G ∩ S ∩ B = ∅
    · exact Or.inr ⟨G, hG, hxG, hGB⟩
    · obtain ⟨b, ⟨hbG, hbS⟩, G', ⟨hG', hG'good⟩, hbG'⟩ := nonempty_iff_ne_empty.2 hGB
      refine Or.inl ⟨G, ⟨hG, ?_⟩, hxG⟩
      rintro y ⟨hyG, hyS⟩ F hF hyF
      obtain ⟨Φ, hΦ, hΦF, ⟨hΦW, hΦc⟩, hΦF'⟩ := exists_patch_step hh hreg hO hc hinj hleft hc0
        hcO (hGc ⟨hyG, hyS.1⟩) hF hyF hG' ⟨b, hbG', hGc ⟨hbG, hbS.1⟩⟩
      obtain ⟨Φ', hΦ', hΦ'F, hΦ'V⟩ := hG'good (Φ y)
        ⟨hΦW, (hΦ.apply_eq y).trans hyS.1, hΦ.mem hyS.2⟩ F hF hΦF'
      refine ⟨Φ.trans Φ', hΦ.trans hΦ', fun z hz hz0 => ?_, hΦ'V⟩
      show Φ' (Φ z) = z
      rw [hΦF z hz hz0, hΦ'F z hz hz0]
  have hB : IsOpen B := isOpen_sUnion fun G hG => hG.1
  have hD : IsOpen D := isOpen_iff_mem_nhds.2 fun x ⟨G, hG, hxG, hGB⟩ =>
    mem_of_superset (hG.mem_nhds hxG) fun y hy => ⟨G, hG, hy, hGB⟩
  obtain ⟨v, hvV, hvS⟩ := hne
  have hvB : v ∈ B := ⟨V, ⟨hV, fun y hy F _ _ => ⟨Diffeomorph.refl (𝓡 3) N ∞,
    IsLevelMove.refl h O, fun _ _ _ => rfl, hy.1⟩⟩, hvV⟩
  have hall : S ⊆ B := by
    intro x hx
    rcases hSBD hx with h1 | h1
    · exact h1
    · obtain ⟨y, hyS, hyB, G, -, hyG, hGB⟩ :=
        hconn B D hB hD hSBD ⟨v, hvS, hvB⟩ ⟨x, hx, h1⟩
      exact absurd hGB (nonempty_iff_ne_empty.1 ⟨y, ⟨hyG, hyS⟩, hyB⟩)
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨Diffeomorph.refl (𝓡 3) N ∞, IsLevelMove.refl h O, by simp⟩
  | @insert p P hp hP ih =>
    rw [insert_subset_iff] at hPO
    obtain ⟨Φ, hΦ, hΦP⟩ := ih hPO.2
    have hpS : Φ p ∈ B ∩ S :=
      have : Φ p ∈ S := ⟨(hΦ.apply_eq p).trans hPO.1.1, hΦ.mem hPO.1.2⟩
      ⟨hall this, this⟩
    obtain ⟨Φ', hΦ', hΦ'F, hΦ'V⟩ := hBgood _ hpS (Φ '' P) (hP.image _)
      fun ⟨q, hq, e⟩ => hp (Φ.injective e ▸ hq)
    refine ⟨Φ.trans Φ', hΦ.trans hΦ', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_insert_iff.1 hx with rfl | hx
    · exact hΦ'V
    · show Φ' (Φ x) ∈ V
      rw [hΦ'F (Φ x) (mem_image_of_mem Φ hx) ((hΦ.apply_eq x).trans (hPO.2 hx).1)]
      exact hΦP (mem_image_of_mem Φ hx)

/-- **Squeeze.**  A closed set is pushed off finitely many disjoint discs of the zero set whose
centres it misses, by a level move fixing the centres. -/
theorem exists_levelSqueeze (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O) {K : Set N}
    (hK : IsClosed K) {ι : Type*} [Finite ι] (c : ι → ℂ → N)
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (c i) (ball 0 2))
    (hinj : ∀ i, InjOn (c i) (ball 0 2))
    (hleft : ∀ i, ∀ z ∈ ball (0 : ℂ) 2, ∃ P : N → ℂ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c i z) ∧ ∀ᶠ v in 𝓝 z, P (c i v) = v)
    (hc0 : ∀ i, ∀ z ∈ ball (0 : ℂ) 2, h (c i z) = 0) (hcO : ∀ i, c i '' ball 0 2 ⊆ O)
    (hdisj : Pairwise (Disjoint on fun i => c i '' ball 0 2)) (hK0 : ∀ i, c i 0 ∉ K) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧ (∀ i, Φ (c i 0) = c i 0) ∧
      ∀ i, Disjoint (Φ '' K) (c i '' closedBall 0 1) := by
  classical
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  obtain ⟨ψ, hψ, hψ0, hψl, hψfix, hψγ⟩ := exists_planeFlow
    (V := fun z => χ z • z) (χ.contDiff.smul contDiff_id) (isCompact_closedBall (0 : ℂ) (3 / 2))
    fun z hz => by
      rw [show χ z = 0 from χ.zero_of_le_dist (not_le.1 fun hle => hz hle).le, zero_smul]
  have hsub : closedBall (0 : ℂ) (3 / 2) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  -- the inverse flow shrinks the unit disc
  have hshrink : ∀ T : ℝ, 0 ≤ T → ∀ z ∈ closedBall (0 : ℂ) 1,
      ψ T (Real.exp (-T) • z) = z := fun T hT z hz => by
    have h1 := hψγ (fun s => Real.exp (s - T) • z) T hT fun s hs => by
      have hs' : Real.exp (s - T) • z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_one₀ (Real.exp_le_one_iff.2 (by linarith [hs.2])) (norm_nonneg _)
          (mem_closedBall_zero_iff.1 hz)
      rw [show χ (Real.exp (s - T) • z) = 1 from χ.one_of_mem_closedBall hs', one_smul]
      simpa using (((hasDerivAt_id s).sub_const T).exp.smul_const z)
    simpa using h1
  -- one time serves all the discs
  obtain ⟨T, hT, hTK⟩ : ∃ T : ℝ, 0 ≤ T ∧
      ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, c i (Real.exp (-T) • z) ∉ K := by
    have hone : ∀ i, ∀ᶠ T : ℝ in atTop,
        ∀ z ∈ closedBall (0 : ℂ) 1, c i (Real.exp (-T) • z) ∉ K := fun i => by
      obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1
        (((hc i).continuousOn.continuousAt (ball_mem_nhds (0 : ℂ) two_pos)).preimage_mem_nhds
          (hK.isOpen_compl.mem_nhds (hK0 i)))
      filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hρ] with T hT z hz
      refine hρK ?_
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (mem_closedBall_zero_iff.1 hz)).trans_lt hT
    exact ((eventually_ge_atTop 0).and (eventually_all.2 hone)).exists
  have hψT : ContDiff ℝ ∞ fun p : ℝ × ℂ => ψ (T * p.1) p.2 :=
    hψ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove h O Φ ∧
      (∀ i, Φ (c i 0) = c i 0) ∧
      (∀ i ∈ s, ∀ z ∈ closedBall (0 : ℂ) 1, Φ (c i (Real.exp (-T) • z)) = c i z) ∧
      ∀ i ∉ s, ∀ z ∈ closedBall (0 : ℂ) (3 / 2), Φ (c i z) = c i z by
    obtain ⟨Φ, hΦ, hΦ0, hΦs, -⟩ := key Finset.univ
    refine ⟨Φ, hΦ, hΦ0, fun i => disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    rw [← hΦs i (Finset.mem_univ i) z hz] at hzx
    exact hTK i z hz (Φ.injective hzx ▸ hx)
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨Diffeomorph.refl (𝓡 3) N ∞, IsLevelMove.refl h O, fun _ => rfl, by simp,
      fun _ _ _ _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨Φ, hΦ, hΦ0, hΦs, hΦo⟩ := ih
    obtain ⟨Ψ, hΨ, hΨc, hΨf⟩ := exists_levelMove_of_patch hh hreg (hc a) (hinj a) (hleft a)
      (hc0 a) hO (isCompact_closedBall (0 : ℂ) (3 / 2)) hsub
      ((image_mono hsub).trans (hcO a)) (ψ := fun t => ψ (T * t))
      (ψ' := fun t => ψ (-(T * t))) hψT
      (hψ.comp (((contDiff_const.mul contDiff_fst).neg).prodMk contDiff_snd))
      (fun z => by simp [hψ0]) (fun t z => hψl _ z)
      (fun t z => by simpa using hψl (-(T * t)) z) fun t z hz => hψfix _ z hz
    have hother : ∀ i ≠ a, ∀ z ∈ ball (0 : ℂ) 2, Ψ (c i z) = c i z := fun i hi z hz =>
      hΨf _ (hc0 i z hz) fun hm => disjoint_left.1 (hdisj hi) (mem_image_of_mem _ hz)
        (image_mono hsub hm)
    have hzero : Ψ (c a 0) = c a 0 := by
      rw [hΨc 0 (mem_ball_self two_pos)]
      have h1 := hshrink T hT 0 (mem_closedBall_self zero_le_one)
      rw [smul_zero] at h1
      show c a (ψ (T * 1) 0) = _
      rw [mul_one, h1]
    have hsub1 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 (3 / 2) :=
      closedBall_subset_closedBall (by norm_num)
    refine ⟨Φ.trans Ψ, hΦ.trans hΨ, fun i => ?_, fun i hi z hz => ?_, fun i hi z hz => ?_⟩
    · show Ψ (Φ (c i 0)) = _
      rw [hΦ0]
      by_cases hia : i = a
      · rw [hia, hzero]
      · exact hother i hia 0 (mem_ball_self two_pos)
    · show Ψ (Φ _) = _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have hm : Real.exp (-T) • z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_one₀ (Real.exp_le_one_iff.2 (by linarith)) (norm_nonneg _)
            (mem_closedBall_zero_iff.1 hz)
        rw [hΦo i ha _ (hsub1 hm), hΨc _ (hsub (hsub1 hm))]
        show c i (ψ (T * 1) _) = _
        rw [mul_one, hshrink T hT z hz]
      · rw [hΦs i hi z hz, hother i (fun hia => ha (hia ▸ hi)) z (hsub (hsub1 hz))]
    · show Ψ (Φ _) = _
      rw [Finset.mem_insert, not_or] at hi
      rw [hΦo i hi.2 z hz, hother i hi.1 z (hsub hz)]

end WaldhausenSphere
