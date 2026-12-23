/-
The loop condition by smooth discs and injectivity on fundamental groups.
-/
import Canon.Bridge.Proofs.CassonGordon.Discs
import Canon.Bridge.Proofs.Export.Waldhausen.SurfaceCharts
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.GlobalFunction
import Canon.Bridge.Proofs.Manifold3.OrientableTwoSided
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Bridge.Proofs.Surface.Piece
import Canon.Lemmas.Checks.Manifold3.Proofs.Incompressible
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.Export.Waldhausen.SmoothSphere
import Canon.Lemmas.HeegaardFloer.StandardZero
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Manifold3.TorusDecomposition.Proofs.DefiningFunction
import Canon.Models.TwoHoleDisc

/-!
# Closed incompressible surfaces and fundamental groups

`Manifold3.IsClosedIncompressibleSurface` asks that no smooth disc compresses the surface.  In a
closed orientable three-manifold this is the same as injectivity on fundamental groups, by the loop
theorem.  The topological disc of that theorem lies, near the surface, on one of its two sides; a
smooth function with regular zeros that vanishes on the surface and on a parallel copy behind it is
not negative on the disc, and there an essential loop bounds a smooth disc.

## Main results

* `Checks.SmoothCompression.exists_isCompressingDisc`: from a disc which meets the surface in its
  rim only to a smooth compressing disc.
* `Checks.SmoothCompression.isClosedIncompressibleSurface_iff`: the equivalence.
* `Checks.SmoothCompression.isClosedIncompressibleSurface_iff_isIncompressible`: the closed
  incompressible surfaces among those of `Manifold3.IsIncompressible`.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Checks.SmoothCompression

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth profile on the line: one away from the origin, regular zeros at `0` and at a negative
number, negative only between them. -/
theorem exists_profile {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ψ : ℝ → ℝ) (a : ℝ), 0 < a ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, δ ≤ |t| → ψ t = 1) ∧
      (∀ t, ψ t = 0 ↔ t = 0 ∨ t = -a) ∧ (∀ t, 0 ≤ t → 0 ≤ ψ t) ∧
      ∀ t, ψ t = 0 → deriv ψ t ≠ 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set a := δ / 4
  have ha : 0 < a := by positivity
  set q : ℝ → ℝ := fun t => t * (t + a)
  have hq : ContDiff ℝ ∞ q := contDiff_id.mul (contDiff_id.add contDiff_const)
  have hone : ∀ t, |t| ≤ δ / 2 → β t = 1 := fun t ht =>
    β.one_of_mem_closedBall (by simpa using ht)
  have hpos : ∀ t, t < -a ∨ 0 < t → 0 < 1 - β t + β t * q t := by
    intro t ht
    have hqt : 0 < q t := by
      rcases ht with ht | ht
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos ht (by linarith)
    rcases β.le_one.lt_or_eq (a := β t) with h | h
    · have := mul_nonneg (β.nonneg (x := t)) hqt.le
      linarith
    · rw [h]
      linarith
  have hin : ∀ t, -a ≤ t → t ≤ 0 → |t| ≤ δ / 2 := fun t h1 h2 =>
    abs_le.2 ⟨by linarith [show a = δ / 4 from rfl], by linarith⟩
  have hzero : ∀ t, 1 - β t + β t * q t = 0 ↔ t = 0 ∨ t = -a := by
    intro t
    constructor
    · intro h0
      by_contra! hne
      rcases lt_or_ge t (-a) with h | h
      · exact (hpos t (Or.inl h)).ne' h0
      rcases lt_or_ge 0 t with h' | h'
      · exact (hpos t (Or.inr h')).ne' h0
      rw [hone t (hin t h h')] at h0
      rcases mul_eq_zero.1 (show q t = 0 by linarith) with h2 | h2
      · exact hne.1 h2
      · exact hne.2 (by linarith)
    · rintro (rfl | rfl)
      · simp [q, hone 0 (by simpa using half_pos hδ |>.le)]
      · simp [q, hone (-a) (hin _ le_rfl (by linarith))]
  refine ⟨fun t => 1 - β t + β t * q t, a, ha,
    (contDiff_const.sub β.contDiff).add (β.contDiff.mul hq), fun t ht => ?_, hzero,
    fun t ht => ?_, fun t ht => ?_⟩
  · simp only [β.zero_of_le_dist (show β.rOut ≤ dist t 0 by simpa using ht)]
    ring
  · rcases ht.eq_or_lt with rfl | h
    · exact ((hzero 0).2 (Or.inl rfl)).ge
    · exact (hpos t (Or.inr h)).le
  · have hev : (fun s => 1 - β s + β s * q s) =ᶠ[𝓝 t] q := by
      have hlt : |t| < δ / 2 := by
        rcases (hzero t).1 ht with rfl | rfl
        · simpa using hδ
        · rw [abs_neg, abs_of_pos ha]
          linarith [show a = δ / 4 from rfl]
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const hlt] with s hs
      rw [hone s hs.le]
      ring
    have hd : HasDerivAt q (2 * t + a) t :=
      ((hasDerivAt_id t).mul ((hasDerivAt_id t).add_const a)).congr_deriv (by simp; ring)
    rw [hev.deriv_eq, hd.deriv]
    rcases (hzero t).1 ht with rfl | rfl <;> intro h <;> linarith

variable [T2Space N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A disc that meets a surface in its rim only is, near the surface, on one side. -/
theorem exists_side {F : ℂ → N} {S O : Set N} {f : N → ℝ} (hF : ContinuousOn F (closedBall 0 1))
    (hFS : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ S ↔ ‖z‖ = 1) (hf : Continuous f) (hO : IsOpen O)
    (hS : S = {x ∈ O | f x = 0}) :
    ∃ V, IsOpen V ∧ S ⊆ V ∧ V ⊆ O ∧ ((∀ x ∈ F '' closedBall 0 1 ∩ V, 0 ≤ f x) ∨
      ∀ x ∈ F '' closedBall 0 1 ∩ V, f x ≤ 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, r < ‖z‖ → F z ∈ O := by
    have hC : IsCompact (closedBall (0 : ℂ) 1 ∩ F ⁻¹' Oᶜ) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        (hF.preimage_isClosed_of_isClosed isClosed_closedBall hO.isClosed_compl) inter_subset_left
    rcases (closedBall (0 : ℂ) 1 ∩ F ⁻¹' Oᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun z hz _ => by_contra fun h => he.le ⟨hz, h⟩⟩
    obtain ⟨w, hw, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖w‖, norm_nonneg _, (mem_closedBall_zero_iff.1 hw.1).lt_of_ne fun h => hw.2
      (hS.le ((hFS w hw.1).2 h)).1, fun z hz hlt => by_contra fun h => ?_⟩
    exact (hmax ⟨hz, h⟩ : ‖z‖ ≤ ‖w‖).not_gt hlt
  set ρ := (1 + r) / 2
  have hρr : r < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hball : closedBall (0 : ℂ) ρ ⊆ closedBall 0 1 := closedBall_subset_closedBall hρ1.le
  have hcl : IsClosed (F '' closedBall 0 ρ) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hF.mono hball)).isClosed
  have hsub : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} ⊆ closedBall 0 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.2.le
  have hne : ∀ z ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}, f (F z) ≠ 0 := fun z hz h0 =>
    hz.2.ne ((hFS z (hsub hz)).1 (hS.ge ⟨hr z (hsub hz) hz.1, h0⟩))
  have hann : IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    simpa using TwoHoleDisc.isPreconnected_annulusAround 0 (ρ := 1) hr0
  have hsign : (∀ z ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}, 0 ≤ f (F z)) ∨
      ∀ z ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}, f (F z) ≤ 0 := by
    by_contra! h
    obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := h
    obtain ⟨u, hu, hu0⟩ := hann.intermediate_value hz hw
      (hf.comp_continuousOn (hF.mono hsub)) ⟨hz0.le, hw0.le⟩
    exact hne u hu hu0
  have hcase : ∀ x ∈ F '' closedBall 0 1 ∩ (O ∩ (F '' closedBall 0 ρ)ᶜ),
      f x = 0 ∨ ∃ z ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}, F z = x := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzO, hzρ⟩
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
    · exact Or.inl (hS.le ((hFS z hz).2 h)).2
    · exact Or.inr ⟨z, ⟨hρr.trans (lt_of_not_ge fun h' => hzρ
        ⟨z, mem_closedBall_zero_iff.2 h', rfl⟩), h⟩, rfl⟩
  refine ⟨O ∩ (F '' closedBall 0 ρ)ᶜ, hO.inter hcl.isOpen_compl, fun x hx => ⟨(hS.le hx).1, ?_⟩,
    inter_subset_left, hsign.imp (fun h x hx => ?_) fun h x hx => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact ((mem_closedBall_zero_iff.1 hz).trans_lt hρ1).ne ((hFS z (hball hz)).1 hx)
  · rcases hcase x hx with h0 | ⟨z, hz, rfl⟩
    exacts [h0.ge, h z hz]
  · rcases hcase x hx with h0 | ⟨z, hz, rfl⟩
    exacts [h0.le, h z hz]

variable [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **A function with a given surface among its zeros and a compact set on one side.**  Let `S` be
the part in an open set of the zeros of a smooth function `f`, regular there, and let the compact
set `K` lie near `S` where `f` is not negative.  Then some smooth function with regular zeros
vanishes on `S` and on another closed set only, and is not negative on `K`. -/
theorem exists_sideFunction {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {O S K : Set N}
    (hO : IsOpen O) (hS : S = {x ∈ O | f x = 0}) (hSc : IsClosed S)
    (hreg : ∀ x ∈ S, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) (hK : ∀ x ∈ K ∩ O, 0 ≤ f x) :
    ∃ H : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) ∧ (∀ x ∈ S, H x = 0) ∧
      IsClosed {x | H x = 0 ∧ x ∉ S} ∧ ∀ x ∈ K, 0 ≤ H x := by
  classical
  -- an open set about the surface on whose closure the function has no other zeros and is regular
  obtain ⟨O₁, hO₁, hSO₁, hcl⟩ := normal_exists_closure_subset hSc
    (hO.inter (Manifold.isOpen_setOf_mfderiv_ne_zero hf)) fun x hx => ⟨(hS.le hx).1, hreg x hx⟩
  -- on the frontier the function is bounded away from zero
  obtain ⟨δ, hδ, hfr⟩ : ∃ δ > 0, ∀ x ∈ frontier O₁, δ < |f x| := by
    rcases (frontier O₁).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd (he ▸ hx) (notMem_empty x)⟩
    obtain ⟨z, hz, hmin⟩ := isClosed_frontier.isCompact.exists_isMinOn hne
      (continuous_abs.comp hf.continuous).continuousOn
    have hz0 : 0 < |f z| := abs_pos.2 fun h0 => by
      rw [hO₁.frontier_eq] at hz
      exact hz.2 (hSO₁ (hS.ge ⟨(hcl hz.1).1, h0⟩))
    exact ⟨|f z| / 2, half_pos hz0, fun x hx => (half_lt_self hz0).trans_le (hmin hx)⟩
  obtain ⟨ψ, a, ha, hψ, hψ1, hψ0, hψpos, hψd⟩ := exists_profile hδ
  have hC : ∀ T : Set ℝ, IsClosed T → (∀ t ∈ T, |t| ≤ δ) → IsClosed {x ∈ O₁ | f x ∈ T} := by
    intro T hT hTδ
    convert isClosed_closure.inter (hT.preimage hf.continuous) using 1
    ext x
    refine ⟨fun hx => ⟨subset_closure hx.1, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
    by_contra hn
    exact (hfr x (hO₁.frontier_eq ▸ ⟨hx.1, hn⟩)).not_ge (hTδ _ hx.2)
  set H : N → ℝ := fun x => if x ∈ O₁ then ψ (f x) else 1
  have hin : ∀ x ∈ O₁, H =ᶠ[𝓝 x] ψ ∘ f := fun x hx =>
    eventually_of_mem (hO₁.mem_nhds hx) fun y hy => if_pos hy
  have hzero : ∀ x, H x = 0 ↔ x ∈ O₁ ∧ (f x = 0 ∨ f x = -a) := by
    intro x
    by_cases hx : x ∈ O₁
    · simp [H, hx, hψ0]
    · simp [H, hx]
  have hSiff : ∀ x ∈ O₁, x ∈ S ↔ f x = 0 := fun x hx => by
    rw [hS]
    exact ⟨fun h => h.2, fun h => ⟨(hcl (subset_closure hx)).1, h⟩⟩
  refine ⟨H, fun x => ?_, fun x hx => ?_, fun x hx => (hzero x).2 ⟨hSO₁ hx,
    Or.inl ((hSiff x (hSO₁ hx)).1 hx)⟩, ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ O₁
    · exact ((hψ.contMDiff (f := ψ) _).comp x (hf x)).congr_of_eventuallyEq (hin x hx)
    · have hcl' := hC (Icc (-δ) δ) isClosed_Icc fun t ht => abs_le.2 ht
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hcl'.isOpen_compl.mem_nhds fun h => hx h.1) fun y hy => ?_)
      by_cases hy' : y ∈ O₁
      · simp only [H, if_pos hy']
        exact hψ1 _ (le_of_not_ge fun h => hy ⟨hy', abs_le.1 h⟩)
      · simp [H, hy']
  · obtain ⟨hxO, hx0⟩ := (hzero x).1 hx
    intro h0
    refine (hcl (subset_closure hxO)).2 (ContinuousLinearMap.ext fun v => ?_)
    rw [(hin x hxO).mfderiv_eq, mfderiv_comp x ((hψ.contMDiff (f := ψ) _).mdifferentiableAt
      (by simp)) ((hf x).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h0
    have h1 := DFunLike.congr_fun h0 v
    rw [show fderiv ℝ ψ (f x) = ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ (f x)) from
      toSpanSingleton_deriv.symm] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hψd _ ((hψ0 _).2 hx0))
  · convert hC {-a} isClosed_singleton ?_ using 1
    · ext x
      refine ⟨fun hx => ?_, fun hx => ⟨(hzero x).2 ⟨hx.1, Or.inr hx.2⟩, fun h => ?_⟩⟩
      · obtain ⟨hxO, h0 | h0⟩ := (hzero x).1 hx.1
        · exact absurd ((hSiff x hxO).2 h0) hx.2
        · exact ⟨hxO, h0⟩
      · have h1 : f x = -a := hx.2
        linarith [(hSiff x hx.1).1 h]
    · rintro t rfl
      by_contra! h
      have := hψ1 (-a) h.le
      rw [(hψ0 _).2 (Or.inr rfl)] at this
      exact zero_ne_one this
  · by_cases hxO : x ∈ O₁
    · simp only [H, if_pos hxO]
      exact hψpos _ (hK x ⟨hx, (hcl (subset_closure hxO)).1⟩)
    · simp [H, hxO]

/-- **A disc on one side of a surface gives a smooth compressing disc.** -/
theorem exists_isCompressingDisc {F : ℂ → N} {S O : Set N} {f : N → ℝ}
    (hF : ContinuousOn F (closedBall 0 1)) (hFS : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ S ↔ ‖z‖ = 1)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hO : IsOpen O) (hS : S = {x ∈ O | f x = 0})
    (hSc : IsClosed S) (hreg : ∀ x ∈ S, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hess : ¬ ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) S ∧
      EqOn G F (sphere 0 1)) : ∃ D, Manifold3.IsCompressingDisc S D := by
  obtain ⟨V, hV, hSV, hVO, hside⟩ := exists_side hF hFS hf.continuous hO hS
  obtain ⟨H, hH, hHreg, hHS, hHc, hHF⟩ : ∃ H : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) ∧ (∀ x ∈ S, H x = 0) ∧
      IsClosed {x | H x = 0 ∧ x ∉ S} ∧ ∀ x ∈ F '' closedBall 0 1, 0 ≤ H x := by
    have hSV' : S = {x ∈ V | f x = 0} := Subset.antisymm (fun x hx => ⟨hSV hx, (hS.le hx).2⟩)
      fun x hx => hS.ge ⟨hVO hx.1, hx.2⟩
    rcases hside with h | h
    · exact exists_sideFunction hf hV hSV' hSc hreg h
    · refine exists_sideFunction (f := fun x => -f x) hf.neg hV (by simpa using hSV') hSc
        (fun x hx h0 => hreg x hx ?_) fun x hx => neg_nonneg.2 (h x hx)
      rw [show (fun x => -f x) = -f from rfl, mfderiv_neg] at h0
      exact neg_eq_zero.1 h0
  obtain ⟨h, hh0, hh, -⟩ := hSc.isOpen_compl.exists_contMDiff_support_eq (𝓡 3) (n := ⊤)
  obtain rfl : S = {x | h x = 0} := by
    rw [← compl_compl S, ← hh0]
    ext x
    simp
  obtain ⟨D⟩ := WaldhausenSphere.exists_levelDisc hH hHreg hh.continuous hHS hHc isOpen_univ hF
    (fun z hz => hHF _ ⟨z, hz, rfl⟩) (fun z hz => ⟨(hFS z (sphere_subset_closedBall hz)).2
      (mem_sphere_zero_iff_norm.1 hz), mem_univ _⟩) hess
  obtain ⟨a, ha, hn, -⟩ := D.exists_band hH hHreg hHS hHc isOpen_univ
  let b : WaldhausenSphere.Band H := ⟨a.toFun, a.contMDiffOn, a.injOn, a.exists_leftInverse,
    fun z hz => hHS _ (a.map_eq_zero z hz)⟩
  have hb : b.IsEssential := fun hb => ha <| by
    obtain ⟨G, hG, hGH, hGb⟩ :=
      (WaldhausenSphere.nullhomotopic_iff_exists_disc (Z := {x | H x = 0}) b.loop).1 hb
    refine (WaldhausenSphere.nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).2
      ⟨G, hG, mapsTo_iff_image_subset.2 ?_, hGb⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.image G hG) _ _ hSc hHc ?_
      (eq_empty_of_forall_notMem fun x hx => hx.2.2.2 hx.2.1)).resolve_right fun h1 =>
        (h1 ⟨(1 : Circle), by simp, rfl⟩).2 ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (em (h (G z) = 0)).imp id fun h2 => ⟨hGH hz, h2⟩
    · rw [hGb 1]
      exact a.map_eq_zero _ (WaldhausenSphere.Band.norm_mem (Circle.norm_coe 1))
  have hfr : frontier {x | 0 ≤ H x} = {x | H x = 0} := by
    refine Subset.antisymm (fun x hx => (frontier_le_subset_eq continuous_const
      hH.continuous hx).symm) fun x hx => ?_
    refine ⟨subset_closure (show 0 ≤ H x from (show H x = 0 from hx).ge), fun hi =>
      hHreg x hx (Manifold.mfderiv_eq_zero_of_isLocalMin hH ?_)⟩
    filter_upwards [isOpen_interior.mem_nhds hi] with y hy
    exact (show H x = 0 from hx).trans_le (interior_subset (s := {x | 0 ≤ H x}) hy)
  obtain ⟨D, ⟨hD, -, hDno⟩, hDb⟩ :=
    CassonGordon.exists_isEssentialDiscIn hH hHreg rfl hfr b hb hn
  have hDS : D ∩ frontier {x | 0 ≤ H x} = D ∩ {x | h x = 0} :=
    Subset.antisymm (fun x hx => ⟨hx.1, a.core_subset (hDb.le hx)⟩)
      fun x hx => ⟨hx.1, hfr ▸ hHS x hx.2⟩
  refine ⟨D, hDS ▸ hD, fun ⟨g, hg, hgD⟩ => hDno ?_⟩
  have hsub : {x | h x = 0} ⊆ frontier {x | 0 ≤ H x} := hfr ▸ hHS
  refine ⟨inclusion hsub ∘ g, (IsEmbedding.inclusion hsub).comp hg, ?_⟩
  rw [image_comp, hgD]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun hx => ⟨⟨x, (hDS.le ⟨hx, x.2⟩).2⟩, hx, rfl⟩

/-- A closed orientable smooth surface of a closed orientable three-manifold is two-sided. -/
theorem isTwoSided_of_isSmoothSurface (hor : Manifold.IsOrientableB (𝓡 3) N) {S : Set N}
    (hS : Manifold3.IsSmoothSurface S) {g : ℕ} (hg : Surface.IsOfType ↥S g 0 0) :
    Canon.IsTwoSided S := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  refine Canon.isTwoSided_of_isOrientableManifold (Bridge.isOrientableManifold_of_isOrientableB hor)
    (Export.manifoldInterior_eq_univ_of_boundary_eq_empty .of_chartedSpace_euclideanSpace
      TopManifold.boundary_eq_empty_of_chartedSpace)
    (isCompact_iff_compactSpace.2 hg.compactSpace) (fun x hx => ?_) hg.isOrientableManifold_other
  obtain ⟨Φ, hxΦ, hΦ⟩ := hS x hx
  exact ⟨Φ.toOpenPartialHomeomorph, hxΦ, fun y hy => Export.mem_iff_coord_two hΦ hy⟩

/-- A closed orientable smooth surface of a closed orientable three-manifold is, in an open set,
the zero set of a smooth function that is regular on it. -/
theorem exists_definingFunction (hor : Manifold.IsOrientableB (𝓡 3) N) {S : Set N}
    (hS : Manifold3.IsSmoothSurface S) {g : ℕ} (hg : Surface.IsOfType ↥S g 0 0) :
    ∃ (f : N → ℝ) (O : Set N), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ IsOpen O ∧ S = {x ∈ O | f x = 0} ∧
      ∀ x ∈ S, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hg.compactSpace
  let := Canon.spaceHalfCharts N
  have := Canon.isManifold_spaceHalfCharts N
  have hbd : (𝓡∂ 3).boundary N = ∅ := Canon.boundary_halfSpaceChartedSpace (𝓡 3) _
  obtain ⟨U, F, hU, hF, hSU, hFreg⟩ := NormalSurfaces.TorusFamily.exists_definingFunction hSc
    (fun x _ => by rw [← (𝓡∂ 3).compl_boundary, hbd]; exact notMem_empty x)
    (isTwoSided_of_isSmoothSurface hor hS hg) fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hS x hx
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
      have hL : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => Φ y 2) Φ.source :=
        L.contMDiff.comp_contMDiffOn Φ.contMDiffOn_toFun
      have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x := ⟨Φ, hxΦ, fun _ _ => rfl⟩
      obtain ⟨v, hv⟩ := (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      have h1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Φ y 2) x v : ℝ) = 1 := by
        have h2 := mfderiv_comp x (L.mdifferentiableAt (x := Φ x)) (hloc.mdifferentiableAt
          (by simp))
        have h3 : L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 1 := by simp [L]
        rw [ContinuousLinearMap.mfderiv_eq] at h2
        exact (DFunLike.congr_fun h2 v).trans ((congrArg L hv).trans h3)
      exact ⟨Φ.source, fun y => Φ y 2, Φ.open_source, hxΦ, Canon.contMDiffOn_spaceHalfCharts hL,
        fun y hy => Export.mem_iff_coord_two hΦ hy, _, fun h0 => one_ne_zero (α := ℝ) (h1.symm.trans
          ((Canon.mfderiv_spaceHalfCharts_apply Φ.open_source hL hxΦ v).trans h0))⟩
  obtain ⟨h, O, hh, hreg, hO, hSO⟩ := Manifold3.CyclicSurgery.exists_function_regular_zeros
    (A := S) ⟨hSc.isClosed, U, F, hU, hF.contMDiffOn, hSU, fun x hx => by
      by_contra! h0
      exact hFreg x hx (ContinuousLinearMap.ext fun v => h0 v fun hb => absurd hb (hbd ▸
        notMem_empty x))⟩
  exact ⟨h, O, hh, hO, hSO, fun x hx => hreg x (hSO.le hx).2⟩

/-- **The loop condition and fundamental groups.**  Let `S` be a smooth closed connected orientable
surface of positive genus in a closed orientable three-manifold.  It is incompressible, that is, no
smooth disc compresses it, exactly when its fundamental group injects. -/
theorem isClosedIncompressibleSurface_iff (hor : Manifold.IsOrientableB (𝓡 3) N) {S : Set N}
    (hS : Manifold3.IsSmoothSurface S) {g : ℕ} (hg : 1 ≤ g) (hT : Surface.IsOfType ↥S g 0 0) :
    Manifold3.IsClosedIncompressibleSurface S ↔ Manifold3.IsPi1Injective S := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN : TopManifold.IsTopologicalManifold 3 N := .of_chartedSpace_euclideanSpace
  have hSc : IsClosed S := (isCompact_iff_compactSpace.2 hT.compactSpace).isClosed
  have hS2 : Canon.IsTopologicalManifoldWithBoundary 2 S := hT.isOrientableManifold_other.1
  have h2 := isTwoSided_of_isSmoothSurface hor hS hT
  have key : Manifold3.IsLoopIncompressible S ↔ Manifold3.IsPi1Injective S :=
    Manifold3.isLoopIncompressible_iff_isPi1Injective_of_isTwoSided hN.toOther
      (h2.toManifold3.isProperlyEmbeddedSurface hN (.ofOther hS2) hSc) h2
  rw [← key]
  constructor
  · rintro ⟨-, -, hno⟩ d hd hdS
    by_contra hb
    obtain ⟨f, O, hf, hO, hSO, hreg⟩ := exists_definingFunction hor hS hT
    classical
    let F : ℂ → N := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then d ⟨z, hz⟩ else d ⟨0, by simp⟩
    have hFd : ∀ z : closedBall (0 : ℂ) 1, F z = d z := fun z => dif_pos z.2
    have hF : ContinuousOn F (closedBall 0 1) :=
      continuousOn_iff_continuous_domRestrict.2 (hd.continuous.congr fun z => (hFd z).symm)
    have hFS : ∀ z ∈ closedBall (0 : ℂ) 1, F z ∈ S ↔ ‖z‖ = 1 := fun z hz => by
      rw [hFd ⟨z, hz⟩]
      exact Set.ext_iff.1 hdS ⟨z, hz⟩
    have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall 0 1 := fun u =>
      mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
    obtain ⟨D, hD⟩ := exists_isCompressingDisc hF hFS hf hO hSO hSc hreg fun ⟨G, hG, hGS, hGF⟩ => by
      let R : C(Circle, {x // x ∈ S}) := ⟨fun u => ⟨F u, (hFS u (hu u)).2 (Circle.norm_coe u)⟩,
        (hF.comp_continuous continuous_subtype_val hu).subtype_mk _⟩
      have hR : R.Nullhomotopic := (WaldhausenSphere.nullhomotopic_iff_exists_disc R).2
        ⟨G, hG, hGS, fun u => hGF (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))⟩
      have hRi : Injective R := fun u v huv => by
        have h1 : F u = F v := congrArg Subtype.val huv
        rw [hFd ⟨u, hu u⟩, hFd ⟨v, hu v⟩] at h1
        exact Circle.ext (Subtype.mk_eq_mk.1 (hd.injective h1))
      refine hb ?_
      convert Manifold3.boundsDisk_range_of_nullhomotopic hS2 hRi hR using 1
      ext x
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext ((hFd z).trans hzx)⟩
      · rintro ⟨u, rfl⟩
        exact ⟨⟨u, hu u⟩, Circle.norm_coe u, (hFd ⟨u, hu u⟩).symm⟩
    exact hno D hD
  · intro h
    refine ⟨hS, ⟨g, hg, hT⟩, ?_⟩
    rintro D ⟨⟨f, ⟨U, -, hU, hf⟩, hi, -, himg, hrim⟩, hno⟩
    have hd := (hf.continuousOn.mono hU).domRestrict.isClosedEmbedding hi.injective
    have hS' : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∈ S ↔ ‖z‖ = 1 := fun z hz => by
      constructor
      · intro hzS
        obtain ⟨w, hw, hwz⟩ := hrim.superset ⟨himg.subset ⟨z, hz, rfl⟩, hzS⟩
        exact hi (sphere_subset_closedBall hw) hz hwz ▸ mem_sphere_zero_iff_norm.1 hw
      · exact fun hz' => (hrim.subset ⟨z, mem_sphere_zero_iff_norm.2 hz', rfl⟩).2
    refine hno ?_
    convert h _ hd.isEmbedding (Set.ext fun z => hS' z z.2) using 1
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hwx⟩ := hrim.superset ⟨hx, x.2⟩
      exact ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw, hwx⟩
    · rintro ⟨z, -, hzx⟩
      exact himg.subset ⟨z, z.2, hzx⟩

/-- **Smooth compressing discs and Thurston's condition.**  In a closed orientable three-manifold
the closed incompressible surfaces are the smooth closed connected orientable surfaces of positive
genus that are incompressible in the sense of `Manifold3.IsIncompressible`: every circle on the
surface that bounds a disc meeting it nowhere else bounds a disc on the surface. -/
theorem isClosedIncompressibleSurface_iff_isIncompressible (hor : Manifold.IsOrientableB (𝓡 3) N)
    {S : Set N} : Manifold3.IsClosedIncompressibleSurface S ↔ Manifold3.IsSmoothSurface S ∧
      (∃ g : ℕ, 1 ≤ g ∧ Surface.IsOfType S g 0 0) ∧ Manifold3.IsIncompressible S := by
  have key : ∀ (hS : Manifold3.IsSmoothSurface S) {g : ℕ} (_ : 1 ≤ g)
      (_ : Surface.IsOfType S g 0 0), Manifold3.IsClosedIncompressibleSurface S ↔
        Manifold3.IsIncompressible S := by
    intro hS g hg hT
    have : SecondCountableTopology N :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
    have hS2 : TopManifold.IsTopologicalManifold 2 S := hT.isTopologicalManifold
    have hc : IsConnected S := isConnected_iff_connectedSpace.2 hT.connectedSpace
    have hcomp : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
      hc.isPreconnected.connectedComponentIn hx
    have hb : TopManifold.boundary 2 S = ∅ := hT.topManifold_boundary_eq_empty_iff.2 rfl
    rw [isClosedIncompressibleSurface_iff hor hS hg hT,
      StronglyIncompressible.isIncompressible_iff .of_chartedSpace_euclideanSpace hS2
        (fun x hx => absurd (hb ▸ hx) (notMem_empty x))
        (isCompact_iff_compactSpace.2 hT.compactSpace).isClosed hc.nonempty
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
        (isTwoSided_of_isSmoothSurface hor hS hT).toManifold3] <;> rw [hcomp x hx]
    · rintro ⟨e⟩
      have h0 := hT.genus_unique (Surface.isOfType_of_homeomorph_standard (g := 0)
        (e.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)))
      omega
    · exact fun h => (ClosedSurfaces.isNonorientableOfGenus_one_of_isProjectivePlane h).not_isOfType
        g hT
    · rintro ⟨⟨e⟩, -⟩
      have h0 := hT.genus_unique (Surface.isOfType_closedBall_complex.of_homeomorph e.symm)
      omega
  exact ⟨fun h => ⟨h.1, h.2.1, let ⟨_, hg, hT⟩ := h.2.1; (key h.1 hg hT).1 h⟩,
    fun ⟨hS, ⟨_, hg, hT⟩, h⟩ => (key hS hg hT).2 h⟩

end Checks.SmoothCompression
