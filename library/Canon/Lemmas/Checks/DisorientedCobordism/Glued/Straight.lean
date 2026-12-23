/-
Collars of a disoriented surface in which the seams are straight.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CoverPiece
import Canon.Lemmas.Checks.DisorientedCobordism.CutMarks
import Canon.Lemmas.Checks.DisorientedCobordism.Glued.Paste
import Canon.Lemmas.OpenClosedTFT.Smoothing.CollarExtend
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Squeeze

/-!
# Collars in which the seams are straight

## Main results

* `Manifold.IsNeatAt.exists_halfPlane`: a neat function is a coordinate of an embedded half plane.
* `ClarkMorrisonWalker.SmoothCobordism.exists_straightCollar`: the collar.
-/

open Set Function Topology Manifold Sum Filter Module OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [IsManifold (𝓡∂ 2) ∞ N]

/-- At a boundary point at which it vanishes, a neat function is a coordinate of an embedded half
plane. -/
theorem IsNeatAt.exists_halfPlane {h : N → ℝ} {x : N} (hx : IsNeatAt h x) {O : Set N}
    (hO : O ∈ 𝓝 x) (hh : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O) (hb : (𝓡∂ 2).IsBoundaryPoint x)
    (h0 : h x = 0) : ∃ e : EuclideanHalfSpace 2 → N, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e ∧
      Injective e ∧ range e ⊆ O ∧ e (OpenClosedTFT.planePoint 0) = x ∧
      ∀ᶠ y in 𝓝 (OpenClosedTFT.planePoint 0), h (e y) = y.1 1 := by
  obtain ⟨Φ, hxΦ, hΦO, hΦ⟩ := hx.exists_partialDiffeomorph hO hh
  have hΦd : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ Φ x := ⟨Φ, hxΦ, fun _ _ => rfl⟩
  have hp0 : (OpenClosedTFT.planePoint 0).1 = 0 := by
    ext i
    fin_cases i <;> simp [OpenClosedTFT.planePoint]
  have hΦx : Φ x = OpenClosedTFT.planePoint 0 := by
    have h1 := HalfSpace.mem_boundary_iff.1 ((hΦd.isBoundaryPoint_iff (by simp)).1 hb)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [hp0]
    fin_cases i
    · exact h1
    · exact (hΦ x hxΦ).trans h0
  have hT : Φ.target ∈ 𝓝 (OpenClosedTFT.planePoint 0) :=
    Φ.open_target.mem_nhds (hΦx ▸ Φ.map_source hxΦ)
  obtain ⟨U, hU, hUT⟩ := (mem_nhds_subtype _ _ _).1 hT
  rw [hp0] at hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨q, hq, hqi, -, hqr, hqc, -⟩ := exists_halfPlaneSqueeze (half_pos hr) (half_lt_self hr)
  have hqT : ∀ y, q y ∈ Φ.target := fun y => hUT (hrU (mem_ball_zero_iff.2 (by
    have h1 : q y ∈ {y : EuclideanHalfSpace 2 | ‖y.1‖ < r} := hqr ▸ mem_range_self y
    exact h1)))
  have hqs : ∀ᶠ y in 𝓝 (OpenClosedTFT.planePoint 0), q y = y := by
    have h1 : ∀ᶠ y : EuclideanHalfSpace 2 in 𝓝 (OpenClosedTFT.planePoint 0), ‖y.1‖ < r / 2 :=
      continuous_subtype_val.norm.continuousAt.eventually_lt_const (by
        show ‖(OpenClosedTFT.planePoint 0).1‖ < r / 2
        rw [hp0, norm_zero]
        exact half_pos hr)
    exact h1.mono fun y hy => hqc y hy.le
  refine ⟨fun y => Φ.symm (q y), fun y => ?_, fun y z hyz => hqi (Φ.symm.injOn (hqT y) (hqT z) hyz),
    ?_, ?_, hqs.mono fun y hy => ?_⟩
  · exact (hq y).comp (𝓡∂ 2) N ⟨Φ.symm, hqT y, fun _ _ => rfl⟩
  · rintro _ ⟨y, rfl⟩
    exact hΦO (Φ.map_target (hqT y))
  · show Φ.symm (q (OpenClosedTFT.planePoint 0)) = x
    rw [hqs.self_of_nhds, ← hΦx]
    exact Φ.left_inv hxΦ
  · have h1 := hΦ _ (Φ.map_target (hqT y))
    exact h1.symm.trans (congrArg (fun z : EuclideanHalfSpace 2 => z.1 1)
      ((Φ.right_inv (hqT y)).trans hy))

end Manifold

namespace ClarkMorrisonWalker.SmoothCobordism

attribute [local instance] OpenClosedTFT.boundaryCurve OpenClosedTFT.isManifold_boundaryCurve

variable {S T : DisorientedSmoothing} (M : SmoothCobordism S T)

/-- **A collar in which the seams are straight**: near the marks functions that define the seams are
constant along it. -/
theorem exists_straightCollar : ∃ (φ : EndMark S T → M.carrier → ℝ)
    (c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M.carrier → M.carrier),
    (∀ m, M.disorientation.Defines (φ m) (M.mark m)) ∧ Injective c ∧
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ (∀ b, c (halfLineMk 0, b) = b) ∧
    ∀ m b, b.1 = M.mark m → ∀ᶠ p in 𝓝 (halfLineMk 0, b), φ m (c p) = φ m p.2 := by
  choose φ hφ using fun m => Khovanov.DisorientedManifold.exists_defines (M.mark_mem_seam m)
  have hn : ∀ m, IsNeatAt (φ m) (M.mark m) := fun m => by
    obtain ⟨U, hU, -, h0, -, hfr, -⟩ := hφ m
    exact Khovanov.DisorientedManifold.IsNeat.isNeatAt (d := M.disorientation)
      (fun _ h => exists_direction h) (M.mark_mem_seam m)
      (hfr _ (mem_of_mem_nhds hU) (M.mark_mem_seam m))
  obtain ⟨V, hV, hVd⟩ := (Set.finite_range M.mark).t2_separation
  have h1 : ∀ m, ∃ e : EuclideanHalfSpace 2 → M.carrier, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ e ∧
      Injective e ∧ range e ⊆ V (M.mark m) ∧ e (OpenClosedTFT.planePoint 0) = M.mark m ∧
      ∀ᶠ y in 𝓝 (OpenClosedTFT.planePoint 0), φ m (e y) = y.1 1 := fun m => by
    obtain ⟨U, hU, hs, h0, -⟩ := hφ m
    have h2 : U ∩ V (M.mark m) ∈ 𝓝 (M.mark m) := inter_mem hU ((hV _).2.mem_nhds (hV _).1)
    obtain ⟨e, he, hei, heO, hex, hey⟩ := (hn m).exists_halfPlane h2 (hs.mono inter_subset_left)
      (M.isBoundaryPoint_mark m) ((h0 _ (mem_of_mem_nhds hU)).2 (M.mark_mem_seam m))
    exact ⟨e, he, hei, heO.trans inter_subset_right, hex, hey⟩
  choose e he hei heV hex hey using h1
  obtain ⟨c, hc, hci, hc0, hce, -⟩ := exists_collar_extending e he hei
    (fun m m' hm => (hVd (mem_range_self m) (mem_range_self m') (injective_mark.ne hm)).mono
      (heV m) (heV m')) (κ := PEmpty.{1}) PEmpty.elim nofun nofun nofun nofun
  refine ⟨φ, c, hφ, hci, hc, hc0, fun m b hb => ?_⟩
  have h0 : invFun (e m) b.1 = OpenClosedTFT.planePoint 0 := by
    rw [hb, ← hex m]
    exact leftInverse_invFun (hei m) _
  have h2 : Tendsto (fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M.carrier =>
      invFun (e m) p.2.1) (𝓝 (halfLineMk 0, b)) (𝓝 (OpenClosedTFT.planePoint 0)) := by
    have h3 := (isLocalDiffeomorphAt_invFun_apply (he m) (hei m)
      (OpenClosedTFT.planePoint 0)).contMDiffAt.continuousAt
    rw [hex m, ← hb] at h3
    have h4 : Tendsto (fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M.carrier =>
        invFun (e m) p.2.1) (𝓝 (halfLineMk 0, b)) (𝓝 (invFun (e m) b.1)) :=
      ContinuousAt.comp (g := invFun (e m)) (x := (halfLineMk 0, b)) h3
        (continuous_subtype_val.comp continuous_snd).continuousAt
    rwa [h0] at h4
  have h5 : Tendsto (IsCollarGerm.straight (e m)) (𝓝 (halfLineMk 0, b)) (𝓝 0) := by
    have h6 := (contMDiff_planeCoord.continuous.tendsto _).comp h2
    have h7 : Tendsto (fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M.carrier =>
        halfLineCoord p.1 • Complex.I) (𝓝 (halfLineMk 0, b)) (𝓝 0) :=
      ((continuous_halfLineCoord.comp continuous_fst).smul continuous_const).tendsto' _ _ (by
        simp [halfLineCoord_mk_of_nonneg le_rfl])
    have h8 := h6.add h7
    rwa [planeCoord_planePoint (by simp [upperPlane]), zero_add] at h8
  have hr : ∀ᶠ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary M.carrier in 𝓝 (halfLineMk 0, b),
      p.2.1 ∈ range (e m) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
      ((he m).isOpen_range.mem_nhds ⟨_, (hex m).trans hb.symm⟩)
  filter_upwards [hce m b 0 (by simp) (hb.trans (by simpa using (hex m).symm)),
    h2.eventually (hey m), (continuous_planePoint.tendsto _ |>.comp h5).eventually (hey m), hr]
    with p h6 h7 h8 h9
  rw [invFun_eq h9] at h7
  rw [h6, h7]
  refine h8.trans ?_
  simp [IsCollarGerm.straight, OpenClosedTFT.planePoint, planeCoord]

end ClarkMorrisonWalker.SmoothCobordism
