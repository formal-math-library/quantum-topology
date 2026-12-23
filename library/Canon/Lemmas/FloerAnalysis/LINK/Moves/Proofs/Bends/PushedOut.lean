/-
Axes pushed out of the chart of a bend.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.BendMap
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Pushing out of the chart of a bend

A compact set on the surface of a bend off the two ovals keeps away from them, so in the disc
about the centre without that point it lies in an annulus.  A radial push there carries it out of
the chart, and the ambient isotopy over the push keeps the diagram placed, for an isotopic link.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_pushedOut`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open Canon Canon.BirthModel MOV Bridge.Stable

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {K U V : Set M.carrier}
  {e : P.D.Surface → M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
  {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀]
  {e₀ : S₀ → M.carrier} {q : S₀} {φ : OpenPartialHomeomorph S₀ P.D.Surface}
  {a b : Circle → P.D.Surface}

/-- **Pushing out.**  A compact set off the ovals leaves the chart by an isotopy which fixes the
ovals and what comes from outside the disc about the centre. -/
theorem LinkPointed.IsPlacedFor.exists_pushedOut (h : P.IsPlacedFor L comp V e)
    (hm : IsBendMap ψ e₀ e q φ a b) {δ : ℂ → S₀} {O : Set ℂ}
    (hδ : BP.IsDisc δ O) (hO : closedBall (0 : ℂ) 2 ⊆ O) (hδ0 : δ 0 = q) {C : Set M.carrier}
    (hC : ψ.source ⊆ C) (hCδ : ∀ x, e₀ x ∈ C → x ∈ δ '' ball (0 : ℂ) 1)
    {Ax : Set P.D.Surface} (hAx : IsCompact Ax) (hAxab : Disjoint Ax (range a ∪ range b)) :
    ∃ (f : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface) (L' : Knot.Link (𝓡 3) M.carrier r),
      L.IsotopicB L' ∧ P.IsPlacedFor L' comp V (e ∘ f) ∧ Disjoint ((e ∘ f) '' Ax) C ∧
      (∀ y ∈ range a ∪ range b, f y = y) ∧
      ∀ x, x ∉ δ '' closedBall (0 : ℂ) 2 → x ∈ φ.source → f (φ x) = φ x := by
  have htgt : ∀ y ∈ Ax, y ∈ φ.target := fun y hy =>
    hm.target_eq ▸ fun hab => disjoint_left.1 hAxab hy hab
  -- where the compact set meets the disc
  set B : Set S₀ := φ.symm '' Ax
  have hBc : IsCompact B := hAx.image_of_continuousOn (φ.continuousOn_symm.mono htgt)
  have hqB : q ∉ B := fun ⟨y, hy, hyq⟩ => hm.source_eq.le (φ.map_target (htgt y hy)) hyq
  set Z : Set ℂ := closedBall (0 : ℂ) 2 ∩ δ ⁻¹' B
  have hZc : IsCompact Z := (isCompact_closedBall _ _).of_isClosed_subset
    ((hδ.contMDiffOn.continuousOn.mono hO).preimage_isClosed_of_isClosed isClosed_closedBall
      hBc.isClosed) inter_subset_left
  obtain ⟨ρ, hρ, hρZ⟩ := Metric.isOpen_iff.1 hZc.isClosed.isOpen_compl 0
    fun h0 => hqB (hδ0 ▸ h0.2)
  -- the push
  have hQ : interior (closedBall (0 : ℂ) 2) = ball (0 : ℂ) 2 := interior_closedBall _ two_ne_zero
  obtain ⟨T, hT, hT1⟩ := Manifold.exists_supportedFamily_radialPush
    (Q := closedBall (0 : ℂ) 2) (N := {z | 1 < ‖z‖}) (P := Z) (b := 0) (c := ρ / 2)
    (isCompact_closedBall _ _) (convex_closedBall _ _) (hQ ▸ mem_ball_self two_pos)
    (isOpen_lt continuous_const continuous_norm)
    (by rw [frontier_closedBall _ two_ne_zero]
        exact fun z hz => by
          rw [mem_sphere_zero_iff_norm] at hz
          simp only [mem_ofPred_eq, hz]; norm_num)
    inter_subset_left le_rfl zero_lt_one (by positivity) fun z hz => by
      rw [gauge_closedBall zero_le_two]
      have : ρ ≤ ‖z‖ := not_lt.1 fun hlt => hρZ (mem_ball_zero_iff.2 hlt) hz
      linarith
  set O' : Set ℂ := interior (closedBall (0 : ℂ) 2) ∩ {z | 0 < gauge (closedBall (0 : ℂ) 2) z}
    with hO'def
  have hO'eq : O' = ball (0 : ℂ) 2 ∩ {(0 : ℂ)}ᶜ := by
    rw [hO'def, hQ]
    ext z
    simp [gauge_closedBall zero_le_two]
  have hO'sub : O' ⊆ closedBall (0 : ℂ) 2 := inter_subset_left.trans interior_subset
  have hne : ∀ z ∈ O', δ z ≠ q := fun z hz he => by
    rw [hO'eq] at hz
    exact hz.2 (hδ.injOn (hO (ball_subset_closedBall hz.1)) (hO (mem_closedBall_self zero_le_two))
      (he.trans hδ0.symm))
  have hdisc : BP.IsDisc (φ ∘ δ) O' := hm.isDisc_comp
    (hδ.mono (hO'eq ▸ isOpen_ball.inter isOpen_compl_singleton) (hO'sub.trans hO)) hne
  obtain ⟨f, Φ, -, hf, hfix, hΦ, hΦ0, hΦV, hΦe⟩ := exists_ambientIsotopy h.isSide h.isEmbedding
    h.contMDiff h.injective_mfderiv h.range_eq hdisc hT
  have hcomp : e ∘ f = Φ 1 ∘ e := funext fun y => (hΦe y).symm
  have hab : ∀ y ∈ range a ∪ range b, f y = y := fun y hy => hfix y fun ⟨z, hz, hzy⟩ =>
    hm.apply_notMem (hne z hz) (show (φ ∘ δ) z ∈ range a ∪ range b from hzy ▸ hy)
  have hsrc : ∀ x, x ∉ δ '' closedBall (0 : ℂ) 2 → x ∈ φ.source → f (φ x) = φ x :=
    fun x hx hxs => hfix _ fun ⟨z, hz, hzx⟩ => hx ⟨z, hO'sub hz,
      φ.injOn (hm.mem_source (hne z hz)) hxs hzx⟩
  refine ⟨f, L.mapDiffeo (Φ 1), isotopicB_mapDiffeo_of_family L hΦ hΦ0, hcomp ▸ ?_, ?_, hab, hsrc⟩
  · have := h.mapDiffeo (Φ 1) (isOrientationPreserving_of_family hΦ hΦ0)
    rwa [hΦV 1] at this
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hyC
  rcases hm.eq_or_exists_of_mem hC hyC with hy' | ⟨x, hxC, hxq, hxy⟩
  · have : f (f y) = f y := hab _ hy'
    exact disjoint_left.1 hAxab hy (f.injective this ▸ hy')
  obtain ⟨z, hz, rfl⟩ := hCδ x hxC
  have hz' : z ∈ O' := by
    rw [hO'eq]
    exact ⟨ball_subset_ball one_le_two hz, fun h0 => hxq (by rw [mem_singleton_iff.1 h0, hδ0])⟩
  by_cases hy' : y ∈ (φ ∘ δ) '' O'
  · obtain ⟨z', hz'', rfl⟩ := hy'
    have hin : z' ∈ Z := ⟨hO'sub hz'', _, hy, φ.left_inv (hm.mem_source (hne z' hz''))⟩
    have hTz : T 1 z' ∈ O' := hT.mapsTo 1 hz''
    obtain ⟨hN, -⟩ := hT1 (mem_image_of_mem (T 1) hin)
    rw [hf z' hz''] at hxy
    obtain rfl := hdisc.injOn hz' hTz hxy
    exact (not_lt.2 (mem_ball_zero_iff.1 hz).le) hN
  · rw [hfix y hy'] at hxy
    exact hy' ⟨z, hz', hxy⟩

end FloerAnalysis.Link

end
