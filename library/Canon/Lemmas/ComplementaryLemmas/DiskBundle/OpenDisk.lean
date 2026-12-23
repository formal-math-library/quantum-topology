import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TotalSpace

open Set Metric Topology Manifold
open scoped ContDiff

namespace ComplementaryLemmas.DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {d : ℕ}

/-- A diffeomorphism of the disk that fixes the boundary takes the open disk to itself. -/
theorem norm_lt_one_iff (g : diffDiskBoundary d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v‖ < 1 ↔ ‖v‖ < 1 := by
  have h (v) (hv : 1 ≤ ‖v‖) : (g : Equiv.Perm (EuclideanSpace ℝ (Fin d))) v = v :=
    g.2.2.self_of_nhdsSet v (by simpa using hv)
  refine ⟨fun hg ↦ lt_of_not_ge fun hv ↦ ?_, fun hv ↦ lt_of_not_ge fun hg ↦ ?_⟩
  · rw [h v hv] at hg
    exact hg.not_ge hv
  · rw [(g : Equiv.Perm (EuclideanSpace ℝ (Fin d))).injective (h _ hg)] at hg
    exact hv.not_ge hg

/-- The points inside the disks form an open part of the total space. -/
theorem isOpen_norm_lt_one (Z : _root_.DiskBundle J B d) :
    IsOpen {p : Z.toFiberBundleCore.TotalSpace | ‖(show EuclideanSpace ℝ (Fin d) from p.2)‖ < 1} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  let e := Z.toFiberBundleCore.localTriv (Z.indexAt p.proj)
  have hpe : p ∈ e.source := Z.toFiberBundleCore.mem_localTriv_source _ _ |>.2 (Z.mem_baseSet_at _)
  have hopen : IsOpen (e.source ∩ e ⁻¹' (univ ×ˢ ball 0 1)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod isOpen_ball)
  have key (q) : q ∈ e ⁻¹' (univ ×ˢ ball 0 1) ↔ ‖(show EuclideanSpace ℝ (Fin d) from q.2)‖ < 1 :=
    ⟨fun h ↦ (norm_lt_one_iff (Z.coordChange (Z.indexAt q.proj) (Z.indexAt p.proj) q.proj) _).1
      (mem_ball_zero_iff.1 h.2), fun h ↦ ⟨mem_univ _, mem_ball_zero_iff.2 ((norm_lt_one_iff _ _).2 h)⟩⟩
  filter_upwards [hopen.mem_nhds ⟨hpe, (key p).2 hp⟩] with q hq using (key q).1 hq.2

end ComplementaryLemmas.DiskBundle
