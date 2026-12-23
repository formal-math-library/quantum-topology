import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Thin tubes around compact sets

A map from the product of a normed space and a compact space that is injective on the core and a
local homeomorphism at the points of the core becomes an open embedding when the normed space is
first shrunk to a small ball.

## Main results

* `Disproofs.exists_isOpenEmbedding_tube`
-/

open Set Metric Topology

namespace Disproofs

variable {E K Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  [CompactSpace K] [TopologicalSpace Y] [T2Space Y]

/-- **A thin tube around a compact core is embedded.**  The tube can be chosen in any given
neighbourhood of the core. -/
theorem exists_isOpenEmbedding_tube {e : E × K → Y} (he : IsLocalHomeomorphOn e ({0} ×ˢ univ))
    (hi : InjOn e ({0} ×ˢ univ)) {O : Set (E × K)} (hO : IsOpen O) (hKO : {0} ×ˢ univ ⊆ O) :
    ∃ s : E → E, IsOpenEmbedding s ∧ s 0 = 0 ∧ (∀ v k, (s v, k) ∈ O) ∧
      IsOpenEmbedding fun q : E × K => e (s q.1, q.2) := by
  have hc : IsCompact ({(0 : E)} ×ˢ (univ : Set K)) := isCompact_singleton.prod isCompact_univ
  obtain ⟨T, hT, hcT, hiT⟩ := hi.exists_isOpen_superset hc (fun x hx => he.continuousAt hx)
    fun x hx => by
      obtain ⟨φ, hφ, rfl⟩ := he x hx
      exact ⟨_, φ.open_source.mem_nhds hφ, φ.injOn⟩
  let S : Set (E × K) := {x | ∃ φ : OpenPartialHomeomorph (E × K) Y, x ∈ φ.source ∧ e = φ}
  have hS : IsOpen S := isOpen_iff_mem_nhds.2 fun x ⟨φ, hφ, h⟩ =>
    Filter.mem_of_superset (φ.open_source.mem_nhds hφ) fun y hy => ⟨φ, hy, h⟩
  obtain ⟨U, W, hU, -, h0U, hW, hUW⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    ((hT.inter hS).inter hO) (subset_inter (subset_inter hcT he) hKO)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 (h0U rfl)
  let s := OpenPartialHomeomorph.univBall (0 : E) r
  have hs : IsOpenEmbedding s := s.isOpenEmbedding (OpenPartialHomeomorph.univBall_source 0 r)
  have hsU (v : E) (k : K) : (s v, k) ∈ (T ∩ S) ∩ O := by
    refine hUW ⟨hrU ?_, hW (mem_univ k)⟩
    rw [← OpenPartialHomeomorph.univBall_target (0 : E) hr]
    exact s.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hsp : IsOpenEmbedding (Prod.map s (id : K → K)) := hs.prodMap .id
  refine ⟨s, hs, OpenPartialHomeomorph.univBall_apply_zero 0 r, fun v k => (hsU v k).2, ?_⟩
  refine IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_) fun x y hxy => hsp.injective
      (hiT (hsU _ _).1.1 (hsU _ _).1.1 hxy)
  exact IsLocalHomeomorphOn.comp (t := S) (fun x hx => hx)
    (fun x _ => hsp.isLocalHomeomorph x) fun x _ => (hsU x.1 x.2).1.2

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
