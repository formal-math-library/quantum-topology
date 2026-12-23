/-
The chart of a node of a tree of places, and the chart of an edge with the node at its far end.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem
import Canon.Lemmas.Clasper.TurnOver

/-!
# Charts around a node

The charts at the three places of one constituent glue, through the rotations between the slots,
to a chart of the domain of a node.  With the chart at the other end of the edge at one of the
slots they glue to a chart of the union of the domain of a disk-leaf and the flipped domain of a
node.

## Main definitions and results

* `Clasper.TreeSurgery.PlaceSystem.IsNodePlaces`: three places around a constituent.
* `Clasper.TreeSurgery.PlaceSystem.nodeChart`, `nodeChart_spec`: the chart of a node.
* `Clasper.TreeSurgery.PlaceSystem.nodeEdgeChart`, `nodeEdgeChart_spec`: the edge and the node.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- Turning over keeps the domain of a node. -/
theorem turn_mem_nodeDomain (b : Bool) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    turn b p ∈ nodeDomain := by
  cases b
  · exact hp
  · exact turnOver_mem_nodeDomain hp

namespace TreeSurgery

/-- Turning over is smooth, positive. -/
theorem smoothPosAt_turn (b : Bool) (q : ℝ × ℂ) : SmoothPosAt (turn b) q := by
  refine ⟨(contDiff_turn b).contDiffAt, ?_⟩
  cases b
  · exact (smoothPosAt_id q).2
  · have hd : HasFDerivAt (turn true)
        ((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
      hasFDerivAt_fst.neg.prodMk
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp q hasFDerivAt_snd)
    have h3 : (((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :
        ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap ((-1 : ℝ) • LinearMap.id)
          Complex.conjAe.toLinearEquiv.toLinearMap := by
      ext p <;> simp
    rw [hd.fderiv, ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_id, Complex.det_conjAe]
    norm_num

/-- On the flipped domain of a node the twisted flip lands in that domain. -/
theorem stdFlip_mem_nodeDomain {q : ℝ × ℂ} (b : Bool) (hq : q ∈ stdFlip false '' nodeDomain) :
    stdFlip b q ∈ nodeDomain := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [stdFlip_eq_turn, show turn b (stdFlip false p) = stdFlip false (turn b p) by
    rw [turn_stdFlip b b false p]; simp, stdFlip_false_involutive]
  exact turn_mem_nodeDomain b hp

/-- The domain of the chart of an edge with the node at its far end. -/
def nodeEdgeDomain : Set (ℝ × ℂ) := diskLeafDomain ∪ stdFlip false '' nodeDomain

/-- Where the domain of a disk-leaf meets the flipped domain of a node it meets the flipped domain
of a disk-leaf. -/
theorem mem_flip_of_mem_diskLeafDomain {q : ℝ × ℂ} (hq : q ∈ diskLeafDomain)
    (hn : q ∈ stdFlip false '' nodeDomain) : q ∈ stdFlip false '' diskLeafDomain := by
  rw [mem_flip_image] at hn ⊢
  have hre : q.2.re < 7 / 2 := by
    rcases hq with ⟨-, h⟩ | h
    · linarith [(Complex.re_le_norm q.2).trans_lt h]
    · exact h.2.2.1
  have hu : 3 / 2 < (slotRotInv 0 (stdFlip false q)).2.re := by
    show 3 / 2 < ((starRingEnd ℂ) (slotDir 0) * (stdFlip false q).2).re
    rw [slotDir_zero, map_one, one_mul, stdFlip_false_re]
    linarith
  have e : slotRotInv 0 (stdFlip false q) = stdFlip false q := by
    simp [slotRotInv, slotDir_zero]
  have hh : |(stdFlip false q).1| < 1 := by
    rcases hn with h | h
    · exact h.1
    · obtain ⟨k, p, hp, hpq⟩ := mem_iUnion.1 h
      rw [← hpq]
      exact hp.1
  rcases mem_disc_or_strip_of_lt_re hn hu with h | h
  · exact Or.inl ⟨hh, h⟩
  · exact Or.inr (e ▸ h)

/-- The domain of the chart of an edge with the node at its far end is open. -/
theorem isOpen_nodeEdgeDomain : IsOpen nodeEdgeDomain := by
  refine (isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))).union ?_
  rw [show stdFlip false '' nodeDomain = stdFlip false ⁻¹' nodeDomain from
    Set.ext fun _ => mem_flip_image]
  exact isOpen_nodeDomain.preimage continuous_stdFlip_false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*}

namespace PlaceSystem

/-- The places `pl 0`, `pl 1`, `pl 2` are the places of one constituent, in the order of their
slots. -/
def IsNodePlaces (S : PlaceSystem o ι V) (pl : Fin 3 → ι) : Prop :=
  ∀ k, S.con (pl k) = S.con (pl 0) ∧ S.slot (pl k) = S.slot (pl 0) + k

/-- The chart of a node: the chart of one of its three places, read through the rotation to its
slot. -/
def nodeChart (S : PlaceSystem o ι V) (pl : Fin 3 → ι) (p : ℝ × ℂ) : M :=
  open Classical in
  if h : ∃ k, slotRotInv k p ∈ diskLeafDomain then S.chart (pl h.choose) (slotRotInv h.choose p)
  else S.chart (pl 0) p

/-- The chart of an edge at `x` with the node, of places `pl`, at its far end. -/
def nodeEdgeChart (S : PlaceSystem o ι V) (x : ι) (pl : Fin 3 → ι) (q : ℝ × ℂ) : M :=
  open Classical in
  if q ∈ diskLeafDomain then S.chart x q else S.nodeChart pl (stdFlip (S.twist x) q)

variable {S : PlaceSystem o ι V} {pl : Fin 3 → ι}

/-- At a slot the chart of a node is the chart of the place there. -/
theorem nodeChart_slotRot (h : S.IsNodePlaces pl) (k : Fin 3) {q : ℝ × ℂ}
    (hq : q ∈ diskLeafDomain) : S.nodeChart pl (slotRot k q) = S.chart (pl k) q := by
  have hex : ∃ i, slotRotInv i (slotRot k q) ∈ diskLeafDomain :=
    ⟨k, by rwa [slotRotInv_slotRot]⟩
  rw [nodeChart, dif_pos hex]
  have hc := hex.choose_spec
  generalize hex.choose = i at hc ⊢
  rw [S.chart_eq_iff_of_con_eq ((h i).1.trans (h k).1.symm) hc hq, (h i).2, (h k).2,
    show S.slot (pl 0) + k - (S.slot (pl 0) + i) = -i + k by abel, ← slotRot_add]
  refine slotRot_injective i ?_
  rw [slotRot_slotRotInv, slotRot_add i (-i), add_neg_cancel, slotRot_zero]

/-- A point of the domain of a node is a point of the domain of a disk-leaf at one slot. -/
theorem exists_slot_of_mem_nodeDomain {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    ∃ k, ∃ q ∈ diskLeafDomain, slotRot k q = p := by
  rcases hp with h | h
  · exact ⟨0, p, Or.inl h, slotRot_zero p⟩
  · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
    exact ⟨k, q, Or.inr hq, rfl⟩

/-- The chart of a node maps into the charts of its places. -/
theorem nodeChart_mem (h : S.IsNodePlaces pl) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    ∃ k, S.nodeChart pl p ∈ S.chart (pl k) '' diskLeafDomain := by
  obtain ⟨k, q, hq, rfl⟩ := exists_slot_of_mem_nodeDomain hp
  exact ⟨k, q, hq, (nodeChart_slotRot h k hq).symm⟩

/-- The chart of a node is smooth, injective and positive on the domain of a node, and maps it
into the interior. -/
theorem nodeChart_spec (h : S.IsNodePlaces pl) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (S.nodeChart pl) nodeDomain ∧
      InjOn (S.nodeChart pl) nodeDomain ∧
      ∀ p ∈ nodeDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o (S.nodeChart pl) p ∧
        S.nodeChart pl p ∈ I.interior M := by
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have key : ∀ p ∈ nodeDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (S.nodeChart pl) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o (S.nodeChart pl) p ∧
        S.nodeChart pl p ∈ I.interior M := by
    intro p hp
    obtain ⟨k, q, hq, rfl⟩ := exists_slot_of_mem_nodeDomain hp
    have hk : slotRotInv k (slotRot k q) ∈ diskLeafDomain := by rwa [slotRotInv_slotRot]
    have hs := smoothPosAt_slotRotInv k (slotRot k q)
    have hev : S.nodeChart pl =ᶠ[nhds (slotRot k q)] S.chart (pl k) ∘ slotRotInv k := by
      filter_upwards [hs.continuousAt.preimage_mem_nhds (hD.mem_nhds hk)] with z hz
      rw [comp_apply, ← nodeChart_slotRot h k hz, slotRot_slotRotInv]
    have hc := (S.contMDiffOn_chart (pl k)).contMDiffAt (hD.mem_nhds hk)
    refine ⟨(hc.comp _ hs.contMDiffAt).congr_of_eventuallyEq hev, ?_, ?_⟩
    · exact (Manifold.Orientation.PreservesAt.comp (S.preservesAt_chart _ _ hk) hs.preservesAt
        (hc.mdifferentiableAt (by simp))
        (hs.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
    · rw [nodeChart_slotRot h k hq]
      exact S.chart_mem_interior _ _ hq
  refine ⟨fun p hp => (key p hp).1.contMDiffWithinAt, fun p hp p' hp' e => ?_,
    fun p hp => (key p hp).2⟩
  obtain ⟨k, q, hq, rfl⟩ := exists_slot_of_mem_nodeDomain hp
  obtain ⟨k', q', hq', rfl⟩ := exists_slot_of_mem_nodeDomain hp'
  rw [nodeChart_slotRot h k hq, nodeChart_slotRot h k' hq',
    S.chart_eq_iff_of_con_eq ((h k).1.trans (h k').1.symm) hq hq', (h k).2, (h k').2] at e
  rw [e, slotRot_add, show k + (S.slot (pl 0) + k' - (S.slot (pl 0) + k)) = k' by abel]

variable {x : ι}

/-- On the flipped domain of a node the chart of the edge and the node is the chart of the node
after the twisted flip. -/
theorem nodeEdgeChart_of_mem_flip (h : S.IsNodePlaces pl) (h0 : pl 0 = S.partner x) {q : ℝ × ℂ}
    (hq : q ∈ stdFlip false '' nodeDomain) :
    S.nodeEdgeChart x pl q = S.nodeChart pl (stdFlip (S.twist x) q) := by
  by_cases hd : q ∈ diskLeafDomain
  · have hf := mem_flip_of_mem_diskLeafDomain hd hq
    have hm := PlaceSystem.stdFlip_mem_diskLeafDomain (S.twist x) hf
    rw [nodeEdgeChart, if_pos hd]
    conv_rhs => rw [← slotRot_zero (stdFlip (S.twist x) q)]
    rw [nodeChart_slotRot h 0 hm, h0, ← S.edgeChart_of_mem x hd, S.edgeChart_of_mem_flip x hf]
  · exact if_neg hd

/-- The chart of an edge and the node at its far end is smooth, injective and positive on its
domain, and maps it into the interior. -/
theorem nodeEdgeChart_spec (h : S.IsNodePlaces pl) (h0 : pl 0 = S.partner x) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (S.nodeEdgeChart x pl) nodeEdgeDomain ∧
      InjOn (S.nodeEdgeChart x pl) nodeEdgeDomain ∧
      ∀ q ∈ nodeEdgeDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o (S.nodeEdgeChart x pl) q ∧
        S.nodeEdgeChart x pl q ∈ I.interior M := by
  obtain ⟨hns, hni, hnp⟩ := nodeChart_spec h
  have hD : IsOpen diskLeafDomain :=
    isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have hFo : IsOpen (stdFlip false '' nodeDomain) := by
    rw [show stdFlip false '' nodeDomain = stdFlip false ⁻¹' nodeDomain from
      Set.ext fun _ => mem_flip_image]
    exact isOpen_nodeDomain.preimage continuous_stdFlip_false
  have hF : ∀ q, SmoothPosAt (stdFlip (S.twist x)) q := by
    intro q
    rw [show stdFlip (S.twist x) = stdFlip false ∘ turn (S.twist x) from
      funext (stdFlip_eq_turn _)]
    exact SmoothPosAt.comp (smoothPosAt_stdFlip _) (smoothPosAt_turn (S.twist x) q)
  have key : ∀ q ∈ nodeEdgeDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (S.nodeEdgeChart x pl) q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o (S.nodeEdgeChart x pl) q ∧
        S.nodeEdgeChart x pl q ∈ I.interior M := by
    rintro q (hq | hq)
    · have hev : S.nodeEdgeChart x pl =ᶠ[nhds q] S.chart x :=
        Filter.eventually_of_mem (hD.mem_nhds hq) fun z hz => if_pos hz
      exact ⟨((S.contMDiffOn_chart x).contMDiffAt (hD.mem_nhds hq)).congr_of_eventuallyEq hev,
        (S.preservesAt_chart x q hq).congr_of_eventuallyEq hev.symm,
        by rw [nodeEdgeChart, if_pos hq]; exact S.chart_mem_interior x q hq⟩
    · have hev : S.nodeEdgeChart x pl =ᶠ[nhds q] S.nodeChart pl ∘ stdFlip (S.twist x) :=
        Filter.eventually_of_mem (hFo.mem_nhds hq) fun z hz => nodeEdgeChart_of_mem_flip h h0 hz
      have hm := stdFlip_mem_nodeDomain (S.twist x) hq
      have hc := hns.contMDiffAt (isOpen_nodeDomain.mem_nhds hm)
      refine ⟨(hc.comp q (hF q).contMDiffAt).congr_of_eventuallyEq hev, ?_, ?_⟩
      · exact (Manifold.Orientation.PreservesAt.comp (hnp _ hm).1 (hF q).preservesAt
          (hc.mdifferentiableAt (by simp))
          ((hF q).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
      · rw [nodeEdgeChart_of_mem_flip h h0 hq]
        exact (hnp _ hm).2
  refine ⟨fun q hq => (key q hq).1.contMDiffWithinAt, ?_, fun q hq => (key q hq).2⟩
  have hflip : Injective (stdFlip (S.twist x)) := by
    intro p p' e
    rw [stdFlip_eq_turn, stdFlip_eq_turn (S.twist x) p'] at e
    exact turn_injective _ ((LeftInverse.injective stdFlip_false_involutive) e)
  have cross : ∀ q q', q ∈ diskLeafDomain → q' ∈ stdFlip false '' nodeDomain →
      S.nodeEdgeChart x pl q = S.nodeEdgeChart x pl q' → q = q' := by
    intro q q' hq hq' e
    rw [nodeEdgeChart, if_pos hq, nodeEdgeChart_of_mem_flip h h0 hq'] at e
    obtain ⟨k, p, hp, hpe⟩ := exists_slot_of_mem_nodeDomain
      (stdFlip_mem_nodeDomain (S.twist x) hq')
    rw [← hpe, nodeChart_slotRot h k hp] at e
    obtain ⟨z, hz, hz', r, -, e1, e2⟩ := S.exists_edge_of_chart_eq (by
      rw [(h k).1, h0]; exact (S.con_partner_ne x).symm) hq hp e
    obtain rfl := S.eq_of_con_eq hz (hz'.trans (by rw [(h k).1, h0]))
    rw [slotRot_injective _ e1]
    rw [(h k).2, h0, ← slotRot_add, hpe] at e2
    exact (hflip (slotRot_injective _ e2)).symm
  rintro q (hq | hq) q' (hq' | hq') e
  · exact S.injOn_chart x hq hq' (by simpa [nodeEdgeChart, hq, hq'] using e)
  · exact cross q q' hq hq' e
  · exact (cross q' q hq' hq e.symm).symm
  · rw [nodeEdgeChart_of_mem_flip h h0 hq, nodeEdgeChart_of_mem_flip h h0 hq'] at e
    exact hflip (hni (stdFlip_mem_nodeDomain _ hq) (stdFlip_mem_nodeDomain _ hq') e)

end PlaceSystem

end TreeSurgery

end Clasper
