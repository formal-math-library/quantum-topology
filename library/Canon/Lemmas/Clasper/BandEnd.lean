/-
The ends of the edges of a graph clasper at its nodes: the chords along which the bands are
attached.
-/
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.YTree

/-!
# The ends of the edges at a node

The standard band at a slot meets the standard disc along a chord, the short side `Re ζ = 2` of
the band.  In a surface with an atlas of star charts the edges therefore meet a node along the
images of the chords at its three slots, which are the ends of the edges incident to the node.

## Main definitions

* `Clasper.stdChord`: the chord of the standard disc along which the standard band at slot `0`
  is attached.

## Main results

* `Clasper.slotRot_image_stdBand_inter_stdDisc`: the standard band at a slot meets the standard
  disc in the chord at that slot.
* `Clasper.IsAtlas.edge_inter_node_eq`: an edge meets a node in the images of the chords at the
  slots of the node at which the edge ends.
* `Clasper.IsAtlas.connectedComponentIn_edge_inter_node`: the connected components of the
  intersection of an edge with a node are the images of these chords.
* `Clasper.yTree_edge_inter_node`: each edge of the Y-tree meets the node in the chord at its
  slot.
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

/-! ### The chord -/

/-- The chord of the standard disc along which the standard band at slot `0` is attached: the
short side `Re ζ = 2` of the band. -/
def stdChord : Set (ℝ × ℂ) := {p | p.1 = 0 ∧ p.2.re = 2 ∧ |p.2.im| ≤ 21 / 10}

/-- The chord is a side of the standard band. -/
theorem stdChord_subset_stdBand : stdChord ⊆ stdBand := fun p hp =>
  ⟨hp.1, hp.2.1.ge, by rw [hp.2.1]; norm_num, hp.2.2⟩

/-- The points of the standard band on the chord are those with `Re ζ = 2`. -/
theorem mem_stdChord_iff_of_mem_stdBand {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    q ∈ stdChord ↔ q.2.re = 2 :=
  ⟨fun h => h.2.1, fun h => ⟨hq.1, h, hq.2.2.2⟩⟩

/-- The midpoint of the chord. -/
theorem two_mem_stdChord : ((0 : ℝ), (2 : ℂ)) ∈ stdChord := by
  refine ⟨rfl, ?_, ?_⟩
  · show (2 : ℂ).re = 2
    simp
  · show |(2 : ℂ).im| ≤ 21 / 10
    simp
    norm_num

/-- The chord is convex. -/
theorem convex_stdChord : Convex ℝ stdChord := by
  have h : stdChord = stdBand ∩ {p : ℝ × ℂ | p.2.re = 2} := by
    ext p
    exact ⟨fun hp => ⟨stdChord_subset_stdBand hp, hp.2.1⟩,
      fun hp => (mem_stdChord_iff_of_mem_stdBand hp.1).2 hp.2⟩
  rw [h]
  refine convex_stdBand.inter ?_
  intro p hp q hq a b _ _ hab
  have hp' : p.2.re = 2 := hp
  have hq' : q.2.re = 2 := hq
  show (a • p + b • q).2.re = 2
  simp only [Prod.snd_add, Prod.smul_snd, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
    hp', hq']
  linear_combination 2 * hab

/-- The chord is connected. -/
theorem isConnected_stdChord : IsConnected stdChord :=
  ⟨⟨_, two_mem_stdChord⟩, convex_stdChord.isPreconnected⟩

/-- The chord is compact. -/
theorem isCompact_stdChord : IsCompact stdChord := by
  have h : stdChord = stdBand ∩ {p : ℝ × ℂ | p.2.re = 2} := by
    ext p
    exact ⟨fun hp => ⟨stdChord_subset_stdBand hp, hp.2.1⟩,
      fun hp => (mem_stdChord_iff_of_mem_stdBand hp.1).2 hp.2⟩
  rw [h]
  exact isCompact_stdBand.inter_right
    (isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const)

/-- The chord at any slot lies in the standard disc. -/
theorem slotRot_mem_stdDisc_of_mem_stdChord (k : Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdChord) :
    slotRot k q ∈ stdDisc := by
  obtain ⟨h1, h2, h3⟩ := hq
  rw [abs_le] at h3
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : Real.sqrt 3 ≤ 2 := by nlinarith
  refine ⟨h1, ?_, fun k' => ?_⟩
  · show ‖slotDir k * q.2‖ ≤ 29 / 10
    rw [norm_mul, norm_slotDir, one_mul]
    have hn := Complex.sq_norm q.2
    rw [Complex.normSq_apply, h2] at hn
    have h0 : 0 ≤ ‖q.2‖ := norm_nonneg _
    nlinarith
  · show ((starRingEnd ℂ) (slotDir k') * (slotDir k * q.2)).re ≤ 2
    by_cases hk : k' = k
    · rw [hk, conj_slotDir_mul_cancel, h2]
    · rcases slotDir_eq_mul_of_ne hk with hd | hd
      · have e : (starRingEnd ℂ) (slotDir k') * (slotDir k * q.2) =
            (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) *
              ((starRingEnd ℂ) (slotDir k') * (slotDir k' * q.2)) := by
          rw [hd]
          ring
        rw [e, conj_slotDir_mul_cancel, Complex.mul_re, h2]
        show -1 / 2 * 2 - Real.sqrt 3 / 2 * q.2.im ≤ 2
        nlinarith
      · have e : (starRingEnd ℂ) (slotDir k') * (slotDir k * q.2) =
            (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) *
              ((starRingEnd ℂ) (slotDir k') * (slotDir k' * q.2)) := by
          rw [hd]
          ring
        rw [e, conj_slotDir_mul_cancel, Complex.mul_re, h2]
        show -1 / 2 * 2 - -(Real.sqrt 3 / 2) * q.2.im ≤ 2
        nlinarith

/-- The standard band at a slot meets the standard disc in the chord at that slot. -/
theorem slotRot_image_stdBand_inter_stdDisc (k : Fin 3) :
    slotRot k '' stdBand ∩ stdDisc = slotRot k '' stdChord := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    exact ⟨q, (mem_stdChord_iff_of_mem_stdBand hq).2 (re_eq_two_of_slotRot_mem_stdDisc hq hp), rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q, stdChord_subset_stdBand hq, rfl⟩, slotRot_mem_stdDisc_of_mem_stdChord k hq⟩

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-! ### The ends of the edges at a node -/

/-- The image of the chord at a slot of a node lies in the node and in the edge that ends at
that slot. -/
theorem IsAtlas.image_stdChord_subset (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (k : Fin 3) :
    χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) ⊆
      edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v := by
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  constructor
  · rw [h.2.2.2.2.2.1 (Sum.inr (Sum.inr (v, k)))]
    exact ⟨_, ⟨q, stdChord_subset_stdBand hq, rfl⟩, rfl⟩
  · rw [h.2.2.2.2.1 v]
    exact ⟨_, slotRot_mem_stdDisc_of_mem_stdChord k hq, rfl⟩

/-- An edge meets a node in the images of the chords at the slots of the node at which the edge
ends. -/
theorem IsAtlas.edge_inter_node_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (e : Fin ne) (v : Fin nn) :
    edge e ∩ node v = ⋃ k : {k : Fin 3 // (ends (Sum.inr (Sum.inr (v, k)))).1 = e},
      χ (Sum.inr (Sum.inr v)) '' (slotRot k.1 '' stdChord) := by
  apply Subset.antisymm
  · rintro z ⟨hze, hzv⟩
    have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
    have hedge := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [hx] at hedge
    rw [hedge] at hze
    rw [h.2.2.2.2.1 v] at hzv
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hze
    obtain ⟨p', hp', heq⟩ := hzv
    rcases h.eq_or_of_band_eq (ends.symm (e, false)) hq
        (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v)) hp') heq.symm with
      ⟨hc, hpp⟩ | ⟨y, -, hy, hc, hpp⟩
    · generalize ends.symm (e, false) = x at hx hc hpp heq
      rcases x with l | d | ⟨v', k⟩
      · exact absurd hc (by simp [endConstituent])
      · exact absurd hc (by simp [endConstituent])
      · obtain rfl : v = v' := Sum.inr.inj (Sum.inr.inj hc)
        have hpp' : p' = slotRot k q := hpp
        rw [hpp'] at hp'
        refine mem_iUnion.2 ⟨⟨k, hx⟩, ?_⟩
        exact ⟨_, ⟨q, (mem_stdChord_iff_of_mem_stdBand hq).2
          (re_eq_two_of_slotRot_mem_stdDisc hq hp'), rfl⟩, rfl⟩
    · rw [hx] at hy hpp
      rcases y with l | d | ⟨v', k⟩
      · exact absurd hc (by simp [endConstituent])
      · exact absurd hc (by simp [endConstituent])
      · obtain rfl : v' = v := Sum.inr.inj (Sum.inr.inj hc)
        have hpp' : p' = slotRot k (stdFlip (twist e) q) := hpp
        have hq' : stdFlip (twist e) q ∈ stdBand := stdFlip_mem_stdBand _ hq
        rw [hpp'] at hp' heq
        refine mem_iUnion.2 ⟨⟨k, hy⟩, ?_⟩
        refine ⟨_, ⟨stdFlip (twist e) q, (mem_stdChord_iff_of_mem_stdBand hq').2
          (re_eq_two_of_slotRot_mem_stdDisc hq' hp'), rfl⟩, heq⟩
  · intro z hz
    obtain ⟨⟨k, hk⟩, hz⟩ := mem_iUnion.1 hz
    have := h.image_stdChord_subset v k hz
    rwa [hk] at this

/-- The images of the chords at two different slots of a node are disjoint. -/
theorem IsAtlas.disjoint_image_stdChord (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) {k k' : Fin 3} (hk : k ≠ k') :
    Disjoint (χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord))
      (χ (Sum.inr (Sum.inr v)) '' (slotRot k' '' stdChord)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨_, ⟨q', hq', rfl⟩, heq⟩
  have hqB := stdChord_subset_stdBand hq
  have hqB' := stdChord_subset_stdBand hq'
  have hp' : slotRot k' q' ∈ chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    slotRot_image_stdBand_subset_chartDomain (Sum.inr (Sum.inr (v, k'))) ⟨q', hqB', rfl⟩
  rcases h.eq_or_of_band_eq (Sum.inr (Sum.inr (v, k))) hqB hp' heq.symm with
    ⟨-, hpp⟩ | ⟨y, -, -, hc, hpp⟩
  · exact hk (slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hqB')
      (mem_stdOverlap_of_mem_stdBand hqB) hpp).symm
  · have hf := stdFlip_mem_stdBand (twist (ends (Sum.inr (Sum.inr (v, k)))).1) hqB
    have hs := slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hqB')
      (mem_stdOverlap_of_mem_stdBand hf) hpp
    rw [← hs] at hpp
    have hq2 := slotRot_injective _ hpp
    have h1 : q'.2.re = 2 := hq'.2.1
    rw [hq2, re_snd_stdFlip, hq.2.1] at h1
    norm_num at h1

/-- The centre of a node lies in no edge. -/
theorem IsAtlas.center_notMem_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) (e : Fin ne) : χ (Sum.inr (Sum.inr v)) ((0 : ℝ), (0 : ℂ)) ∉ edge e := by
  intro he
  have hv : χ (Sum.inr (Sum.inr v)) ((0 : ℝ), (0 : ℂ)) ∈ node v := by
    rw [h.2.2.2.2.1 v]
    exact ⟨_, zero_mem_stdDisc, rfl⟩
  have hmem : χ (Sum.inr (Sum.inr v)) ((0 : ℝ), (0 : ℂ)) ∈ edge e ∩ node v := ⟨he, hv⟩
  rw [h.edge_inter_node_eq] at hmem
  obtain ⟨⟨k, _⟩, _, ⟨q, hq, rfl⟩, heq⟩ := mem_iUnion.1 hmem
  have hqB := stdChord_subset_stdBand hq
  have hp' : ((0 : ℝ), (0 : ℂ)) ∈ chartDomain (Sum.inr (Sum.inr v) : Fin nl ⊕ Fin nd ⊕ Fin nn) :=
    stdPiece_subset_chartDomain (Sum.inr (Sum.inr v)) zero_mem_stdDisc
  rcases h.eq_or_of_band_eq (Sum.inr (Sum.inr (v, k))) hqB hp' heq with
    ⟨-, hpp⟩ | ⟨y, -, -, -, hpp⟩
  · have h1 : (0 : ℂ) = slotDir k * q.2 := congrArg Prod.snd hpp
    have h2 : q.2 = 0 := by
      have := congrArg (fun z => (starRingEnd ℂ) (slotDir k) * z) h1
      simp only [mul_zero, conj_slotDir_mul_cancel] at this
      exact this.symm
    have h3 : q.2.re = 2 := hq.2.1
    rw [h2] at h3
    norm_num at h3
  · have h1 : (0 : ℂ) = slotDir (endSlot y) *
        (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) q).2 := congrArg Prod.snd hpp
    have h2 : (stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) q).2 = 0 := by
      have := congrArg (fun z => (starRingEnd ℂ) (slotDir (endSlot y)) * z) h1
      simp only [mul_zero, conj_slotDir_mul_cancel] at this
      exact this.symm
    have h3 := re_snd_stdFlip (twist (ends (Sum.inr (Sum.inr (v, k)))).1) q
    rw [h2, hq.2.1] at h3
    norm_num at h3

/-- The connected components of the intersection of an edge with a node are the images of the
chords at the slots of the node at which the edge ends: these are the ends of the edge at the
node. -/
theorem IsAtlas.connectedComponentIn_edge_inter_node [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) (k : Fin 3) {z : M}
    (hz : z ∈ χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord)) :
    connectedComponentIn (edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v) z =
      χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) := by
  have hcont : ∀ k' : Fin 3, ContinuousOn (χ (Sum.inr (Sum.inr v))) (slotRot k' '' stdChord) :=
    fun k' => (h.1 (Sum.inr (Sum.inr v))).continuousOn.mono
      ((image_mono stdChord_subset_stdBand).trans
        (slotRot_image_stdBand_subset_chartDomain (Sum.inr (Sum.inr (v, k')))))
  have hcomp : ∀ k' : Fin 3, IsCompact (χ (Sum.inr (Sum.inr v)) '' (slotRot k' '' stdChord)) :=
    fun k' => (isCompact_stdChord.image (contDiff_slotRot k').continuous).image_of_continuousOn
      (hcont k')
  have hconn : IsPreconnected (χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord)) :=
    (isConnected_stdChord.isPreconnected.image _
      (contDiff_slotRot k).continuous.continuousOn).image _ (hcont k)
  apply Subset.antisymm
  · -- the component lies in the union of the chord at `k` and the other chords
    have hpre := isPreconnected_connectedComponentIn
      (F := edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v) (x := z)
    have hsub : connectedComponentIn (edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v) z ⊆
        ⋃ k' : {k' : Fin 3 // (ends (Sum.inr (Sum.inr (v, k')))).1 =
            (ends (Sum.inr (Sum.inr (v, k)))).1},
          χ (Sum.inr (Sum.inr v)) '' (slotRot k'.1 '' stdChord) := by
      rw [← h.edge_inter_node_eq]
      exact connectedComponentIn_subset _ _
    have hclosed : IsClosed (⋃ k' : {k' : Fin 3 // k' ≠ k},
        χ (Sum.inr (Sum.inr v)) '' (slotRot k'.1 '' stdChord)) :=
      isClosed_iUnion_of_finite fun k' => (hcomp k'.1).isClosed
    have hcover : connectedComponentIn (edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v) z ⊆
        χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) ∪
          ⋃ k' : {k' : Fin 3 // k' ≠ k},
            χ (Sum.inr (Sum.inr v)) '' (slotRot k'.1 '' stdChord) := by
      intro w hw
      obtain ⟨⟨k', _⟩, hw'⟩ := mem_iUnion.1 (hsub hw)
      by_cases hkk : k' = k
      · exact Or.inl (hkk ▸ hw')
      · exact Or.inr (mem_iUnion.2 ⟨⟨k', hkk⟩, hw'⟩)
    have hdisj : connectedComponentIn (edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v) z ∩
        (χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) ∩
          ⋃ k' : {k' : Fin 3 // k' ≠ k},
            χ (Sum.inr (Sum.inr v)) '' (slotRot k'.1 '' stdChord)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨-, hw1, hw2⟩
      obtain ⟨⟨k', hkk⟩, hw2⟩ := mem_iUnion.1 hw2
      exact Set.disjoint_left.1 (h.disjoint_image_stdChord v (Ne.symm hkk)) hw1 hw2
    have hzc : z ∈ connectedComponentIn (edge (ends (Sum.inr (Sum.inr (v, k)))).1 ∩ node v) z :=
      mem_connectedComponentIn (h.image_stdChord_subset v k hz)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (hcomp k).isClosed hclosed
      hcover hdisj with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨⟨k', hkk⟩, hw2⟩ := mem_iUnion.1 (h1 hzc)
      exact Set.disjoint_left.1 (h.disjoint_image_stdChord v (Ne.symm hkk)) hz hw2
  · exact hconn.subset_connectedComponentIn hz (h.image_stdChord_subset v k)

/-- The chords at the three slots of a node have different images. -/
theorem IsAtlas.injective_image_stdChord (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (v : Fin nn) :
    Function.Injective fun k : Fin 3 => χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) := by
  intro k k' hkk
  by_contra hne
  have hmem : χ (Sum.inr (Sum.inr v)) (slotRot k ((0 : ℝ), (2 : ℂ))) ∈
      χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) := ⟨_, ⟨_, two_mem_stdChord, rfl⟩, rfl⟩
  have hmem' : χ (Sum.inr (Sum.inr v)) (slotRot k ((0 : ℝ), (2 : ℂ))) ∈
      χ (Sum.inr (Sum.inr v)) '' (slotRot k' '' stdChord) := by
    have := congrFun hkk (χ (Sum.inr (Sum.inr v)) (slotRot k ((0 : ℝ), (2 : ℂ))))
    exact this.mp hmem
  exact Set.disjoint_left.1 (h.disjoint_image_stdChord v hne) hmem hmem'

/-- The ends of the edges at a node, that is the connected components of the intersections of
the edges with the node, are the images of the chords at its three slots. -/
theorem IsAtlas.setOf_connectedComponentIn_edge_inter_node [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) :
    {A : Set M | ∃ (e : Fin ne) (x : M), x ∈ edge e ∩ node v ∧
        A = connectedComponentIn (edge e ∩ node v) x} =
      Set.range fun k : Fin 3 => χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) := by
  ext A
  constructor
  · rintro ⟨e, x, hx, rfl⟩
    have hx' : x ∈ ⋃ k : {k : Fin 3 // (ends (Sum.inr (Sum.inr (v, k)))).1 = e},
        χ (Sum.inr (Sum.inr v)) '' (slotRot k.1 '' stdChord) := by
      rw [← h.edge_inter_node_eq]
      exact hx
    obtain ⟨⟨k, hk⟩, hxk⟩ := mem_iUnion.1 hx'
    refine ⟨k, ?_⟩
    have := h.connectedComponentIn_edge_inter_node v k hxk
    rw [hk] at this
    exact this.symm
  · rintro ⟨k, rfl⟩
    have hz : χ (Sum.inr (Sum.inr v)) (slotRot k ((0 : ℝ), (2 : ℂ))) ∈
        χ (Sum.inr (Sum.inr v)) '' (slotRot k '' stdChord) := ⟨_, ⟨_, two_mem_stdChord, rfl⟩, rfl⟩
    exact ⟨(ends (Sum.inr (Sum.inr (v, k)))).1, _, h.image_stdChord_subset v k hz,
      (h.connectedComponentIn_edge_inter_node v k hz).symm⟩

/-- A node has exactly three ends of edges: the intersections of the edges with the node have
three connected components in all. -/
theorem IsAtlas.ncard_setOf_connectedComponentIn_edge_inter_node [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (v : Fin nn) :
    {A : Set M | ∃ (e : Fin ne) (x : M), x ∈ edge e ∩ node v ∧
        A = connectedComponentIn (edge e ∩ node v) x}.ncard = 3 := by
  rw [h.setOf_connectedComponentIn_edge_inter_node v,
    Set.ncard_range_of_injective (h.injective_image_stdChord v), Nat.card_fin]

end Atlas

/-! ### The Y-tree -/

section YTree

variable {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
  {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F}

/-- Each edge of the Y-tree meets the node in the chord at its slot. -/
theorem yTree_edge_inter_node (e : Fin 3) (v : Fin 1) :
    (yTree γ hn hd).edge e ∩ (yTree γ hn hd).node v = slotRot e '' stdChord := by
  rw [yTree_edge, yTree_node, slotRot_image_stdBand_inter_stdDisc]

/-- The chord at a slot is a connected component of the intersection of the edge of the Y-tree
at that slot with the node. -/
theorem connectedComponentIn_yTree_edge_inter_node (e : Fin 3) (v : Fin 1) :
    connectedComponentIn ((yTree γ hn hd).edge e ∩ (yTree γ hn hd).node v)
      (slotRot e ((0 : ℝ), (2 : ℂ))) = slotRot e '' stdChord := by
  rw [yTree_edge_inter_node]
  exact ((isConnected_stdChord.image _
    (contDiff_slotRot e).continuous.continuousOn).isPreconnected).connectedComponentIn
      ⟨_, two_mem_stdChord, rfl⟩

/-- The chords at the three slots are different sets. -/
theorem slotRot_image_stdChord_injective :
    Function.Injective fun k : Fin 3 => slotRot k '' stdChord := by
  intro k k' hkk
  have hmem : slotRot k ((0 : ℝ), (2 : ℂ)) ∈ slotRot k' '' stdChord := by
    have := congrFun hkk (slotRot k ((0 : ℝ), (2 : ℂ)))
    exact this.mp ⟨_, two_mem_stdChord, rfl⟩
  obtain ⟨q, hq, hqk⟩ := hmem
  exact (slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand (stdChord_subset_stdBand hq))
    (mem_stdOverlap_of_mem_stdBand two_mem_stdBand) hqk).symm

/-- The chords are not empty. -/
theorem slotRot_image_stdChord_nonempty (k : Fin 3) : (slotRot k '' stdChord).Nonempty :=
  ⟨_, _, two_mem_stdChord, rfl⟩

/-- The centre of the standard disc lies on no chord. -/
theorem zero_notMem_slotRot_image_stdChord (k : Fin 3) :
    ((0 : ℝ), (0 : ℂ)) ∉ slotRot k '' stdChord := by
  rintro ⟨q, hq, hqk⟩
  have h1 : slotDir k * q.2 = 0 := congrArg Prod.snd hqk
  have h2 : q.2 = 0 := by
    have := congrArg (fun z => (starRingEnd ℂ) (slotDir k) * z) h1
    simp only [mul_zero, conj_slotDir_mul_cancel] at this
    exact this
  have h3 : q.2.re = 2 := hq.2.1
  rw [h2] at h3
  norm_num at h3

/-- The standard disc is not a chord. -/
theorem stdDisc_ne_slotRot_image_stdChord (k : Fin 3) : stdDisc ≠ slotRot k '' stdChord :=
  fun h => zero_notMem_slotRot_image_stdChord k (h ▸ zero_mem_stdDisc)

/-- The ends of the edges of the Y-tree at its node, the connected components of the
intersections of the edges with the node, are the chords at the three slots. -/
theorem setOf_connectedComponentIn_yTree_edge_inter_node (v : Fin 1) :
    {A : Set (ℝ × ℂ) | ∃ (e : Fin 3) (x : ℝ × ℂ),
        x ∈ (yTree γ hn hd).edge e ∩ (yTree γ hn hd).node v ∧
        A = connectedComponentIn ((yTree γ hn hd).edge e ∩ (yTree γ hn hd).node v) x} =
      Set.range fun k : Fin 3 => slotRot k '' stdChord := by
  ext A
  constructor
  · rintro ⟨e, x, hx, rfl⟩
    refine ⟨e, ?_⟩
    rw [yTree_edge_inter_node] at hx ⊢
    exact (((isConnected_stdChord.image _
      (contDiff_slotRot e).continuous.continuousOn).isPreconnected).connectedComponentIn
        hx).symm
  · rintro ⟨k, rfl⟩
    refine ⟨k, slotRot k ((0 : ℝ), (2 : ℂ)), ?_, ?_⟩
    · rw [yTree_edge_inter_node]
      exact ⟨_, two_mem_stdChord, rfl⟩
    · exact (connectedComponentIn_yTree_edge_inter_node k v).symm

end YTree

end Clasper
