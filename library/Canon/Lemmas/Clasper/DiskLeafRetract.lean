/-
Attaching convex pieces to a simply connected set, and the surface of a graph clasper without
leaves: each disk-leaf is pushed onto the chord along which its edge is attached.
-/
import Canon.Lemmas.Clasper.BandEnd
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.DiskLeafCrossing
import Canon.Lemmas.Jordan.Arc
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Pushing the disk-leaves of a graph clasper into their edges

A closed simply connected set stays simply connected when a convex piece is attached to it along
a retract of the piece: the piece is pushed onto the retract along straight lines.

A disk-leaf of a graph clasper is a disc that meets the rest of the surface only along the arc
in which its edge is attached.  In its star chart the disc is convex and the arc is a chord, onto
which the disc retracts.  So the surface of a graph clasper without leaves is simply connected
as soon as the union of its nodes and edges is.

## Main definitions and results

* `Clasper.simplyConnectedSpace_image_of_convex`: an injective continuous image of a nonempty
  compact convex set is simply connected.
* `Clasper.simplyConnectedSpace_union_image_of_convex`: a closed simply connected set stays
  simply connected when such an image is attached to it along the image of a retract.
* `Clasper.chordProj`: the projection of the standard disc onto its chord.
* `Clasper.IsAtlas.injOn_stdPiece`, `Clasper.IsAtlas.disjoint_constituent`: the star chart of a
  constituent is injective on its standard piece, and different constituents are disjoint.
* `Clasper.IsAtlas.diskLeaf_inter_edge_subset`: a disk-leaf meets the edges in its chord.
* `Clasper.GraphClasper.simplyConnectedSpace_carrier`: the surface of a graph clasper without
  leaves is simply connected as soon as the union of its nodes and edges is.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### Attaching a convex piece -/

section Push

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- An injective continuous image of a nonempty compact convex subset of `ℝ × ℂ` is simply
connected. -/
theorem simplyConnectedSpace_image_of_convex {g : ℝ × ℂ → M} {K : Set (ℝ × ℂ)}
    (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty) (hg : ContinuousOn g K)
    (hinj : InjOn g K) : SimplyConnectedSpace ↥(g '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : ContractibleSpace K := hKc.contractibleSpace hne
  have hc : Continuous (Equiv.Set.imageOfInjOn g K hinj) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _
  exact (hc.homeoOfEquivCompactToT2.symm.toHomotopyEquiv).simplyConnectedSpace

/-- **Attaching a convex piece.**  Let `A` be a closed simply connected subset of a Hausdorff
space and let `g` be continuous and injective on a compact convex set `K`.  If `K` retracts onto
a subset `C` by a continuous map `ρ`, the image of `K` meets `A` only in the image of `C`, and
the image of `C` lies in `A`, then the union of `A` and the image of `K` is simply connected: the
image of `K` is pushed onto the image of `C` along the segments from `p` to `ρ p`. -/
theorem simplyConnectedSpace_union_image_of_convex {A : Set M} (hA : IsClosed A)
    (hsc : SimplyConnectedSpace A) {g : ℝ × ℂ → M} {K C : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hg : ContinuousOn g K) (hinj : InjOn g K) {ρ : ℝ × ℂ → ℝ × ℂ}
    (hρ : ContinuousOn ρ K) (hρK : MapsTo ρ K C) (hCK : C ⊆ K) (hρC : ∀ p ∈ C, ρ p = p)
    (hAK : A ∩ g '' K ⊆ g '' C) (hCA : g '' C ⊆ A) : SimplyConnectedSpace ↥(A ∪ g '' K) := by
  classical
  let φ : M → ℝ × ℂ := Function.invFunOn g K
  have hφ : ∀ z ∈ g '' K, φ z ∈ K ∧ g (φ z) = z := fun z hz => Function.invFunOn_pos hz
  have hφg : ∀ p ∈ K, φ (g p) = p := fun p hp => hinj.leftInvOn_invFunOn hp
  let F : ℝ → M → M := fun t z => if z ∈ g '' K then g (φ z + t • (ρ (φ z) - φ z)) else z
  have hFK : ∀ t, ∀ z ∈ g '' K, F t z = g (φ z + t • (ρ (φ z) - φ z)) := fun t z hz => if_pos hz
  have hFA : ∀ t, ∀ z ∈ A, F t z = z := by
    intro t z hz
    by_cases hzK : z ∈ g '' K
    · obtain ⟨q, hq, rfl⟩ := hAK ⟨hz, hzK⟩
      rw [hFK t _ hzK, hφg q (hCK hq), hρC q hq, sub_self, smul_zero, add_zero]
    · exact if_neg hzK
  have hmemK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ g '' K, φ z + t • (ρ (φ z) - φ z) ∈ K :=
    fun t ht z hz => hKc.add_smul_sub_mem (hφ z hz).1 (hCK (hρK (hφ z hz).1)) ht
  have hcont : ContinuousOn (fun q : ℝ × M => F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ (A ∪ g '' K)) := by
    have hKcl : IsClosed (g '' K) := (hK.image_of_continuousOn hg).isClosed
    rw [prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod hA) (isClosed_Icc.prod hKcl)
    · exact continuous_snd.continuousOn.congr fun q hq => hFA q.1 q.2 hq.2
    · have hinv : ContinuousOn φ (g '' K) := Jordan.continuousOn_invFunOn hK hg hinj
      have h1 : ContinuousOn (fun q : ℝ × M => φ q.2) (Icc (0 : ℝ) 1 ×ˢ (g '' K)) :=
        hinv.comp continuous_snd.continuousOn fun q hq => hq.2
      have h2 : ContinuousOn (fun q : ℝ × M => ρ (φ q.2)) (Icc (0 : ℝ) 1 ×ˢ (g '' K)) :=
        hρ.comp h1 fun q hq => (hφ q.2 hq.2).1
      have h3 : ContinuousOn (fun q : ℝ × M => φ q.2 + q.1 • (ρ (φ q.2) - φ q.2))
          (Icc (0 : ℝ) 1 ×ˢ (g '' K)) :=
        h1.add (continuous_fst.continuousOn.smul (h2.sub h1))
      exact (hg.comp h3 fun q hq => hmemK q.1 hq.1 q.2 hq.2).congr fun q hq => hFK q.1 q.2 hq.2
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ∪ g '' K, F t z ∈ A ∪ g '' K := by
    rintro t ht z (hz | hz)
    · rw [hFA t z hz]
      exact Or.inl hz
    · rw [hFK t z hz]
      exact Or.inr (mem_image_of_mem _ (hmemK t ht z hz))
  have hone : ∀ z ∈ A ∪ g '' K, F 1 z ∈ A := by
    rintro z (hz | hz)
    · rw [hFA 1 z hz]
      exact hz
    · rw [hFK 1 z hz, one_smul, add_sub_cancel]
      exact hCA (mem_image_of_mem _ (hρK (hφ z hz).1))
  have hzero : ∀ z ∈ A ∪ g '' K, F 0 z = z := by
    rintro z (hz | hz)
    · exact hFA 0 z hz
    · rw [hFK 0 z hz, zero_smul, add_zero]
      exact (hφ z hz).2
  have hc1 : Continuous fun z : ↥(A ∪ g '' K) => F 1 z.1 := by
    have : Continuous fun z : ↥(A ∪ g '' K) => ((1 : ℝ), z.1) :=
      continuous_const.prodMk continuous_subtype_val
    exact hcont.comp_continuous this fun z => ⟨⟨zero_le_one, le_rfl⟩, z.2⟩
  let r : C(↥(A ∪ g '' K), ↥A) := ⟨fun z => ⟨F 1 z.1, hone z.1 z.2⟩, hc1.subtype_mk _⟩
  let ι : C(↥A, ↥(A ∪ g '' K)) := ⟨fun z => ⟨z.1, Or.inl z.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hcH : Continuous fun q : unitInterval × ↥(A ∪ g '' K) => F (q.1 : ℝ) q.2.1 := by
    have : Continuous fun q : unitInterval × ↥(A ∪ g '' K) => ((q.1 : ℝ), q.2.1) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact hcont.comp_continuous this fun q => ⟨q.1.2, q.2.2⟩
  have e : ContinuousMap.HomotopyEquiv ↥(A ∪ g '' K) ↥A := by
    refine ⟨r, ι, ?_, ?_⟩
    · refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ⟨F (q.1 : ℝ) q.2.1,
        hmem _ q.1.2 _ q.2.2⟩, hcH.subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
      · exact Subtype.ext (hzero z.1 z.2)
      · rfl
    · have e : r.comp ι = ContinuousMap.id _ := by
        ext z
        exact hFA 1 z.1 z.2
      rw [e]
  exact e.simplyConnectedSpace

end Push

/-! ### The standard disc retracts onto its chord -/

/-- The projection onto the chord of the standard disc at slot `0`: the point `2 + i y` of the
chord, where `y` is the imaginary part of the given point, cut off at the ends `± 21/10` of the
chord. -/
def chordProj (p : ℝ × ℂ) : ℝ × ℂ :=
  (0, (2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I)

/-- The projection onto the chord is continuous. -/
theorem continuous_chordProj : Continuous chordProj := by
  have him : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  exact continuous_const.prodMk (continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min him))).mul
      continuous_const))

/-- The projection onto the chord takes its values in the chord. -/
theorem chordProj_mem_stdChord (p : ℝ × ℂ) : chordProj p ∈ stdChord := by
  refine ⟨rfl, ?_, ?_⟩
  · show ((2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I).re = 2
    simp
  · show |((2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I).im| ≤
      21 / 10
    have e : ((2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I).im =
        max (-(21 / 10)) (min (21 / 10) p.2.im) := by simp
    rw [e, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The projection onto the chord fixes the points of the chord. -/
theorem chordProj_of_mem_stdChord {p : ℝ × ℂ} (hp : p ∈ stdChord) : chordProj p = p := by
  obtain ⟨h1, h2, h3⟩ := hp
  rw [abs_le] at h3
  refine Prod.ext h1.symm (Complex.ext ?_ ?_)
  · show ((2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I).re = p.2.re
    rw [h2]
    simp
  · show ((2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I).im = p.2.im
    have e : ((2 : ℂ) + ((max (-(21 / 10)) (min (21 / 10) p.2.im) : ℝ) : ℂ) * Complex.I).im =
        max (-(21 / 10)) (min (21 / 10) p.2.im) := by simp
    rw [e, min_eq_right h3.2, max_eq_right h3.1]

/-- The chord at slot `0` lies in the standard disc. -/
theorem stdChord_subset_stdDisc : stdChord ⊆ stdDisc := fun p hp => by
  have h := slotRot_mem_stdDisc_of_mem_stdChord 0 hp
  rwa [slotRot_zero] at h

/-- A point which, turned to a slot, lies in the standard disc lies on the near side of the
chord at slot `0`. -/
theorem re_le_two_of_slotRot_mem_stdDisc {k : Fin 3} {q : ℝ × ℂ} (h : slotRot k q ∈ stdDisc) :
    q.2.re ≤ 2 := by
  have h1 : ((starRingEnd ℂ) (slotDir k) * (slotDir k * q.2)).re ≤ 2 := h.2.2 k
  have h2 : (starRingEnd ℂ) (slotDir k) * (slotDir k * q.2) = q.2 := by
    rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (slotDir k)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_slotDir]
    simp
  rwa [h2] at h1

/-- The standard piece of a constituent lies in the standard disc. -/
theorem stdPiece_subset_stdDisc {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    stdPiece c ⊆ stdDisc := by
  rcases c with l | d | v
  · exact fun p hp => hp.1
  · exact fun p hp => hp
  · exact fun p hp => hp

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-! ### Where a disk-leaf meets the rest of the surface -/

/-- The star chart of a constituent is injective on its standard piece. -/
theorem IsAtlas.injOn_stdPiece (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : InjOn (χ c) (stdPiece c) := by
  intro p hp p' hp' heq
  rcases (h.2.2.2.2.2.2.1 c c p p' (stdPiece_subset_chartDomain c hp)
      (stdPiece_subset_chartDomain c hp')).1 heq with
    ⟨-, e⟩ | ⟨x, y, -, -, -, -, q, -, e1, e2⟩
  · exact e
  · have hpD : p ∈ stdDisc := stdPiece_subset_stdDisc c hp
    have hpD' : p' ∈ stdDisc := stdPiece_subset_stdDisc c hp'
    rw [e1] at hpD
    rw [e2] at hpD'
    have h1 := re_le_two_of_slotRot_mem_stdDisc hpD
    have h2 := re_le_two_of_slotRot_mem_stdDisc hpD'
    rw [re_snd_stdFlip] at h2
    linarith

/-- Two different constituents of a surface with an atlas of star charts are disjoint. -/
theorem IsAtlas.disjoint_constituent (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} (hc : c ≠ c') :
    Disjoint (χ c '' stdPiece c) (χ c' '' stdPiece c') := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', heq⟩
  rcases (h.2.2.2.2.2.2.1 c c' p p' (stdPiece_subset_chartDomain c hp)
      (stdPiece_subset_chartDomain c' hp')).1 heq.symm with
    ⟨e, -⟩ | ⟨x, y, -, -, -, -, q, -, e1, e2⟩
  · exact hc e
  · have hpD : p ∈ stdDisc := stdPiece_subset_stdDisc c hp
    have hpD' : p' ∈ stdDisc := stdPiece_subset_stdDisc c' hp'
    rw [e1] at hpD
    rw [e2] at hpD'
    have h1 := re_le_two_of_slotRot_mem_stdDisc hpD
    have h2 := re_le_two_of_slotRot_mem_stdDisc hpD'
    rw [re_snd_stdFlip] at h2
    linarith

/-- A disk-leaf meets an edge only in the image of the chord of its chart. -/
theorem IsAtlas.diskLeaf_inter_edge_subset (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (d : Fin nd) (e : Fin ne) :
    diskLeaf d ∩ edge e ⊆ χ (Sum.inr (Sum.inl d)) '' stdChord := by
  rintro z ⟨hzd, hze⟩
  have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  have hedge := h.2.2.2.2.2.1 (ends.symm (e, false))
  rw [hx] at hedge
  rw [hedge] at hze
  rw [h.2.2.2.1 d] at hzd
  obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hze
  obtain ⟨p', hp', heq⟩ := hzd
  rcases h.eq_or_of_band_eq (ends.symm (e, false)) hq
      (stdPiece_subset_chartDomain (Sum.inr (Sum.inl d)) hp') heq.symm with
    ⟨hc, hpp⟩ | ⟨y, -, -, hc, hpp⟩
  · generalize ends.symm (e, false) = x at hc hpp heq
    rcases x with l | d' | ⟨v', k⟩
    · exact absurd hc (by simp [endConstituent])
    · obtain rfl : d = d' := Sum.inl.inj (Sum.inr.inj hc)
      have hpp' : p' = slotRot 0 q := hpp
      rw [slotRot_zero] at hpp'
      rw [hpp'] at hp'
      have hre : q.2.re = 2 := le_antisymm (re_le_two_of_slotRot_mem_stdDisc
        (k := 0) (by rwa [slotRot_zero])) hq.2.1
      refine ⟨q, (mem_stdChord_iff_of_mem_stdBand hq).2 hre, ?_⟩
      show χ (Sum.inr (Sum.inl d)) q = χ (Sum.inr (Sum.inl d)) (slotRot 0 q)
      rw [slotRot_zero]
    · exact absurd hc (by simp [endConstituent])
  · rcases y with l | d' | ⟨v', k⟩
    · exact absurd hc (by simp [endConstituent])
    · obtain rfl : d' = d := Sum.inl.inj (Sum.inr.inj hc)
      have hpp' : p' = slotRot 0 (stdFlip (twist (ends (ends.symm (e, false))).1) q) := hpp
      rw [slotRot_zero] at hpp'
      have hq' : stdFlip (twist (ends (ends.symm (e, false))).1) q ∈ stdBand :=
        stdFlip_mem_stdBand _ hq
      rw [hpp'] at hp' heq
      have hre : (stdFlip (twist (ends (ends.symm (e, false))).1) q).2.re = 2 :=
        le_antisymm (re_le_two_of_slotRot_mem_stdDisc (k := 0) (by rwa [slotRot_zero])) hq'.2.1
      exact ⟨_, (mem_stdChord_iff_of_mem_stdBand hq').2 hre, heq⟩
    · exact absurd hc (by simp [endConstituent])

/-- The image of the chord of a disk-leaf lies in the edge attached to the disk-leaf. -/
theorem IsAtlas.image_stdChord_subset_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (d : Fin nd) :
    χ (Sum.inr (Sum.inl d)) '' stdChord ⊆ edge (ends (Sum.inr (Sum.inl d))).1 := by
  rintro _ ⟨q, hq, rfl⟩
  rw [h.2.2.2.2.2.1 (Sum.inr (Sum.inl d))]
  refine ⟨_, ⟨q, stdChord_subset_stdBand hq, rfl⟩, ?_⟩
  show χ (Sum.inr (Sum.inl d)) (slotRot 0 q) = χ (Sum.inr (Sum.inl d)) q
  rw [slotRot_zero]

end Atlas

/-! ### The surface of a graph clasper without leaves -/

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **The disk-leaves can be pushed into the edges.**  The surface of a graph clasper without
leaves is simply connected as soon as the union of its nodes and its edges is: the disk-leaves,
which make up the rest of the surface, are attached to this union one after the other, each
along the arc in which its edge ends. -/
theorem simplyConnectedSpace_carrier [T2Space M] (G : GraphClasper o γ) (h0 : G.numLeaves = 0)
    (hG : SimplyConnectedSpace ↥((⋃ v, G.node v) ∪ ⋃ e, G.edge e)) :
    SimplyConnectedSpace G.carrier := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hcomp : ∀ c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes,
      IsCompact (χ c '' stdPiece c) := fun c =>
    (isCompact_stdPiece c).image_of_continuousOn
      ((h.1 c).continuousOn.mono (stdPiece_subset_chartDomain c))
  have hdEq : ∀ d, G.diskLeaf d = χ (Sum.inr (Sum.inl d)) '' stdDisc := h.2.2.2.1
  have hdCl : ∀ d, IsClosed (G.diskLeaf d) := fun d => by
    rw [hdEq d]
    exact (hcomp (Sum.inr (Sum.inl d))).isClosed
  have hvCl : ∀ v, IsClosed (G.node v) := fun v => by
    rw [h.2.2.2.2.1 v]
    exact (hcomp (Sum.inr (Sum.inr v))).isClosed
  have heCl : ∀ e, IsClosed (G.edge e) := fun e => by
    have hx : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
    have hedge := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [hx] at hedge
    rw [hedge, image_image]
    refine (isCompact_stdBand.image_of_continuousOn ?_).isClosed
    exact (h.1 _).continuousOn.comp (contDiff_slotRot _).continuous.continuousOn fun q hq =>
      slotRot_image_stdBand_subset_chartDomain _ (mem_image_of_mem _ hq)
  -- the nodes, the edges and the first `j` disk-leaves
  let X : ℕ → Set M := fun j =>
    ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) ∪ ⋃ d ∈ {d : Fin G.numDiskLeaves | (d : ℕ) < j}, G.diskLeaf d
  have hXcl : ∀ j, IsClosed (X j) := fun j =>
    ((isClosed_iUnion_of_finite hvCl).union (isClosed_iUnion_of_finite heCl)).union
      ((Set.toFinite _).isClosed_biUnion fun d _ => hdCl d)
  have key : ∀ j, j ≤ G.numDiskLeaves → SimplyConnectedSpace ↥(X j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hX : X 0 = (⋃ v, G.node v) ∪ ⋃ e, G.edge e := by
        show ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) ∪
          ⋃ d ∈ {d : Fin G.numDiskLeaves | (d : ℕ) < 0}, G.diskLeaf d = _
        simp
      rw [hX]
      exact hG
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hU : {d : Fin G.numDiskLeaves | (d : ℕ) < j + 1} =
          insert (⟨j, hj⟩ : Fin G.numDiskLeaves) {d : Fin G.numDiskLeaves | (d : ℕ) < j} := by
        ext d
        simp only [mem_ofPred_eq, mem_insert_iff, Fin.ext_iff]
        omega
      have hX : X (j + 1) = X j ∪ χ (Sum.inr (Sum.inl ⟨j, hj⟩)) '' stdDisc := by
        show ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) ∪
            ⋃ d ∈ {d : Fin G.numDiskLeaves | (d : ℕ) < j + 1}, G.diskLeaf d =
          (((⋃ v, G.node v) ∪ ⋃ e, G.edge e) ∪
            ⋃ d ∈ {d : Fin G.numDiskLeaves | (d : ℕ) < j}, G.diskLeaf d) ∪ _
        rw [hU, biUnion_insert, hdEq ⟨j, hj⟩, union_comm (χ _ '' stdDisc), ← union_assoc]
      rw [hX]
      refine simplyConnectedSpace_union_image_of_convex (hXcl j) ih' isCompact_stdDisc
        convex_stdDisc ((h.1 _).continuousOn.mono stdDisc_subset_diskLeafDomain)
        (h.injOn_stdPiece (Sum.inr (Sum.inl ⟨j, hj⟩))) continuous_chordProj.continuousOn
        (fun p _ => chordProj_mem_stdChord p) stdChord_subset_stdDisc
        (fun p hp => chordProj_of_mem_stdChord hp) ?_ ?_
      · rintro z ⟨((hz | hz) | hz), hzd⟩
        · obtain ⟨v, hv⟩ := mem_iUnion.1 hz
          rw [h.2.2.2.2.1 v] at hv
          have hc : (Sum.inr (Sum.inl ⟨j, hj⟩) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕
              Fin G.numNodes) ≠ Sum.inr (Sum.inr v) := by simp
          exact absurd hv (Set.disjoint_left.1 (h.disjoint_constituent hc) hzd)
        · obtain ⟨e, he⟩ := mem_iUnion.1 hz
          rw [← hdEq ⟨j, hj⟩] at hzd
          exact h.diskLeaf_inter_edge_subset ⟨j, hj⟩ e ⟨hzd, he⟩
        · obtain ⟨d, hd, hzd'⟩ := mem_iUnion₂.1 hz
          have hd' : (d : ℕ) < j := hd
          rw [hdEq d] at hzd'
          have hc : (Sum.inr (Sum.inl ⟨j, hj⟩) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕
              Fin G.numNodes) ≠ Sum.inr (Sum.inl d) := by
            intro e
            have : (⟨j, hj⟩ : Fin G.numDiskLeaves) = d := Sum.inl.inj (Sum.inr.inj e)
            rw [← this] at hd'
            exact lt_irrefl _ hd'
          exact absurd hzd' (Set.disjoint_left.1 (h.disjoint_constituent hc) hzd)
      · intro z hz
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨_, h.image_stdChord_subset_edge ⟨j, hj⟩ hz⟩))
  have hall := key G.numDiskLeaves le_rfl
  have hempty : IsEmpty (Fin G.numLeaves) := by
    rw [h0]
    infer_instance
  have hfinal : X G.numDiskLeaves = G.carrier := by
    show ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) ∪
      ⋃ d ∈ {d : Fin G.numDiskLeaves | (d : ℕ) < G.numDiskLeaves}, G.diskLeaf d = G.carrier
    have hd : (⋃ d ∈ {d : Fin G.numDiskLeaves | (d : ℕ) < G.numDiskLeaves}, G.diskLeaf d) =
        ⋃ d, G.diskLeaf d := by
      ext z
      simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨d, hz⟩ => ⟨d, hz.2⟩, fun ⟨d, hz⟩ => ⟨d, d.isLt, hz⟩⟩
    have hl : (⋃ l, G.leaf l) = ∅ := iUnion_of_empty _
    rw [hd]
    unfold GraphClasper.carrier
    rw [hl]
    ext z
    simp only [mem_union, mem_empty_iff_false, false_or]
    tauto
  rw [hfinal] at hall
  exact hall

end GraphClasper

end Clasper
