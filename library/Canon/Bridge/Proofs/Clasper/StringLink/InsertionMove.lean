/-
Box moves of realised braids as moves of string links in star charts.
-/
import Canon.Bridge.Proofs.Clasper.StringLink.BoxSoundness
import Canon.Bridge.Proofs.Clasper.StringLink.Isotopy
import Canon.Bridge.Proofs.Clasper.StringLink.RealisedInsertion
import Canon.Lemmas.Clasper.CompositionMove
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.SimpleAMove
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Box

/-!
# Insertions of braids as `A_k`-moves in star charts

When surgery on a clasper inside a box of three-space, off the obstacles, inserts strands, a slab
map carries the clasper into the thickened surface, and surgery on it carries the image of the
tangle onto the image of the moved tangle.  With the translation of trees to star charts this makes
insertions of realised braids simple `A_k`-moves of string links.

## Main results

* `Clasper.CylinderLink.exists_isSurgery_of_isInserted`
* `Clasper.CylinderLink.relatesInsertions_of_isSimpleAMove`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Filter Topology Function TopologicalSpace

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J 1 M] {o : Manifold.Orientation J M} {γ : Set M} (U : Opens M) [Nonempty U]

/-- A graph clasper restricted to an open set containing it keeps its components and its points on
the link: it stays admissible or simple and has the same A-degree. -/
theorem aDegree_restrictOpens (G : GraphClasper o γ)
    (hU : ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
        (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M),
      IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
        ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ U) (hG : G.carrier ⊆ U) :
    (G.restrictOpens U hU).aDegree = G.aDegree ∧
      (G.IsAdmissible → (G.restrictOpens U hU).IsAdmissible) ∧
      (G.IsSimple → (G.restrictOpens U hU).IsSimple) := by
  have hemb : IsEmbedding (Subtype.val : U → M) := IsEmbedding.subtypeVal
  have himg : ∀ {A : Set M}, A ⊆ U → Subtype.val '' ((Subtype.val : U → M) ⁻¹' A) = A :=
    fun hA => by rw [image_preimage_eq_of_subset]; simpa using hA
  have hc : (Subtype.val : U → M) '' (G.restrictOpens U hU).carrier = G.carrier := by
    rw [G.carrier_restrictOpens hU, himg hG]
  have hd : ∀ d, G.diskLeaf d ⊆ U := fun d =>
    Subset.trans (fun p hp => Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hp⟩)))) hG
  have hv : ∀ v, G.node v ⊆ U := fun v =>
    Subset.trans (fun p hp => Or.inl (Or.inr (mem_iUnion.2 ⟨v, hp⟩))) hG
  refine ⟨?_, fun ha y hy => ?_, fun hs d => ?_⟩
  · unfold aDegree minComponentADegree
    rw [← hc, image_image]
    refine congrArg sInf (image_congr fun y hy => ?_)
    rw [← componentADegree_image hemb _ _ hy]
    show componentADegree _ (fun d => Subtype.val '' ((Subtype.val : U → M) ⁻¹' G.diskLeaf d))
      (fun v => Subtype.val '' ((Subtype.val : U → M) ⁻¹' G.node v)) _ = _
    simp only [fun d => himg (hd d), fun v => himg (hv v)]
  · obtain ⟨d, hd'⟩ := ha y (hc ▸ mem_image_of_mem _ hy)
    refine ⟨d, (image_subset_image_iff hemb.injective).1 ?_⟩
    rw [Surface.DiscBoundary.image_connectedComponentIn_of_isEmbedding hemb hy, hc]
    exact (himg (hd d)).subset.trans hd'
  · obtain ⟨x, hx⟩ := hs d
    refine ⟨⟨x, hd d (hx.symm.subset (mem_singleton x)).1⟩, ?_⟩
    ext y
    rw [mem_singleton_iff, Subtype.ext_iff]
    exact Set.ext_iff.1 hx y

end GraphClasper

namespace CylinderLink

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

open Canon.SlabTangle (slot slotBox slot_subset_slotBox slot_unique IsInserted)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n h N : ℕ}
  {o : Manifold.Orientation (Canon.surfaceCylinderModel I) (S × unitInterval)} {x : Fin n → S}
  (hx : ∀ i, I.IsInteriorPoint (x i))

/-- The middle of a slot lies inside the box. -/
theorem exists_mem_slot_interior (p : Fin N) : ∃ r ∈ slot p, r ∈ interior (slotBox N) := by
  refine ⟨_, ⟨0, by norm_num, rfl⟩, mem_interior.2
    ⟨{y : V | y 0 ∈ Ioo (0 : ℝ) (N + 1) ∧ y 1 ∈ Ioo (-1 : ℝ) 1 ∧ y 2 ∈ Ioo (-1 : ℝ) 2},
      fun y hy => ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2.1,
        Ioo_subset_Icc_self hy.2.2⟩, ?_, ?_⟩⟩
  · have hc : ∀ i, Continuous fun y : V => y i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_Ioo.preimage (hc 0)).inter
      ((isOpen_Ioo.preimage (hc 1)).inter (isOpen_Ioo.preimage (hc 2)))
  · have hp : ((p : ℕ) : ℝ) < N := Nat.cast_lt.2 p.2
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    simp only [mem_ofPred_eq, Canon.BraidWord.strand, Canon.BraidWord.strandX,
      Canon.BraidWord.strandY, mem_Ioo]
    norm_num
    exact ⟨by linarith, by simp⟩

open Canon.SlabTangle in
/-- **An insertion by surgery inside the box is a surgery on the images**: if surgery on a clasper
inside the box, off the obstacles, turns the other slots into the inserted strands, then surgery on
a clasper of the same kind turns the image of the first tangle into that of the second one. -/
theorem exists_isSurgery_of_isInserted (hxi : Injective x) {F : Canon.SlabMap o.toOther x h}
    {γ γ' : Canon.SlabTangle n h} {L L' : Canon.SurfaceStringLink I x} (hL : F.IsImage γ L)
    (hL' : F.IsImage γ' L') {obst : Finset (Fin N)} (hobst : obst ≠ Finset.univ)
    {X : Fin N → Set V} {e : V → V} (hins : IsInserted e obst X γ γ')
    {G : GraphClasper (Manifold.Orientation.euclidean 3) (⋃ p ∉ obst, slot p)} {f : V → V}
    {U : Set V} {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → V}
    (hκ : G.IsSurgeryTube U κ) (hU : U ⊆ interior (slotBox N) \ ⋃ p ∈ obst, slot p)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) (hfK : ∀ p ∉ K, f p = p)
    (hex : IsTubeExchange (Manifold.Orientation.euclidean 3) κ ν f)
    (hX : ∀ p ∉ obst, f '' slot p = X p) :
    ∃ (G' : GraphClasper o (ofSurface hx L).carrier) (L₁ : CylinderLink I x),
      (G.IsAdmissible → G'.IsAdmissible) ∧ (G.IsSimple → G'.IsSimple) ∧ G'.aDegree = G.aDegree ∧
        (ofSurface hx L).IsSurgery G' L₁ ∧ L₁.Equivalent (ofSurface hx L') := by
  obtain ⟨hpos, hslab, hlines, hγ, hγ', hout⟩ := hins
  have hinj := hpos.1.injective
  have hboxU : ∀ r ∈ slotBox N, r ∉ ⋃ p ∈ obst, slot p → r ∈ e ⁻¹' Canon.slabDomain n h :=
    fun r hr hno => ⟨hslab r hr, fun hm => hno <| by
      obtain ⟨r', hr', e'⟩ := hlines.le ⟨hm, mem_image_of_mem e hr⟩
      exact hinj e' ▸ hr'⟩
  -- the part of the box off the obstacles and its embedding in the cylinder
  let W : Opens V := ⟨interior (slotBox N) \ ⋃ p ∈ obst, slot p,
    isOpen_interior.sdiff (obst.finite_toSet.isClosed_biUnion fun p _ => isClosed_slot p)⟩
  have hWne : Nonempty W := by
    obtain ⟨p, hp⟩ : ∃ p, p ∉ obst := by
      by_contra! hne
      exact hobst (Finset.eq_univ_of_forall hne)
    obtain ⟨r, hr, hri⟩ := exists_mem_slot_interior p
    refine ⟨⟨r, hri, fun hm => ?_⟩⟩
    obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 hm
    exact hp (slot_unique hr hrq ▸ hq)
  have hWU : ∀ r : W, (r : V) ∈ e ⁻¹' Canon.slabDomain n h := fun r =>
    hboxU r (interior_subset r.2.1) r.2.2
  have hUo : IsOpen (e ⁻¹' Canon.slabDomain n h) :=
    (Canon.isOpen_slabDomain n h).preimage hpos.1.continuous
  have hg : Canon.IsOpenPush (Canon.standardOrientation 3) o.toOther (e ⁻¹' Canon.slabDomain n h)
      (F.toFun ∘ e) := by
    obtain ⟨he₁, he₂, hd, he₃⟩ := hpos
    exact (F.isOpenPush.isPositiveEmbeddingOn_comp hUo
      ⟨he₁.comp hUo.isOpenEmbedding_subtypeVal, he₂.contMDiffOn, hd, fun p _ => he₃ p⟩
      fun _ hr => hr).isOpenPush hUo
  set j : W → S × unitInterval := fun r => F.toFun (e r) with hj
  have hjs : ContMDiff (𝓡 3) (Canon.surfaceCylinderModel I) ∞ j := fun r =>
    (hg.isLocalDiffeomorphAt r (hWU r)).contMDiffAt.comp r (contMDiff_subtype_val r)
  have hjinj : Injective j := fun r r' e' => Subtype.ext (hg.injOn (hWU r) (hWU r') e')
  have hjopen : IsOpenEmbedding j := by
    refine .of_continuous_injective_isOpenMap hjs.continuous hjinj fun A hA => ?_
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨r, hr, rfl⟩
    have hloc := hg.isLocalDiffeomorphAt r (hWU r)
    have hA' : IsOpen ((Subtype.val : W → V) '' A) := W.isOpen.isOpenMap_subtype_val A hA
    have hcont : ContinuousAt hloc.localInverse (j r) :=
      hloc.localInverse.contMDiffOn_toFun.continuousOn.continuousAt
        (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
    have hval : hloc.localInverse (j r) = (r : V) :=
      hloc.localInverse_left_inv hloc.localInverse_mem_target
    filter_upwards [hcont.preimage_mem_nhds (hA'.mem_nhds ⟨r, hr, hval.symm⟩),
      hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with z ⟨r', hr', he'⟩ hz
    exact ⟨r', hr', (congrArg (F.toFun ∘ e) he').trans (hloc.localInverse_right_inv hz)⟩
  have hint : ∀ r : W, j r ∈ (Canon.surfaceCylinderModel I).interior (S × unitInterval) :=
    fun r => F.isInteriorPoint_apply (hWU r)
  have hor : ∀ r : W, ((Manifold.Orientation.euclidean 3).restrictOpens W).PreservesAt o j r := by
    intro r
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o (F.toFun ∘ e) r := by
      refine ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o _ _).2 ?_
      have := hg.preservesOrientationAt r (hWU r)
      rw [← Manifold.Orientation.toOther_euclidean 3] at this
      exact this
    exact Manifold.Orientation.PreservesAt.comp (g := F.toFun ∘ e) (f := Subtype.val) h1
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves W r)
      ((hg.isLocalDiffeomorphAt r (hWU r)).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  let kinv : S × unitInterval → W := opensLift W (invFunOn (F.toFun ∘ e) (W : Set V))
  have hkinv : ∀ r : W, ContMDiffAt (Canon.surfaceCylinderModel I) (𝓡 3) ∞ kinv (j r) ∧
      kinv (j r) = r ∧ ∀ᶠ z in 𝓝 (j r), j (kinv z) = z := by
    intro r
    have hrange : range j ∈ 𝓝 (j r) := hjopen.isOpen_range.mem_nhds (mem_range_self r)
    have hleft : ∀ r : W, invFunOn (F.toFun ∘ e) (W : Set V) (j r) = r := fun r =>
      (hg.injOn.mono fun z (hz : z ∈ (W : Set V)) => hWU ⟨z, hz⟩).leftInvOn_invFunOn r.2
    have hkj : ∀ r : W, kinv (j r) = r := fun r =>
      (opensLift_eq_iff (by rw [hleft r]; exact r.2) r).2 (hleft r)
    have hloc := hg.isLocalDiffeomorphAt r (hWU r)
    have hnb : ∀ᶠ z in 𝓝 (j r), hloc.localInverse z ∈ (W : Set V) := by
      refine (hloc.contmdiffOn_localInverse.continuousOn.continuousAt
        (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)).preimage_mem_nhds
        (W.isOpen.mem_nhds ?_)
      show hloc.localInverse ((F.toFun ∘ e) r) ∈ _
      rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
      exact r.2
    refine ⟨?_, hkj r, ?_⟩
    · refine (ContMDiffAt.subtypeVal_comp_iff W _ (j r)).1 ?_
      refine ((hloc.contmdiffOn_localInverse).contMDiffAt
        (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)).congr_of_eventuallyEq
        ?_
      filter_upwards [hnb, hloc.localInverse_eventuallyEq_right] with z hz hz'
      have hzj : j ⟨_, hz⟩ = z := hz'
      show (kinv z : V) = hloc.localInverse z
      have := congrArg Subtype.val (hkj ⟨_, hz⟩)
      rwa [hzj] at this
    · filter_upwards [hrange] with z ⟨r', hr'⟩
      rw [← hr', hkj]
  -- the clasper carried into the cylinder
  have hUW : U ⊆ (W : Set V) := hU
  have hνW : ∀ z, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν z q ∈ U := fun z q hq =>
    IsTubeExchange.nu_mem (o := Manifold.Orientation.euclidean 3) hex
      (fun p hp => hfK p fun hm => hp (hKU hm))
      (fun z t w hw => hκ.apply_mem z t hw.le)
      (fun z t w hw hw0 => hκ.apply_notMem_tubeCores z t hw0 hw.le) z (mem_ball_zero_iff.1 hq.2)
  have hres := GraphClasper.IsSurgeryMap.restrictOpens (U := W) hκ hUW hK hKU hfK hex
    fun z q hq => hUW (hνW z q hq)
  have hcar : ∀ r : W, (j r ∈ (ofSurface hx L).carrier ↔ (r : V) ∈ ⋃ p ∉ obst, slot p) := by
    intro r
    have hcarrier : (ofSurface hx L).carrier = L.toProperLink.image := by
      rw [Link.carrier, Canon.ProperLink.image]
      simp only [range_ofSurface_arc]
      simp [Knot.Link.carrier]
    rw [hcarrier, hL.mem_image_iff]
    constructor
    · rintro ⟨i, t, ht, hit⟩
      obtain ⟨r', hr', e'⟩ := hγ.le ⟨mem_iUnion.2 ⟨i, t, ht, hL.eq_of_apply_eq ht (hWU r) hit⟩,
        mem_image_of_mem e (interior_subset r.2.1)⟩
      exact hinj e' ▸ hr'
    · intro hr
      obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 (hγ.ge (mem_image_of_mem e hr)).1
      exact ⟨i, t, ht, congrArg F.toFun hit⟩
  obtain ⟨G', hG', hadm', hdeg, ⟨-, -, hs'⟩, -⟩ := GraphClasper.exists_isSurgeryMap_image hres hjs
    hjopen.isEmbedding (fun r _ => hor r) (fun r _ => hint r) (k := kinv) (fun r _ => hkinv r)
    (γ' := (ofSurface hx L).carrier) (fun r _ => hcar r)
  set g : S × unitInterval → S × unitInterval :=
    extend j (j ∘ opensLift W (f ∘ Subtype.val)) id with hg'
  obtain ⟨L₁, hL₁, harc, -⟩ := Link.exists_isSurgery_of_isSurgeryMap hG'
  -- the map on the two kinds of points
  have hgout : ∀ y, (∀ r ∈ K, F.toFun (e r) ≠ y) → g y = y := by
    intro y hy
    by_cases hr : y ∈ range j
    · obtain ⟨r, rfl⟩ := hr
      have hrK : (r : V) ∉ K := fun hm => hy r hm rfl
      rw [hg', hjinj.extend_apply]
      refine congrArg j ((opensLift_eq_iff (g := f ∘ Subtype.val) ?_ r).2 (hfK r hrK))
      show f r ∈ W
      rw [hfK r hrK]
      exact r.2
    · exact extend_apply' _ _ _ hr
  have hslotcore : ∀ r : W, (r : V) ∈ ⋃ p ∉ obst, slot p → (r : V) ∉ GraphClasper.tubeCores κ := by
    exact fun r hr => hκ.subset_compl_tubeCores hr
  have hgin : ∀ r ∈ ⋃ p ∉ obst, slot p, g (F.toFun (e r)) = F.toFun (e (f r)) := by
    intro r hr
    by_cases hrW : r ∈ (W : Set V)
    · show g (j ⟨r, hrW⟩) = _
      rw [hg', hjinj.extend_apply]
      have hfr : f r ∈ W := apply_mem_opens_of_injOn (hKU.trans hUW)
        (hκ.tubeCores_subset.trans hUW) hfK hex.2.1 hrW (hslotcore ⟨r, hrW⟩ hr)
      show F.toFun (e (opensLift W (f ∘ Subtype.val) ⟨r, hrW⟩ : V)) = _
      rw [coe_opensLift (g := f ∘ Subtype.val) hfr]
      rfl
    · rw [hfK r fun hm => hrW (hUW (hKU hm))]
      refine hgout _ fun r' hr' e' => hrW ?_
      obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr
      have hrU := hboxU r (slot_subset_slotBox p hrp) fun hm => by
        obtain ⟨q, hq, hrq⟩ := mem_iUnion₂.1 hm
        exact hp (slot_unique hrp hrq ▸ hq)
      exact (hg.injOn (hWU ⟨r', hUW (hKU hr')⟩) hrU e') ▸ hUW (hKU hr')
  have hfix : ∀ (δ : Canon.SlabTangle n h) (M : Canon.SurfaceStringLink I x), F.IsImage δ M →
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, δ.toFun i t ∉ e '' slotBox N →
        g (F.toFun (δ.toFun i t)) = F.toFun (δ.toFun i t) := by
    intro δ M hM i t ht hnb
    refine hgout _ fun r hr hre => hnb ⟨r, ?_, ?_⟩
    · exact interior_subset (hUW (hKU hr)).1
    · exact (hM.eq_of_apply_eq ht (hWU ⟨r, hUW (hKU hr)⟩) hre.symm).symm
  have himage : (⋃ i, range (L₁.arc i)) = ⋃ i, range ((ofSurface hx L').arc i) := by
    ext y
    simp only [mem_iUnion, mem_range, harc, ofSurface_arc]
    constructor
    · rintro ⟨i, t, rfl⟩
      rw [hL i t t.2]
      by_cases hb : γ.toFun i t ∈ e '' slotBox N
      · obtain ⟨r, hr, hre⟩ := hγ.le ⟨mem_iUnion.2 ⟨i, t, t.2, rfl⟩, hb⟩
        obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr
        have hm : f r ∈ X p := hX p hp ▸ mem_image_of_mem f hrp
        obtain ⟨i', s, hs, hjs⟩ := mem_iUnion.1
          (hγ'.ge (mem_image_of_mem e (mem_iUnion₂.2 ⟨p, hp, hm⟩))).1
        refine ⟨i', ⟨s, hs⟩, ?_⟩
        rw [hL' i' s hs, hjs, ← hre]
        exact (hgin r hr).symm
      · obtain ⟨s, hs, hse⟩ := ((hout i).le ⟨mem_image_of_mem _ t.2, hb⟩).1
        exact ⟨i, ⟨s, hs⟩, by rw [hL' i s hs, hse, hfix γ L hL i t t.2 hb]⟩
    · rintro ⟨i, t, rfl⟩
      rw [hL' i t t.2]
      by_cases hb : γ'.toFun i t ∈ e '' slotBox N
      · obtain ⟨r', hr', hre⟩ := hγ'.le ⟨mem_iUnion.2 ⟨i, t, t.2, rfl⟩, hb⟩
        obtain ⟨p, hp, hrp⟩ := mem_iUnion₂.1 hr'
        obtain ⟨r, hr, rfl⟩ := (hX p hp).ge hrp
        have hrS : r ∈ ⋃ q ∉ obst, slot q := mem_iUnion₂.2 ⟨p, hp, hr⟩
        obtain ⟨i', s, hs, hjs⟩ := mem_iUnion.1 (hγ.ge (mem_image_of_mem e hrS)).1
        refine ⟨i', ⟨s, hs⟩, ?_⟩
        rw [hL i' s hs, hjs, ← hre]
        exact hgin r hrS
      · obtain ⟨s, hs, hse⟩ := ((hout i).ge ⟨mem_image_of_mem _ t.2, hb⟩).1
        refine ⟨i, ⟨s, hs⟩, ?_⟩
        rw [hL i s hs, hfix γ L hL i s hs (hse ▸ hb), hse]
  have hiso : (toSurface L₁).IsIsotopic (ofSurface hx L').toSurface :=
    Canon.ProperLink.isIsotopic_of_image_eq
      (by
        show (_ ∪ ⋃ i, (toSurface L₁).toProperLink.arc i '' Icc 0 1) =
          _ ∪ ⋃ i, (ofSurface hx L').toSurface.toProperLink.arc i '' Icc 0 1
        simp only [image_toSurface_arc, himage]
        simp)
      (fun i => ((toSurface L₁).arc_zero i).trans ((ofSurface hx L').toSurface.arc_zero i).symm)
      fun i => ((toSurface L₁).arc_one i).trans ((ofSurface hx L').toSurface.arc_one i).symm
  obtain ⟨hdW, haW, hsW⟩ := G.aDegree_restrictOpens W (hκ.exists_isAtlas_of_subset hUW)
    (hκ.carrier_subset_tube.trans hUW)
  exact ⟨G', L₁, fun h => hadm' (haW h), fun h => hs' (hsW h), hdeg.trans hdW, hL₁,
    equivalent_of_isIsotopic hx hxi hiso⟩

/-- **Insertions of realised braids are simple moves** of A-degree at least the number of nodes and
one more, given maps of the models of the two parts of the library. -/
theorem relatesInsertions_of_isSimpleAMove (hxi : Injective x) (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (fm : ForthModel) (F : Canon.SlabMap o.toOther x h) {N : ℕ}
    {R : CylinderLink I x → CylinderLink I x → Prop}
    (hR : ∀ l γ γ', N + 1 ≤ l → γ.IsSimpleAMove o l γ' → R γ γ')
    {b : Canon.BraidWord (N + 2)} (hb : Canon.SlabTangle.IsRealised N b) :
    F.RelatesInsertions (fun L L' => R (ofSurface hx L) (ofSurface hx L')) b := by
  intro obst hobst
  obtain ⟨X, G, f, U, κ, ν, hX, -, hadm, hs, hdeg, hκ, hU, ⟨K, hK, hKU, hfK⟩, hex, hfX⟩ :=
    hb.exists_surgery_insertion m hm haxis fm hobst
  have hcard : obst.card < N + 2 := by
    simpa using (Finset.card_lt_iff_ne_univ obst).2 hobst
  refine ⟨X, hX, fun e γ γ' L L' hL hL' hins => ?_⟩
  obtain ⟨G', L₁, hadm', hs', hdeg', hL₁, he⟩ := exists_isSurgery_of_isInserted hx hxi hL hL' hobst
    hins hκ hU hK hKU hfK hex fun p _ => hfX p
  exact hR _ _ _ (by omega) ⟨G', L₁, hadm' hadm, hs' hs, hdeg', hL₁, he⟩

end CylinderLink

end Clasper
