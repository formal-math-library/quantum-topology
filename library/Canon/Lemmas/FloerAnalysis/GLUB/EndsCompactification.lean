/-
Compactifying a one-manifold whose ends are finitely many half lines.
-/
import Canon.TopManifold.Basic
import Canon.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Lindelof

/-!
# Ends of one-manifolds

Let `M` be a one-manifold without boundary and `e i : (0, ∞) → M`, for finitely many `i`, be
continuous injective half lines with disjoint images which leave every compact set and whose
complement, once truncated, is compact.  Then `M` is the interior of a compact one-manifold with
boundary, the boundary points being the indices `i`.

## Main results

* `FloerAnalysis.GLUB.isOpen_image_of_injOn_line`: an injective continuous map between one-manifolds is
  open.
* `FloerAnalysis.GLUB.continuousOn_invFunOn_line`: hence its inverse is continuous.
* `FloerAnalysis.GLUB.IsEndSystem.exists_compactification`: the compact one-manifold with the given
  ends.
* `FloerAnalysis.GLUB.isCompact_compl_iUnion_of_seq`: the compactness hypothesis from a statement
  about sequences.
* `FloerAnalysis.GLUB.exists_isEndSystem_of_lengths`: the half lines given by neck lengths.
* `FloerAnalysis.GLUB.exists_compactification_of_lengths`: the compactification when the ends are
  given by neck lengths on open sets and compactness is known for sequences.
-/

open Set Filter Topology

namespace FloerAnalysis.GLUB

universe u v

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

/-- An injective continuous function on an open subset of the real line has open image. -/
theorem isOpen_image_of_injOn_real {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t ht
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ U := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have hle : t - ε / 2 ≤ t + ε / 2 := by linarith
  have htm : t ∈ Icc (t - ε / 2) (t + ε / 2) := ⟨by linarith, by linarith⟩
  have himg : f '' Ioo (t - ε / 2) (t + ε / 2) ⊆ f '' U :=
    image_mono (Ioo_subset_Icc_self.trans hsub)
  rcases (hf.mono hsub).strictMonoOn_of_injOn_Icc' hle (hi.mono hsub) with hm | hm
  · exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨hm (left_mem_Icc.2 hle) htm (by linarith),
      hm htm (right_mem_Icc.2 hle) (by linarith)⟩)
      ((intermediate_value_Ioo hle (hf.mono hsub)).trans himg)
  · exact mem_of_superset (isOpen_Ioo.mem_nhds ⟨hm htm (right_mem_Icc.2 hle) (by linarith),
      hm (left_mem_Icc.2 hle) htm (by linarith)⟩)
      ((intermediate_value_Ioo' hle (hf.mono hsub)).trans himg)

/-- An injective continuous map from an open subset of a one-manifold to a one-manifold has open
image. -/
theorem isOpen_image_of_injOn_line (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    (hN : ∀ p : N, ∃ Φ : OpenPartialHomeomorph N ℝ, p ∈ Φ.source) {U : Set M} (hU : IsOpen U)
    {g : M → N} (hg : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hΦ⟩ := hM p
  obtain ⟨Ψ, hΨ⟩ := hN (g p)
  have hV : IsOpen (U ∩ g ⁻¹' Ψ.source) := hg.isOpen_inter_preimage hU Ψ.open_source
  set W : Set ℝ := Φ.target ∩ Φ.symm ⁻¹' (U ∩ g ⁻¹' Ψ.source)
  have hW : IsOpen W := Φ.isOpen_inter_preimage_symm hV
  have hgs : ContinuousOn (fun r => g (Φ.symm r)) W :=
    hg.comp (Φ.continuousOn_symm.mono inter_subset_left) fun r hr => hr.2.1
  have hcont : ContinuousOn (fun r => Ψ (g (Φ.symm r))) W :=
    Ψ.continuousOn.comp hgs fun r hr => hr.2.2
  have hinj : InjOn (fun r => Ψ (g (Φ.symm r))) W := fun r hr r' hr' h =>
    Φ.symm.injOn hr.1 hr'.1 (hi hr.2.1 hr'.2.1 (Ψ.injOn hr.2.2 hr'.2.2 h))
  have ho : IsOpen ((fun r => Ψ (g (Φ.symm r))) '' W) :=
    isOpen_image_of_injOn_real hW hcont hinj
  have hsub : (fun r => Ψ (g (Φ.symm r))) '' W ⊆ Ψ.target := by
    rintro _ ⟨r, hr, rfl⟩
    exact Ψ.map_source hr.2.2
  refine mem_of_superset ((Ψ.isOpen_image_symm_of_subset_target ho hsub).mem_nhds
    ⟨Ψ (g p), ⟨Φ p, ⟨Φ.map_source hΦ, ?_⟩, ?_⟩, Ψ.left_inv hΨ⟩) ?_
  · simpa [mem_preimage, Φ.left_inv hΦ] using And.intro hp hΨ
  · simp only [Φ.left_inv hΦ]
  · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨Φ.symm r, hr.2.1, (Ψ.left_inv hr.2.2).symm⟩

/-- The inverse of an injective continuous map between one-manifolds is continuous. -/
theorem continuousOn_invFunOn_line [Nonempty M]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
    (hN : ∀ p : N, ∃ Φ : OpenPartialHomeomorph N ℝ, p ∈ Φ.source) {U : Set M} (hU : IsOpen U)
    {g : M → N} (hg : ContinuousOn g U) (hi : InjOn g U) :
    ContinuousOn (Function.invFunOn g U) (g '' U) := by
  rw [continuousOn_open_iff (isOpen_image_of_injOn_line hM hN hU hg hi)]
  intro V hV
  have h : g '' U ∩ Function.invFunOn g U ⁻¹' V = g '' (U ∩ V) := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      rw [mem_preimage, hi.leftInvOn_invFunOn hp] at hq
      exact ⟨p, ⟨hp, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpV⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rwa [mem_preimage, hi.leftInvOn_invFunOn hp]⟩
  rw [h]
  exact isOpen_image_of_injOn_line hM hN (hU.inter hV) (hg.mono inter_subset_left)
    (hi.mono inter_subset_left)

variable {ι : Type v}

/-- Half lines in `M` that are the ends of `M`: continuous, injective with disjoint images,
leaving every compact set, the complement of some truncation being compact. -/
structure IsEndSystem (e : ι → ℝ → M) : Prop where
  /-- Each half line is continuous. -/
  continuousOn : ∀ i, ContinuousOn (e i) (Ioi 0)
  /-- The half lines are injective and pairwise disjoint. -/
  inj : ∀ i j, ∀ s t : ℝ, 0 < s → 0 < t → e i s = e j t → i = j ∧ s = t
  /-- Each half line leaves every compact set. -/
  tendsto : ∀ i, Tendsto (e i) atTop (cocompact M)
  /-- Off a truncation of the half lines the space is compact. -/
  isCompact : ∃ T : ℝ, 0 < T ∧ IsCompact (⋃ i, e i '' Ioi T)ᶜ

/-- A system of ends indexed by an equivalent type. -/
theorem IsEndSystem.comp_equiv {κ : Type*} {e : ι → ℝ → M} (h : IsEndSystem e) (E : κ ≃ ι) :
    IsEndSystem fun k => e (E k) where
  continuousOn k := h.continuousOn _
  inj k k' s t hs ht hst := (h.inj _ _ s t hs ht hst).imp_left fun hk => E.injective hk
  tendsto k := h.tendsto _
  isCompact := by
    obtain ⟨T, hT, hc⟩ := h.isCompact
    exact ⟨T, hT, by rwa [E.surjective.iUnion_comp fun i => e i '' Ioi T]⟩

/-- The space `M` with one point added at each end. -/
def EndsExtension (_e : ι → ℝ → M) : Type (max u v) := M ⊕ ι

namespace EndsExtension

variable {e : ι → ℝ → M}

/-- A point of `M`, in the extension. -/
def point (p : M) : EndsExtension e := Sum.inl p

/-- The point added at the end `i`. -/
def tip (i : ι) : EndsExtension e := Sum.inr i

/-- A set is open when its part in `M` is open and it contains a tail of every end whose added
point it contains. -/
instance : TopologicalSpace (EndsExtension e) where
  IsOpen s := IsOpen (point ⁻¹' s) ∧ ∀ i, tip i ∈ s → ∀ᶠ t in atTop, point (e i t) ∈ s
  isOpen_univ := ⟨by simp, fun i _ => by simp⟩
  isOpen_inter s t hs ht :=
    ⟨hs.1.inter ht.1, fun i hi => (hs.2 i hi.1).and (ht.2 i hi.2)⟩
  isOpen_sUnion S hS := ⟨by
      rw [preimage_sUnion]
      exact isOpen_biUnion fun s hs => (hS s hs).1,
    fun i ⟨s, hs, hi⟩ => ((hS s hs).2 i hi).mono fun _ ht => ⟨s, hs, ht⟩⟩

theorem isOpen_iff {s : Set (EndsExtension e)} :
    IsOpen s ↔ IsOpen (point ⁻¹' s) ∧
      ∀ i, tip i ∈ s → ∀ᶠ t in atTop, point (e i t) ∈ s :=
  Iff.rfl

omit [TopologicalSpace M] in
theorem point_injective : Function.Injective (point (e := e)) := fun _ _ h => Sum.inl_injective h

omit [TopologicalSpace M] in
theorem tip_injective : Function.Injective (tip (e := e)) := fun _ _ h => Sum.inr_injective h

omit [TopologicalSpace M] in
theorem point_ne_tip (p : M) (i : ι) : (point p : EndsExtension e) ≠ tip i := Sum.inl_ne_inr

omit [TopologicalSpace M] in
/-- Every point of the extension lies in `M` or is added. -/
theorem point_or_tip (x : EndsExtension e) : (∃ p, x = point p) ∨ ∃ i, x = tip i := by
  cases x with
  | inl p => exact .inl ⟨p, rfl⟩
  | inr i => exact .inr ⟨i, rfl⟩

/-- An open subset of `M` is open in the extension. -/
theorem isOpen_image_point {U : Set M} (hU : IsOpen U) :
    IsOpen (point '' U : Set (EndsExtension e)) :=
  isOpen_iff.2 ⟨by rwa [preimage_image_eq _ point_injective],
    fun i ⟨p, _, hp⟩ => absurd hp (point_ne_tip p i)⟩

/-- `M` is an open subspace of the extension. -/
theorem isOpenEmbedding_point : IsOpenEmbedding (point (e := e)) :=
  .of_continuous_injective_isOpenMap ⟨fun _ hs => hs.1⟩ point_injective
    fun _ hU => isOpen_image_point hU

/-- The half lines converge to the added points. -/
theorem tendsto_tip (i : ι) : Tendsto (fun t => point (e := e) (e i t)) atTop (𝓝 (tip i)) :=
  tendsto_nhds.2 fun _ hs hi => hs.2 i hi

/-- The added point `i` with the part of its end beyond `T`. -/
def nbhd (e : ι → ℝ → M) (i : ι) (T : ℝ) : Set (EndsExtension e) :=
  insert (tip i) (point '' (e i '' Ioi T))

end EndsExtension

open EndsExtension

namespace IsEndSystem

variable {e : ι → ℝ → M} (h : IsEndSystem e)
  (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source)
include h

theorem injOn (i : ι) : InjOn (e i) (Ioi 0) := fun s hs t ht hst => (h.inj i i s t hs ht hst).2

include hM

/-- The half lines are open maps. -/
theorem isOpen_image (i : ι) {V : Set ℝ} (hV : IsOpen V) (hV0 : V ⊆ Ioi 0) :
    IsOpen (e i '' V) :=
  isOpen_image_of_injOn_line (fun t => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩) hM hV
    ((h.continuousOn i).mono hV0) ((h.injOn i).mono hV0)

theorem isOpen_nbhd (i : ι) {T : ℝ} (hT : 0 ≤ T) : IsOpen (nbhd e i T) := by
  refine EndsExtension.isOpen_iff.2 ⟨?_, ?_⟩
  · have : point ⁻¹' nbhd e i T = e i '' Ioi T := by
      ext p
      simp [nbhd, point_ne_tip, point_injective.eq_iff]
    rw [this]
    exact h.isOpen_image hM i isOpen_Ioi (Ioi_subset_Ioi hT)
  · intro j hj
    obtain rfl : j = i := by
      rcases hj with hj | ⟨_, -, hj⟩
      · exact tip_injective hj
      · exact absurd hj (point_ne_tip _ _)
    filter_upwards [eventually_gt_atTop T] with t ht
    exact .inr ⟨_, ⟨t, ht, rfl⟩, rfl⟩

omit hM in
theorem compactSpace [Finite ι] : CompactSpace (EndsExtension e) := by
  refine ⟨isCompact_of_finite_subcover fun U hU hcov => ?_⟩
  choose n hn using fun i : ι => mem_iUnion.1 (hcov (mem_univ (tip i)))
  obtain ⟨T₀, hT₀, hK⟩ := h.isCompact
  have hev : ∀ i, ∀ᶠ t in atTop, point (e i t) ∈ U (n i) := fun i => (hU (n i)).2 i (hn i)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_all.2 hev).and (eventually_ge_atTop T₀))
  have hTT : T₀ ≤ T := (hT T le_rfl).2
  -- the complement of the longer tails is compact
  have hpieces : IsCompact ((⋃ i, e i '' Ioi T₀)ᶜ ∪ ⋃ i, e i '' Icc T₀ T) :=
    hK.union (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      ((h.continuousOn i).mono fun t ht => hT₀.trans_le ht.1))
  classical
  obtain ⟨s, hs⟩ := (hpieces.image isOpenEmbedding_point.continuous).elim_finite_subcover U hU
    ((subset_univ _).trans hcov)
  have := Fintype.ofFinite ι
  refine ⟨s ∪ Finset.univ.image n, fun x _ => ?_⟩
  have hleft : x ∈ ⋃ i ∈ s, U i → x ∈ ⋃ i ∈ s ∪ Finset.univ.image n, U i := by
    simp only [mem_iUnion, Finset.mem_union]
    exact fun ⟨i, hi, hx⟩ => ⟨i, .inl hi, hx⟩
  rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩
  · by_cases hp : p ∈ ⋃ i, e i '' Ioi T₀
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      by_cases htT : t ≤ T
      · exact hleft (hs (mem_image_of_mem _
          (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨(mem_Ioi.1 ht).le, htT⟩⟩))))
      · refine mem_iUnion₂.2 ⟨n i, Finset.mem_union_right _ ?_, (hT t (not_le.1 htT).le).1 i⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact hleft (hs (mem_image_of_mem _ (.inl hp)))
  · exact mem_iUnion₂.2 ⟨n i, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hn i⟩

theorem t2Space [T2Space M] : T2Space (EndsExtension e) := by
  have := isOpenEmbedding_point (e := e)
  -- a point of `M` and an added point
  have hpt : ∀ (p : M) (i : ι), ∃ U V : Set (EndsExtension e),
      IsOpen U ∧ IsOpen V ∧ point p ∈ U ∧ tip i ∈ V ∧ Disjoint U V := by
    intro p i
    obtain ⟨Φ, hΦ⟩ := hM p
    obtain ⟨K, hK, hKn, hKs⟩ := exists_compact_subset Φ.open_target (Φ.map_source hΦ)
    have hKc : IsCompact (Φ.symm '' K) :=
      hK.image_of_continuousOn (Φ.continuousOn_symm.mono hKs)
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((h.tendsto i).eventually (hKc.compl_mem_cocompact))
    refine ⟨_, _, isOpen_image_point (Φ.isOpen_image_symm_of_subset_target isOpen_interior
        (interior_subset.trans hKs)), h.isOpen_nbhd hM i (le_max_left (0 : ℝ) T),
      mem_image_of_mem _ ⟨Φ p, hKn, Φ.left_inv hΦ⟩, mem_insert _ _, ?_⟩
    rw [disjoint_left]
    rintro _ ⟨q, ⟨r, hr, rfl⟩, rfl⟩ (hx | ⟨_, ⟨t, ht, rfl⟩, hx⟩)
    · exact point_ne_tip _ _ hx
    · exact hT t ((le_max_right _ _).trans (mem_Ioi.1 ht).le)
        ⟨r, interior_subset hr, (point_injective hx).symm⟩
  refine ⟨fun x y hxy => ?_⟩
  rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases point_or_tip y with ⟨q, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation fun hpq => hxy (congrArg point hpq)
    exact ⟨_, _, isOpen_image_point hU, isOpen_image_point hV, mem_image_of_mem _ hp,
      mem_image_of_mem _ hq, (disjoint_image_iff point_injective).2 hd⟩
  · exact hpt p j
  · obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := hpt q i
    exact ⟨V, U, hV, hU, hq, hp, hd.symm⟩
  · refine ⟨_, _, h.isOpen_nbhd hM i le_rfl, h.isOpen_nbhd hM j le_rfl, mem_insert _ _,
      mem_insert _ _, ?_⟩
    rw [disjoint_left]
    rintro _ (rfl | ⟨_, ⟨s, hs, rfl⟩, rfl⟩) (hx | ⟨_, ⟨t, ht, rfl⟩, hx⟩)
    · exact hxy hx
    · exact point_ne_tip _ _ hx
    · exact point_ne_tip _ _ hx
    · obtain rfl := (h.inj j i t s ht hs (point_injective hx)).1
      exact hxy rfl

/-- The chart of the extension at an added point. -/
theorem exists_halfLine_chart (i : ι) :
    ∃ Φ : OpenPartialHomeomorph (EndsExtension e) (EuclideanHalfSpace 1),
      tip i ∈ Φ.source ∧ (Φ (tip i)).1 0 = 0 := by
  classical
  let f : EuclideanHalfSpace 1 → EndsExtension e := fun r =>
    if Manifold.halfLineCoord r = 0 then tip i else point (e i (Manifold.halfLineCoord r)⁻¹)
  have hpos : ∀ r, Manifold.halfLineCoord r ≠ 0 → 0 < (Manifold.halfLineCoord r)⁻¹ := fun r hr =>
    inv_pos.2 (lt_of_le_of_ne (Manifold.halfLineCoord_nonneg r) (Ne.symm hr))
  have hcoord := Manifold.continuous_halfLineCoord
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    by_cases hr : Manifold.halfLineCoord r = 0
    · refine tendsto_nhds.2 fun s hs hfs => ?_
      simp only [f, hr, if_true] at hfs
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hs.2 i hfs)
      have hlt : ∀ᶠ r' in 𝓝 r, Manifold.halfLineCoord r' < (max T 1)⁻¹ :=
        hcoord.continuousAt.eventually (Iio_mem_nhds (by rw [hr]; positivity))
      filter_upwards [hlt] with r' hr'
      show f r' ∈ s
      by_cases h0 : Manifold.halfLineCoord r' = 0
      · simpa [f, h0] using hfs
      · simp only [f, h0, if_false]
        exact hT _ ((le_max_left T 1).trans
          ((le_inv_comm₀ (lt_of_lt_of_le one_pos (le_max_right T 1))
            (inv_pos.1 (hpos r' h0))).2 hr'.le))
    · have hev : f =ᶠ[𝓝 r] fun r' => point (e i (Manifold.halfLineCoord r')⁻¹) := by
        filter_upwards [hcoord.continuousAt.eventually_ne hr] with r' hr'
        simp [f, hr']
      refine ContinuousAt.congr ?_ hev.symm
      refine isOpenEmbedding_point.continuous.continuousAt.comp ?_
      exact ContinuousAt.comp (f := fun r' => (Manifold.halfLineCoord r')⁻¹)
        ((h.continuousOn i).continuousAt (Ioi_mem_nhds (hpos r hr)))
        (hcoord.continuousAt.fun_inv₀ hr)
  have hfi : Function.Injective f := by
    intro r r' hrr'
    refine Manifold.halfLine_ext ?_
    by_cases h0 : Manifold.halfLineCoord r = 0 <;> by_cases h0' : Manifold.halfLineCoord r' = 0
    · rw [h0, h0']
    · simp [f, h0, h0', (point_ne_tip _ _).symm] at hrr'
    · simp [f, h0, h0', point_ne_tip] at hrr'
    · simp only [f, h0, h0', if_false] at hrr'
      exact inv_injective (h.injOn i (hpos r h0) (hpos r' h0') (point_injective hrr'))
  have hfo : IsOpenMap f := by
    intro V hV
    refine EndsExtension.isOpen_iff.2 ⟨?_, ?_⟩
    · have heq : point ⁻¹' (f '' V) =
          e i '' ((fun t => Manifold.halfLineMk t⁻¹) ⁻¹' V ∩ Ioi 0) := by
        ext p
        constructor
        · rintro ⟨r, hr, hrp⟩
          by_cases h0 : Manifold.halfLineCoord r = 0
          · simp [f, h0, (point_ne_tip _ _).symm] at hrp
          · simp only [f, h0, if_false] at hrp
            exact ⟨_, ⟨by simpa using hr, hpos r h0⟩, point_injective hrp⟩
        · rintro ⟨t, ⟨htV, ht⟩, rfl⟩
          refine ⟨_, htV, ?_⟩
          have hc : Manifold.halfLineCoord (Manifold.halfLineMk t⁻¹) = t⁻¹ :=
            Manifold.halfLineCoord_mk_of_nonneg (inv_nonneg.2 (mem_Ioi.1 ht).le)
          simp [f, hc, (mem_Ioi.1 ht).ne']
      rw [heq]
      refine h.isOpen_image hM i ?_ inter_subset_right
      rw [inter_comm]
      exact ContinuousOn.isOpen_inter_preimage (Manifold.continuous_halfLineMk.comp_continuousOn
        (continuousOn_inv₀.mono fun t ht => (mem_Ioi.1 ht).ne')) isOpen_Ioi hV
    · rintro j ⟨r, hrV, hr⟩
      by_cases h0 : Manifold.halfLineCoord r = 0
      · simp only [f, h0, if_true] at hr
        obtain rfl := tip_injective hr
        obtain rfl : r = Manifold.halfLineMk 0 :=
          Manifold.halfLine_ext (by rw [h0, Manifold.halfLineCoord_mk_of_nonneg le_rfl])
        filter_upwards [(Manifold.continuous_halfLineMk.continuousAt.tendsto.comp
            tendsto_inv_atTop_zero).eventually (hV.mem_nhds hrV),
          eventually_gt_atTop 0] with t htV ht
        refine ⟨_, htV, ?_⟩
        have hc : Manifold.halfLineCoord (Manifold.halfLineMk t⁻¹) = t⁻¹ :=
          Manifold.halfLineCoord_mk_of_nonneg (inv_nonneg.2 ht.le)
        simp [f, hc, ht.ne']
      · simp [f, h0, point_ne_tip] at hr
  have hemb := IsOpenEmbedding.of_continuous_injective_isOpenMap hfc hfi hfo
  have hc0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have : Nonempty (EuclideanHalfSpace 1) := ⟨Manifold.halfLineMk 0⟩
  have htip : f (Manifold.halfLineMk 0) = tip i := by simp [f, hc0]
  refine ⟨(hemb.toOpenPartialHomeomorph f).symm, ⟨Manifold.halfLineMk 0, by simpa using htip⟩,
    ?_⟩
  rw [← htip]
  rw [hemb.toOpenPartialHomeomorph_left_inv]
  exact hc0

/-- The added points are boundary points of the extension, the others are not. -/
theorem range_tip_eq_boundary : range (tip (e := e)) = TopManifold.boundary 1 (EndsExtension e) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact h.exists_halfLine_chart hM i
  · intro hx
    rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨Φ, hΦ⟩ := hM p
      have : Nonempty M := ⟨p⟩
      refine absurd hx (TopManifold.notMem_boundary_of_mem_source
        (((isOpenEmbedding_point (e := e)).toOpenPartialHomeomorph point).symm.trans
          (Φ.transHomeomorph ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
            (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm))) ?_)
      refine ⟨⟨p, by simp⟩, ?_⟩
      simpa [isOpenEmbedding_point.toOpenPartialHomeomorph_left_inv] using hΦ
    · exact mem_range_self i

theorem secondCountableTopology [Finite ι] [SecondCountableTopology M] :
    SecondCountableTopology (EndsExtension e) := by
  set b := TopologicalSpace.countableBasis M
  let S : Set (Set (EndsExtension e)) :=
    (fun U => point '' U) '' b ∪ range (fun p : ι × ℕ => nbhd e p.1 p.2)
  have hS : S.Countable :=
    ((TopologicalSpace.countable_countableBasis M).image _).union (countable_range _)
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s := S) ?_
    ?_).secondCountableTopology hS
  · rintro _ (⟨U, hU, rfl⟩ | ⟨⟨i, n⟩, rfl⟩)
    · exact isOpen_image_point (TopologicalSpace.isOpen_of_mem_countableBasis hU)
    · exact h.isOpen_nbhd hM i (Nat.cast_nonneg n)
  · intro x s hx hs
    rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨U, hU, hpU, hUs⟩ :=
        (TopologicalSpace.isBasis_countableBasis M).exists_subset_of_mem_open
          (show p ∈ point ⁻¹' s from hx) hs.1
      exact ⟨_, .inl ⟨U, hU, rfl⟩, mem_image_of_mem _ hpU, image_subset_iff.2 hUs⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.1 (hs.2 i hx)
      obtain ⟨n, hn⟩ := exists_nat_ge T
      refine ⟨_, .inr ⟨(i, n), rfl⟩, mem_insert _ _, insert_subset hx ?_⟩
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact hT t (hn.trans (mem_Ioi.1 ht).le)

theorem isTopologicalManifold [Finite ι] [T2Space M] [SecondCountableTopology M] :
    TopManifold.IsTopologicalManifold 1 (EndsExtension e) := by
  refine ⟨h.secondCountableTopology hM, h.t2Space hM, fun x => ?_⟩
  rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨Φ, hΦ⟩ := hM p
    have : Nonempty M := ⟨p⟩
    refine .inl ⟨((isOpenEmbedding_point (e := e)).toOpenPartialHomeomorph point).symm.trans
      (Φ.transHomeomorph ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.symm)), ⟨p, by simp⟩, ?_⟩
    simpa [isOpenEmbedding_point.toOpenPartialHomeomorph_left_inv] using hΦ
  · exact .inr ⟨inferInstance, h.exists_halfLine_chart hM i⟩

/-- **The compactification by ends.**  A one-manifold without boundary with a finite system of
ends is the interior of a compact one-manifold whose boundary points are in bijection with the
ends, each half line converging to its boundary point. -/
theorem exists_compactification [Finite ι] [T2Space M] [SecondCountableTopology M] :
    ∃ (P : Type (max u v)) (_ : TopologicalSpace P) (j : M → P) (b : ι → P),
      CompactSpace P ∧ TopManifold.IsTopologicalManifold 1 P ∧ IsOpenEmbedding j ∧
        range j = (TopManifold.boundary 1 P)ᶜ ∧ Function.Injective b ∧
          range b = TopManifold.boundary 1 P ∧
            ∀ i, Tendsto (fun t => j (e i t)) atTop (𝓝 (b i)) := by
  refine ⟨EndsExtension e, inferInstance, point, tip, h.compactSpace,
    h.isTopologicalManifold hM, isOpenEmbedding_point, ?_, tip_injective,
    h.range_tip_eq_boundary hM, tendsto_tip⟩
  rw [← h.range_tip_eq_boundary hM]
  ext x
  rcases point_or_tip x with ⟨p, rfl⟩ | ⟨i, rfl⟩
  · simp [(point_ne_tip _ _).symm]
  · simp [point_ne_tip]

end IsEndSystem

/-- In a second countable space a closed set is compact when each of its sequences has a
subsequence converging in the space. -/
theorem isCompact_of_forall_seq [SecondCountableTopology M] {s : Set M} (hs : IsClosed s)
    (hseq : ∀ x : ℕ → M, (∀ n, x n ∈ s) →
      ∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) : IsCompact s := by
  refine isCompact_of_finite_subcover fun {κ} U hU hcov => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨∅, empty_subset _⟩
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hcov hp₀)
  obtain ⟨A, hA, hAeq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  obtain ⟨a, ha⟩ := (hA.insert i₀).exists_eq_range (insert_nonempty _ _)
  have hcov' : s ⊆ ⋃ n, U (a n) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hAeq ▸ hcov hx : x ∈ ⋃ i ∈ A, U i)
    obtain ⟨n, hn⟩ : i ∈ range a := ha ▸ mem_insert_of_mem _ hi
    exact mem_iUnion.2 ⟨n, by rwa [hn]⟩
  classical
  by_contra hno
  push Not at hno
  have hx : ∀ n : ℕ, ∃ x ∈ s, ∀ m < n, x ∉ U (a m) := fun n => by
    obtain ⟨x, hxs, hx⟩ := not_subset.1 (hno ((Finset.range n).image a))
    exact ⟨x, hxs, fun m hm hxm => hx (mem_iUnion₂.2
      ⟨a m, Finset.mem_image_of_mem _ (Finset.mem_range.2 hm), hxm⟩)⟩
  choose x hxs hxU using hx
  obtain ⟨p, k, hk, hp⟩ := hseq x hxs
  have hps : p ∈ s := hs.mem_of_tendsto hp (.of_forall fun n => hxs _)
  obtain ⟨m, hm⟩ := mem_iUnion.1 (hcov' hps)
  obtain ⟨n, hn, hn'⟩ := ((hp.eventually ((hU (a m)).mem_nhds hm)).and
    (eventually_gt_atTop m)).exists
  exact hxU (k n) m (hn'.trans_le hk.le_apply) hn

/-- The compactness hypothesis on a system of half lines, from a statement about sequences: a
sequence with no convergent subsequence runs off along one of the half lines. -/
theorem isCompact_compl_iUnion_of_seq [SecondCountableTopology M] {e : ι → ℝ → M} {T : ℝ}
    (hopen : ∀ i, IsOpen (e i '' Ioi T))
    (hseq : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ᶠ n in atTop, x n ∈ e i '' Ioi T) :
    IsCompact (⋃ i, e i '' Ioi T)ᶜ := by
  refine isCompact_of_forall_seq (isOpen_iUnion hopen).isClosed_compl fun x hx => ?_
  refine (hseq x).resolve_right ?_
  rintro ⟨i, hi⟩
  obtain ⟨n, hn⟩ := hi.exists
  exact hx n (mem_iUnion.2 ⟨i, hn⟩)

/-- **The half lines of neck lengths.**  In a one-manifold `M` without boundary let `U i`, for
finitely many `i`, be disjoint open sets with continuous injective lengths `L i` onto `(T₀, ∞)`,
such that no sequence of growing length converges in `M` and every sequence has either a
convergent subsequence or a subsequence in some `U i` of growing length.  Then the inverses of
the lengths, shifted to start at zero, are a system of ends. -/
theorem exists_isEndSystem_of_lengths [Finite ι] [SecondCountableTopology M]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) {U : ι → Set M}
    {L : ι → M → ℝ} {T₀ : ℝ} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : ∀ i, ContinuousOn (L i) (U i)) (hi : ∀ i, InjOn (L i) (U i))
    (himg : ∀ i, L i '' U i = Ioi T₀)
    (hleave : ∀ i (x : ℕ → M) (p : M), (∀ n, x n ∈ U i) →
      Tendsto (fun n => L i (x n)) atTop atTop → ¬ Tendsto x atTop (𝓝 p))
    (hseq : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, x (k n) ∈ U i) ∧
        Tendsto (fun n => L i (x (k n))) atTop atTop) :
    ∃ e : ι → ℝ → M, IsEndSystem e ∧ (∀ i, ∀ t > 0, e i t ∈ U i ∧ L i (e i t) = T₀ + t) ∧
      ∀ i, ∀ p ∈ U i, e i (L i p - T₀) = p := by
  have hne : ∀ i, Nonempty M := fun i =>
    ⟨(Set.image_nonempty.1 (himg i ▸ nonempty_Ioi)).some⟩
  -- the half lines
  let e : ι → ℝ → M := fun i t => @Function.invFunOn _ _ (hne i) (L i) (U i) (T₀ + t)
  have hmem : ∀ i, ∀ t > 0, T₀ + t ∈ L i '' U i := fun i t ht => by
    rw [himg i]
    exact mem_Ioi.2 (by linarith)
  have heU : ∀ i, ∀ t > 0, e i t ∈ U i := fun i t ht =>
    @Function.invFunOn_mem _ _ _ _ _ (hne i) (hmem i t ht)
  have heL : ∀ i, ∀ t > 0, L i (e i t) = T₀ + t := fun i t ht =>
    @Function.invFunOn_eq _ _ _ _ _ (hne i) (hmem i t ht)
  have hLlt : ∀ i, ∀ p ∈ U i, 0 < L i p - T₀ := fun i p hp => by
    have : L i p ∈ Ioi T₀ := himg i ▸ mem_image_of_mem _ hp
    linarith [mem_Ioi.1 this]
  have heinv : ∀ i, ∀ p ∈ U i, e i (L i p - T₀) = p := fun i p hp =>
    hi i (heU i _ (hLlt i p hp)) hp (by rw [heL i _ (hLlt i p hp)]; ring)
  have hecont : ∀ i, ContinuousOn (e i) (Ioi 0) := fun i => by
    have := hne i
    exact (continuousOn_invFunOn_line hM (fun t => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩)
      (hU i) (hc i) (hi i)).comp (continuousOn_const.add continuousOn_id) fun t ht => hmem i t ht
  have hR : ∀ t : ℝ, ∃ Φ : OpenPartialHomeomorph ℝ ℝ, t ∈ Φ.source := fun t =>
    ⟨OpenPartialHomeomorph.refl ℝ, mem_univ t⟩
  have hsys : IsEndSystem e := by
    refine ⟨hecont, ?_, fun i => ?_, 1, one_pos, ?_⟩
    · intro i j s t hs ht hst
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hd hij) (hst ▸ heU i s hs) (heU j t ht)
      refine ⟨rfl, ?_⟩
      have := congrArg (L i) hst
      rw [heL i s hs, heL i t ht] at this
      linarith
    · refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
      by_contra hev
      rw [not_eventually] at hev
      obtain ⟨s, hs, hsK⟩ := exists_seq_forall_of_frequently
        (hev.and_eventually (eventually_gt_atTop 0))
      obtain ⟨p, -, k, hk, hp⟩ := hK.tendsto_subseq fun n => not_not.1 (hsK n).1
      refine hleave i _ p (fun n => heU i _ (hsK (k n)).2) ?_ hp
      exact Tendsto.congr (fun n => (heL i _ (hsK (k n)).2).symm)
        (tendsto_atTop_add_const_left _ _ (hs.comp hk.tendsto_atTop))
    · refine isCompact_compl_iUnion_of_seq (fun i => isOpen_image_of_injOn_line hR hM isOpen_Ioi
        ((hecont i).mono (Ioi_subset_Ioi zero_le_one)) ?_) fun x => ?_
      · intro s hs t ht hst
        have := congrArg (L i) hst
        rw [heL i s (one_pos.trans hs), heL i t (one_pos.trans ht)] at this
        linarith
      · refine (hseq x).imp_right ?_
        rintro ⟨i, k, hk, hkU, hkL⟩
        refine ⟨i, Frequently.mono ?_ fun n hn => hn⟩
        refine hk.tendsto_atTop.frequently (Eventually.frequently ?_)
        filter_upwards [hkL.eventually_gt_atTop (T₀ + 1)] with n hn
        exact ⟨L i (x (k n)) - T₀, mem_Ioi.2 (by linarith), heinv i _ (hkU n)⟩
  exact ⟨e, hsys, fun i t ht => ⟨heU i t ht, heL i t ht⟩, heinv⟩

/-- **The compactification from neck lengths.**  In a one-manifold `M` without boundary let `U i`,
for finitely many `i`, be disjoint open sets with continuous injective lengths `L i` onto
`(T₀, ∞)`, such that no sequence of growing length converges in `M` and every sequence has either
a convergent subsequence or a subsequence in some `U i` of growing length.  Then `M` is the
interior of a compact one-manifold, its boundary points in bijection with the indices, and a
sequence of growing length in `U i` converges to the boundary point `i`. -/
theorem exists_compactification_of_lengths [Finite ι] [T2Space M] [SecondCountableTopology M]
    (hM : ∀ p : M, ∃ Φ : OpenPartialHomeomorph M ℝ, p ∈ Φ.source) {U : ι → Set M}
    {L : ι → M → ℝ} {T₀ : ℝ} (hU : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (hc : ∀ i, ContinuousOn (L i) (U i)) (hi : ∀ i, InjOn (L i) (U i))
    (himg : ∀ i, L i '' U i = Ioi T₀)
    (hleave : ∀ i (x : ℕ → M) (p : M), (∀ n, x n ∈ U i) →
      Tendsto (fun n => L i (x n)) atTop atTop → ¬ Tendsto x atTop (𝓝 p))
    (hseq : ∀ x : ℕ → M, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (x ∘ k) atTop (𝓝 p)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ n, x (k n) ∈ U i) ∧
        Tendsto (fun n => L i (x (k n))) atTop atTop) :
    ∃ (P : Type (max u v)) (_ : TopologicalSpace P) (j : M → P) (b : ι → P),
      CompactSpace P ∧ TopManifold.IsTopologicalManifold 1 P ∧ IsOpenEmbedding j ∧
        range j = (TopManifold.boundary 1 P)ᶜ ∧ Function.Injective b ∧
          range b = TopManifold.boundary 1 P ∧
            ∀ i (x : ℕ → M), (∀ n, x n ∈ U i) → Tendsto (fun n => L i (x n)) atTop atTop →
              Tendsto (fun n => j (x n)) atTop (𝓝 (b i)) := by
  obtain ⟨e, he, -, heinv⟩ := exists_isEndSystem_of_lengths hM hU hd hc hi himg hleave hseq
  obtain ⟨P, _, j, b, hP, hPm, hj, hjr, hb, hbr, hlim⟩ := he.exists_compactification hM
  refine ⟨P, inferInstance, j, b, hP, hPm, hj, hjr, hb, hbr, fun i x hx hxL => ?_⟩
  refine ((hlim i).comp (show Tendsto (fun n => L i (x n) - T₀) atTop atTop from ?_)).congr
    fun n => ?_
  · simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T₀) hxL
  · simp only [Function.comp_apply, heinv i _ (hx n)]

end FloerAnalysis.GLUB
