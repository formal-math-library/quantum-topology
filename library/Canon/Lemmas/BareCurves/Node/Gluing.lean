/-
Lemmas only: the domains of the curves with a band or a hole at a node.
-/
import Canon.Lemmas.BareCurves.Nodes
import Mathlib.Analysis.Complex.Convex

/-!
# The domains of the curves near a node

The domain of a curve with a band is made of that of the nodal curve by gluing two half discs, and
the domain of a curve with a hole is the domain of the nodal curve without a disc.  So the unions of
components correspond.

## Main results

* `BareCurves.Band.isClopen_image_map`, `BareCurves.Hole.isClopen_image_map`: the parts of the
  curves near a node.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BareCurves

section Discs

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ρ r : ℝ}
  {α β : ℂ → S}

/-- The half disc is embedded. -/
theorem IsEdgeDisc.injOn (hα : IsEdgeDisc ρ α) : InjOn α (halfDisc ρ) :=
  injOn_iff_injective.2 hα.isOpenEmbedding.injective

/-- The image of a part of the half disc is open. -/
theorem IsEdgeDisc.isOpen_image (hα : IsEdgeDisc ρ α) {O : Set ℂ} (hO : IsOpen O) :
    IsOpen (α '' (halfDisc ρ ∩ O)) := by
  convert hα.isOpenEmbedding.isOpenMap _ (hO.preimage continuous_subtype_val) using 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha.1⟩, ha.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a.2, ha⟩, rfl⟩

/-- A clopen set contains a half disc or nothing of it. -/
theorem IsEdgeDisc.mem_iff (hα : IsEdgeDisc ρ α) {K : Set S} (hK : IsClopen K) {a b : ℂ}
    (ha : a ∈ halfDisc ρ) (hb : b ∈ halfDisc ρ) : α a ∈ K ↔ α b ∈ K := by
  have h1 : IsPreconnected (α '' halfDisc ρ) := by
    refine (Convex.isPreconnected ?_).image α hα.contMDiffOn.continuousOn
    have h2 : halfDisc ρ = {a : ℂ | 0 ≤ a.im} ∩ ball 0 ρ := by
      ext a
      exact and_congr_right fun _ => mem_ball_zero_iff.symm
    exact h2 ▸ (convex_halfSpace_im_ge 0).inter (convex_ball 0 ρ)
  exact ⟨fun h => h1.subset_isClopen hK ⟨_, ⟨a, ha, rfl⟩, h⟩ ⟨b, hb, rfl⟩,
    fun h => h1.subset_isClopen hK ⟨_, ⟨b, hb, rfl⟩, h⟩ ⟨a, ha, rfl⟩⟩

/-- The points of the first half disc that are left over. -/
theorem left_mem_offDiscs_iff (hα : IsEdgeDisc ρ α)
    (hd : Disjoint (α '' halfDisc ρ) (β '' halfDisc ρ)) {a : ℂ} (ha : a ∈ halfDisc ρ) :
    α a ∈ offDiscs ρ r α β ↔ r < ρ * ‖a‖ := by
  refine ⟨fun h => not_le.1 fun h' => (h a ha h').1 rfl,
    fun h b hb hbr => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · exact hbr.not_gt (hα.injOn ha hb h' ▸ h)
  · exact disjoint_left.1 hd ⟨a, ha, rfl⟩ ⟨b, hb, h'.symm⟩

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The two half discs play the same role. -/
theorem offDiscs_swap : offDiscs ρ r α β = offDiscs ρ r β α := by
  ext x
  exact forall₂_congr fun a _ => imp_congr_right fun _ => and_comm

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Larger half discs leave less. -/
theorem offDiscs_anti {s : ℝ} (h : r ≤ s) : offDiscs ρ s α β ⊆ offDiscs ρ r α β :=
  fun _ hx a ha har => hx a ha (har.trans h)

variable [T2Space S]

/-- The surface without two closed half discs is open. -/
theorem isOpen_offDiscs (hρ : 0 < ρ) (hα : IsEdgeDisc ρ α) (hβ : IsEdgeDisc ρ β) (hr : r < ρ ^ 2) :
    IsOpen (offDiscs ρ r α β) := by
  have h1 : {a : ℂ | 0 ≤ a.im ∧ ρ * ‖a‖ ≤ r} ⊆ halfDisc ρ := fun a ha => ⟨ha.1, by
    have := ha.2
    nlinarith⟩
  have h2 : IsCompact {a : ℂ | 0 ≤ a.im ∧ ρ * ‖a‖ ≤ r} := by
    refine (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset ?_ fun a ha =>
      mem_closedBall_zero_iff.2 (h1 ha).2.le
    exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (continuous_const.mul continuous_norm) continuous_const)
  have h3 := ((h2.image_of_continuousOn (hα.contMDiffOn.continuousOn.mono h1)).union
    (h2.image_of_continuousOn (hβ.contMDiffOn.continuousOn.mono h1))).isClosed.isOpen_compl
  convert h3 using 1
  ext x
  constructor
  · rintro hx (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    exacts [(hx a (h1 ha) ha.2).1 rfl, (hx a (h1 ha) ha.2).2 rfl]
  · exact fun hx a ha har => ⟨fun h => hx (.inl ⟨a, ⟨ha.1, har⟩, h.symm⟩),
      fun h => hx (.inr ⟨a, ⟨ha.1, har⟩, h.symm⟩)⟩

end Discs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J₀ : ℝ → EndoField E X}
  {t₀ : ℝ} {u : BareMap (range i)} {r : ℝ}

/-- The points of a half disc near the node are glued to the other half disc. -/
theorem exists_mul_eq {ρ : ℝ} (hr : 0 < r) {a : ℂ} (ha : a ∈ halfDisc ρ) (h : r < ρ * ‖a‖) :
    ∃ b ∈ halfDisc ρ, a * b = -r ∧ ‖a‖ * ‖b‖ = r := by
  have hρ : 0 < ρ := (norm_nonneg a).trans_lt ha.2
  have h0 : 0 < ‖a‖ := pos_of_mul_pos_right (hr.trans h) hρ.le
  have h1 : a * ((-(r / ‖a‖ ^ 2) : ℝ) * conj a) = -r := by
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, neg_mul,
      div_mul_cancel₀ _ (pow_pos h0 2).ne', Complex.ofReal_neg]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2
  refine ⟨_, ⟨?_, lt_of_mul_lt_mul_left (h2.trans_lt (h.trans_eq (mul_comm _ _))) h0.le⟩, h1, h2⟩
  rw [Complex.im_ofReal_mul, Complex.conj_im, neg_mul_neg]
  exact mul_nonneg (by positivity) ha.1

namespace Band

variable (B : Band J₀ i t₀ u)

/-- The points that are glued to the first half disc. -/
theorem exists_map_left_eq (hr : r ∈ Ioo 0 (B.radius ^ 2)) {a : ℂ} (ha : a ∈ halfDisc B.radius)
    (h : r < B.radius * ‖a‖) :
    ∃ b ∈ halfDisc B.radius, ‖a‖ * ‖b‖ = r ∧ r < B.radius * ‖b‖ ∧
      B.map r (B.left a) = B.map r (B.right b) := by
  obtain ⟨b, hb, hab, h1⟩ := exists_mul_eq hr.1 ha h
  have h2 : r < B.radius * ‖b‖ := by
    have h3 : 0 < ‖b‖ := pos_of_mul_pos_right (h1 ▸ hr.1) (norm_nonneg a)
    nlinarith [ha.2]
  refine ⟨b, hb, h1, h2, (B.map_eq_map_iff r hr _ ?_ _ ?_).2 (.inr ⟨a, ha, b, hb, hab, rfl⟩)⟩
  · exact (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).2 h
  · rw [offDiscs_swap]
    exact (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).2 h2

/-- The points that are glued to the second half disc. -/
theorem exists_map_right_eq (hr : r ∈ Ioo 0 (B.radius ^ 2)) {b : ℂ} (hb : b ∈ halfDisc B.radius)
    (h : r < B.radius * ‖b‖) :
    ∃ a ∈ halfDisc B.radius, ‖a‖ * ‖b‖ = r ∧ r < B.radius * ‖a‖ ∧
      B.map r (B.right b) = B.map r (B.left a) := by
  obtain ⟨a, ha, hab, h1⟩ := exists_mul_eq hr.1 hb h
  rw [mul_comm] at hab h1
  have h2 : r < B.radius * ‖a‖ := by
    have h3 : 0 < ‖a‖ := pos_of_mul_pos_left (h1 ▸ hr.1) (norm_nonneg b)
    nlinarith [hb.2]
  refine ⟨a, ha, h1, h2, ((B.map_eq_map_iff r hr _ ?_ _ ?_).2 (.inr ⟨a, ha, b, hb, hab, rfl⟩)).symm⟩
  · exact (left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).2 h2
  · rw [offDiscs_swap]
    exact (left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).2 h

variable {K : Set u.carrier} (hK : IsClopen K) (hK' : B.left 0 ∈ K ↔ B.right 0 ∈ K)
include hK hK'

/-- Points of the two half discs lie in the same parts. -/
theorem left_mem_iff {a b : ℂ} (ha : a ∈ halfDisc B.radius) (hb : b ∈ halfDisc B.radius) :
    B.left a ∈ K ↔ B.right b ∈ K := by
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  exact (B.isEdgeDisc_left.mem_iff hK ha h0).trans (hK'.trans (B.isEdgeDisc_right.mem_iff hK h0 hb))

/-- **The parts of a curve with a band**: an open and closed part of the curve that contains both
points of the node, or none, gives an open and closed part of the curve with the band. -/
theorem isClopen_image_map (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    IsClopen (B.map r '' (K ∩ offDiscs B.radius r B.left B.right)) := by
  have key (K : Set u.carrier) (hK : IsClopen K) (hK' : B.left 0 ∈ K ↔ B.right 0 ∈ K) :
      IsClosed (B.map r '' (K ∩ offDiscs B.radius r B.left B.right)) := by
    have hρ := B.radius_pos
    have h0 : 0 < √r := Real.sqrt_pos.2 hr.1
    have h1 : √r < B.radius := (Real.sqrt_lt' hρ).2 hr.2
    have hsq : √r * √r = r := Real.mul_self_sqrt hr.1.le
    let D : Set u.carrier := B.left '' (halfDisc B.radius ∩ ball 0 √r) ∪
      B.right '' (halfDisc B.radius ∩ ball 0 √r)
    have hD : IsOpen D :=
      (B.isEdgeDisc_left.isOpen_image isOpen_ball).union
        (B.isEdgeDisc_right.isOpen_image isOpen_ball)
    have h2 : K \ D ⊆ K ∩ offDiscs B.radius r B.left B.right := by
      refine fun x hx => ⟨hx.1, fun a ha har => ?_⟩
      have h3 : a ∈ ball 0 √r := mem_ball_zero_iff.2 (by nlinarith)
      exact ⟨fun h => hx.2 (.inl ⟨a, ⟨ha, h3⟩, h.symm⟩), fun h => hx.2 (.inr ⟨a, ⟨ha, h3⟩, h.symm⟩)⟩
    have h3 : B.map r '' (K ∩ offDiscs B.radius r B.left B.right) = B.map r '' (K \ D) := by
      refine Subset.antisymm ?_ (image_mono h2)
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxD : x ∈ D
      · obtain ⟨a, ⟨ha, ha'⟩, rfl⟩ | ⟨b, ⟨hb, hb'⟩, rfl⟩ := hxD
        · obtain ⟨b, hb, hab, -, h4⟩ := B.exists_map_left_eq hr ha
            ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).1 hx.2)
          refine ⟨B.right b, ⟨(B.left_mem_iff hK hK' ha hb).1 hx.1, ?_⟩, h4.symm⟩
          rintro (⟨a', ha', h5⟩ | ⟨b', hb', h5⟩)
          · exact disjoint_left.1 B.disjoint ⟨a', ha'.1, rfl⟩ ⟨b, hb, h5.symm⟩
          · obtain rfl := B.isEdgeDisc_right.injOn hb'.1 hb h5
            exact (mul_lt_mul'' (mem_ball_zero_iff.1 ha') (mem_ball_zero_iff.1 hb'.2)
              (norm_nonneg a) (norm_nonneg b')).ne (hab.trans hsq.symm)
        · obtain ⟨a, ha, hab, -, h4⟩ := B.exists_map_right_eq hr hb
            ((left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).1 (offDiscs_swap ▸ hx.2))
          refine ⟨B.left a, ⟨(B.left_mem_iff hK hK' ha hb).2 hx.1, ?_⟩, h4.symm⟩
          rintro (⟨a', ha', h5⟩ | ⟨b', hb', h5⟩)
          · obtain rfl := B.isEdgeDisc_left.injOn ha'.1 ha h5
            exact (mul_lt_mul'' (mem_ball_zero_iff.1 ha'.2) (mem_ball_zero_iff.1 hb')
              (norm_nonneg a') (norm_nonneg b)).ne (hab.trans hsq.symm)
          · exact disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨b', hb'.1, h5⟩
      · exact ⟨x, ⟨hx.1, hxD⟩, rfl⟩
    rw [h3]
    exact ((hK.isClosed.sdiff hD).isCompact.image_of_continuousOn
      ((B.contMDiffOn_map r hr).continuousOn.mono (h2.trans inter_subset_right))).isClosed
  refine ⟨key K hK hK', isClosed_compl_iff.1 ?_⟩
  convert key Kᶜ hK.compl (not_congr hK') using 1
  ext s
  constructor
  · intro hs
    obtain ⟨x, hx, rfl⟩ := B.surjOn_map r hr (mem_univ s)
    exact ⟨x, ⟨fun h => hs ⟨x, ⟨h, hx⟩, rfl⟩, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, h⟩
    obtain rfl | ⟨a, ha, b, hb, -, h⟩ := (B.map_eq_map_iff r hr y hy' x hx').1 h
    · exact hx hy
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 h
      exacts [hx ((B.left_mem_iff hK hK' ha hb).1 hy), hx ((B.left_mem_iff hK hK' ha hb).2 hy)]

end Band

/-- **The parts of a curve with a hole**: an open and closed part of the curve gives an open and
closed part of the curve with the hole. -/
theorem Hole.isClopen_image_map (B : Hole J₀ i t₀ u) {K : Set u.carrier} (hK : IsClopen K)
    (hr : r ∈ Ioo 0 (B.radius ^ 2)) : IsClopen (B.map r '' (K \ B.disc '' {a | ‖a‖ ^ 2 < r})) := by
  have hlt {a : ℂ} (h : ‖a‖ ^ 2 < r) : a ∈ ball 0 B.radius :=
    mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (h.trans hr.2))
  have hD : IsOpen (B.disc '' {a | ‖a‖ ^ 2 < r}) := by
    convert B.isOpenEmbedding_disc.isOpenMap _ ((isOpen_lt (continuous_norm.pow 2)
      (continuous_const (y := r))).preimage continuous_subtype_val) using 1
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, hlt ha⟩, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
  have key (K : Set u.carrier) (hK : IsClopen K) :
      IsClosed (B.map r '' (K \ B.disc '' {a | ‖a‖ ^ 2 < r})) :=
    ((hK.isClosed.sdiff hD).isCompact.image_of_continuousOn
      ((B.contMDiffOn_map r hr).continuousOn.mono fun _ hx => hx.2)).isClosed
  refine ⟨key K hK, isClosed_compl_iff.1 ?_⟩
  convert key Kᶜ hK.compl using 1
  ext s
  constructor
  · intro hs
    obtain ⟨x, hx, rfl⟩ := (B.bijOn_map r hr).surjOn (mem_univ s)
    exact ⟨x, ⟨fun h => hs ⟨x, ⟨h, hx⟩, rfl⟩, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, h⟩
    exact hx ((B.bijOn_map r hr).injOn hy' hx' h ▸ hy)

end BareCurves
