/-
The side of a splitting cut along the disc of a reducing curve.
-/
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscInjective
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent

/-!
# Cuts along the disc of a reducing curve

The disc in `0 ≤ h` of a reducing curve has a meridian chart; cutting along it leaves a side of
which every component contains the upper or the lower end of the disc.  The component of the
upper end is the nonnegative side of a summand of the splitting.

## Main definitions

* `WaldhausenSphere.ReducingCut h`: the chart, the slab and the cut function.
* `WaldhausenSphere.ReducingCut.side`: the component of the upper end.
* `WaldhausenSphere.ReducingCut.IsSummand f`: `f` has that component as its nonnegative side.

## Main results

* `WaldhausenSphere.exists_reducingCut`, `WaldhausenSphere.ReducingCut.eq_side_or`.
* `WaldhausenSphere.ReducingCut.IsSummand.isFreeGroup_pos`: its open side has free groups.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- The model rises towards the axis and away from the middle plane. -/
theorem handleModel_le_handleModel {τ : ℝ} {p q : ℂ × ℝ} (h₁ : ‖q.1‖ ≤ ‖p.1‖)
    (h₂ : |p.2| ≤ |q.2|) : handleModel τ p ≤ handleModel τ q := by
  refine sub_le_sub (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) 1)
    (mul_le_mul_of_nonneg_left (expNegInvGlue_mono ?_) (by positivity))
  rw [div_pow, div_pow]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (sq_le_sq.2 h₂) (sq_nonneg _)) _

/-- The model does not see the sign of the height. -/
theorem handleModel_neg_snd (τ : ℝ) (p : ℂ × ℝ) :
    handleModel τ (p.1, -p.2) = handleModel τ p := by
  simp [handleModel, neg_div]

section Groups

variable {X : Type*} [TopologicalSpace X]

/-- A piece that is open and closed in a set has its groups injected in those of the set. -/
theorem fundamentalGroup_map_injective_of_clopen {U V : Set X} (hUV : U ⊆ V)
    (hU : IsClopen (Subtype.val ⁻¹' U : Set V)) (x : U) :
    Injective (FundamentalGroup.map
      (⟨inclusion hUV, continuous_inclusion _⟩ : C(U, V)) x) := by
  refine (fundamentalGroup_map_injective_iff _ x).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 hq
  have hmem : ∀ z, (K z : X) ∈ U := fun z => by
    have h0 : (K (0, 0) : X) ∈ U := by simp
    exact (isPreconnected_range K.continuous).subset_isClopen hU ⟨_, mem_range_self _, h0⟩
      (mem_range_self z)
  exact Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => ⟨K z, hmem z⟩
    continuous_toFun := (continuous_subtype_val.comp K.continuous).subtype_mk _
    map_zero_left := fun s => Subtype.ext (by simp)
    map_one_left := fun s => Subtype.ext (by simp)
    prop' := fun t s hs => Subtype.ext (show (K (t, s) : X) = γ s from
      congrArg Subtype.val (K.eq_fst t hs)) }⟩

/-- A group that embeds in a free one is free. -/
theorem isFreeGroup_of_injective {G H : Type*} [Group G] [Group H] [IsFreeGroup H] (φ : G →* H)
    (hφ : Injective φ) : IsFreeGroup G :=
  IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hφ).symm

end Groups

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A meridian chart, a cut along a slab in it, and a taller slab inside the chart. -/
structure ReducingCut (h : N → ℝ) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph (ℂ × ℝ) N
  /-- Half the thickness of the cut. -/
  τ : ℝ
  /-- Half the thickness of the taller slab. -/
  T : ℝ
  /-- The cut function. -/
  cut : N → ℝ
  isMeridianChart : IsMeridianChart h chart
  lt : τ < T
  slab_subset : slab T ⊆ chart.source
  isHandleCut : IsHandleCut h chart τ cut

/-- The disc of a null band has a cut. -/
theorem exists_reducingCut [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ}
    (hh : IsCompactSide h) (a : Band h) (ha : a.IsNullIn {x | 0 ≤ h x}) :
    ∃ R : ReducingCut h, (fun z : ℂ => R.chart (z, 0)) '' sphere 0 1 = a.core := by
  obtain ⟨F, hF, hF0, hFa⟩ := ha
  obtain ⟨e, he, he', hd, hsign, hrim⟩ := exists_meridianChart_of_isCompact_zeros hh.contMDiff
    hh.regular hh.isCompact_zeros (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (one_lt_two (α := ℝ)) a.contMDiffOn a.injOn a.exists_leftInverse a.map_eq_zero hF hF0
    fun z hz => hFa (mem_sphere_zero_iff_norm.2 hz)
  have hm : IsMeridianChart h e :=
    ⟨he, he', hd, fun p hp => (hsign p hp).1, fun p hp => (hsign p hp).2⟩
  obtain ⟨T, hT, hsub⟩ := exists_slab_subset e.open_source hd
  obtain ⟨h₁, hc⟩ := hm.exists_isHandleCut hh.contMDiff hh.regular (half_pos hT)
    (hsub _ (half_le_self hT.le))
  exact ⟨⟨e, T / 2, T, h₁, hm, half_lt_self hT, hsub T le_rfl, hc⟩, hrim⟩

namespace ReducingCut

variable {h : N → ℝ} (R : ReducingCut h)

/-- The height of the cut is positive. -/
theorem τ_pos : 0 < R.τ := R.isHandleCut.pos

/-- The height of the taller slab is positive. -/
theorem T_pos : 0 < R.T := R.τ_pos.trans R.lt

/-- Points of the closed cylinder lie in the chart. -/
theorem mem_source {p : ℂ × ℝ} (h₁ : ‖p.1‖ ≤ 1 + R.T) (h₂ : |p.2| ≤ R.T) :
    p ∈ R.chart.source :=
  R.slab_subset ⟨mem_closedBall_zero_iff.2 h₁, abs_le.1 h₂⟩

/-- In the chart the cut function has the signs of the model. -/
theorem nonneg_iff {p : ℂ × ℝ} (hp : p ∈ R.chart.source) :
    0 ≤ R.cut (R.chart p) ↔ 0 ≤ handleModel R.τ p := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, R.isHandleCut.pos_iff_chart p hp, eq_comm,
    R.isHandleCut.eq_zero_iff_chart p hp, eq_comm (a := (0 : ℝ))]

/-- The cut with the heights reversed. -/
def flip : ReducingCut h where
  chart := ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).toOpenPartialHomeomorph.trans R.chart
  τ := R.τ
  T := R.T
  cut := R.cut
  isMeridianChart :=
    { contMDiffOn := R.isMeridianChart.contMDiffOn.comp
        ((contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn) fun p hp => hp.2
      contMDiffOn_symm := ((contDiff_fst.prodMk contDiff_snd.neg).contMDiff.comp_contMDiffOn
        (R.isMeridianChart.contMDiffOn_symm.mono inter_subset_left) :)
      disc_subset := fun p ⟨h1, (h2 : p.2 = 0)⟩ => ⟨trivial,
        R.isMeridianChart.disc_subset ⟨h1, show -p.2 = 0 by rw [h2, neg_zero]⟩⟩
      pos_iff := fun p hp => R.isMeridianChart.pos_iff (p.1, -p.2) hp.2
      eq_zero_iff := fun p hp => R.isMeridianChart.eq_zero_iff (p.1, -p.2) hp.2 }
  lt := R.lt
  slab_subset p hp := ⟨trivial, R.slab_subset ⟨hp.1, neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩⟩
  isHandleCut := by
    have hs : ∀ t, (fun p : ℂ × ℝ => R.chart (p.1, -p.2)) '' slab t = R.chart '' slab t := fun t =>
      Subset.antisymm
        (image_subset_iff.2 fun p hp => ⟨(p.1, -p.2), ⟨hp.1, neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩,
          rfl⟩)
        (image_subset_iff.2 fun p hp => ⟨(p.1, -p.2), ⟨hp.1, neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩,
          by simp⟩)
    refine ⟨R.τ_pos, fun p hp => ⟨trivial, R.isHandleCut.slab_subset
      ⟨hp.1, neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩⟩, R.isHandleCut.contMDiff, R.isHandleCut.regular,
      fun p hp => ?_, fun p hp => ?_, fun x hx => R.isHandleCut.pos_iff x ?_,
      fun x hx => R.isHandleCut.eq_zero_iff x ?_⟩
    · rw [← handleModel_neg_snd]
      exact R.isHandleCut.pos_iff_chart (p.1, -p.2) hp.2
    · rw [← handleModel_neg_snd]
      exact R.isHandleCut.eq_zero_iff_chart (p.1, -p.2) hp.2
    all_goals rw [← hs]; exact hx

/-- The reversed chart reads the heights backwards. -/
theorem flip_chart (p : ℂ × ℝ) : R.flip.chart p = R.chart (p.1, -p.2) := rfl

/-- The component of the cut side that contains the upper end. -/
def side : Set N := connectedComponentIn {x | 0 ≤ R.cut x} (R.chart (0, R.T))

/-- The upper end lies in the open cut side. -/
theorem top_pos : 0 < R.cut (R.chart (0, R.T)) := by
  rw [R.isHandleCut.pos_iff_chart _ (R.mem_source (by simp; linarith [R.T_pos])
    (by simp [abs_of_pos R.T_pos])), handleModel_of_le R.τ_pos (by
      simp [abs_of_pos R.T_pos, R.lt.le])]
  simp

/-- The side lies in the cut side. -/
theorem side_subset : R.side ⊆ {x | 0 ≤ R.cut x} := connectedComponentIn_subset _ _

/-- The cut side above the middle plane lies in the side. -/
theorem mem_side {p : ℂ × ℝ} (h₀ : 0 < p.2) (hT : p.2 ≤ R.T)
    (hp : 0 ≤ handleModel R.τ p) : R.chart p ∈ R.side := by
  have hn : ‖p.1‖ ≤ 1 := by nlinarith [hp.trans (handleModel_le R.τ p), norm_nonneg p.1]
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, ((r • p.1, p.2) : ℂ × ℝ) ∈ R.chart.source ∧
      0 ≤ R.cut (R.chart (r • p.1, p.2)) := fun r hr => by
    have h1 : ‖r • p.1‖ ≤ ‖p.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    have hs : ((r • p.1, p.2) : ℂ × ℝ) ∈ R.chart.source :=
      R.mem_source (h1.trans (hn.trans (by linarith [R.T_pos]))) (by rwa [abs_of_pos h₀])
    exact ⟨hs, (R.nonneg_iff hs).2 (hp.trans (handleModel_le_handleModel h1 le_rfl))⟩
  have hax : ∀ s ∈ Icc p.2 R.T, (((0 : ℂ), s) : ℂ × ℝ) ∈ R.chart.source ∧
      0 ≤ R.cut (R.chart (0, s)) := fun s hs => by
    have hs' : (((0 : ℂ), s) : ℂ × ℝ) ∈ R.chart.source := R.mem_source
      (by simp; linarith [R.T_pos]) (by rw [abs_of_pos (h₀.trans_le hs.1)]; exact hs.2)
    refine ⟨hs', (R.nonneg_iff hs').2 (hp.trans (handleModel_le_handleModel (by simp) ?_))⟩
    rw [abs_of_pos h₀, abs_of_pos (h₀.trans_le hs.1)]
    exact hs.1
  set A := (fun r : ℝ => R.chart (r • p.1, p.2)) '' Icc 0 1 ∪
    (fun s : ℝ => R.chart (0, s)) '' Icc p.2 R.T
  have hA : IsPreconnected A := IsPreconnected.union (R.chart (0, p.2))
    ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩ ⟨p.2, left_mem_Icc.2 hT, rfl⟩
    (isPreconnected_Icc.image _ (R.chart.continuousOn.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
      fun r hr => (hseg r hr).1))
    (isPreconnected_Icc.image _ (R.chart.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => (hax s hs).1))
  refine hA.subset_connectedComponentIn (.inr ⟨R.T, right_mem_Icc.2 hT, rfl⟩)
    (by
      rintro _ (⟨r, hr, rfl⟩ | ⟨s, hs, rfl⟩)
      exacts [(hseg r hr).2, (hax s hs).2])
    (.inl ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The cut side is a compact side. -/
theorem isCompactSide (hf : IsFreeSplitting h) : IsCompactSide R.cut :=
  R.isHandleCut.isCompactSide R.isMeridianChart hf.isCompactSide

/-- The outside of the cut side is connected. -/
theorem isPreconnected_neg (hf : IsFreeSplitting h) : IsPreconnected {x | R.cut x < 0} := by
  obtain ⟨z, hz⟩ := hf.isConnected_zeros.nonempty
  obtain ⟨b, hb⟩ := closure_nonempty_iff.1 ⟨z, hf.isCompactSide.zero_mem_closure_neg hz⟩
  exact R.isHandleCut.isPreconnected_neg R.isMeridianChart hb
    (hf.isCompactSide.isPreconnected_neg_of_nonpos hf.isPathConnected_nonpos.isConnected.2)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The middle of the disc is outside. -/
theorem centre_neg : R.cut (R.chart (0, 0)) < 0 := by
  refine lt_of_not_ge fun h0 => (handleModel_neg (τ := R.τ) (0 : ℂ)).not_ge
    ((R.nonneg_iff (R.mem_source (by simp; linarith [R.T_pos]) (by simp [R.T_pos.le]))).1 h0)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The cut side is proper. -/
theorem nonneg_ne_univ : {x | 0 ≤ R.cut x} ≠ univ := fun he =>
  R.centre_neg.not_ge (he.ge (mem_univ _))

/-- The rest of the cut side is closed. -/
theorem isClosed_diff_side (hf : IsFreeSplitting h) :
    IsClosed ({x | 0 ≤ R.cut x} \ R.side) := by
  have hh := R.isCompactSide hf
  have := hh.locallyPathConnectedSpace
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨_, R.top_pos.le⟩ : {x | 0 ≤ R.cut x})))
  have hOP : O ∩ {x | 0 ≤ R.cut x} = R.side := by
    rw [side, connectedComponentIn_eq_image (show R.chart (0, R.T) ∈ _ from R.top_pos.le), ← hOc,
      Subtype.image_preimage_coe, inter_comm]
  rw [show {x | 0 ≤ R.cut x} \ R.side = {x | 0 ≤ R.cut x} \ O by
    rw [← hOP, sdiff_inter_self_eq_sdiff]]
  exact hh.isCompact.isClosed.sdiff hO

variable [SimplyConnectedSpace N]

/-- Every component of the cut side contains one of the two ends of the disc. -/
theorem eq_side_or (hf : IsFreeSplitting h) {x : N} (hx : 0 ≤ R.cut x) :
    x ∈ R.side ∨ x ∈ R.flip.side := by
  have hh := R.isCompactSide hf
  have := hh.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set X := {y | 0 ≤ R.cut y}
  set P := connectedComponentIn X x with hP
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  have hOP : O ∩ X = P := by
    rw [hP, connectedComponentIn_eq_image (show x ∈ X from hx), ← hOc, Subtype.image_preimage_coe,
      inter_comm]
  obtain ⟨y, hy, hy0⟩ := (hh.isConnected_edge_component R.nonneg_ne_univ
    (R.isPreconnected_neg hf) hx).nonempty
  -- the edge of the component meets the slab
  obtain ⟨_, ⟨hzP, hz0⟩, p, hp, rfl⟩ : (P ∩ {y | R.cut y = 0} ∩
      R.chart '' slab R.τ).Nonempty := by
    by_contra hno
    have hE : IsClosed (R.chart '' slab R.τ) := ((isCompact_slab _).image_of_continuousOn
      (R.chart.continuousOn.mono R.isHandleCut.slab_subset)).isClosed
    have hZh : P ∩ {y | R.cut y = 0} ⊆ {y | h y = 0} := fun z hz =>
      (R.isHandleCut.eq_zero_iff z fun hs => hno ⟨z, hz, hs⟩).1 hz.2
    have hclop : IsClopen (Subtype.val ⁻¹' (P ∩ {y | R.cut y = 0}) : Set {y | h y = 0}) := by
      refine ⟨(IsClosed.inter (closure_subset_iff_isClosed.1
        ((isPreconnected_connectedComponentIn (F := X) (x := x)).closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hx))
          (closure_minimal (connectedComponentIn_subset X x) hh.isCompact.isClosed)))
        (isClosed_eq hh.contMDiff.continuous continuous_const)).preimage continuous_subtype_val, ?_⟩
      convert (hO.inter hE.isOpen_compl).preimage
        (continuous_subtype_val (p := fun y => y ∈ {y | h y = 0})) using 1
      ext ⟨z, hz⟩
      refine ⟨fun h' => ⟨(hOP.ge h'.1).1, fun hs => hno ⟨z, h', hs⟩⟩, fun h' => ?_⟩
      have h0 : R.cut z = 0 := (R.isHandleCut.eq_zero_iff z h'.2).2 hz
      exact ⟨hOP.le ⟨h'.1, h0.ge⟩, h0⟩
    have : PreconnectedSpace {y | h y = 0} :=
      Subtype.preconnectedSpace hf.isConnected_zeros.isPreconnected
    have hu := hclop.eq_univ ⟨⟨y, hZh ⟨hy, hy0⟩⟩, hy, hy0⟩
    have hp : (((1 : ℂ), (0 : ℝ)) : ℂ × ℝ) ∈ slab R.τ :=
      ⟨mem_closedBall_zero_iff.2 (by simp [R.τ_pos.le]), by simp [R.τ_pos.le]⟩
    have h1 : h (R.chart ((1 : ℂ), (0 : ℝ))) = 0 :=
      (R.isMeridianChart.eq_zero_iff _ (R.isHandleCut.slab_subset hp)).2 (by simp)
    exact hno ⟨_, show R.chart _ ∈ P ∩ {y | R.cut y = 0} from hu.ge (mem_univ ⟨_, h1⟩),
      mem_image_of_mem _ hp⟩
  have hm : 0 ≤ handleModel R.τ p := (R.nonneg_iff (R.isHandleCut.slab_subset hp)).1 hz0.ge
  have hp0 : p.2 ≠ 0 := fun h0 => (handleModel_neg (τ := R.τ) p.1).not_ge
    (by rwa [show (p.1, (0 : ℝ)) = p from Prod.ext rfl h0.symm])
  have hxP : x ∈ P := mem_connectedComponentIn hx
  rw [hP, connectedComponentIn_eq hzP] at hxP
  rcases hp0.lt_or_gt with hlt | hgt
  · refine .inr ?_
    have h1 := R.flip.mem_side (p := (p.1, -p.2)) (neg_pos.2 hlt)
      (show -p.2 ≤ R.T by linarith [hp.2.1, R.lt])
      ((handleModel_neg_snd R.τ p).ge.trans' hm)
    rw [show R.flip.chart (p.1, -p.2) = R.chart p by rw [flip_chart]; simp] at h1
    rw [side, connectedComponentIn_eq h1]
    exact hxP
  · refine .inl ?_
    rw [side, connectedComponentIn_eq (R.mem_side hgt (hp.2.2.trans R.lt.le) hm)]
    exact hxP

omit [SimplyConnectedSpace N] in
/-- A function whose nonnegative side is the component of the upper end. -/
structure IsSummand (f : N → ℝ) : Prop where
  isCompactSide : IsCompactSide f
  nonneg_eq : {x | 0 ≤ f x} = R.side
  pos_eq : {x | 0 < f x} = R.side ∩ {x | 0 < R.cut x}
  zeros_eq : {x | f x = 0} = R.side ∩ {x | R.cut x = 0}
  isConnected_zeros : IsConnected {x | f x = 0}

/-- The component of the upper end is the nonnegative side of a function. -/
theorem exists_isSummand (hf : IsFreeSplitting h) : ∃ f, R.IsSummand f := by
  have hh := R.isCompactSide hf
  have := hh.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨f, h1, -, h2, h3, h4⟩ := hh.exists_component_eqOn R.top_pos.le
  exact ⟨f, h1, h2, h3, h4,
    h4 ▸ hh.isConnected_edge_component R.nonneg_ne_univ (R.isPreconnected_neg hf) R.top_pos.le⟩

namespace IsSummand

variable {R} {f : N → ℝ} (hs : R.IsSummand f)
include hs

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- The side of the summand lies in the cut side, so in the side of the splitting. -/
theorem nonneg_subset {x : N} (hx : 0 ≤ f x) : 0 ≤ R.cut x ∧ 0 ≤ h x := by
  have : 0 ≤ R.cut x := R.side_subset (hs.nonneg_eq.le hx)
  exact ⟨this, R.isHandleCut.nonneg_of_nonneg R.isMeridianChart this⟩

/-- The open side of the summand lies in the open sides. -/
theorem pos_subset {x : N} (hx : 0 < f x) : 0 < R.cut x ∧ 0 < h x := by
  have : 0 < R.cut x := (hs.pos_eq.le hx).2
  exact ⟨this, R.isHandleCut.pos_of_pos R.isMeridianChart this⟩

/-- The summand vanishes where it is in the side and the cut function vanishes. -/
theorem eq_zero {x : N} (hx : x ∈ R.side) (h0 : R.cut x = 0) : f x = 0 :=
  hs.zeros_eq.ge ⟨hx, h0⟩

/-- The groups of the open side of a summand of a free splitting are free. -/
theorem isFreeGroup_pos [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (hf : IsFreeSplitting h) (x : {y // 0 < f y}) :
    IsFreeGroup (FundamentalGroup {y // 0 < f y} x) := by
  have hfree := isFreeGroup_pos_of_nonneg hf.isCompactSide hf.isFreeGroup_nonneg
    ⟨x, (hs.pos_subset x.2).2⟩
  refine isFreeGroup_of_injective ((FundamentalGroup.map (⟨fun y => ⟨y,
      R.isHandleCut.pos_of_pos R.isMeridianChart y.2⟩, by fun_prop⟩ :
        C({y // 0 < R.cut y}, {y // 0 < h y})) _).comp (FundamentalGroup.map
      (⟨inclusion fun y hy => (hs.pos_subset hy).1, continuous_inclusion _⟩ :
        C({y | 0 < f y}, {y | 0 < R.cut y})) x))
    ((R.isHandleCut.fundamentalGroup_map_injective R.isMeridianChart _).comp
      (fundamentalGroup_map_injective_of_clopen _ ⟨?_, ?_⟩ x))
  · show IsClosed (Subtype.val ⁻¹' {y | 0 < f y} : Set {y | 0 < R.cut y})
    rw [hs.pos_eq, preimage_inter, Subtype.coe_preimage_self, inter_univ, ← hs.nonneg_eq]
    exact hs.isCompactSide.isCompact.isClosed.preimage continuous_subtype_val
  · exact hs.isCompactSide.isOpen_pos.preimage continuous_subtype_val

end IsSummand

end ReducingCut

end WaldhausenSphere
