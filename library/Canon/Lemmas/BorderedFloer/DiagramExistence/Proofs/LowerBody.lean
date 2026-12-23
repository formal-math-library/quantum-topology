/-
The part below the surface of the diagram is a manifold with boundary.
-/
import Canon.Bridge.Proofs.Manifold3.Sides.Half
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.StraightPart
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace

/-!
# The body below the surface

The part below the surface is the side `0 ≤ lowerGap` of a continuous height: the middle level
less the height away from the landed disc, the height of the cap less the height over it.  So it is
a manifold with the surface and the boundary outside the marked disc as boundary, and so is the
straightened part, its homeomorphic copy.

## Main definitions

* `BorderedFloer.capExtend`, `BorderedFloer.lowerGap`.

## Main results

* `BorderedFloer.IsMiddleFlow.isManifold_lowerPart`,
  `BorderedFloer.IsMiddleFlow.isManifold_straightPart`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace BorderedFloer

open Canon

variable {k : ℕ} {Z : PointedMatchedCircle k} {M N : BordismB.ClosedOrientedManifold 2}
  {W : BordismB M N} {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ low high c : ℝ} {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier}
  {ψ : Z.Surface ≃ₜ M.carrier}

/-- The height of the cap, continued negatively inside radius one half. -/
def capExtend (c r : ℝ) : ℝ :=
  floorHeight c r + min 0 (r - 1 / 2)

theorem continuous_capExtend (c : ℝ) : Continuous (capExtend c) :=
  (continuous_floorHeight c).add (continuous_const.min (continuous_id.sub continuous_const))

theorem capExtend_of_le {c r : ℝ} (hr : 1 / 2 ≤ r) : capExtend c r = floorHeight c r := by
  rw [capExtend, min_eq_left (by linarith), add_zero]

theorem capExtend_neg {c r : ℝ} (hc : 0 < c) (hr : r < 1 / 2) : capExtend c r < 0 := by
  rw [capExtend, floorHeight_of_le_half hc hr.le, min_eq_right (by linarith)]
  linarith

/-- Below the middle height the cap is crossed at the radius where it rises to that height. -/
theorem le_capExtend_iff (hc : 0 < c) {a : ℝ} (ha : a ∈ Ico 0 c) (r : ℝ) :
    (a ≤ capExtend c r ↔ riseRadius c a ≤ r) ∧ (capExtend c r ≤ a ↔ r ≤ riseRadius c a) := by
  obtain ⟨hm, he⟩ := riseRadius_spec hc (Ico_subset_Icc_self ha)
  rcases lt_or_ge r (1 / 2) with hr | hr
  · have := capExtend_neg hc hr
    constructor <;> constructor <;> intro _ <;> linarith [hm.1, ha.1]
  rw [capExtend_of_le hr]
  refine ⟨(riseRadius_le_iff hc (Ico_subset_Icc_self ha) hr).symm, fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 := (riseRadius_le_iff hc (Ico_subset_Icc_self ha) hr).1 hlt.le
    rcases (eq_floorHeight_iff hc (Ico_subset_Icc_self ha) hlt.le).1 (le_antisymm h1 h) with h | h
    · exact ha.2.ne h
    · exact hlt.ne' h
  · rcases hr.eq_or_lt with rfl | hr'
    · rw [floorHeight_of_le_half hc le_rfl]
      exact ha.1
    · rw [floorHeight_of_half_lt hc hr', ← he]
      exact (capHeight_strictMonoOn hc).monotoneOn (h.trans hm.2) hm.2 h

/-- The height at which the lid of the tube over the landed disc is. -/
def lidHeight (high c : ℝ) : ℝ :=
  (c + high) / 2

/-- The tube of columns over the landed disc, below the lid. -/
def tubeDomain (high c : ℝ) : Set (ℝ × ℂ) :=
  Icc 0 (lidHeight high c) ×ˢ closedBall 0 (3 / 4)

open scoped Classical in
/-- The height of the surface over a point less its height. -/
def lowerGap (W : BordismB M N) (f : W.carrier → ℝ) (δ high c : ℝ)
    (Θ : ℝ → W.carrier → W.carrier) (ψ : Z.Surface ≃ₜ M.carrier) (q : W.carrier) : ℝ :=
  if q ∈ polygonColumn W f δ c Θ ψ '' tubeDomain high c then
    capExtend c ‖(invFunOn (polygonColumn W f δ c Θ ψ) (tubeDomain high c) q).2‖ - f q
  else c - f q

namespace IsMiddleFlow

variable [IsEmpty N.carrier] (F : IsMiddleFlow W f v δ low high top c v' Θ)
  (hψ : IsLanded W f v δ low high c Θ ψ)

include F

omit [IsEmpty N.carrier] in
theorem lidHeight_mem : lidHeight high c ∈ Ioo c high := by
  have := F.mem.2
  constructor <;> simp only [lidHeight] <;> linarith

include hψ

theorem injOn_tubeDomain : InjOn (polygonColumn W f δ c Θ ψ) (tubeDomain high c) :=
  fun _ ha _ hb e => (F.polygonColumn_eq_iff hψ ⟨ha.1.1, ha.1.2.trans_lt F.lidHeight_mem.2⟩
    (mem_closedBall_zero_iff.1 ha.2) ⟨hb.1.1, hb.1.2.trans_lt F.lidHeight_mem.2⟩
    (mem_closedBall_zero_iff.1 hb.2)).1 e

theorem continuousOn_tubeDomain :
    ContinuousOn (polygonColumn W f δ c Θ ψ) (tubeDomain high c) := by
  refine F.continuousOn_column.comp (continuousOn_fst.prodMk (ψ.continuous.comp_continuousOn
    (Z.continuousOn_planePoint.comp continuousOn_snd fun a ha => ?_))) fun a ha =>
      polygonColumn_mem_domain hψ ⟨ha.1.1, ha.1.2.trans_lt F.lidHeight_mem.2⟩
        (mem_closedBall_zero_iff.1 ha.2)
  exact closedBall_subset_closedBall (by norm_num) ha.2

/-- On the tube the gap is read in the coordinates. -/
theorem lowerGap_polygonColumn {a : ℝ × ℂ} (ha : a ∈ tubeDomain high c) :
    lowerGap W f δ high c Θ ψ (polygonColumn W f δ c Θ ψ a) = capExtend c ‖a.2‖ - a.1 := by
  rw [lowerGap, if_pos (mem_image_of_mem _ ha), (F.injOn_tubeDomain hψ).leftInvOn_invFunOn ha,
    F.f_polygonColumn hψ ⟨ha.1.1, ha.1.2.trans_lt F.lidHeight_mem.2⟩
      (mem_closedBall_zero_iff.1 ha.2)]

omit [IsEmpty N.carrier] F hψ in
theorem lowerGap_of_notMem {q : W.carrier}
    (hq : q ∉ polygonColumn W f δ c Θ ψ '' tubeDomain high c) :
    lowerGap W f δ high c Θ ψ q = c - f q :=
  if_neg hq

/-- Below the lid the gap is continuous. -/
theorem continuousOn_lowerGap :
    ContinuousOn (lowerGap W f δ high c Θ ψ) {q | f q < lidHeight high c} := by
  set g := polygonColumn W f δ c Θ ψ
  set T := tubeDomain high c
  set O := g '' (Ico 0 high ×ˢ ball 0 (3 / 4))
  have hO : IsClosed Oᶜ := (F.isOpen_image_polygonColumn hψ le_rfl).isClosed_compl
  have hTc : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK : IsClosed (g '' T) :=
    (hTc.image_of_continuousOn (F.continuousOn_tubeDomain hψ)).isClosed
  have hfc := F.height.contMDiff.continuous
  have h1 : ContinuousOn (lowerGap W f δ high c Θ ψ) (g '' T) :=
    ((((continuous_capExtend c).comp (continuous_norm.comp continuous_snd)).comp_continuousOn
      (Jordan.continuousOn_invFunOn hTc (F.continuousOn_tubeDomain hψ)
        (F.injOn_tubeDomain hψ))).sub hfc.continuousOn).congr fun q hq => if_pos hq
  have h2 : ContinuousOn (lowerGap W f δ high c Θ ψ) Oᶜ := by
    refine ((continuous_const (y := c)).sub hfc).continuousOn.congr fun q hq => ?_
    by_cases hm : q ∈ g '' T
    swap; · exact lowerGap_of_notMem hm
    obtain ⟨a, ha, rfl⟩ := hm
    have ha' : a.1 ∈ Ico 0 high := ⟨ha.1.1, ha.1.2.trans_lt F.lidHeight_mem.2⟩
    have hz := mem_closedBall_zero_iff.1 ha.2
    have h34 : ‖a.2‖ = 3 / 4 := hz.antisymm (not_lt.1 fun h =>
      hq ⟨a, ⟨ha', mem_ball_zero_iff.2 h⟩, rfl⟩)
    rw [F.lowerGap_polygonColumn hψ ha, h34, capExtend_of_le (by norm_num),
      floorHeight_of_le F.middle_pos.le (by norm_num)]
    show c - a.1 = c - f _
    rw [F.f_polygonColumn hψ ha' hz]
  refine (h1.union_of_isClosed h2 hK hO).mono fun q hq => ?_
  by_cases hm : q ∈ O
  swap; · exact .inr hm
  obtain ⟨a, ⟨ha, hz⟩, rfl⟩ := hm
  refine .inl ⟨a, ⟨⟨ha.1, ?_⟩, ball_subset_closedBall hz⟩, rfl⟩
  rw [← F.f_polygonColumn hψ ha (mem_ball_zero_iff.1 hz).le]
  exact hq.le

/-- The part below the surface is where the gap is nonnegative. -/
theorem lowerPart_eq_gap :
    lowerPart W f δ c Θ ψ =
      {q | q ∈ {q | f q < lidHeight high c} ∧ 0 ≤ lowerGap W f δ high c Θ ψ q} := by
  have hc := F.middle_pos
  have hlid := F.lidHeight_mem
  have hrem : ∀ {q}, q ∈ (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) ''
      {a | a.1 ∈ Icc 0 c ∧ (a.2 ∈ fingerSet ψ (ball 0 (1 / 2)) ∨
        a.2 ∈ fingerSet ψ (closedBall 0 (5 / 8)) ∧ fingerTop c ψ a.2 < a.1)} →
      q ∈ polygonColumn W f δ c Θ ψ '' tubeDomain high c := by
    rintro q ⟨⟨b, x⟩, ⟨hb, hx⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ fingerSet ψ (closedBall 0 (5 / 8)) :=
      hx.elim (fun h => image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))) h) And.left
    exact ⟨(b, z), ⟨⟨hb.1, hb.2.trans hlid.1.le⟩,
      closedBall_subset_closedBall (by norm_num) hz⟩, rfl⟩
  ext q
  by_cases hm : q ∈ polygonColumn W f δ c Θ ψ '' tubeDomain high c
  · obtain ⟨a, ha, rfl⟩ := hm
    have hz := mem_closedBall_zero_iff.1 ha.2
    have ha' : a.1 ∈ Ico 0 high := ⟨ha.1.1, ha.1.2.trans_lt hlid.2⟩
    have hfa := F.f_polygonColumn hψ ha' hz
    rw [mem_ofPred_eq, F.lowerGap_polygonColumn hψ ha, mem_ofPred_eq, hfa, sub_nonneg]
    constructor
    · intro hq
      have hac : a.1 ∈ Icc 0 c := ⟨ha.1.1, hfa ▸ hq.1⟩
      have hhalf : 1 / 2 ≤ ‖a.2‖ := not_lt.1 fun h =>
        hq.2 ⟨(a.1, _), ⟨hac, .inl ⟨a.2, mem_ball_zero_iff.2 h, rfl⟩⟩, rfl⟩
      rw [capExtend_of_le hhalf]
      exact ⟨hac.2.trans_lt hlid.1,
        (F.polygonColumn_mem_lowerPart_iff hψ hac ⟨hhalf, hz⟩).1 hq⟩
    · rintro ⟨-, hle⟩
      have hhalf : 1 / 2 ≤ ‖a.2‖ := not_lt.1 fun h => by linarith [capExtend_neg hc h, ha.1.1]
      rw [capExtend_of_le hhalf] at hle
      exact (F.polygonColumn_mem_lowerPart_iff hψ ⟨ha.1.1, hle.trans (floorHeight_mem hc _).2⟩
        ⟨hhalf, hz⟩).2 hle
  · rw [mem_ofPred_eq, lowerGap_of_notMem hm, sub_nonneg]
    exact ⟨fun hq => ⟨hq.1.trans_lt hlid.1, hq.1⟩, fun hq => ⟨hq.2, fun h => hm (hrem h)⟩⟩

/-- The surface is where the gap vanishes. -/
theorem lowerGap_eq_zero_iff {q : W.carrier} (hq : f q < lidHeight high c) :
    lowerGap W f δ high c Θ ψ q = 0 ↔ q ∈ fingerSurface W f δ c Θ ψ := by
  have hc := F.middle_pos
  have hlid := F.lidHeight_mem
  have hkey : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ∀ a : ℝ × ℂ, a ∈ tubeDomain high c →
      column W f δ c Θ c (ψ (Z.planePoint z)) = polygonColumn W f δ c Θ ψ a → (c, z) = a :=
    fun z hz a ha e => F.injOn_tubeDomain hψ
      ⟨⟨hc.le, hlid.1.le⟩, mem_closedBall_zero_iff.2 hz⟩ ha e
  constructor
  · intro h0
    by_cases hm : q ∈ polygonColumn W f δ c Θ ψ '' tubeDomain high c
    · obtain ⟨a, ha, rfl⟩ := hm
      have hz := mem_closedBall_zero_iff.1 ha.2
      rw [F.lowerGap_polygonColumn hψ ha, sub_eq_zero] at h0
      have hhalf : 1 / 2 ≤ ‖a.2‖ := not_lt.1 fun h => by linarith [capExtend_neg hc h, ha.1.1]
      rw [capExtend_of_le hhalf] at h0
      rcases le_or_gt ‖a.2‖ (5 / 8) with h | h
      · refine .inr ⟨_, ⟨a.2, ⟨mem_closedBall_zero_iff.2 h,
          fun hb => hhalf.not_gt (mem_ball_zero_iff.1 hb)⟩, rfl⟩, ?_⟩
        show column W f δ c Θ (fingerTop c ψ _) _ = column W f δ c Θ a.1 _
        rw [fingerTop_planePoint c ψ (hz.trans (by norm_num)), h0]
      · rw [floorHeight_of_le hc.le h.le] at h0
        refine .inl ⟨?_, ?_⟩
        · rw [F.f_polygonColumn hψ ⟨ha.1.1, ha.1.2.trans_lt hlid.2⟩ hz, h0]
        rintro ⟨_, ⟨z, hzb, rfl⟩, e⟩
        rw [mem_ball_zero_iff] at hzb
        exact h.not_gt ((hkey z (hzb.le.trans (by norm_num)) a ha e) ▸ hzb)
    · rw [lowerGap_of_notMem hm, sub_eq_zero] at h0
      refine .inl ⟨h0.symm, ?_⟩
      rintro ⟨_, ⟨z, hzb, rfl⟩, rfl⟩
      exact hm ⟨(c, z), ⟨⟨hc.le, hlid.1.le⟩, ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num)) hzb⟩, rfl⟩
  · rintro (⟨hfq, hn⟩ | ⟨_, ⟨z, ⟨hz, hzn⟩, rfl⟩, rfl⟩)
    · by_cases hm : q ∈ polygonColumn W f δ c Θ ψ '' tubeDomain high c
      swap; · rw [lowerGap_of_notMem hm, hfq, sub_self]
      obtain ⟨a, ha, rfl⟩ := hm
      have hz := mem_closedBall_zero_iff.1 ha.2
      rw [F.f_polygonColumn hψ ⟨ha.1.1, ha.1.2.trans_lt hlid.2⟩ hz] at hfq
      have h58 : 5 / 8 ≤ ‖a.2‖ := not_lt.1 fun h => hn ⟨_, ⟨a.2, mem_ball_zero_iff.2 h, rfl⟩, by
        show column W f δ c Θ c _ = column W f δ c Θ a.1 _
        rw [hfq]⟩
      rw [F.lowerGap_polygonColumn hψ ha, capExtend_of_le (le_trans (by norm_num) h58),
        floorHeight_of_le hc.le h58, hfq, sub_self]
    · have hz' := mem_closedBall_zero_iff.1 hz
      have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => hzn (mem_ball_zero_iff.2 h)
      have hmem := fingerTop_mem hc ψ (ψ (Z.planePoint z))
      simp only []
      rw [show column W f δ c Θ (fingerTop c ψ (ψ (Z.planePoint z))) (ψ (Z.planePoint z)) =
          polygonColumn W f δ c Θ ψ (fingerTop c ψ (ψ (Z.planePoint z)), z) from rfl,
        F.lowerGap_polygonColumn hψ ⟨⟨hmem.1, hmem.2.trans hlid.1.le⟩,
          closedBall_subset_closedBall (by norm_num) hz⟩, capExtend_of_le hhalf,
        fingerTop_planePoint c ψ (hz'.trans (by norm_num)), sub_self]

/-- The open tube off the boundary in coordinates. -/
theorem exists_tubeChart : ∃ e : OpenPartialHomeomorph (ℝ × ℂ) W.carrier,
    e.source = Ioo 0 (lidHeight high c) ×ˢ ball 0 (3 / 4) ∧
      ∀ a ∈ e.source, e a = polygonColumn W f δ c Θ ψ a := by
  set V : Set (ℝ × ℂ) := Ioo 0 (lidHeight high c) ×ˢ ball 0 (3 / 4)
  have hVT : V ⊆ tubeDomain high c :=
    prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have ho : IsOpenMap (V.domRestrict (polygonColumn W f δ c Θ ψ)) := fun U hU => by
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    set φ : ℝ × ball (0 : ℂ) 1 → ℝ × M.carrier := Prod.map id (ψ ∘ Z.discEmb)
    have hφ : IsOpenMap φ :=
      IsOpenMap.id.prodMap (ψ.isOpenMap.comp Z.isOpenEmbedding_discEmb.isOpenMap)
    set P : Set (ℝ × ball (0 : ℂ) 1) := {p | (p.1, (p.2 : ℂ)) ∈ U' ∩ V}
    have hP : IsOpen (φ '' P) := hφ P ((hU'.inter hV).preimage (by fun_prop))
    have he : V.domRestrict (polygonColumn W f δ c Θ ψ) '' (Subtype.val ⁻¹' U') =
        (fun a : ℝ × M.carrier => column W f δ c Θ a.1 a.2) '' (φ '' P) := by
      ext q
      constructor
      · rintro ⟨⟨⟨a, z⟩, hV'⟩, hU'', rfl⟩
        exact ⟨_, ⟨(a, ⟨z, ball_subset_ball (by norm_num) hV'.2⟩), ⟨hU'', hV'⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨a, z⟩, ⟨hU'', hV'⟩, rfl⟩, rfl⟩
        exact ⟨⟨(a, (z : ℂ)), hV'⟩, hU'', rfl⟩
    rw [he]
    refine F.isOpen_image_column hP ?_
    rintro _ ⟨⟨a, z⟩, ⟨-, hV'⟩, rfl⟩
    exact ⟨polygonColumn_mem_domain hψ (a := (a, (z : ℂ)))
      ⟨hV'.1.1.le, hV'.1.2.trans F.lidHeight_mem.2⟩ (mem_ball_zero_iff.1 hV'.2).le, hV'.1.1⟩
  have hi : InjOn (polygonColumn W f δ c Θ ψ) V := (F.injOn_tubeDomain hψ).mono hVT
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv _ V)
    ((F.continuousOn_tubeDomain hψ).mono hVT) ho hV, rfl, fun _ _ => rfl⟩

omit [IsEmpty N.carrier] F hψ in
/-- The open tube in the collar in coordinates. -/
theorem exists_collarChart :
    ∃ e : OpenPartialHomeomorph (EuclideanHalfSpace 1 × ℂ) W.carrier,
      e.source = {p | p.1.1 0 < δ ∧ ‖p.2‖ < 3 / 4} ∧
        ∀ p ∈ e.source, e p = polygonColumn W f δ c Θ ψ (p.1.1 0, p.2) := by
  set V : Set (EuclideanHalfSpace 1 × ℂ) := {p | p.1.1 0 < δ ∧ ‖p.2‖ < 3 / 4}
  have hV : IsOpen V :=
    (isOpen_lt (f := fun p : EuclideanHalfSpace 1 × ℂ => p.1.1 0) (by fun_prop)
      continuous_const).inter
    (isOpen_lt (f := fun p : EuclideanHalfSpace 1 × ℂ => ‖p.2‖) (by fun_prop) continuous_const)
  set g : EuclideanHalfSpace 1 × ℂ → W.carrier := fun p =>
    W.inCollar (p.1, ψ (Z.planePoint p.2))
  have hg : ∀ p ∈ V, g p = polygonColumn W f δ c Θ ψ (p.1.1 0, p.2) := fun p hp => by
    show _ = column W f δ c Θ (p.1.1 0) _
    rw [column, if_pos hp.1]
    exact congrArg (fun u => W.inCollar (u, ψ (Z.planePoint p.2)))
      (Manifold.halfLineMk_coord p.1).symm
  have ho : IsOpenMap (V.domRestrict g) := fun U hU => by
    obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
    set φ : EuclideanHalfSpace 1 × ball (0 : ℂ) 1 → EuclideanHalfSpace 1 × M.carrier :=
      Prod.map id (ψ ∘ Z.discEmb)
    have hφ : IsOpenMap φ :=
      IsOpenMap.id.prodMap (ψ.isOpenMap.comp Z.isOpenEmbedding_discEmb.isOpenMap)
    set P : Set (EuclideanHalfSpace 1 × ball (0 : ℂ) 1) := {p | (p.1, (p.2 : ℂ)) ∈ U' ∩ V}
    have hP : IsOpen (φ '' P) := hφ P ((hU'.inter hV).preimage (by fun_prop))
    have he : V.domRestrict g '' (Subtype.val ⁻¹' U') = W.inCollar '' (φ '' P) := by
      ext q
      constructor
      · rintro ⟨⟨⟨a, z⟩, hV'⟩, hU'', rfl⟩
        exact ⟨_, ⟨(a, ⟨z, mem_ball_zero_iff.2 (hV'.2.trans (by norm_num))⟩),
          ⟨hU'', hV'⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨a, z⟩, ⟨hU'', hV'⟩, rfl⟩, rfl⟩
        exact ⟨⟨(a, (z : ℂ)), hV'⟩, hU'', rfl⟩
    rw [he]
    exact W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap _ hP
  have hi : InjOn g V := fun p hp p' hp' e => by
    have h1 := W.injective_inCollar e
    exact Prod.ext (congrArg Prod.fst h1 :)
      (Z.eq_of_planePoint_eq (hp.2.trans (by norm_num)) (hp'.2.le.trans (by norm_num))
        (ψ.injective (congrArg Prod.snd h1 :)))
  have hgc : ContinuousOn g V := W.isLocalDiffeomorph_inCollar.isLocalHomeomorph.continuous
    |>.comp_continuousOn (continuous_fst.continuousOn.prodMk (ψ.continuous.comp_continuousOn
      (Z.continuousOn_planePoint.comp continuous_snd.continuousOn fun p hp =>
        mem_closedBall_zero_iff.2 (hp.2.le.trans (by norm_num)))))
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv _ V) hgc ho hV,
    rfl, hg⟩

omit [IsEmpty N.carrier] F hψ in
/-- The half-plane by the line, turned by `u` and sheared by `φ`. -/
theorem exists_shear {u : ℂ} (hu : u ≠ 0) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    ∃ τ : EuclideanHalfSpace 2 × ℝ ≃ₜ EuclideanHalfSpace 1 × ℂ,
      ∀ y, (τ y).1.1 0 = y.1.1 0 ∧
        (τ y).2 / u = ((y.2 + φ (y.1.1 0, y.1.1 1) : ℝ) : ℂ) + (y.1.1 1 : ℝ) * Complex.I := by
  refine ⟨{
    toFun := fun y => (Manifold.halfLineMk (y.1.1 0),
      u * (((y.2 + φ (y.1.1 0, y.1.1 1) : ℝ) : ℂ) + (y.1.1 1 : ℝ) * Complex.I))
    invFun := fun p => (⟨!₂[p.1.1 0, (p.2 / u).im], by simpa using p.1.2⟩,
      (p.2 / u).re - φ (p.1.1 0, (p.2 / u).im))
    left_inv := fun y => ?_
    right_inv := fun p => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun y => ⟨?_, ?_⟩⟩
  · have h0 : (Manifold.halfLineMk (y.1.1 0)).1 0 = y.1.1 0 :=
      Manifold.halfLineCoord_mk_of_nonneg y.1.2
    simp only [h0, mul_div_cancel_left₀ _ hu]
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (by simp)
    fin_cases i <;> simp
  · refine Prod.ext ?_ ?_
    · simp only [Matrix.cons_val_zero]
      exact Manifold.halfLineMk_coord p.1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel, Complex.re_add_im,
        mul_div_cancel₀ _ hu]
  · refine (Manifold.continuous_halfLineMk.comp (by fun_prop)).prodMk ?_
    exact continuous_const.mul (by fun_prop)
  · refine (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _).prodMk ?_
    · fin_cases i <;> simp <;> fun_prop
    · fun_prop
  · exact Manifold.halfLineCoord_mk_of_nonneg y.1.2
  · exact mul_div_cancel_left₀ _ hu

/-- Near the marked circle the gap reads as the last coordinate of a half-plane by a line. -/
theorem exists_gapChart_collar {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1 / 2) :
    ∃ b : OpenPartialHomeomorph W.carrier (EuclideanHalfSpace 2 × ℝ),
      polygonColumn W f δ c Θ ψ (0, z₀) ∈ b.source ∧
        b.source ⊆ {q | f q < lidHeight high c} ∧ ∀ x ∈ b.source,
          (0 ≤ lowerGap W f δ high c Θ ψ x ↔ 0 ≤ (b x).2) ∧
            (lowerGap W f δ high c Θ ψ x ≤ 0 ↔ (b x).2 ≤ 0) := by
  have hc := F.middle_pos
  have hlid := F.lidHeight_mem
  obtain ⟨e, hes, hee⟩ := exists_collarChart (W := W) (f := f) (δ := δ) (c := c) (Θ := Θ) (ψ := ψ)
  set φ : ℝ × ℝ → ℝ := fun p => Real.sqrt (riseRadius c (max 0 (min c p.1)) ^ 2 - p.2 ^ 2)
  have hφ : Continuous φ := by
    have hG : Continuous fun a : ℝ => riseRadius c (max 0 (min c a)) :=
      (continuousOn_riseRadius hc).comp_continuous (by fun_prop) fun a =>
        ⟨le_max_left _ _, max_le hc.le (min_le_left _ _)⟩
    exact Real.continuous_sqrt.comp (((hG.comp continuous_fst).pow 2).sub (continuous_snd.pow 2))
  set u : ℂ := 2 * z₀
  have hun : ‖u‖ = 1 := by rw [norm_mul, Complex.norm_ofNat, hz₀]; norm_num
  have hu : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hun]; exact one_ne_zero)
  obtain ⟨τ, hτ⟩ := exists_shear hu hφ
  set U : Set (EuclideanHalfSpace 2 × ℝ) :=
    {y | |y.1.1 1| < 1 / 2 ∧ 0 < y.2 + φ (y.1.1 0, y.1.1 1)}
  have hU : IsOpen U :=
    (isOpen_lt (f := fun y : EuclideanHalfSpace 2 × ℝ => |y.1.1 1|) (by fun_prop)
      continuous_const).inter
    (isOpen_lt (g := fun y : EuclideanHalfSpace 2 × ℝ => y.2 + φ (y.1.1 0, y.1.1 1))
      continuous_const (by fun_prop))
  set b := (e.symm.trans τ.symm.toOpenPartialHomeomorph).trans
    (OpenPartialHomeomorph.ofSet U hU)
  have hb : ∀ x ∈ b.source, x ∈ e.target ∧ e.symm x ∈ e.source ∧ τ.symm (e.symm x) ∈ U :=
    fun x hx => by
      simp only [b, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.ofSet_source,
        preimage_univ, inter_univ, mem_inter_iff, mem_preimage] at hx
      exact ⟨hx.1, e.map_target hx.1, hx.2⟩
  have hbv : ∀ x, b x = τ.symm (e.symm x) := fun x => rfl
  have hd : δ < c := F.lt_middle
  refine ⟨b, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hp : ((Manifold.halfLineMk 0, z₀) : EuclideanHalfSpace 1 × ℂ) ∈ e.source := by
      rw [hes]
      exact ⟨(Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt F.height.pos,
        by rw [hz₀]; norm_num⟩
    have he0 : e (Manifold.halfLineMk 0, z₀) = polygonColumn W f δ c Θ ψ (0, z₀) := by
      rw [hee _ hp]
      exact congrArg (fun a => polygonColumn W f δ c Θ ψ (a, z₀))
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
    simp only [b, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.ofSet_source,
      preimage_univ, inter_univ, mem_inter_iff, mem_preimage]
    refine ⟨he0 ▸ e.map_source hp, ?_⟩
    rw [← he0]
    simp only [OpenPartialHomeomorph.coe_trans, comp_apply, e.left_inv hp,
      Homeomorph.toOpenPartialHomeomorph_apply]
    obtain ⟨h1, h2⟩ := hτ (τ.symm (Manifold.halfLineMk 0, z₀))
    rw [τ.apply_symm_apply] at h1 h2
    have hz0 : z₀ ≠ 0 := right_ne_zero_of_mul hu
    simp only [show z₀ / u = ((1 / 2 : ℝ) : ℂ) by
      rw [show u = 2 * z₀ from rfl]; push_cast; field_simp] at h2
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp at hre him
    exact ⟨by rw [← him]; norm_num, by linarith⟩
  · obtain ⟨hxt, hxs, -⟩ := hb x hx
    have hxs' := hes ▸ hxs
    rw [mem_ofPred_eq, ← e.right_inv hxt, hee _ hxs]
    rw [F.f_polygonColumn hψ (a := ((e.symm x).1.1 0, (e.symm x).2))
      ⟨(e.symm x).1.2, hxs'.1.trans (hd.trans F.mem.2)⟩ hxs'.2.le]
    exact hxs'.1.trans (hd.trans hlid.1)
  · obtain ⟨hxt, hxs, hθ, hre⟩ := hb x hx
    have hxs' := hes ▸ hxs
    obtain ⟨h1, h2⟩ := hτ (τ.symm (e.symm x))
    rw [τ.apply_symm_apply] at h1 h2
    set y := τ.symm (e.symm x)
    set a := (e.symm x).1.1 0
    set z := (e.symm x).2
    have ha : a ∈ Ico 0 c := ⟨(e.symm x).1.2, hxs'.1.trans hd⟩
    have hT : (a, z) ∈ tubeDomain high c :=
      ⟨⟨ha.1, (ha.2.trans hlid.1).le⟩, mem_closedBall_zero_iff.2 hxs'.2.le⟩
    have hgap : lowerGap W f δ high c Θ ψ x = capExtend c ‖z‖ - a := by
      rw [← e.right_inv hxt, hee _ hxs]
      exact F.lowerGap_polygonColumn hψ hT
    rw [hgap, sub_nonneg, sub_nonpos, (le_capExtend_iff hc ha ‖z‖).1,
      (le_capExtend_iff hc ha ‖z‖).2, hbv]
    simp only [show τ.symm (e.symm x) = y from rfl]
    have hzn : ‖z‖ = Real.sqrt ((y.2 + φ (y.1.1 0, y.1.1 1)) ^ 2 + y.1.1 1 ^ 2) := by
      have : ‖z / u‖ = ‖z‖ := by rw [norm_div, hun, div_one]
      rw [← this, h2, Complex.norm_add_mul_I]
    have hG := (riseRadius_spec hc (Ico_subset_Icc_self ha)).1.1
    have hclamp : max 0 (min c (y.1.1 0)) = a := by
      rw [← h1, min_eq_right ha.2.le, max_eq_right ha.1]
    have hpos : 0 < riseRadius c a ^ 2 - y.1.1 1 ^ 2 := by
      nlinarith [abs_lt.1 hθ]
    have hφy : φ (y.1.1 0, y.1.1 1) ^ 2 = riseRadius c a ^ 2 - y.1.1 1 ^ 2 := by
      simp only [φ, hclamp]
      exact Real.sq_sqrt hpos.le
    have hφ0 : 0 ≤ φ (y.1.1 0, y.1.1 1) := Real.sqrt_nonneg _
    rw [hzn, Real.le_sqrt (by linarith) (by positivity), Real.sqrt_le_left (by linarith)]
    constructor <;> constructor <;> intro h <;> nlinarith

/-- **The part below the surface is a manifold** with the surface and the boundary outside the
marked disc as boundary. -/
theorem isManifold_lowerPart :
    IsTopologicalManifoldWithBoundary 3 (lowerPart W f δ c Θ ψ) ∧
      Subtype.val '' manifoldBoundary 3 (lowerPart W f δ c Θ ψ) =
        lowerFace W f δ c Θ ψ := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) W.carrier
  have hfc := F.height.contMDiff.continuous
  have hc := F.middle_pos
  have hlid := F.lidHeight_mem
  set g := polygonColumn W f δ c Θ ψ
  have hN : IsOpen {q | f q < lidHeight high c} := isOpen_lt hfc continuous_const
  obtain ⟨h1, h2⟩ := SurfaceSide.isManifold_side
    (isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)) hN
    (F.continuousOn_lowerGap hψ) (fun q hq => F.lowerGap_eq_zero_iff hψ hq) fun s hs => by
      have hsN : f s < lidHeight high c := by
        refine lt_of_le_of_lt (b := c) ?_ hlid.1
        rcases hs with ⟨hq, -⟩ | ⟨_, ⟨z, ⟨hz, -⟩, rfl⟩, rfl⟩
        · exact hq.le
        · exact (F.f_column (hψ.fingerSet_mem_domain
            ⟨z, closedBall_subset_closedBall (by norm_num) hz, rfl⟩
            (a := fingerTop c ψ (ψ (Z.planePoint z))) ⟨(fingerTop_mem hc ψ _).1,
              (fingerTop_mem hc ψ _).2.trans_lt F.mem.2⟩)).trans_le (fingerTop_mem hc ψ _).2
      set K := g '' (Icc 0 (lidHeight high c) ×ˢ closedBall 0 (11 / 16))
      by_cases hsK : s ∈ K
      · obtain ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩ := hsK
        rw [mem_closedBall_zero_iff] at hz
        have hT : (a, z) ∈ tubeDomain high c :=
          ⟨ha, mem_closedBall_zero_iff.2 (hz.trans (by norm_num))⟩
        have h0 := (F.lowerGap_eq_zero_iff hψ hsN).2 hs
        rw [F.lowerGap_polygonColumn hψ hT, sub_eq_zero] at h0
        simp only at h0
        rcases ha.1.eq_or_lt with rfl | hpos
        · refine F.exists_gapChart_collar hψ ?_
          have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => (capExtend_neg hc h).ne h0
          rcases hhalf.eq_or_lt with h | h
          · exact h.symm
          rw [capExtend_of_le hhalf, floorHeight_of_half_lt hc h] at h0
          exact absurd h0 (capHeight_mem hc h).1.ne'
        obtain ⟨e, hes, hee⟩ := F.exists_tubeChart hψ
        let σ : ℝ × ℂ ≃ₜ ℂ × ℝ :=
          { toFun := fun p => (p.2, capExtend c ‖p.2‖ - p.1)
            invFun := fun p => (capExtend c ‖p.1‖ - p.2, p.1)
            left_inv := fun p => by simp
            right_inv := fun p => by simp
            continuous_toFun := continuous_snd.prodMk
              (((continuous_capExtend c).comp continuous_snd.norm).sub continuous_fst)
            continuous_invFun := (((continuous_capExtend c).comp continuous_fst.norm).sub
              continuous_snd).prodMk continuous_fst }
        have hmem : (a, z) ∈ e.source := by
          rw [hes]
          exact ⟨⟨hpos, F.f_polygonColumn hψ (a := (a, z)) ⟨ha.1, ha.2.trans_lt hlid.2⟩
            (hz.trans (by norm_num)) ▸ hsN⟩, mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))⟩
        refine ⟨e.symm.trans (σ.toOpenPartialHomeomorph.trans
          (((Complex.orthonormalBasisOneI.repr.toHomeomorph).toOpenPartialHomeomorph.trans
            euclideanToHalfSpace).prod (OpenPartialHomeomorph.refl ℝ))), ?_, fun x hx => ?_,
          fun x hx => ?_⟩
        · have he := hee _ hmem
          simp [euclideanToHalfSpace, ← he, e.map_source hmem, g]
        · have hxs := hes ▸ e.map_target hx.1
          rw [mem_ofPred_eq, ← e.right_inv hx.1, hee _ (e.map_target hx.1),
            F.f_polygonColumn hψ ⟨hxs.1.1.le, hxs.1.2.trans hlid.2⟩
              (mem_ball_zero_iff.1 hxs.2).le]
          exact hxs.1.2
        · have hxs := hes ▸ e.map_target hx.1
          have : lowerGap W f δ high c Θ ψ x = (σ (e.symm x)).2 := by
            conv_lhs => rw [← e.right_inv hx.1, hee _ (e.map_target hx.1)]
            exact F.lowerGap_polygonColumn hψ
              ⟨Ioo_subset_Icc_self hxs.1, ball_subset_closedBall hxs.2⟩
          simp [this]
      · have hKc : IsClosed K :=
          ((isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) (11 / 16))).image_of_continuousOn
            ((F.continuousOn_tubeDomain hψ).mono
              (prod_mono Subset.rfl (closedBall_subset_closedBall (by norm_num))))).isClosed
        have hgap : ∀ x, x ∉ K → lowerGap W f δ high c Θ ψ x = c - f x := fun x hx => by
          by_cases hm : x ∈ g '' tubeDomain high c
          swap; · exact lowerGap_of_notMem hm
          obtain ⟨b, hb, rfl⟩ := hm
          have hbz : 11 / 16 < ‖b.2‖ := not_le.1 fun h =>
            hx ⟨b, ⟨hb.1, mem_closedBall_zero_iff.2 h⟩, rfl⟩
          rw [F.lowerGap_polygonColumn hψ hb, capExtend_of_le (by linarith),
            floorHeight_of_le hc.le (by linarith),
            F.f_polygonColumn hψ ⟨hb.1.1, hb.1.2.trans_lt hlid.2⟩ (mem_closedBall_zero_iff.1 hb.2)]
        have hfs : f s = c := by
          have := hgap s hsK
          rw [(F.lowerGap_eq_zero_iff hψ hsN).2 hs] at this
          linarith
        have hdf : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f s ≠ 0 := fun h0 => F.field_middle hfs
          ((F.eq_zero_iff s).2 (.inr
          ⟨F.height.contMDiff.contMDiffAt.mdifferentiableAt (by simp), h0⟩))
        obtain ⟨Φ, hsΦ, -, -, -, hΦ⟩ :=
          Sutured.exists_levelChart F.height.contMDiff (F.middle_mem_interior hfs) hdf
        set O := {q | f q < lidHeight high c} ∩ Kᶜ
        have hO : IsOpen O := hN.inter hKc.isOpen_compl
        refine ⟨(Φ.restrOpen O hO).trans ((Homeomorph.prodComm ℝ ℂ).toOpenPartialHomeomorph.trans
          (((Complex.orthonormalBasisOneI.repr.toHomeomorph).toOpenPartialHomeomorph.trans
            euclideanToHalfSpace).prod (Homeomorph.subLeft c).toOpenPartialHomeomorph)),
          ?_, fun x hx => hx.1.2.1, fun x hx => ?_⟩
        · simp [O, hsΦ, euclideanToHalfSpace, hsK, hsN]
        · have e : (Φ x).1 = f x := hΦ x hx.1.1
          simp [e, hgap x hx.1.2.2]
  rw [← F.lowerPart_eq_gap hψ] at h1
  refine ⟨h1, Set.ext fun q => ?_⟩
  have hmb : ∀ x : W.carrier, x ∈ manifoldBoundary 3 W.carrier ↔ f x = 0 := fun x => by
    refine ⟨fun hb => ((F.height.nonneg x).antisymm (not_lt.1 fun hlt => hb
      ((Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) x).1
        ((F.height.isInteriorPoint_iff _).2 hlt)))).symm, fun h0 hi => ?_⟩
    have := (F.height.isInteriorPoint_iff _).1
      ((Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) x).2 hi)
    linarith
  have key : ∀ (A : Set W.carrier) (hA : A = {q | q ∈ {q | f q < lidHeight high c} ∧
      0 ≤ lowerGap W f δ high c Θ ψ q}) (x : A),
      x ∈ manifoldBoundary 3 A ↔ (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∨ f x = 0 := by
    rintro A rfl x
    rw [h2 x, hmb]
  have hzero : ∀ x, f x = 0 → x ∈ lowerPart W f δ c Θ ψ →
      x ∈ column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ := fun x hx hm => by
    obtain ⟨s, hs, rfl⟩ := F.height.exists_inCollar (x := x) (by rw [hx]; exact F.height.pos)
    have hcol : column W f δ c Θ 0 s.2 = W.inCollar s := by
      rw [column, if_pos F.height.pos]
      refine congrArg (fun u => W.inCollar (u, s.2)) ?_
      rw [← hx, ← hs]
      exact Manifold.halfLineMk_coord s.1
    exact ⟨s.2, fun hin => hm.2 ⟨(0, s.2), ⟨⟨le_rfl, hc.le⟩, .inl hin⟩, hcol⟩, hcol⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (key _ (F.lowerPart_eq_gap hψ) x).1 hx with h | h
    · exact .inl h
    · exact .inr (hzero _ h x.2)
  · rintro (hq | ⟨y, hy, rfl⟩)
    · have hq' : q ∈ lowerPart W f δ c Θ ψ :=
        (upperPart_inter_lowerPart (F := F) hψ).ge hq |>.2
      exact ⟨⟨q, hq'⟩, (key _ (F.lowerPart_eq_gap hψ) _).2 (.inl hq), rfl⟩
    · have hmem : column W f δ c Θ 0 y ∈ lowerPart W f δ c Θ ψ := by
        rw [F.lowerPart_eq_gap hψ]
        have hf0 : f (column W f δ c Θ 0 y) = 0 :=
          F.f_column (a := (0, y)) (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩)
        refine ⟨show f _ < _ by rw [hf0]; linarith [hlid.1], ?_⟩
        by_cases hm : column W f δ c Θ 0 y ∈ g '' tubeDomain high c
        swap; · rw [lowerGap_of_notMem hm, hf0]; linarith
        obtain ⟨⟨a, z⟩, ha, e⟩ := hm
        have hz := mem_closedBall_zero_iff.1 ha.2
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ ψ (Z.planePoint z) = y := Prod.ext_iff.1
          (F.injOn_column (polygonColumn_mem_domain hψ (a := (a, z))
            ⟨ha.1.1, ha.1.2.trans_lt hlid.2⟩ hz)
            (show ((0 : ℝ), y) ∈ _ from .inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩) e)
        rw [← e, F.lowerGap_polygonColumn hψ ha, sub_nonneg]
        have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩
        rw [capExtend_of_le hhalf]
        exact (floorHeight_mem hc _).1
      exact ⟨⟨_, hmem⟩, (key _ (F.lowerPart_eq_gap hψ) _).2
        (.inr (F.f_column (a := (0, y)) (.inl ⟨le_rfl, F.height.pos.trans F.height.lt_low⟩))), rfl⟩

/-- **So is the straightened part**, with its face as boundary. -/
theorem isManifold_straightPart :
    IsTopologicalManifoldWithBoundary 3 (straightPart W f δ high c Θ ψ) ∧
      Subtype.val '' manifoldBoundary 3 (straightPart W f δ high c Θ ψ) =
        straightFace W f δ c Θ ψ := by
  obtain ⟨h1, h2⟩ := F.isManifold_lowerPart hψ
  obtain ⟨Q, hQ, -, -⟩ := F.exists_homeomorph_straightPart hψ
  refine ⟨h1.of_homeomorph Q.symm, Set.ext fun q => ⟨?_, fun hq => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hQ x, ← h2]
    exact mem_image_of_mem _ ((image_manifoldBoundary Q).le (mem_image_of_mem Q hx))
  · have hmem : q ∈ straightPart W f δ high c Θ ψ := F.straightFace_subset hψ hq
    have hb := (hQ ⟨q, hmem⟩).1 hq
    rw [← h2] at hb
    obtain ⟨y, hy, hye⟩ := hb
    obtain rfl : y = Q ⟨q, hmem⟩ := Subtype.ext hye
    obtain ⟨x, hx, hxe⟩ := (image_manifoldBoundary Q).ge hy
    exact ⟨x, hx, congrArg Subtype.val (Q.injective hxe)⟩

end IsMiddleFlow

end BorderedFloer
