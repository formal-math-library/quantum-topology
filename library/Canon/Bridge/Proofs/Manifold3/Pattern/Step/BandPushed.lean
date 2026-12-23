/-
The band above which the triangulation at the spots is placed.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.BandSpots
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.LiftedBand
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.PushedDrawing

/-!
# A pushed triangulation

The band of a triangulation with a band lifts to the universal cover, and the triangulation at its
spots lifts with it: a lifted spot lies at its time in the bottom of one lifted square, and the
next one forward from it.  The places of the stage are at corners and the traces are straight in
the band, so this is a band along the rim above which the fine pattern is placed.

## Main definitions and results

* `Manifold3.Pattern.Cut.BandTriangulation.liftedFoot`: the square of a lifted spot.
* `Manifold3.Pattern.Cut.BandTriangulation.pushed`: **the pushed triangulation**.
-/

noncomputable section

open Set Topology TopManifold FinePattern
open AbstractSimplicialComplex (closedFace)
open scoped Pointwise

namespace Manifold3.Pattern.Cut.BandTriangulation

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [DecidableEq G]
  [MulAction G F] {D : SimpleGraph F} {c : Cut m m'} {st : Stage m p G D}
  (M : c.BandTriangulation st.placeMarks)
  (S₁ : LiftedSurface c.C st.deck (cliqueComplex M.graph) M.e)
  (S : LiftedSurface c.C st.deck M.triangulation.K M.triangulation.e)
  (hp : Canon.IsUniversalCover p)

/-- The lifted band. -/
abbrev liftedCollar : Collar (liftGraph S₁.bandCocycle)
    (fun y : G × M.Corner => (y.1, M.cornerVertex y.2)) (M.collar.liftedNext S₁.bandCocycle) :=
  M.collar.lift S₁.bandCocycle

/-- The chart of the lifted band. -/
abbrev liftedChart (x : G × M.Corner) (z : ℝ × ℝ) : W :=
  (S₁.bandBase hp).bandChart (M.liftedCollar S₁) x z

omit [DecidableEq G] in
/-- A point of a square lies on the surface below. -/
theorem square_mem (x : M.Corner) {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    M.collar.square x z ∈ (cliqueComplex M.graph).stdRealization :=
  (stdRealization_cliqueComplex M.graph).symm.subset (M.collar.square_mem_body x hz)

/-- A time of the bottom. -/
theorem bottom_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (r, (0 : ℝ)) ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨hr, le_rfl, zero_le_one⟩

/-- The chart lies over the square. -/
theorem proj_liftedChart (g : G) (x : M.Corner) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    p (M.liftedChart S₁ hp (g, x) (r, t)) =
      M.e ⟨M.collar.square x (r, t / 2),
        M.square_mem x ⟨hr, by linarith [ht.1], by linarith [ht.2]⟩⟩ :=
  (S₁.proj_bandChart hp M.collar (g, x) (r, t) ht).trans (congrArg (fun z => (M.e z : X))
    (Subtype.ext (M.collar.square_eq_strip x (z := (r, t / 2))
      ⟨hr, by linarith [ht.1], by linarith [ht.2]⟩).symm))

/-- The bottom is read once before the end of a square. -/
theorem liftedChart_inj {x x' : G × M.Corner} {r r' : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (hr' : r' ∈ Ico (0 : ℝ) 1)
    (h : M.liftedChart S₁ hp x (r, 0) = M.liftedChart S₁ hp x' (r', 0)) : x = x' ∧ r = r' := by
  set B := M.liftedCollar S₁
  have hbody : ∀ (y : G × M.Corner) (s : ℝ), B.strip y (s, 0 / 2) ∈
      body (cliques (liftGraph S₁.bandCocycle)) := fun y s => B.square_mem_body _
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂, -⟩ := (B.strip_eq_iff x (z := (r, 0 / 2)) (z' := (r', 0 / 2))
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1
      ((S₁.bandBase hp).injOn (hbody x r) (hbody x' r') h)
  have hf : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → ⌊s⌋ = 0 := fun hs =>
    Int.floor_eq_iff.2 ⟨by simpa using hs.1, by simpa using hs.2⟩
  simp only [hf hr, hf hr', zpow_zero, Equiv.Perm.one_apply, Int.fract, Int.cast_zero,
    sub_zero] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Over a spot lies a point of the bottom of a lifted square. -/
theorem exists_shift_spot [LocallyPathConnectedSpace W] (s : M.collar.Spot) :
    ∃ h : G, M.liftedChart S₁ hp (h, s.1) (M.collar.spotTime s, 0) =
      S.pointAt (1, M.collar.spotVertex M.truncation s) := by
  have hr := Ico_subset_Icc_self (M.collar.spotTime_mem s)
  have hproj : p (S.pointAt (1, M.collar.spotVertex M.truncation s)) =
      p (M.liftedChart S₁ hp (1, s.1) (M.collar.spotTime s, 0)) := by
    rw [M.proj_liftedChart S₁ hp 1 s.1 hr ⟨le_rfl, zero_le_one⟩]
    refine ((st.deck 1).2 _).trans ((S.proj_point _).trans
      ((M.coe_e_spotVertex s (M.square_mem s.1 (bottom_mem hr))).trans ?_))
    exact congrArg (fun z => (M.e z : X)) (Subtype.ext (by
      show M.collar.square _ _ = M.collar.square _ _
      rw [zero_div]))
  have := hp.simplyConnectedSpace
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap hproj
  refine ⟨st.deck.symm δ * 1, ?_⟩
  rw [liftedChart, liftedCollar, S₁.bandChart_smul hp M.collar _ 1 s.1 _ ⟨le_rfl, zero_le_one⟩,
    st.deck.apply_symm_apply]
  exact hδ

variable [LocallyPathConnectedSpace W]

/-- The square of a lifted spot. -/
def liftedFoot (y : G × M.collar.Spot) : G × M.Corner :=
  (y.1 * (M.exists_shift_spot S₁ S hp y.2).choose, y.2.1)

/-- **A lifted spot is at its time in the bottom of its square.** -/
theorem rimPoint_spot (y : G × M.collar.Spot) :
    S.rimPoint (M.collar.spotVertex M.truncation) y =
      M.liftedChart S₁ hp (M.liftedFoot S₁ S hp y) (M.collar.spotTime y.2, 0) := by
  have h := S.rimPoint_smul (b := M.collar.spotVertex M.truncation) y.1 ((1 : G), y.2)
  rw [mul_one, Prod.mk.eta] at h
  rw [h, liftedFoot, liftedChart, liftedCollar, S₁.bandChart_smul hp M.collar y.1 _ y.2.1 _
    ⟨le_rfl, zero_le_one⟩]
  exact congrArg _ (M.exists_shift_spot S₁ S hp y.2).choose_spec.symm

/-- **The arc from a lifted spot** is the bottom up to the time of the next. -/
theorem rimArc_spot_and_end [T2Space W] [T2Space X]
    (y : G × M.collar.Spot) :
    S.rimArc M.isBoundary y = M.liftedChart S₁ hp (M.liftedFoot S₁ S hp y) ''
        (Icc (M.collar.spotTime y.2) (M.collar.spotStop y.2) ×ˢ {0}) ∧
      S.rimPoint (M.collar.spotVertex M.truncation) (liftNext M.isBoundary S.isCocycle y) =
        M.liftedChart S₁ hp (M.liftedFoot S₁ S hp y) (M.collar.spotStop y.2, 0) := by
  obtain ⟨g, s⟩ := y
  let I := Icc (M.collar.spotTime s) (M.collar.spotStop s)
  let v := M.collar.spotVertex M.truncation
  let k : G := (M.exists_shift_spot S₁ S hp s).choose
  have hlt := M.collar.spotTime_lt_stop s
  have hI : ∀ t ∈ I, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨(M.collar.spotTime_mem s).1.trans ht.1, ht.2.trans (M.collar.spotStop_mem s).2⟩
  let up : I → M.truncation.complex.stdRealization := fun t =>
    (M.collar.stretch M.truncation).symm
      ⟨M.collar.square s.1 (t.1, 0), M.square_mem s.1 (bottom_mem (hI t t.2))⟩
  have hup : Continuous up := by
    refine (M.collar.stretch M.truncation).symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (M.collar.continuousOn_square s.1).comp_continuous (by fun_prop)
      fun t => bottom_mem (hI t t.2)
  have hback : ∀ t : I,
      (M.collar.stretch M.truncation (up t) : M.Base → ℝ) = M.collar.square s.1 (t.1, 0) :=
    fun t => by rw [(M.collar.stretch M.truncation).apply_symm_apply]
  have hface : ∀ t : I, (up t : M.truncation.Vertex → ℝ) ∈
      closedFace {v s, v (M.collar.spotSucc s)} := fun t => by
    obtain ⟨z, hz, hzt⟩ := (M.collar.stretch_closedFace_spot M.truncation s).symm.subset
      (mem_image_of_mem (M.collar.square s.1) (show (t.1, (0 : ℝ)) ∈ _ from ⟨t.2, mem_singleton _⟩))
    have : up t = z := (M.collar.stretch M.truncation).injective
      (Subtype.ext ((hback t).trans hzt.symm))
    exact this ▸ hz
  let f : I → W := fun t =>
    S.edgeLift M.isBoundary s ⟨(up t : M.triangulation.Vertex → ℝ), hface t⟩
  let f' : I → W := fun t => M.liftedChart S₁ hp (k, s.1) (t.1, 0)
  have hf : Continuous f :=
    (S.continuous_edgeLift M.isBoundary s).comp ((continuous_subtype_val.comp hup).subtype_mk _)
  have hf' : Continuous f' :=
    ((S₁.bandBase hp).continuousOn_bandChart _ _).comp_continuous (by fun_prop)
      fun _ => ⟨mem_univ _, le_rfl, zero_le_one⟩
  have hproj : p ∘ f = p ∘ f' := funext fun t => by
    show p (S.edgeLift M.isBoundary s _) = p (M.liftedChart S₁ hp (k, s.1) (t.1, 0))
    rw [S.proj_edgeLift, M.proj_liftedChart S₁ hp k s.1 (hI t t.2) ⟨le_rfl, zero_le_one⟩]
    exact congrArg (fun z => (M.e z : X)) (Subtype.ext (by
      show (M.collar.stretch M.truncation (up t) : M.Base → ℝ) = M.collar.square s.1 (t.1, 0 / 2)
      rw [hback, zero_div]))
  have hcorner : ∀ (t : I) (i : M.collar.Spot) (hi : v i ∈
      ({v s, v (M.collar.spotSucc s)} : Finset M.triangulation.Vertex)),
      (M.collar.stretch M.truncation (M.truncation.complex.vertex (v i)) : M.Base → ℝ) =
        M.collar.square s.1 (t.1, 0) →
          f t = S.pointAt (S.shift (v s) (v i), v i) := fun t i hi h => by
    rw [← S.edgeLift_corner M.isBoundary s hi]
    show S.edgeLift M.isBoundary s _ = _
    refine congrArg (S.edgeLift M.isBoundary s) (Subtype.ext ?_)
    have : up t = M.truncation.complex.vertex (v i) := (M.collar.stretch M.truncation).injective
      (Subtype.ext ((hback t).trans h.symm))
    show (up t : M.truncation.Vertex → ℝ) = Pi.single (v i) 1
    rw [this, AbstractSimplicialComplex.coe_vertex]
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain heq : f = f' := hp.isCoveringMap.eq_of_comp_eq hf hf' hproj ⟨_, le_rfl, hlt.le⟩ (by
    rw [hcorner _ s (by simp) (M.collar.stretch_spotVertex M.truncation s), S.shift_self]
    exact (M.exists_shift_spot S₁ S hp s).choose_spec.symm)
  have hmove : ∀ z, z.2 ∈ Icc (0 : ℝ) 1 → M.liftedChart S₁ hp (M.liftedFoot S₁ S hp (g, s)) z =
      st.deck g • M.liftedChart S₁ hp (k, s.1) z := fun z hz =>
    S₁.bandChart_smul hp M.collar g k s.1 z hz
  constructor
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      have hq : (q : M.truncation.Vertex → ℝ) ∈ closedFace {v s, v (M.collar.spotSucc s)} := q.2
      let yq : M.truncation.complex.stdRealization :=
        ⟨_, AbstractSimplicialComplex.closedFace_subset_realization _
          (M.isBoundary.edge_mem s).1 hq⟩
      obtain ⟨⟨t, l⟩, ⟨ht, hl⟩, hty⟩ := (M.collar.stretch_closedFace_spot M.truncation s).subset
        (mem_image_of_mem (fun y => (M.collar.stretch M.truncation y : M.Base → ℝ))
          (show yq ∈ _ from hq))
      obtain rfl : l = 0 := hl
      have hyq : up ⟨t, ht⟩ = yq := (M.collar.stretch M.truncation).injective
        (Subtype.ext ((hback ⟨t, ht⟩).trans hty))
      have hq' : f ⟨t, ht⟩ = S.edgeLift M.isBoundary s q := congrArg (S.edgeLift M.isBoundary s)
        (Subtype.ext (show (up ⟨t, ht⟩ : M.truncation.Vertex → ℝ) = _ from
          congrArg Subtype.val hyq))
      refine ⟨(t, 0), ⟨ht, mem_singleton _⟩, ?_⟩
      rw [hmove _ ⟨le_rfl, zero_le_one⟩, ← hq', heq]
    · rintro _ ⟨⟨t, l⟩, ⟨ht, hl⟩, rfl⟩
      obtain rfl : l = 0 := hl
      refine ⟨f ⟨t, ht⟩, ⟨_, rfl⟩, ?_⟩
      show st.deck g • f ⟨t, ht⟩ = _
      rw [hmove _ ⟨le_rfl, zero_le_one⟩, heq]
  · rw [hmove _ ⟨le_rfl, zero_le_one⟩]
    show _ = st.deck g • f' ⟨_, hlt.le, le_rfl⟩
    rw [← heq, hcorner _ (M.collar.spotSucc s) (by simp) ?_]
    · refine Eq.trans ?_ ((S.rimPoint_smul (b := v) g
        (liftNext M.isBoundary S.isCocycle (1, s))).trans ?_) <;>
        simp [liftNext, LiftedSurface.rimPoint, v]
    rw [M.collar.stretch_spotVertex, M.collar.spotSucc_apply]
    rcases M.collar.spotNext_cases s with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩
    · rw [h₁, h₂]
    · rw [h₂, h₃]
      show _ = M.collar.square s.1 (M.collar.spotStop s, 0)
      rw [h₁, M.collar.square_right s.1 ⟨le_rfl, zero_le_one⟩]

/-- Over a point of the truncation the push is at the point it is mapped to. -/
theorem proj_pushMap_truncation {y : M.truncation.complex.stdRealization} {w : W}
    (hw : p w = M.triangulation.e y) :
    p ((S₁.bandBase hp).pushMap (M.liftedCollar S₁) w) = M.e (M.truncation.map y) := by
  rw [S₁.proj_pushMap hp M.collar (hw ▸ Subtype.prop _ : p w ∈ c.C.surface)]
  refine congrArg (fun z => (M.e z : X)) (Subtype.ext ?_)
  rw [show (⟨p w, _⟩ : c.C.surface) = M.e (M.collar.stretch M.truncation y) from
    Subtype.ext hw, M.e.symm_apply_apply]
  exact M.collar.shrink_stretch M.truncation y

/-- The traces of the cut space on the surface, seen from the cover. -/
theorem image_traces :
    p '' ((S₁.bandBase hp).pushMap (M.liftedCollar S₁) ''
          (p ⁻¹' (Subtype.val '' (M.triangulation.e '' complexPart M.triangulation.T))) ∪
        ⋃ y ∈ {y : G × M.collar.Spot |
            ∃ t ∈ M.triangulation.T, M.collar.spotVertex M.truncation y.2 ∈ t},
          M.liftedChart S₁ hp (M.liftedFoot S₁ S hp y) ''
            ((fun t : ℝ => (t * M.collar.spotTime y.2, t)) '' Icc 0 1)) =
      Subtype.val '' (M.e '' complexPart M.T) := by
  have hdata := M.complexPart_T_eq
  have hpush : ∀ (y : M.truncation.complex.stdRealization) (w : W),
      p w = M.triangulation.e y →
      p ((S₁.bandBase hp).pushMap (M.liftedCollar S₁) w) = M.e (M.truncation.map y) :=
    fun y w hw => M.proj_pushMap_truncation S₁ hp hw
  have hgerm : ∀ (g : G) (s : M.collar.Spot) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      ∃ h, p (M.liftedChart S₁ hp (M.liftedFoot S₁ S hp (g, s)) (t * M.collar.spotTime s, t)) =
        M.e ⟨M.collar.square s.1 (t * M.collar.spotTime s, t / 2), h⟩ := fun g s t ht =>
    ⟨_, M.proj_liftedChart S₁ hp _ _
      ⟨mul_nonneg ht.1 (M.collar.spotTime_mem s).1,
        (mul_le_one₀ ht.2 (M.collar.spotTime_mem s).1 (M.collar.spotTime_mem s).2.le)⟩ ht⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz | hz, rfl⟩
    · obtain ⟨w, ⟨_, ⟨y, hy, rfl⟩, hyw⟩, rfl⟩ := hz
      obtain ⟨q, hq, hqe⟩ := hdata.symm.subset (.inl (mem_image_of_mem _ hy))
      exact ⟨_, mem_image_of_mem _ hq,
        ((hpush y w hyw.symm).trans (congrArg (fun z => (M.e z : X))
          (Subtype.ext hqe.symm))).symm⟩
    · obtain ⟨⟨g, s⟩, hs, _, ⟨t, ht, rfl⟩, rfl⟩ := mem_iUnion₂.1 hz
      obtain ⟨q, hq, hqe⟩ := hdata.symm.subset
        (.inr (mem_iUnion₂.2 ⟨s, hs, mem_image_of_mem _ (mem_image_of_mem _ ht)⟩))
      obtain ⟨h, he⟩ := hgerm g s t ht
      exact ⟨_, mem_image_of_mem _ hq, (he.trans (congrArg (fun z => (M.e z : X))
        (Subtype.ext hqe.symm))).symm⟩
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rcases hdata.subset (mem_image_of_mem _ hq) with ⟨y, hy, hyq⟩ | hz
    · obtain ⟨w, hw⟩ := hp.surjective (M.triangulation.e y : X)
      exact ⟨_, .inl (mem_image_of_mem _ ⟨_, mem_image_of_mem _ hy, hw.symm⟩),
        (hpush y w hw).trans (congrArg (fun z => (M.e z : X)) (Subtype.ext hyq))⟩
    · obtain ⟨s, hs, _, ⟨t, ht, rfl⟩, htq⟩ := mem_iUnion₂.1 hz
      obtain ⟨h, he⟩ := hgerm 1 s t ht
      exact ⟨_, .inr (mem_iUnion₂.2 ⟨(1, s), hs, mem_image_of_mem _ (mem_image_of_mem _ ht)⟩),
        he.trans (congrArg (fun z => (M.e z : X)) (Subtype.ext htq))⟩

variable [T2Space X] [T2Space W] [LocallyCompactSpace W] [CompactSpace X]
  (hX : IsTopologicalManifold 3 X)

/-- **The pushed triangulation.** -/
def pushed : Triangulation.Pushed M.triangulation S M.isBoundary hp where
  Base := G × M.Base
  decEq := inferInstance
  graph := liftGraph S₁.bandCocycle
  Corner := G × M.Corner
  cornerVertex y := (y.1, M.cornerVertex y.2)
  succ := M.collar.liftedNext S₁.bandCocycle
  collar := M.liftedCollar S₁
  base := S₁.bandBase hp
  locallyFinite := S₁.locallyFiniteCells_bandBase hp
  support_base := S₁.support_bandBase hp
    ((c.witness.1.isTopologicalManifold hX).of_homeomorph M.e.symm)
  foot := M.liftedFoot S₁ S hp
  time y := M.collar.spotTime y.2
  stop y := M.collar.spotStop y.2
  time_mem y := M.collar.spotTime_mem y.2
  exists_seat := fun ⟨g, x⟩ =>
    ⟨(g * (M.exists_shift_spot S₁ S hp (M.collar.seat x)).choose⁻¹, M.collar.seat x),
      Prod.ext (inv_mul_cancel_right _ _) rfl, M.collar.spotTime_seat x⟩
  rimPoint_eq := M.rimPoint_spot S₁ S hp
  rimArc_eq y := (M.rimArc_spot_and_end S₁ S hp y).1
  next_cases y := by
    refine ⟨M.collar.spotTime_lt_stop y.2, ?_⟩
    have hn : (liftNext M.isBoundary S.isCocycle y).2 = M.collar.spotNext y.2 := rfl
    have e := (M.rimPoint_spot S₁ S hp (liftNext M.isBoundary S.isCocycle y)).symm.trans
      (M.rimArc_spot_and_end S₁ S hp y).2
    rw [hn] at e
    rcases M.collar.spotNext_cases y.2 with ⟨-, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · refine .inl ⟨(M.liftedChart_inj S₁ hp (M.collar.spotTime_mem _) ?_ e).1, ?_⟩
      · exact ⟨(M.collar.spotStop_mem y.2).1, h₃⟩
      · rw [hn, h₂]
    · refine .inr ⟨h₁, ?_, by rw [hn, h₃]⟩
      rw [h₃, h₁, show ((1 : ℝ), (0 : ℝ)) = (0 + ((1 : ℤ) : ℝ), 0) by simp] at e
      rw [liftedChart, liftedChart, ← Drawing.bandChart_shift, zpow_one] at e
      exact (M.liftedChart_inj S₁ hp ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩ e).1
  act g x := (g * x.1, x.2)
  chart_act g x z hz := S₁.bandChart_smul hp M.collar g x.1 x.2 z hz
  foot_mul g y := Prod.ext (mul_assoc g y.1 _) rfl
  time_mul _ _ := rfl
  push_smul g z hz := S₁.pushMap_smul hp M.collar g hz
  time_place := by
    rintro ⟨g, s⟩ u hu
    show M.collar.spotTime s = 0
    have hr := Ico_subset_Icc_self (M.collar.spotTime_mem s)
    have hpe := (congrArg p (M.rimPoint_spot S₁ S hp (g, s))).trans
      (M.proj_liftedChart S₁ hp _ _ hr ⟨le_rfl, zero_le_one⟩)
    have hrim : p (S.rimPoint (M.collar.spotVertex M.truncation) (g, s)) ∈
        c.C.surface ∩ boundary 3 X := by
      have hps : p (S.rimPoint (M.collar.spotVertex M.truncation) (g, s)) = M.triangulation.e
          (M.triangulation.K.vertex (M.collar.spotVertex M.truncation s)) :=
        ((st.deck g).2 _).trans (S.proj_point _)
      refine Eq.mpr (congrArg (· ∈ c.C.surface ∩ boundary 3 X) hps)
        (M.triangulation.mem_rim M.rim_spots (y := s) ?_)
      rw [AbstractSimplicialComplex.coe_vertex]
      exact AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self _ _)
    obtain ⟨i, hi⟩ := M.marks_mem ⟨⟨_, mem_iUnion.2 ⟨u, hu⟩, rfl⟩, hrim⟩
    obtain ⟨_, ⟨q, ⟨x, hq⟩, rfl⟩, hqi⟩ := M.rim_eq.symm.subset hrim
    have hqi' : q = (cliqueComplex M.graph).vertex i :=
      M.e.injective (Subtype.ext (hqi.trans hi.symm))
    obtain ⟨x', rfl⟩ : ∃ x', M.cornerVertex x' = i := by
      have := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hq (i := i)
        (by simp [hqi', AbstractSimplicialComplex.coe_vertex])
      rcases Finset.mem_insert.1 this with e | e
      exacts [⟨x, e.symm⟩, ⟨_, (Finset.mem_singleton.1 e).symm⟩]
    have hsq := congrArg Subtype.val (M.e.injective (Subtype.ext (hi.trans hpe)))
    rw [AbstractSimplicialComplex.coe_vertex] at hsq
    have hx' : M.collar.square x' ((0 : ℝ), (0 : ℝ)) = Pi.single (M.cornerVertex x') 1 := by
      rw [M.collar.square_left x' ⟨le_rfl, zero_le_one⟩]; simp
    simp only [zero_div] at hsq
    rw [← hx'] at hsq
    rcases (M.collar.square_eq_iff _ (bottom_mem ⟨le_rfl, zero_le_one⟩) (bottom_mem hr)).1 hsq
      with ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    · exact (Prod.mk.inj e).1.symm
    · exact absurd e zero_ne_one
    · exact absurd e (M.collar.spotTime_mem s).2.ne
  traces_eq := by
    rw [M.traces_eq]
    exact congrArg (fun A => _ ∪ c.q ⁻¹' A) (M.image_traces S₁ S hp).symm
  vertices_eq := by
    intro z hz
    obtain ⟨i, hi⟩ := M.vertices_mem hz
    by_cases hib : i ∈ range M.cornerVertex
    · obtain ⟨x, rfl⟩ := hib
      have hproj : p z = p (M.liftedChart S₁ hp (1, x) (0, 0)) := by
        rw [M.proj_liftedChart S₁ hp 1 x ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩, ← hi]
        refine congrArg (fun z => (M.e z : X)) (Subtype.ext ?_)
        show _ = M.collar.square x ((0 : ℝ), (0 : ℝ) / 2)
        rw [AbstractSimplicialComplex.coe_vertex, zero_div,
          M.collar.square_left x ⟨le_rfl, zero_le_one⟩]
        simp
      have := hp.simplyConnectedSpace
      obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap hproj
      set y : G × M.collar.Spot := (st.deck.symm δ *
        (M.exists_shift_spot S₁ S hp (M.collar.seat x)).choose⁻¹, M.collar.seat x)
      refine .inr ⟨y, M.collar.spotTime_seat x, ?_⟩
      rw [M.rimPoint_spot S₁ S hp, show M.liftedFoot S₁ S hp y = (st.deck.symm δ * 1, x) from
        Prod.ext ((inv_mul_cancel_right _ _).trans (mul_one _).symm) rfl,
        show M.collar.spotTime y.2 = 0 from M.collar.spotTime_seat x, liftedChart, liftedCollar,
        S₁.bandChart_smul hp M.collar _ 1 x _ ⟨le_rfl, zero_le_one⟩, st.deck.apply_symm_apply]
      exact hδ
    · obtain ⟨k, hk⟩ := M.truncation.exists_vertex i fun h => hib (by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
        exact ⟨x, hx⟩)
      have hkb : k ∉ range (M.collar.spotVertex M.truncation) := by
        rintro ⟨s, rfl⟩
        obtain ⟨x, hx⟩ := M.collar.edgeAt_fst s.1 s.2.1
        have := congrFun ((congrArg Subtype.val hk).symm.trans
          (M.collar.pos_spotVertex M.truncation s)) (M.collar.spotEdge s).1
        have hne : (M.collar.spotEdge s).1 ≠ (M.collar.spotEdge s).2 := fun e =>
          M.collar.edgeAt_snd s.1 s.2.2.le (e ▸ ⟨x, hx⟩)
        have hi' : (M.collar.spotEdge s).1 ≠ i := fun e => hib ⟨x, hx.trans e⟩
        rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.crossPoint_apply,
          if_pos rfl, if_neg hne, Pi.single_eq_of_ne hi'] at this
        norm_num at this
      have hw : p (S.pointAt (1, k)) = M.triangulation.e (M.triangulation.K.vertex k) :=
        ((st.deck 1).2 _).trans (S.proj_point k)
      have hsurf : p (S.pointAt (1, k)) ∈ c.C.surface := hw ▸ Subtype.prop _
      have hproj : p z = p ((S₁.bandBase hp).pushMap (M.liftedCollar S₁) (S.pointAt (1, k))) := by
        rw [S₁.proj_pushMap hp M.collar hsurf, ← hi]
        refine congrArg (fun z => (M.e z : X)) (Subtype.ext ?_)
        rw [show (⟨p _, _⟩ : c.C.surface) =
          M.e (M.collar.stretch M.truncation (M.truncation.complex.vertex k)) from Subtype.ext hw,
          M.e.symm_apply_apply]
        exact (congrArg Subtype.val hk).symm.trans (M.collar.shrink_stretch M.truncation _).symm
      have := hp.simplyConnectedSpace
      obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap hproj
      refine .inl ⟨(st.deck.symm δ, k), hkb, ?_⟩
      rw [show S.pointAt (st.deck.symm δ, k) = st.deck (st.deck.symm δ) • S.pointAt (1, k) by
          simp [LiftedSurface.pointAt],
        S₁.pushMap_smul hp M.collar _ hsurf, st.deck.apply_symm_apply]
      exact hδ

end Manifold3.Pattern.Cut.BandTriangulation

end
