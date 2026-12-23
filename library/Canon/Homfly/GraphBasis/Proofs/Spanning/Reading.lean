/-
A graph read in the chart of another graph, up to the marked points.
-/
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramTransport
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Homfly.GraphBasis.Proofs.Spanning.EndReading
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# A graph read in another chart

A graph of a filling whose inner points are in the image of an open part of the chart of another
graph, which reaches the marked points, is drawn in this chart by a smooth map of space that is
smooth up to the face.

## Main results

* `SkeinStructure.GraphBasis.exists_reading`: the map of space.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing DGGPR.Spanning RibbonGraphB
  RibbonGraphB.Diagram Set Filter Metric

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}

/-- A graph of a filling has no point on the bottom face. -/
theorem bottom_pts_eq_empty (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) :
    T.bottom.pts = ∅ :=
  eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨p, hp, -⟩ := T.bottom_end a ha
    exact hp.elim

/-- **The reading.** A map of space draws `T` in the chart of `G` and carries its ends to those
of `G`. -/
theorem exists_reading (G T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W)
    (hG : G.nhd.Nonempty) (h : T.nhd.Nonempty) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hVG : V ⊆ G.nhd) (hVc : V ⊆ openCube)
    (hend : ∀ b ∈ G.top.pts, ∃ (Q : Set (ℝ × ℝ)) (δ : ℝ), IsOpen Q ∧ b.1 ∈ Q ∧ 0 < δ ∧
      ∀ q ∈ Q, ∀ z ∈ Ioo (1 - δ) 1, ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ V)
    (hT : ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ G.chart hG '' V) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Θ ∧ InjOn Θ T.diagram.support ∧
      (∀ x ∈ T.diagram.support, x ∈ openCube → Θ x ∈ V) ∧
      (∀ x ∈ T.diagram.support, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
        (fderiv ℝ Θ x (0, 0, 1))) ∧
      (∀ a ∈ T.top.pts, ∃ b ∈ G.top.pts, CarriesEnd Θ true a b) ∧
      (∀ b ∈ G.top.pts, ∃ a ∈ T.top.pts,
        Θ (a.1.1, a.1.2, level true) = (b.1.1, b.1.2, level true)) ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) (G.chart hG)
        ((innerFigure T.diagram.figure).map Θ) := by
  classical
  obtain ⟨εT, -, aT, haT, haTi, hasT, hgT, -⟩ := exists_topGerms T
  obtain ⟨εG, -, aG, haG, haGi, hasG, hgG, -⟩ := exists_topGerms G
  choose hT' GT hGT using hgT
  choose hG' GM hGM using hgG
  obtain ⟨hO, L, hL, hLs⟩ := exists_chartLift G T hG h hV hVG
  set O := T.nhd ∩ openCube ∩ T.chart h ⁻¹' (G.chart hG '' V)
  have hbG : ∀ i, aG i ∈ G.top.pts := fun i => haG ▸ mem_range_self i
  have haTm : ∀ i, aT i ∈ T.top.pts := fun i => haT ▸ mem_range_self i
  choose Q δ hQ hbQ hδ hQV using fun i => hend (aG i) (hbG i)
  have hE := fun i => exists_endLift (hG := hG) (h := h) (GT i) (GM i) hVG (hQ i) (hbQ i) (hδ i)
    (hQV i) hO hL hLs
  let E := fun i => (hE i).some
  have : Finite ↥S.marks := S.finite_marks.to_subtype
  -- a common height, and separated positions
  obtain ⟨η, hη, hvert, hplq, -⟩ := T.diagram.exists_nearFace true
  obtain ⟨r, hr0, hr1, hrE, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ i, (E i).start ≤ r) ∧ 1 - η < r := by
    have h1 : ∀ x < (1 : ℝ), ∀ᶠ r in 𝓝[<] (1 : ℝ), x < r := fun x hx =>
      nhdsWithin_le_nhds (Ioi_mem_nhds hx)
    obtain ⟨r, ⟨⟨h0, h2⟩, h3⟩, h4⟩ := (((h1 0 one_pos).and ((eventually_all.2 fun i =>
      h1 (E i).start (E i).start_mem.2))).and (h1 (1 - η) (by linarith [hη.1]))).and
        self_mem_nhdsWithin |>.exists
    exact ⟨r, h0, h4, fun i => (h2 i).le, h3⟩
  obtain ⟨ρ, hρ, hρdom, hρsep⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      (∀ i, closedBall (aT i).1 ρ ⊆ (E i).dom) ∧
      ∀ i j, i ≠ j → Disjoint (closedBall (aT i).1 ρ) (closedBall (aT j).1 ρ) := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, closedBall (aT i).1 ρ ⊆ (E i).dom :=
      eventually_all.2 fun i => nhdsWithin_le_nhds
        (eventually_closedBall_subset ((E i).isOpen_dom.mem_nhds (E i).mem_dom))
    have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
        Disjoint (closedBall (aT i).1 ρ) (closedBall (aT j).1 ρ) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ hne => absurd hij hne
      · have hd : 0 < dist (aT i).1 (aT j).1 := dist_pos.2 fun e => hij (haTi
          (T.top.position_injective _ (haTm i) _ (haTm j) e))
        filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with ρ hρ _
        exact closedBall_disjoint_closedBall (by linarith [hρ.2])
    obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h1, h2⟩
  -- the heights up to the face
  have hI : ∀ i, Ioo r 1 ⊆ Ioo (E i).start 1 := fun i => Ioo_subset_Ioo_left (hrE i)
  obtain ⟨m, hm⟩ := exists_between hr1
  have hk : ∀ i, ∃ k : ℝ → ℝ, ContDiffOn ℝ ∞ k (Ioi r) ∧ (∀ z, r < z → 0 < deriv k z) ∧
      k 1 = 1 ∧ (∀ z ≤ m, k z = (E i).height z) ∧
      (∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, k z = (E i).height z') ∧
      ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, (E i).height z = k z' := fun i => by
    refine exists_height_extension hr0.le hr1 ((E i).contDiffOn_height.mono (hI i))
      (fun z hz => (E i).height_deriv z (hI i hz))
      (fun z hz => (CGP.mem_nearLevel_iff.1 ((E i).height_mem z (hI i hz)).1).2.1)
      (fun w hw => ?_) hm
    have hmono : StrictMonoOn (E i).height (Ioo (E i).start 1) := strictMonoOn_of_deriv_pos
      (convex_Ioo _ _) (E i).contDiffOn_height.continuousOn fun z hz =>
        (E i).height_deriv z (interior_subset hz)
    obtain ⟨z, hz, hlt⟩ := (E i).height_sup (max w ((E i).height m))
      (max_lt hw (CGP.mem_nearLevel_iff.1 ((E i).height_mem m (hI i hm)).1).2.1)
    refine ⟨z, ⟨hm.1.trans (lt_of_not_ge fun hle => ?_), hz.2⟩, (le_max_left _ _).trans_lt hlt⟩
    exact (((le_max_right w ((E i).height m)).trans_lt hlt).trans_le
      (hmono.monotoneOn hz (hI i hm) hle)).false
  choose k hks hkd hk1 hkm hk' hk'' using hk
  have hkmono : ∀ i, StrictMonoOn (k i) (Ioi r) := fun i => strictMonoOn_of_deriv_pos
    (convex_Ioi r) (hks i).continuousOn fun z hz => hkd i z (interior_subset hz)
  -- the map on boxes round the segments and off them
  let Box : ↥S.marks → Set (ℝ × ℝ × ℝ) := fun i =>
    {x | (x.1, x.2.1) ∈ ball (aT i).1 ρ ∧ r < x.2.2}
  let F : ↥S.marks → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun i y =>
    (((E i).map (y.1, y.2.1)).1, ((E i).map (y.1, y.2.1)).2, k i y.2.2)
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => if hx : ∃ i, x ∈ Box i then F hx.choose x else L x
  have hBoxo : ∀ i, IsOpen (Box i) := fun i => (isOpen_ball.preimage (by fun_prop)).inter
    (isOpen_Ioi.preimage (f := fun x : ℝ × ℝ × ℝ => x.2.2) (by fun_prop))
  have huniq : ∀ x i j, x ∈ Box i → x ∈ Box j → i = j := fun x i j hi hj => by
    by_contra hne
    exact disjoint_left.1 (hρsep i j hne) (ball_subset_closedBall hi.1)
      (ball_subset_closedBall hj.1)
  have hΦbox : ∀ i, ∀ x ∈ Box i, Φ x = F i x := fun i x hx => by
    simp only [Φ, dif_pos (⟨i, hx⟩ : ∃ i, x ∈ Box i)]
    rw [huniq x _ i (Exists.choose_spec (⟨i, hx⟩ : ∃ i, x ∈ Box i)) hx]
  let low : ↥S.marks → Set (ℝ × ℝ × ℝ) := fun i =>
    {x | (x.1, x.2.1) ∉ closedBall (aT i).1 ρ ∨ x.2.2 < m}
  set N := O ∩ ⋂ i, low i
  have hNo : IsOpen N := hO.inter (isOpen_iInter_of_finite fun i =>
    (isClosed_closedBall.isOpen_compl.preimage (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1))
      (by fun_prop)).union (isOpen_Iio.preimage (f := fun x : ℝ × ℝ × ℝ => x.2.2) (by fun_prop)))
  have hΦN : ∀ x ∈ N, Φ x = L x := fun x hx => by
    by_cases hb : ∃ i, x ∈ Box i
    · obtain ⟨i, hi⟩ := hb
      have hzm : x.2.2 < m :=
        ((mem_iInter.1 hx.2 i).resolve_left fun hn => hn (ball_subset_closedBall hi.1))
      rw [hΦbox i x hi]
      exact (((E i).lift_eq _ (hρdom i (ball_subset_closedBall hi.1)) x.2.2
        (hI i ⟨hi.2, hzm.trans hm.2⟩)).2.trans (by simp only [F, hkm i _ hzm.le])).symm
    · simp only [Φ, dif_neg hb]
  set Nb := N ∪ ⋃ i, Box i
  have hFs : ∀ i, ContDiffOn ℝ ∞ (F i) (Box i) := fun i => by
    have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => (E i).map (y.1, y.2.1)) (Box i) :=
      (E i).contDiffOn_map.comp (by fun_prop) fun y hy => hρdom i (ball_subset_closedBall hy.1)
    have h2 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => k i y.2.2) (Box i) :=
      (hks i).comp (by fun_prop) fun y hy => hy.2
    exact (contDiff_fst.comp_contDiffOn h1).prodMk
      ((contDiff_snd.comp_contDiffOn h1).prodMk h2)
  have hevBox : ∀ i, ∀ x ∈ Box i, Φ =ᶠ[𝓝 x] F i := fun i x hx =>
    eventually_of_mem ((hBoxo i).mem_nhds hx) (hΦbox i)
  have hevN : ∀ x ∈ N, Φ =ᶠ[𝓝 x] L := fun x hx => eventually_of_mem (hNo.mem_nhds hx) hΦN
  have hΦs : ∀ x ∈ Nb, ContDiffAt ℝ ∞ Φ x := by
    rintro x (hx | hx)
    · exact (hL.contDiffAt (hO.mem_nhds hx.1)).congr_of_eventuallyEq (hevN x hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ((hFs i).contDiffAt ((hBoxo i).mem_nhds hi)).congr_of_eventuallyEq (hevBox i x hi)
  -- the points of the drawing
  have hface : ∀ x ∈ T.diagram.support, x ∈ openCube ∨ ∃ i, x = ((aT i).1.1, (aT i).1.2, 1) :=
    fun x hx => (DGGPR.mem_openCube_or_face T.diagram hx).imp_right fun ⟨top, a, ha, e⟩ => by
      cases top
      · simp [bottom_pts_eq_empty T] at ha
      · simp only [if_true, ← haT] at ha
        obtain ⟨i, rfl⟩ := ha
        exact ⟨i, by simpa [level] using e⟩
  have hseg : ∀ x ∈ T.diagram.support, x ∈ openCube → r < x.2.2 →
      ∃ i, (x.1, x.2.1) = (aT i).1 := fun x hx hc hz => by
    have hd : depth true x < η := by simp only [depth, outward, level, if_true]; linarith
    rcases hx with hx | hx
    · obtain ⟨ρ', s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨a, ha, e1, e2, -⟩ := hvert ρ' s hs hc hd
      simp only [if_true, ← haT] at ha
      obtain ⟨i, rfl⟩ := ha
      exact ⟨i, Prod.ext e1 e2⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact absurd hd (not_lt.2 (hplq c q hq))
  have hcase : ∀ x ∈ T.diagram.support,
      (∃ i, ∃ z, r < z ∧ z ≤ 1 ∧ x = ((aT i).1.1, (aT i).1.2, z)) ∨
        (x ∈ openCube ∧ x ∈ N ∧ ¬∃ i, ∃ z ∈ Ioo r 1, x = ((aT i).1.1, (aT i).1.2, z)) := by
    intro x hx
    rcases hface x hx with hc | ⟨i, rfl⟩
    swap
    · exact Or.inl ⟨i, 1, hr1, le_rfl, rfl⟩
    by_cases hA : ∃ i, ∃ z ∈ Ioo r 1, x = ((aT i).1.1, (aT i).1.2, z)
    · obtain ⟨i, z, hz, rfl⟩ := hA
      exact Or.inl ⟨i, z, hz.1, hz.2.le, rfl⟩
    · refine Or.inr ⟨hc, ⟨⟨⟨T.support_subset_nhd ⟨hx, hc⟩, hc⟩, hT x ⟨hx, hc⟩⟩,
        mem_iInter.2 fun i => ?_⟩, hA⟩
      by_cases hz : x.2.2 < m
      · exact Or.inr hz
      · obtain ⟨j, hj⟩ := hseg x hx hc (hm.1.trans_le (not_lt.1 hz))
        refine absurd ⟨j, x.2.2, ⟨hm.1.trans_le (not_lt.1 hz), hc.2.2⟩, ?_⟩ hA
        rw [← hj]
  have hAbox : ∀ i z, r < z → ((aT i).1.1, (aT i).1.2, z) ∈ Box i := fun i z hz =>
    ⟨mem_ball_self hρ, hz⟩
  have hsub : T.diagram.support ⊆ Nb := fun x hx => by
    rcases hcase x hx with ⟨i, z, hz, -, rfl⟩ | ⟨-, hN', -⟩
    exacts [Or.inr (mem_iUnion.2 ⟨i, hAbox i z hz⟩), Or.inl hN']
  -- extended to space
  obtain ⟨c, hc, -, hc1, K, hK, hKN, hc0⟩ := Manifold.exists_contDiff_eq_one_near
    T.diagram.isCompact_support (hNo.union (isOpen_iUnion hBoxo)) hsub
  set Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => c x • Φ x
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ K
    · exact hc.contDiffAt.smul (hΦs x (hKN hx))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [Θ, hc0 y hy]
  have hevΘ : ∀ x ∈ T.diagram.support, Θ =ᶠ[𝓝 x] Φ := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hc1 x hx] with y hy
    simp [Θ, hy]
  have hΘA : ∀ i z, r < z → z ≤ 1 → ((aT i).1.1, (aT i).1.2, z) ∈ T.diagram.support →
      Θ ((aT i).1.1, (aT i).1.2, z) = ((aG i).1.1, (aG i).1.2, k i z) := fun i z hz _ hx => by
    rw [(hevΘ _ hx).self_of_nhds, hΦbox i _ (hAbox i z hz)]
    simp only [F, (E i).map_eq]
  have hΘB : ∀ x ∈ T.diagram.support, x ∈ N → Θ =ᶠ[𝓝 x] L := fun x hx hN' =>
    (hevΘ x hx).trans (hevN x hN')
  have hAimg : ∀ i z, z ∈ Ioo r 1 → ∃ z' ∈ Ioo r 1,
      ((aT i).1.1, (aT i).1.2, z') ∈ O ∧
      L ((aT i).1.1, (aT i).1.2, z') = ((aG i).1.1, (aG i).1.2, k i z) := fun i z hz => by
    obtain ⟨z', hz', e⟩ := hk' i z hz
    have h1 := (E i).lift_eq _ (E i).mem_dom z' (hI i hz')
    refine ⟨z', hz', h1.1, h1.2.trans ?_⟩
    rw [(E i).map_eq, e]
  have hAcube : ∀ i z, z ∈ Ioo r 1 → ((aG i).1.1, (aG i).1.2, k i z) ∈ V := fun i z hz => by
    obtain ⟨z', -, hm', e⟩ := hAimg i z hz
    exact e ▸ (hLs _ hm').1
  have hinner : ∀ x ∈ T.diagram.support, x ∈ openCube → Θ x ∈ V := fun x hx hxc => by
    rcases hcase x hx with ⟨i, z, hz, hz1, rfl⟩ | ⟨-, hN', -⟩
    · rw [hΘA i z hz hz1 hx]
      exact hAcube i z ⟨hz, hxc.2.2⟩
    · rw [(hΘB x hx hN').self_of_nhds]
      exact (hLs x hN'.1).1
  refine ⟨Θ, hΘs, fun x hx y hy e => ?_, hinner, fun x hx => ?_, fun a ha => ?_, fun b hb => ?_,
    ?_⟩
  · -- injective
    have hAB : ∀ i z y, r < z → z ≤ 1 → y ∈ T.diagram.support → y ∈ openCube → y ∈ N →
        (¬∃ i, ∃ z ∈ Ioo r 1, y = ((aT i).1.1, (aT i).1.2, z)) →
        ((aT i).1.1, (aT i).1.2, z) ∈ T.diagram.support →
        Θ ((aT i).1.1, (aT i).1.2, z) ≠ Θ y := by
      intro i z y hz hz1 hy hyc hyN hA hx e
      rw [hΘA i z hz hz1 hx, (hΘB y hy hyN).self_of_nhds] at e
      rcases hz1.eq_or_lt with rfl | hz1
      · have := (hVc (hLs y hyN.1).1).2.2
        rw [← e, hk1 i] at this
        exact lt_irrefl 1 this
      · obtain ⟨z', hz', hm', e'⟩ := hAimg i z ⟨hz, hz1⟩
        refine hA ⟨i, z', hz', T.injOn_chart h hyN.1.1.1 hm'.1.1 ?_⟩
        rw [← (hLs y hyN.1).2.1, ← (hLs _ hm').2.1, e', e]
    rcases hcase x hx with ⟨i, z, hz, hz1, rfl⟩ | ⟨hxc, hxN, hxA⟩ <;>
      rcases hcase y hy with ⟨j, w, hw, hw1, rfl⟩ | ⟨hyc, hyN, hyA⟩
    · rw [hΘA i z hz hz1 hx, hΘA j w hw hw1 hy] at e
      simp only [Prod.mk.injEq] at e
      obtain rfl : i = j := haGi (G.top.position_injective _ (hbG i) _ (hbG j) (Prod.ext e.1 e.2.1))
      rw [(hkmono i).injOn hz hw e.2.2]
    · exact absurd e (hAB i z y hz hz1 hy hyc hyN hyA hx)
    · exact absurd e.symm (hAB j w x hw hw1 hx hxc hxN hxA hy)
    · rw [(hΘB x hx hxN).self_of_nhds, (hΘB y hy hyN).self_of_nhds] at e
      refine T.injOn_chart h hxN.1.1.1 hyN.1.1.1 ?_
      rw [← (hLs x hxN.1).2.1, ← (hLs y hyN.1).2.1, e]
  · -- positive frames
    rcases hcase x hx with ⟨i, z, hz, hz1, rfl⟩ | ⟨-, hN', -⟩
    · have hd : (fderiv ℝ Θ ((aT i).1.1, (aT i).1.2, z)) = fderiv ℝ (F i) _ :=
        ((hevΘ _ hx).trans (hevBox i _ (hAbox i z hz))).fderiv_eq
      rw [hd, (fderiv_planeLine (x := ((aT i).1.1, (aT i).1.2, z))
        (((E i).contDiffOn_map.contDiffAt
          ((E i).isOpen_dom.mem_nhds (E i).mem_dom)).differentiableAt (by simp))
        (((hks i).contDiffAt (Ioi_mem_nhds hz)).differentiableAt (by simp))
        EventuallyEq.rfl).2.2]
      exact mul_pos ((E i).area_pos _ (E i).mem_dom) (hkd i z hz)
    · rw [(hΘB x hx hN').fderiv_eq]
      exact (hLs x hN'.1).2.2
  · -- the ends
    rw [← haT] at ha
    obtain ⟨i, rfl⟩ := ha
    have h1 : ((aT i).1.1, (aT i).1.2, level true) ∈ T.diagram.support := by
      obtain ⟨b, -, e⟩ := T.diagram.boundary_covered true (aT i) (haTm i)
      exact e ▸ T.diagram.strand_mem_support _ (level_mem_Icc _)
    refine ⟨aG i, hbG i, Prod.ext ((hasG i).1.trans (hasT i).1.symm)
      ((hasG i).2.trans (hasT i).2.symm), ?_, ?_⟩
    · rw [show level true = (1 : ℝ) from rfl] at h1 ⊢
      rw [hΘA i 1 hr1 le_rfl h1, hk1 i]
    · have hev : ∀ᶠ z in 𝓝 (level true),
          Θ =ᶠ[𝓝 (((aT i).1.1, (aT i).1.2, z) : ℝ × ℝ × ℝ)] F i := by
        have h2 : Θ =ᶠ[𝓝 (((aT i).1.1, (aT i).1.2, level true) : ℝ × ℝ × ℝ)] F i :=
          (hevΘ _ h1).trans (hevBox i _ (hAbox i 1 hr1))
        exact (show Continuous fun z : ℝ => (((aT i).1.1, (aT i).1.2, z) : ℝ × ℝ × ℝ) by
          fun_prop).continuousAt.eventually h2.eventuallyEq_nhds
      filter_upwards [hev, Ioi_mem_nhds (show r < level true from hr1)] with z hz hzr
      have e := hz.self_of_nhds
      refine ⟨by rw [e]; simp only [F, (E i).map_eq], by rw [e]; simp only [F, (E i).map_eq], ?_⟩
      rw [hz.fderiv_eq, (fderiv_planeLine (x := ((aT i).1.1, (aT i).1.2, z))
        (((E i).contDiffOn_map.contDiffAt
          ((E i).isOpen_dom.mem_nhds (E i).mem_dom)).differentiableAt (by simp))
        (((hks i).contDiffAt (Ioi_mem_nhds hzr)).differentiableAt (by simp))
        EventuallyEq.rfl).1]
      simp only [(E i).fderiv_map]
  · rw [← haG] at hb
    obtain ⟨i, rfl⟩ := hb
    have h1 : ((aT i).1.1, (aT i).1.2, level true) ∈ T.diagram.support := by
      obtain ⟨b, -, e⟩ := T.diagram.boundary_covered true (aT i) (haTm i)
      exact e ▸ T.diagram.strand_mem_support _ (level_mem_Icc _)
    refine ⟨aT i, haTm i, ?_⟩
    rw [show level true = (1 : ℝ) from rfl] at h1 ⊢
    rw [hΘA i 1 hr1 le_rfl h1, hk1 i]
  · -- the figure
    have hΘd : ∀ x, DifferentiableAt ℝ Θ x := fun x => hΘs.differentiable (by simp) x
    have hFin : ∀ z ∈ (innerFigure T.diagram.figure).1,
        z.1 ∈ T.diagram.support ∩ openCube := fun z hz =>
      ⟨T.diagram.fst_mem_support_of_mem_figure hz.1, hz.2⟩
    rw [image_map (G.chart hG) (innerFigure T.diagram.figure) (fun z _ => hΘd _) fun z hz =>
      G.mdifferentiableAt_chart hG (hVG (hinner _ (hFin z hz).1 (hFin z hz).2)),
      figure_eq_image_innerFigure T h]
    have hpush : ∀ x ∈ T.diagram.support, x ∈ N →
        G.chart hG ∘ Θ =ᶠ[𝓝 x] T.chart h := fun x hx hN' => by
      filter_upwards [hΘB x hx hN', hO.mem_nhds hN'.1] with y hy hyO
      rw [Function.comp_apply, hy, (hLs y hyO).2.1]
    let seg : ↥S.marks → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) := fun i =>
      {w ∈ T.diagram.figure.1 | ∃ z ∈ Ioo r 1, w.1 = ((aT i).1.1, (aT i).1.2, z)}
    have hsegim : ∀ i, pushPoint (G.chart hG ∘ Θ) '' seg i = pushPoint (T.chart h) '' seg i :=
      fun i => (E i).image_segment_eq (hGT i) (haTm i) (hasT i).1 (hasT i).2
        ⟨hrE i, hr1⟩ (hks i) (hkd i) (hk' i) (hk'' i) fun z hz => by
          have hmem : (((aT i).1.1, (aT i).1.2, z) : ℝ × ℝ × ℝ) ∈ T.diagram.support := by
            obtain ⟨ρ', s, hs, e⟩ :=
              (hGT i).2.2.1 z ((E i).subset_nearLevel (hI i hz))
            exact e ▸ T.diagram.strand_mem_support ρ' hs
          exact (hevΘ _ hmem).trans (hevBox i _ (hAbox i z hz.1))
    have hsegin : ∀ i, seg i ⊆ (innerFigure T.diagram.figure).1 := fun i w hw => by
      obtain ⟨hw, z, hz, e⟩ := hw
      exact ⟨hw, e ▸ ⟨T.top.mem_openSquare _ (haTm i), hr0.trans hz.1, hz.2⟩⟩
    refine Prod.ext (Set.ext fun x => ?_) ?_
    · show x ∈ pushPoint (T.chart h) '' _ ↔ x ∈ pushPoint (G.chart hG ∘ Θ) '' _
      have split : ∀ w ∈ (innerFigure T.diagram.figure).1,
          (∃ i, w ∈ seg i) ∨
            pushPoint (G.chart hG ∘ Θ) w = pushPoint (T.chart h) w := fun w hw => by
        rcases hcase w.1 (hFin w hw).1 with ⟨i, z, hz, -, e⟩ | ⟨-, hN', -⟩
        · exact Or.inl ⟨i, hw.1, z, ⟨hz, by have := hw.2.2.2; rw [e] at this; exact this⟩, e⟩
        · exact Or.inr (pushPoint_congr w (hpush _ (hFin w hw).1 hN'))
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases split w hw with ⟨i, hi⟩ | e
        · exact image_mono (hsegin i)
            ((hsegim i).symm.subset (mem_image_of_mem (pushPoint (T.chart h)) hi))
        · exact ⟨w, hw, e⟩
      · rintro ⟨w, hw, rfl⟩
        rcases split w hw with ⟨i, hi⟩ | e
        · exact image_mono (hsegin i)
            ((hsegim i).subset (mem_image_of_mem (pushPoint (G.chart hG ∘ Θ)) hi))
        · exact ⟨w, hw, e.symm⟩
    · have e : ∀ w ∈ T.diagram.figure.2,
          (G.chart hG ∘ Θ) ∘ w.1 = T.chart h ∘ w.1 := by
        rintro w ⟨j, rfl⟩
        funext q
        have hx := T.diagram.plaque_mem_support j q.2
        rcases hcase _ hx with ⟨i, z, hz, -, e⟩ | ⟨-, hN', -⟩
        · refine absurd (hplq j q.1 q.2) (not_le.2 ?_)
          rw [e]
          simp only [depth, outward, level, if_true]
          linarith
        · exact (hpush _ hx hN').self_of_nhds
      refine Set.ext fun w => ?_
      show (∃ w₀ ∈ (innerFigure T.diagram.figure).2, _) ↔
        ∃ w₀ ∈ (innerFigure T.diagram.figure).2, _
      refine exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
      rw [e w₀ hw₀]

end SkeinStructure.GraphBasis

end
