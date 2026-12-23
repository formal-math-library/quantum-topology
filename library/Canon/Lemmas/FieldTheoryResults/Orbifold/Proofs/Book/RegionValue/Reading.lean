/-
A graph of a filling read as a figure of space with ends on both faces.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Reading
import Canon.Homfly.GraphBasis.Proofs.Spanning.Upright
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.EndProduct
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Turned

/-!
# A graph of a filling read in space

An embedding of an open subset of the open cube into a filling, which reaches every marked point
straight at a point of the bottom or of the top face, draws each graph of the filling inside its
image as a figure of space with ends at these points.  Up to a diffeomorphism of the filling it is
the figure of a diagram between these points.

## Main results

* `FieldTheoryResults.Orbifold.exists_spaceReading`: the map of space.
* `FieldTheoryResults.Orbifold.exists_diagram_of_filling`: the diagram.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR DGGPR.Gluing DGGPR.Spanning RibbonGraphB
  RibbonGraphB.Diagram Set Filter Metric
open SkeinStructure.GraphBasis (fderiv_planeLine exists_height_extension innerFigure
  bottom_pts_eq_empty figure_eq_image_innerFigure image_map)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}
  {W : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
  {β : ℝ × ℝ × ℝ → W.carrier} {U : Set (ℝ × ℝ × ℝ)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Marked points that the embedding reaches at the same point of a face are one. -/
theorem ReachesMark.pt_eq {top : Bool} {b b' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    {p p' : MarkedPoint C S.surface} (h : ReachesMark β U top b p)
    (h' : ReachesMark β U top b' p') (e : b.1 = b'.1) : p.pt = p'.pt := by
  obtain ⟨-, -, χ, N, γ, δ, -, hp, hγ, hδ, -, hχ, -, hprod⟩ := h
  obtain ⟨-, -, χ', N', γ', δ', -, hp', hγ', hδ', -, hχ', -, hprod'⟩ := h'
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min (mul_pos hγ hδ) (mul_pos hγ' hδ'))
  have h1 := (hprod _ hp (t / γ) ⟨div_pos ht0 hγ, (div_lt_iff₀' hγ).2
    (ht.trans_le (min_le_left _ _))⟩).2
  have h2 := (hprod' _ hp' (t / γ') ⟨div_pos ht0 hγ', (div_lt_iff₀' hγ').2
    (ht.trans_le (min_le_right _ _))⟩).2
  rw [mul_div_cancel₀ _ hγ.ne', hχ, e] at h1
  rw [mul_div_cancel₀ _ hγ'.ne', hχ', h1] at h2
  exact congrArg Prod.snd (W.injective_outCollar h2)

/-- **The reading.**  A map of space draws the graph in the embedding and carries its ends to the
assigned points of the two faces. -/
theorem exists_spaceReading (hU : IsOpen U) (hUc : U ⊆ openCube)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U) (hβi : InjOn β U)
    (hβo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation β p)
    {A' B' : Boundary C} (e : ↥S.marks → Bool × ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (he : ∀ i, (e i).2 ∈ (if (e i).1 then B' else A').pts)
    (hreach : ∀ i, ReachesMark β U (e i).1 (e i).2 i.1)
    (hcover : ∀ top, ∀ b ∈ (if top then B' else A').pts, ∃ i, e i = (top, b))
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (h : T.nhd.Nonempty)
    (hT : ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ β '' U) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Θ ∧ InjOn Θ T.diagram.support ∧
      (∀ x ∈ T.diagram.support, x ∈ openCube → Θ x ∈ U) ∧
      (∀ x ∈ T.diagram.support, x ∉ openCube → Θ x ∉ openCube) ∧
      (∀ x ∈ T.diagram.support, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
        (fderiv ℝ Θ x (0, 0, 1))) ∧
      (∀ top, ∀ a ∈ (if top then T.top else T.bottom).pts,
        ∃ top', ∃ b ∈ (if top' then B' else A').pts, TurnsEnd Θ top top' a b) ∧
      (∀ top', ∀ b ∈ (if top' then B' else A').pts, ∃ top,
        ∃ a ∈ (if top then T.top else T.bottom).pts,
          Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top')) ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) β ((innerFigure T.diagram.figure).map Θ) := by
  classical
  obtain ⟨εT, -, aT, haT, haTi, hasT, hgT, -⟩ := exists_topGerms T
  choose hT' GT hGT using hgT
  obtain ⟨hO, L, hL, hLs⟩ := exists_spaceLift hU hβ hβi hβo T h
  set O := T.nhd ∩ openCube ∩ T.chart h ⁻¹' (β '' U)
  have hLs' : ∀ x ∈ O, L x ∈ U ∧ β (L x) = T.chart h x :=
    fun x hx => ⟨(hLs x hx).1, (hLs x hx).2.1⟩
  have haTm : ∀ i, aT i ∈ T.top.pts := fun i => haT ▸ mem_range_self i
  have hE := fun i => exists_endProduct (GT i) hβi (hreach i) hLs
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
  have hIn : ∀ i, Ioo r 1 ⊆ CGP.nearLevel true (GT i).width := fun i =>
    (hI i).trans (E i).subset_nearLevel
  obtain ⟨m, hm⟩ := exists_between hr1
  let κ : ↥S.marks → ℝ → ℝ := fun i z => 1 - (E i).scale * (GT i).height z
  have hk : ∀ i, ∃ k : ℝ → ℝ, ContDiffOn ℝ ∞ k (Ioi r) ∧ (∀ z, r < z → 0 < deriv k z) ∧
      k 1 = 1 ∧ (∀ z ≤ m, k z = κ i z) ∧
      (∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, k z = κ i z') ∧
      ∀ z ∈ Ioo r 1, ∃ z' ∈ Ioo r 1, κ i z = k z' := fun i => by
    have hh := (GT i).contDiffOn_height.mono (hIn i)
    refine exists_height_extension hr0.le hr1 (contDiffOn_const.sub (contDiffOn_const.mul hh))
      (fun z hz => ?_) (fun z hz => by
        have := mul_pos (E i).scale_pos ((GT i).height_pos z (hIn i hz))
        linarith)
      (fun w hw => ?_) hm
    · show 0 < deriv (fun z => 1 - (E i).scale * (GT i).height z) z
      have hd := ((hh.contDiffAt (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)).hasDerivAt
      rw [((hd.const_mul (E i).scale).const_sub 1).deriv]
      have := (GT i).height_deriv z (hIn i hz)
      simp only [outward, if_true, one_mul] at this
      nlinarith [(E i).scale_pos]
    · obtain ⟨w₀, hw₀, hw₀e⟩ := (GT i).height_small _ (div_pos (sub_pos.2 hw) (E i).scale_pos)
      obtain ⟨z, hz⟩ := exists_between (max_lt (SkeinStructure.GraphBasis.nearLevel_true.1 hw₀).2.1
        hr1)
      have hzr : z ∈ Ioo r 1 := ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩
      refine ⟨z, hzr, ?_⟩
      have := (strictAntiOn_height (GT i) hw₀ (hIn i hzr)
        ((le_max_left _ _).trans_lt hz.1)).trans hw₀e
      rw [lt_div_iff₀ (E i).scale_pos] at this
      linarith
  choose k hks hkd hk1 hkm hk' hk'' using hk
  have hkmono : ∀ i, StrictMonoOn (k i) (Ioi r) := fun i => strictMonoOn_of_deriv_pos
    (convex_Ioi r) (hks i).continuousOn fun z hz => hkd i z (interior_subset hz)
  -- the map on boxes round the segments and off them
  let lev : ↥S.marks → ℝ → ℝ := fun i z =>
    level (e i).1 - outward (e i).1 * (1 - k i z)
  let Box : ↥S.marks → Set (ℝ × ℝ × ℝ) := fun i =>
    {x | (x.1, x.2.1) ∈ ball (aT i).1 ρ ∧ r < x.2.2}
  let F : ↥S.marks → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun i y =>
    (((E i).map (y.1, y.2.1)).1, ((E i).map (y.1, y.2.1)).2, lev i y.2.2)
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
        (hI i ⟨hi.2, hzm.trans hm.2⟩)).2.trans
          (by simp only [F, lev, hkm i _ hzm.le, κ, sub_sub_cancel])).symm
    · simp only [Φ, dif_neg hb]
  set Nb := N ∪ ⋃ i, Box i
  have hlevs : ∀ i, ContDiffOn ℝ ∞ (lev i) (Ioi r) := fun i =>
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_const.sub (hks i)))
  have hFs : ∀ i, ContDiffOn ℝ ∞ (F i) (Box i) := fun i => by
    have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => (E i).map (y.1, y.2.1)) (Box i) :=
      (E i).contDiffOn_map.comp (by fun_prop) fun y hy => hρdom i (ball_subset_closedBall hy.1)
    have h2 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => lev i y.2.2) (Box i) :=
      (hlevs i).comp (by fun_prop) fun y hy => hy.2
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
  have hΘA : ∀ i z, r < z → ((aT i).1.1, (aT i).1.2, z) ∈ T.diagram.support →
      Θ ((aT i).1.1, (aT i).1.2, z) = ((e i).2.1.1, (e i).2.1.2, lev i z) := fun i z hz hx => by
    rw [(hevΘ _ hx).self_of_nhds, hΦbox i _ (hAbox i z hz)]
    simp only [F, (E i).map_eq]
  have hΘB : ∀ x ∈ T.diagram.support, x ∈ N → Θ =ᶠ[𝓝 x] L := fun x hx hN' =>
    (hevΘ x hx).trans (hevN x hN')
  have hlev1 : ∀ i, lev i 1 = level (e i).1 := fun i => by simp [lev, hk1 i]
  have hAimg : ∀ i z, z ∈ Ioo r 1 → ∃ z' ∈ Ioo r 1,
      ((aT i).1.1, (aT i).1.2, z') ∈ O ∧
      L ((aT i).1.1, (aT i).1.2, z') = ((e i).2.1.1, (e i).2.1.2, lev i z) := fun i z hz => by
    obtain ⟨z', hz', e'⟩ := hk' i z hz
    have h1 := (E i).lift_eq _ (E i).mem_dom z' (hI i hz')
    refine ⟨z', hz', h1.1, h1.2.trans ?_⟩
    simp only [(E i).map_eq, lev, e', κ, sub_sub_cancel]
  have hAU : ∀ i z, z ∈ Ioo r 1 → ((e i).2.1.1, (e i).2.1.2, lev i z) ∈ U := fun i z hz => by
    obtain ⟨z', -, hm', e'⟩ := hAimg i z hz
    exact e' ▸ (hLs _ hm').1
  have hnface : ∀ i, ((e i).2.1.1, (e i).2.1.2, lev i 1) ∉ openCube := fun i hc' => by
    rw [hlev1] at hc'
    cases hb : (e i).1 <;> simp [hb, openCube, level] at hc'
  have hinner : ∀ x ∈ T.diagram.support, x ∈ openCube → Θ x ∈ U := fun x hx hxc => by
    rcases hcase x hx with ⟨i, z, hz, -, rfl⟩ | ⟨-, hN', -⟩
    · rw [hΘA i z hz hx]
      exact hAU i z ⟨hz, hxc.2.2⟩
    · rw [(hΘB x hx hN').self_of_nhds]
      exact (hLs x hN'.1).1
  have hdist : ∀ i j, (e i).1 = (e j).1 → (e i).2.1 = (e j).2.1 → i = j := fun i j h1 h2 =>
    Subtype.ext (S.injOn_pt i.2 j.2 ((hreach i).pt_eq (h1 ▸ hreach j) h2))
  have hmem1 : ∀ i, ((aT i).1.1, (aT i).1.2, level true) ∈ T.diagram.support := fun i => by
    obtain ⟨b, -, e'⟩ := T.diagram.boundary_covered true (aT i) (haTm i)
    exact e' ▸ T.diagram.strand_mem_support _ (level_mem_Icc _)
  refine ⟨Θ, hΘs, fun x hx y hy e' => ?_, hinner, fun x hx hxc => ?_, fun x hx => ?_,
    fun top a ha => ?_, fun top' b hb => ?_, ?_⟩
  · -- injective
    have hAB : ∀ i z y, r < z → z ≤ 1 → y ∈ T.diagram.support → y ∈ openCube → y ∈ N →
        (¬∃ i, ∃ z ∈ Ioo r 1, y = ((aT i).1.1, (aT i).1.2, z)) →
        ((aT i).1.1, (aT i).1.2, z) ∈ T.diagram.support →
        Θ ((aT i).1.1, (aT i).1.2, z) ≠ Θ y := by
      intro i z y hz hz1 hy hyc hyN hA hx e'
      rw [hΘA i z hz hx, (hΘB y hy hyN).self_of_nhds] at e'
      rcases hz1.eq_or_lt with rfl | hz1
      · exact hnface i (e' ▸ hUc (hLs y hyN.1).1)
      · obtain ⟨z', hz', hm', e''⟩ := hAimg i z ⟨hz, hz1⟩
        refine hA ⟨i, z', hz', T.injOn_chart h hyN.1.1.1 hm'.1.1 ?_⟩
        rw [← (hLs y hyN.1).2.1, ← (hLs _ hm').2.1, e'', e']
    rcases hcase x hx with ⟨i, z, hz, hz1, rfl⟩ | ⟨hxc, hxN, hxA⟩ <;>
      rcases hcase y hy with ⟨j, w, hw, hw1, rfl⟩ | ⟨hyc, hyN, hyA⟩
    · rw [hΘA i z hz hx, hΘA j w hw hy] at e'
      obtain rfl : i = j := by
        rcases hz1.eq_or_lt with rfl | hz1' <;> rcases hw1.eq_or_lt with rfl | hw1'
        · simp only [Prod.mk.injEq, hlev1] at e'
          refine hdist i j ?_ (Prod.ext e'.1 e'.2.1)
          cases hi : (e i).1 <;> cases hj : (e j).1 <;> simp [hi, hj, level] at e' ⊢
        · exact absurd (e' ▸ hUc (hAU j w ⟨hw, hw1'⟩)) (hnface i)
        · exact absurd (e'.symm ▸ hUc (hAU i z ⟨hz, hz1'⟩)) (hnface j)
        · obtain ⟨z', hz', hm', e1⟩ := hAimg i z ⟨hz, hz1'⟩
          obtain ⟨w', hw', hn', e2⟩ := hAimg j w ⟨hw, hw1'⟩
          have := T.injOn_chart h hm'.1.1 hn'.1.1
            (by rw [← (hLs _ hm').2.1, ← (hLs _ hn').2.1, e1, e2, e'])
          simp only [Prod.mk.injEq] at this
          exact haTi (T.top.position_injective _ (haTm i) _ (haTm j)
            (Prod.ext this.1 this.2.1))
      simp only [Prod.mk.injEq, lev, sub_right_inj] at e'
      rw [(hkmono i).injOn hz hw (sub_right_inj.1 (mul_left_cancel₀ (by
        cases (e i).1 <;> simp [outward]) e'.2.2))]
    · exact absurd e' (hAB i z y hz hz1 hy hyc hyN hyA hx)
    · exact absurd e'.symm (hAB j w x hw hw1 hx hxc hxN hxA hy)
    · rw [(hΘB x hx hxN).self_of_nhds, (hΘB y hy hyN).self_of_nhds] at e'
      refine T.injOn_chart h hxN.1.1.1 hyN.1.1.1 ?_
      rw [← (hLs x hxN.1).2.1, ← (hLs y hyN.1).2.1, e']
  · -- the faces
    obtain ⟨i, rfl⟩ := (hface x hx).resolve_left hxc
    rw [hΘA i 1 hr1 hx]
    exact hnface i
  · -- positive frames
    rcases hcase x hx with ⟨i, z, hz, -, rfl⟩ | ⟨-, hN', -⟩
    · have hd : (fderiv ℝ Θ ((aT i).1.1, (aT i).1.2, z)) = fderiv ℝ (F i) _ :=
        ((hevΘ _ hx).trans (hevBox i _ (hAbox i z hz))).fderiv_eq
      have hkd' : DifferentiableAt ℝ (k i) z :=
        ((hks i).contDiffAt (Ioi_mem_nhds hz)).differentiableAt (by simp)
      rw [hd, (fderiv_planeLine (x := ((aT i).1.1, (aT i).1.2, z))
        (((E i).contDiffOn_map.contDiffAt
          ((E i).isOpen_dom.mem_nhds (E i).mem_dom)).differentiableAt (by simp))
        (((hlevs i).contDiffAt (Ioi_mem_nhds hz)).differentiableAt (by simp))
        EventuallyEq.rfl).2.2]
      have hl : deriv (lev i) z = outward (e i).1 * deriv (k i) z := by
        rw [((((hkd'.hasDerivAt.const_sub 1).const_mul (outward (e i).1))).const_sub
          (level (e i).1)).deriv]
        ring
      rw [hl, ← mul_assoc, mul_comm _ (outward (e i).1)]
      exact mul_pos ((E i).area_pos _ (E i).mem_dom) (hkd i z hz)
    · rw [(hΘB x hx hN').fderiv_eq]
      exact (hLs x hN'.1).2.2
  · -- the ends
    cases top
    · simp [bottom_pts_eq_empty T] at ha
    simp only [if_true, ← haT] at ha
    obtain ⟨i, rfl⟩ := ha
    refine ⟨(e i).1, (e i).2, he i, (hreach i).1.trans (hasT i).1.symm,
      (hreach i).2.1.trans ?_, ?_, ?_⟩
    · rw [(hasT i).2]
      cases i.1.positive <;> cases (e i).1 <;> rfl
    · rw [show level true = (1 : ℝ) from rfl, hΘA i 1 hr1 (hmem1 i), hlev1 i]
    · have hev : ∀ᶠ z in 𝓝 (level true),
          Θ =ᶠ[𝓝 (((aT i).1.1, (aT i).1.2, z) : ℝ × ℝ × ℝ)] F i := by
        have h2 : Θ =ᶠ[𝓝 (((aT i).1.1, (aT i).1.2, level true) : ℝ × ℝ × ℝ)] F i :=
          (hevΘ _ (hmem1 i)).trans (hevBox i _ (hAbox i 1 hr1))
        exact (show Continuous fun z : ℝ => (((aT i).1.1, (aT i).1.2, z) : ℝ × ℝ × ℝ) by
          fun_prop).continuousAt.eventually h2.eventuallyEq_nhds
      filter_upwards [hev, Ioi_mem_nhds (show r < level true from hr1)] with z hz hzr
      have e' := hz.self_of_nhds
      refine ⟨by rw [e']; simp only [F, (E i).map_eq], by rw [e']; simp only [F, (E i).map_eq], ?_⟩
      rw [hz.fderiv_eq, (fderiv_planeLine (x := ((aT i).1.1, (aT i).1.2, z))
        (((E i).contDiffOn_map.contDiffAt
          ((E i).isOpen_dom.mem_nhds (E i).mem_dom)).differentiableAt (by simp))
        (((hlevs i).contDiffAt (Ioi_mem_nhds hzr)).differentiableAt (by simp))
        EventuallyEq.rfl).1]
      simp only [(E i).fderiv_map]
  · obtain ⟨i, hi⟩ := hcover top' b hb
    refine ⟨true, aT i, haTm i, ?_⟩
    rw [show level true = (1 : ℝ) from rfl, hΘA i 1 hr1 (hmem1 i), hlev1 i, hi]
  · -- the figure
    have hΘd : ∀ x, DifferentiableAt ℝ Θ x := fun x => hΘs.differentiable (by simp) x
    have hFin : ∀ z ∈ (innerFigure T.diagram.figure).1,
        z.1 ∈ T.diagram.support ∩ openCube := fun z hz =>
      ⟨T.diagram.fst_mem_support_of_mem_figure hz.1, hz.2⟩
    rw [image_map β (innerFigure T.diagram.figure) (fun z _ => hΘd _) fun z hz =>
      (hβ.contMDiffAt (hU.mem_nhds (hinner _ (hFin z hz).1 (hFin z hz).2))).mdifferentiableAt
        (by simp), figure_eq_image_innerFigure T h]
    have hpush : ∀ x ∈ T.diagram.support, x ∈ N → β ∘ Θ =ᶠ[𝓝 x] T.chart h := fun x hx hN' => by
      filter_upwards [hΘB x hx hN', hO.mem_nhds hN'.1] with y hy hyO
      rw [Function.comp_apply, hy, (hLs y hyO).2.1]
    let seg : ↥S.marks → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) := fun i =>
      {w ∈ T.diagram.figure.1 | ∃ z ∈ Ioo r 1, w.1 = ((aT i).1.1, (aT i).1.2, z)}
    have hsegim : ∀ i, pushPoint (β ∘ Θ) '' seg i = pushPoint (T.chart h) '' seg i :=
      fun i => (E i).image_segment_eq hU hβ hLs' (hGT i) (haTm i) (hasT i).1 (hasT i).2
        ⟨hrE i, hr1⟩ (hks i) (hkd i) (hk' i) (hk'' i) fun z hz => by
          have hmem : (((aT i).1.1, (aT i).1.2, z) : ℝ × ℝ × ℝ) ∈ T.diagram.support := by
            obtain ⟨ρ', s, hs, e'⟩ :=
              (hGT i).2.2.1 z (hIn i hz)
            exact e' ▸ T.diagram.strand_mem_support ρ' hs
          exact (hevΘ _ hmem).trans (hevBox i _ (hAbox i z hz.1))
    have hsegin : ∀ i, seg i ⊆ (innerFigure T.diagram.figure).1 := fun i w hw => by
      obtain ⟨hw, z, hz, e'⟩ := hw
      exact ⟨hw, e' ▸ ⟨T.top.mem_openSquare _ (haTm i), hr0.trans hz.1, hz.2⟩⟩
    refine Prod.ext (Set.ext fun x => ?_) ?_
    · show x ∈ pushPoint (T.chart h) '' _ ↔ x ∈ pushPoint (β ∘ Θ) '' _
      have split : ∀ w ∈ (innerFigure T.diagram.figure).1,
          (∃ i, w ∈ seg i) ∨
            pushPoint (β ∘ Θ) w = pushPoint (T.chart h) w := fun w hw => by
        rcases hcase w.1 (hFin w hw).1 with ⟨i, z, hz, -, e'⟩ | ⟨-, hN', -⟩
        · exact Or.inl ⟨i, hw.1, z, ⟨hz, by have := hw.2.2.2; rw [e'] at this; exact this⟩, e'⟩
        · exact Or.inr (pushPoint_congr w (hpush _ (hFin w hw).1 hN'))
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases split w hw with ⟨i, hi⟩ | e'
        · exact image_mono (hsegin i)
            ((hsegim i).symm.subset (mem_image_of_mem (pushPoint (T.chart h)) hi))
        · exact ⟨w, hw, e'⟩
      · rintro ⟨w, hw, rfl⟩
        rcases split w hw with ⟨i, hi⟩ | e'
        · exact image_mono (hsegin i)
            ((hsegim i).subset (mem_image_of_mem (pushPoint (β ∘ Θ)) hi))
        · exact ⟨w, hw, e'.symm⟩
    · have e' : ∀ w ∈ T.diagram.figure.2, (β ∘ Θ) ∘ w.1 = T.chart h ∘ w.1 := by
        rintro w ⟨j, rfl⟩
        funext q
        have hx := T.diagram.plaque_mem_support j q.2
        rcases hcase _ hx with ⟨i, z, hz, -, e'⟩ | ⟨-, hN', -⟩
        · refine absurd (hplq j q.1 q.2) (not_le.2 ?_)
          rw [e']
          simp only [depth, outward, level, if_true]
          linarith
        · exact (hpush _ hx hN').self_of_nhds
      refine Set.ext fun w => ?_
      show (∃ w₀ ∈ (innerFigure T.diagram.figure).2, _) ↔
        ∃ w₀ ∈ (innerFigure T.diagram.figure).2, _
      refine exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
      rw [e' w₀ hw₀]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The inner part of a carried figure is the inner part carried, when the map keeps the open cube
and its outside on the points of the figure. -/
theorem innerFigure_map {F : Figure C} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ z ∈ F.1, (Θ z.1 ∈ openCube ↔ z.1 ∈ openCube)) :
    innerFigure (F.map Θ) = (innerFigure F).map Θ := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨⟨z₀, hz₀, rfl⟩, hc⟩
    exact ⟨z₀, ⟨hz₀, (h z₀ hz₀).1 hc⟩, rfl⟩
  · rintro ⟨z₀, hz₀, rfl⟩
    exact ⟨⟨z₀, hz₀.1, rfl⟩, (h z₀ hz₀.1).2 hz₀.2⟩

/-- A graph without chart is the image of a diagram without points between the assigned points. -/
theorem exists_diagram_of_isEmpty_nhd {A' B' : Boundary C}
    (e : ↥S.marks → Bool × ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hcover : ∀ top, ∀ b ∈ (if top then B' else A').pts, ∃ i, e i = (top, b))
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (h : ¬T.nhd.Nonempty) :
    ∃ E : Diagram A' B', E.support = ∅ ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) β (innerFigure E.figure) := by
  set D := T.diagram
  have hmarks : ∀ i : ↥S.marks, False := fun i => by
    obtain ⟨_, _, h', -⟩ := T.marks_top i.1 i.2
    exact h h'
  have hD : D.support = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
    rcases DGGPR.mem_openCube_or_face D hx with hc | ⟨top, a, ha, -⟩
    · exact h ⟨x, T.support_subset_nhd ⟨hx, hc⟩⟩
    · cases top
      · simp [bottom_pts_eq_empty T] at ha
      · obtain ⟨p, hp, -⟩ := T.top_end a ha
        exact hmarks ⟨p, hp⟩
  obtain ⟨E, hE⟩ := exists_diagram_turned (A' := A') (B' := B') D contDiff_id
    (hD ▸ injOn_empty _) (fun q hq => (hD.subset hq).elim) (fun q hq => (hD.subset hq).elim)
    (fun c q hq => (hD.subset (D.plaque_mem_support c hq)).elim)
    (fun top a ha => by
      obtain ⟨r, -, e'⟩ := D.boundary_covered top a ha
      exact (hD.subset (e' ▸ D.strand_mem_support _ (level_mem_Icc _))).elim)
    fun top b hb => (hmarks (hcover top b hb).choose).elim
  have hEs : E.support = ∅ := by
    rw [D.support_eq_image_of_figure_eq E hE, hD, image_empty]
  refine ⟨E, hEs, Prod.ext (Set.ext fun z => ⟨fun hz => absurd
    ((CobordismGraph.mem_figure_fst_iff _ _).1 hz).1 h, ?_⟩) (Set.ext fun w => ⟨fun hw => absurd
      ((CobordismGraph.mem_figure_snd_iff _ _).1 hw).1 h, ?_⟩)⟩
  · rintro ⟨z₀, hz₀, -⟩
    exact (hEs.subset (E.fst_mem_support_of_mem_figure hz₀.1)).elim
  · rintro ⟨w₀, ⟨c, rfl⟩, -⟩
    exact (hEs.subset (E.plaque_mem_support c (q := (0, 0))
      ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)).elim

/-- **The diagram of a filling.**  Up to a diffeomorphism of the filling, a graph inside the
image of the embedding is the image of a diagram between the assigned points of the faces. -/
theorem exists_diagram_of_filling (hU : IsOpen U) (hUc : U ⊆ openCube)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β U) (hβi : InjOn β U)
    (hβo : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation β p)
    {A' B' : Boundary C} (e : ↥S.marks → Bool × ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (he : ∀ i, (e i).2 ∈ (if (e i).1 then B' else A').pts)
    (hreach : ∀ i, ReachesMark β U (e i).1 (e i).2 i.1)
    (hcover : ∀ top, ∀ b ∈ (if top then B' else A').pts, ∃ i, e i = (top, b))
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W)
    (hT : ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ β '' U) :
    ∃ (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := S) W) (E : Diagram A' B'),
      (∀ n, (⟨W, T, n⟩ : DecoratedCobordism DecoratedSurface.empty S).IsDiffeomorphic
        ⟨W, T', n⟩) ∧
      E.support ∩ openCube ⊆ U ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) β (innerFigure E.figure) := by
  set D := T.diagram
  by_cases h : T.nhd.Nonempty
  swap
  · -- there is no graph
    obtain ⟨E, hEs, hfig⟩ := exists_diagram_of_isEmpty_nhd (β := β) e hcover T h
    exact ⟨T, E, fun n => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      BordismFigure.map_id_eq _, rfl⟩, by simp [hEs], hfig⟩
  obtain ⟨Θ, hΘ, hΘi, hin, hout, hdet, hend, hcov, hfig⟩ :=
    exists_spaceReading hU hUc hβ hβi hβo e he hreach hcover T h (hT h)
  have hΘd : ∀ x, DifferentiableAt ℝ Θ x := fun x => hΘ.differentiable (by simp) x
  -- the coupons set upright
  obtain ⟨g, K, hK, hKU, hfix, hgdet, hup⟩ :=
    SkeinStructure.GraphBasis.exists_upright_diffeomorph (f := fun c q => Θ (D.plaque c q))
      (fun c => hΘ.comp (D.plaque_contDiff c))
      (fun c q hq => by
        intro x y hxy
        rw [fderiv_comp_space (hΘd _) ((D.plaque_contDiff c).differentiable (by simp) q),
          fderiv_comp_space (hΘd _) ((D.plaque_contDiff c).differentiable (by simp) q)] at hxy
        exact D.plaque_immersion c q hq
          (injective_of_det3_pos _ (hdet _ (D.plaque_mem_support c hq)) hxy))
      (fun c c' q hq q' hq' e' => D.plaque_injective c c' q q' hq hq'
        (hΘi (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') e'))
      hU fun c q hq => hin _ (D.plaque_mem_support c hq) (D.plaque_mem_openCube c q hq)
  obtain ⟨H, hH, happ, hgU, hHout⟩ := exists_chartDiffeo hU hβ hβi hβo g hgdet hK hKU hfix
  have hgd : ∀ x, DifferentiableAt ℝ g x := fun x =>
    g.contMDiff.contDiff.differentiable (by simp) x
  -- near the faces nothing moves
  have hnear : ∀ top top' (a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool),
      Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top') →
      ∀ᶠ z in 𝓝 (level top), g ∘ Θ =ᶠ[𝓝 ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ)] Θ := by
    intro top top' a b e'
    have h1 : Θ (a.1.1, a.1.2, level top) ∈ Kᶜ := fun hc => by
      have := (hUc (hKU (e' ▸ hc))).2
      cases top' <;> simp [level] at this
    have h2 : ∀ᶠ z in 𝓝 (level top), Θ (a.1.1, a.1.2, z) ∈ Kᶜ :=
      (hΘ.continuous.comp (f := fun z : ℝ => ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ))
        (by fun_prop)).continuousAt.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds h1)
    filter_upwards [h2] with z hz
    filter_upwards [hΘ.continuous.continuousAt.eventually_mem
      (hK.isClosed.isOpen_compl.mem_nhds hz)] with y hy using hfix _ hy
  obtain ⟨E, hE⟩ := exists_diagram_turned (A' := A') (B' := B') D
    (Θ := g ∘ Θ) (g.contMDiff.contDiff.comp hΘ) (g.injective.comp_injOn hΘi)
    (fun q hq hc => hUc (hgU _ (hin q hq hc)))
    (fun p hp => by
      rw [fderiv_comp p (hgd _) (hΘd p), ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, det3_map]
      exact mul_pos (hgdet _) (hdet p hp))
    (fun c q hq => hup c q hq)
    (fun top a ha => by
      obtain ⟨top', b, hb, h1, h2, h3, h4⟩ := hend top a ha
      have hn := hnear top top' a b h3
      refine ⟨top', b, hb, h1, h2, hn.self_of_nhds.self_of_nhds.trans h3, ?_⟩
      filter_upwards [h4, hn] with z hz hn'
      rw [hn'.self_of_nhds, hn'.fderiv_eq]
      exact hz)
    fun top' b hb => by
      obtain ⟨top, a, ha, e'⟩ := hcov top' b hb
      exact ⟨top, a, ha, (hnear top top' a b e').self_of_nhds.self_of_nhds.trans e'⟩
  have hinner : innerFigure E.figure = ((innerFigure D.figure).map Θ).map g := by
    rw [Figure.map_map (hΘ.differentiable (by simp)) hgd, hE]
    refine innerFigure_map fun z₀ hz₀ => ⟨fun hc => ?_, fun hc =>
      hUc (hgU _ (hin _ (D.fst_mem_support_of_mem_figure hz₀) hc))⟩
    by_contra hn
    have hx := D.fst_mem_support_of_mem_figure hz₀
    refine hout _ hx hn ?_
    have hk : Θ z₀.1 ∉ K := fun hk => hout _ hx hn (hUc (hKU hk))
    exact hfix _ hk ▸ hc
  refine ⟨T.map H hH, E, fun n => ⟨H, hH, (T.figure_map H hH).symm, rfl⟩, ?_, ?_⟩
  · rw [D.support_eq_image_of_figure_eq E hE]
    rintro _ ⟨⟨x, hx, rfl⟩, hc⟩
    refine hgU _ (hin x hx ?_)
    by_contra hn
    have hk : Θ x ∉ K := fun hk => hout _ hx hn (hUc (hKU hk))
    exact hout _ hx hn (hfix _ hk ▸ hc)
  · rw [T.figure_map H hH, hfig, hinner]
    have key := map_sup_figureImage hU hβ (φ := g) hgd hgU hK hKU H happ hHout ⊥
      (fun z hz => hz.elim) (fun w hw => hw.elim) ((innerFigure D.figure).map Θ) ?_ ?_
    · rwa [bot_sup_eq, bot_sup_eq] at key
    · rintro _ ⟨z, hz, rfl⟩
      exact hin _ (D.fst_mem_support_of_mem_figure hz.1) hz.2
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
      exact hin _ (D.plaque_mem_support c q.2) (D.plaque_mem_openCube c _ q.2)

end FieldTheoryResults.Orbifold

end
