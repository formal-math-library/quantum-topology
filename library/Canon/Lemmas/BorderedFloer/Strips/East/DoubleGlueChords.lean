/-
The chords of the glued curves of two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueFacts
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleInner
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSetup
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZeroDisc
import Canon.Lemmas.BorderedFloer.Strips.East.SimpleCriterion
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroPerturbation

/-!
# The chords of the glued curves of two merging sheets

A point of the glued surface at east infinity is either an old puncture off the two discs, near
which the glued map is that of the model and so keeps the chord, or one of the punctures of the
piece of the half-plane, with the chords between the outer ends of the two chords of the pair.
So with the moved heights the glued map carries the chords of the set which the pair resolves.

## Main results

* `BorderedFloer.Strips.East.DoublePair.eventually_glued_chords`: the chords.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover FloerAnalysis
open BorderedRiemannSurface EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips.East

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A point of the open strip does not go to the circle. -/
private theorem norm_toDisc_ne_one {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ‖toDisc w‖ ≠ 1 := by
  intro h
  have hI := Ioo_subset_Icc_self hw
  rw [toDisc, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (exp_add_I_ne_zero hI))] at h
  have h2 := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im] at h2
  have him : 0 < (Complex.exp (Complex.I * Real.pi * w)).im := by
    rw [Complex.exp_im]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
      simp <;> nlinarith [Real.pi_pos, hw.1, hw.2]
  linarith

section Image

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {i : X → X'} {O : Set X}

omit [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanHalfSpace 2) X'] in
/-- The inverse of an injective open map is continuous. -/
private theorem continuousOn_invFunOn [Nonempty X] (hO : IsOpen O) (hi : InjOn i O)
    (hio : ∀ O' ⊆ O, IsOpen O' → IsOpen (i '' O')) :
    ContinuousOn (Function.invFunOn i O) (i '' O) := by
  refine continuousOn_iff'.2 fun W hW => ⟨i '' (W ∩ O), hio _ inter_subset_right (hW.inter hO), ?_⟩
  ext y
  constructor
  · rintro ⟨hy, r, hr, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hr] at hy
    exact ⟨⟨r, ⟨hy, hr⟩, rfl⟩, r, hr, rfl⟩
  · rintro ⟨⟨r, ⟨hrW, hr⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hr], r, hr, rfl⟩

/-- **A chord under a local homeomorphism** that respects the boundary. -/
theorem hasChord_image {u : X → H.Surface} {u' : X' → H.Surface} {q : X}
    {c : Fin (4 * k) × Fin (4 * k)} (hO : IsOpen O) (hq : q ∈ O) (hi : InjOn i O)
    (hic : ContinuousOn i O) (hio : ∀ O' ⊆ O, IsOpen O' → IsOpen (i '' O'))
    (hib : ∀ r ∈ O, i r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hu : ∀ r ∈ O, u' (i r) = u r) (hc : H.HasChord u q c) : H.HasChord u' (i q) c := by
  have : Nonempty X := ⟨q⟩
  obtain ⟨hlt, N, hN, θ, hθc, hθ, hends⟩ := hc
  set N₀ := interior N ∩ O with hN₀
  have hN₀o : IsOpen N₀ := isOpen_interior.inter hO
  have hqN₀ : q ∈ N₀ := ⟨mem_interior_iff_mem_nhds.2 hN, hq⟩
  have hback : ∀ {r}, r ∈ N₀ → i r ≠ i q → r ∈ N \ {q} := fun hr hne =>
    ⟨interior_subset hr.1, fun e => hne (congrArg i e)⟩
  refine ⟨hlt, i '' N₀, (hio _ inter_subset_right hN₀o).mem_nhds ⟨q, hqN₀, rfl⟩,
    θ ∘ Function.invFunOn i O, ?_, ?_, ?_⟩
  · refine hθc.comp ((continuousOn_invFunOn hO hi hio).mono
      (sdiff_subset.trans (image_mono inter_subset_right))) ?_
    rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    rw [hi.leftInvOn_invFunOn hr.2]
    exact hback hr hne
  · rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    simp only [Function.comp_apply, hi.leftInvOn_invFunOn hr.2, hu r hr.2]
    exact hθ r (hback hr hne)
  · intro U' hU' a ha
    have hpre : i ⁻¹' U' ∩ N₀ ∈ 𝓝 q :=
      inter_mem ((hic.continuousAt (hO.mem_nhds hq)).preimage_mem_nhds hU') (hN₀o.mem_nhds hqN₀)
    obtain ⟨r, ⟨⟨⟨hrU, -⟩, hrb⟩, hrq⟩, hra⟩ := hends _ hpre a ha
    exact ⟨i r, ⟨⟨⟨hrU.1, r, hrU.2, rfl⟩, (hib r hrU.2.2).2 hrb⟩,
      fun e => hrq (hi hrU.2.2 hq e)⟩, by simpa [hi.leftInvOn_invFunOn hrU.2.2] using hra⟩

end Image

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ}
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- Near a puncture the maps of families near that of the curve are it times the exponential of
something small. -/
private theorem exists_exp_nhd (h : IsCurveData H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    (∀ᶠ η in 𝓝 η₀, (∀ q, M.curve η q = H.puncture ↔ q ∈ E) ∧
        ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
          ((v q).re = 1 ∧ M.curve η q ∈ H.alphaSet) ∨
            ((v q).re = 0 ∧ M.curve η q ∈ H.betaSet)) ∧
      ∀ q ∈ E, ∀ ε > (0 : ℝ), ∃ O : Set X, IsOpen O ∧ q ∈ O ∧
        (∀ r ∈ O, r ∉ Pm ∪ Pp ∧ (r ∈ E → r = q) ∧ u r ∈ H.endChart.source) ∧
        ∀ᶠ η in 𝓝 η₀, ∀ r ∈ O, M.curve η r ∈ V ∧ ∃ w : ℂ, ‖w‖ < ε ∧
          M.curve η r ∈ H.endChart.source ∧
            H.endChart (M.curve η r) = H.endChart (u r) * Complex.exp w := by
  have := ‹BorderedRiemannSurface X›.toT2Space
  have : SecondCountableTopology (EuclideanHalfSpace 2) := by
    unfold EuclideanHalfSpace
    infer_instance
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hc hδ.pos)
  have hcc : c ≤ c' := (le_max_left c 0).trans hc'.le
  have hnear := M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
    fun i x => (hη₀ i x).trans (le_max_left c 0)
  refine ⟨hnear.mono fun η hη => M.curve_facts hv hbd hp' hδ hc'δ hη, fun q hq ε hε => ?_⟩
  have hqP : q ∉ Pm ∪ Pp := fun hP => disjoint_left.1 h.punctures.2.2.2 hP hq
  have hsrc : u q ∈ H.endChart.source := (h.eq_puncture_iff q).2 hq ▸ H.endChart_spec.1
  have hVev : ∀ᶠ a in 𝓝 η₀ ×ˢ 𝓝 q, M.curve a.1 a.2 ∈ V := by
    have h1 := (M.continuousAt_curve hv hbd hp hp' hδ hc hη₀ q).tendsto
    rw [nhds_prod_eq, hu, (h.eq_puncture_iff q).2 hq] at h1
    exact h1.eventually hV
  have hwev : ∀ᶠ a : (Fin M.cover.size → TR.StripSections 1 p) × X in 𝓝 η₀ ×ˢ 𝓝 q,
      ∃ w : ℂ, ‖w‖ < ε ∧ M.curve a.1 a.2 ∈ H.endChart.source ∧
        H.endChart (M.curve a.1 a.2) = H.endChart (u a.2) * Complex.exp w := by
    by_contra hn
    obtain ⟨ns, hns, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hn)
    obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 hns
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually hnear)
    have hshift := tendsto_add_atTop_nat N
    have h3 := M.isExpNear_curve hv hbd h.punctures.2.2.2 hp hp' hδ hc'δ
      (fun i x => (hη₀ i x).trans hcc) hu (h1.comp hshift)
      (fun n => hN (n + N) (Nat.le_add_left N n)) q hq ε hε
    obtain ⟨n, hn'⟩ := ((tendsto_id.prodMk (h2.comp hshift)).eventually h3).exists
    exact hbad (n + N) hn'
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 (hVev.and hwev)
  refine ⟨interior ({r | pb r} ∩ u ⁻¹' H.endChart.source) ∩ (Pm ∪ Pp ∪ (E \ {q}))ᶜ,
    isOpen_interior.inter ?_, ⟨mem_interior_iff_mem_nhds.2 (inter_mem hpb
      (h.continuous.1.continuousAt.preimage_mem_nhds (H.endChart.open_source.mem_nhds hsrc))),
      fun h' => h'.elim hqP fun h'' => h''.2 rfl⟩, fun r hr => ⟨fun h' => hr.2 (.inl h'),
      fun hrE => by_contra fun hne => hr.2 (.inr ⟨hrE, hne⟩), (interior_subset hr.1).2⟩, ?_⟩
  · exact (h.punctures.1.subset (union_subset_union_right _ sdiff_subset)).isClosed.isOpen_compl
  · exact hpa.mono fun η hη r hr => hP hη (interior_subset hr.1).1

namespace DoublePair

variable {t₀ : ℝ} (D : DoublePair M t₀)

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The centre of a sheet is the puncture. -/
private theorem sheet_zero_eq (k : Bool) : D.sheet k 0 = D.puncture k := by
  refine ((D.spec k).east _ (planePoint_mem ⟨mem_ball_self (D.spec k).radius.1,
    show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩)).2 ?_
  rw [planePoint, edgeCoord_eastPoint]

/-- The closed rims of the two sheets. -/
private def rims : Set X :=
  ⋃ k, D.sheet k '' (closedBall 0 D.cut.rOut ∩ {w | 0 ≤ w.im})

omit [BorderedRiemannSurface X] [CompactSpace X] in
private theorem isClosed_rims [T2Space X] : IsClosed D.rims :=
  isClosed_iUnion_of_finite fun k => (((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
      ((D.continuousOn_sheet k).mono
        (inter_subset_inter_left _ (closedBall_subset_ball D.cut_lt)))).isClosed

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- Off the rims a point is on the old part and the map is that of the model. -/
private theorem of_notMem_rims {r : X} (hr : r ∉ D.rims) :
    r ∈ D.outer ∧ ∀ s (η : Fin M.cover.size → TR.StripSections 1 p),
      D.outerCurve s η r = M.curve η r := by
  obtain ⟨-, h3, -⟩ := D.gluingRadius_spec
  have := D.cut.rIn_lt_rOut
  have := D.cut.rIn_pos
  refine ⟨fun k ⟨w, hw, he⟩ => hr (mem_iUnion.2 ⟨k, w, ⟨mem_closedBall_zero_iff.2 ?_, hw.2⟩, he⟩),
    fun s η => D.outerCurve_of_far s η fun k hk => ?_⟩
  · linarith [mem_ball_zero_iff.1 hw.1]
  · by_contra hlt
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    exact hr (mem_iUnion.2
      ⟨k, _, ⟨mem_closedBall_zero_iff.2 (not_le.1 hlt).le, hw.2⟩, he⟩)

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The only punctures in the rims are the two centres. -/
private theorem notMem_rims {q : X} (hq : q ∈ E) (hne : ∀ k, q ≠ D.puncture k) :
    q ∉ D.rims := by
  intro h
  obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 h
  have hwD : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨closedBall_subset_ball D.cut_lt hw.1, hw.2⟩
  exact hne k (by rw [(D.sheet_mem_east_iff k hwD).1 hq, D.sheet_zero_eq k])

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The old punctures off the inner parts are those off the pair. -/
private theorem mem_east_outer_iff {q : X} :
    q ∈ E ∩ D.outer ↔ q ∈ E ∧ ∀ k, q ≠ D.puncture k := by
  refine ⟨fun h => ⟨h.1, fun k e => h.2 k ⟨0, ⟨mem_ball_self D.gluingRadius_spec.1,
      show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩,
    (D.sheet_zero_eq k).trans e.symm⟩⟩,
    fun h => ⟨h.1, (D.of_notMem_rims (p := 1) (D.notMem_rims h.1 h.2)).1⟩⟩

variable {D} {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'} {j : ℂ → X'}

namespace IsGlued

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The punctures of the piece are off the old part. -/
private theorem ne_of_root (h : D.IsGlued b β s f i j) {z : ℂ}
    (hz : z = (s.1 : ℂ) ∨ z = -(s.2 : ℂ)) {a : X} (ha : a ∈ D.outer) : i a ≠ j z := fun he => by
  obtain ⟨hm, -, hc⟩ := h.root_mem hz
  have := ((h.eq_iff a ha z hm).1 he).1
  rw [hc, norm_zero] at this
  linarith [D.gluingRadius_spec.1]

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The boundary of the glued surface in the old part. -/
private theorem mem_boundary_left (h : D.IsGlued b β s f i j) (hv : IsStripMap v Pm Pp)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b q).re ∈ Ioo (0 : ℝ) 1) {r : X}
    (hr : r ∈ D.outer) (hrP : r ∉ Pm ∪ Pp) :
    i r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X := by
  rw [h.boundary_iff, h.map_left r hr, IsStripMap.completion_of_notMem hrP]
  refine ⟨fun h1 => by_contra fun hb => norm_toDisc_ne_one (hre r hb) h1,
    fun hb => norm_toDisc_of_line ?_⟩
  rw [M.data.deform_of_mem_boundary b hb, re_heightShift]
  exact hv.boundary r hb hrP

omit [BorderedRiemannSurface X] [CompactSpace X] in
include hv hbd in
/-- **An old puncture keeps its chord.** -/
private theorem hasChord_left (h : D.IsGlued b β s f i j) (hd : IsCurveData H Js x y ρs Pm Pp E u v)
    {η : Fin M.cover.size → TR.StripSections 1 p} {K : H.StructureFamily}
    (hK : (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hre : ∀ q ∉ (𝓡∂ 2).boundary X, (M.data.deform b q).re ∈ Ioo (0 : ℝ) 1)
    (hU : Continuous (D.gluedCurve s η i j)) {B : Set ℂ} (hB : B.Finite)
    (hsec : ∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ sec : ℂ → X',
      ContinuousOn sec O → (∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) →
        CauchyTransform.IsSurfaceCurveOn K (D.gluedCurve s η i j ∘ sec) id O)
    (hpunct : ∀ q, M.curve η q = H.puncture ↔ q ∈ E)
    (hside : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ M.curve η q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.curve η q ∈ H.betaSet))
    {δ : ℝ} (hδ : δ ≤ 1) (hray : ∀ (a a' : H.Surface) (w : ℂ), ‖w‖ < δ →
      a ∈ H.endChart.source → a' ∈ H.endChart.source → a ≠ H.puncture →
      a ∈ H.alphaSet ∪ H.betaSet → a' ∈ H.alphaSet ∪ H.betaSet →
      H.endChart a' = H.endChart a * Complex.exp w →
        w.im = 0 ∧ ∀ i, a' ∈ range (H.arc i) ↔ a ∈ range (H.arc i))
    {O : Set X} (hO : IsOpen O) {q : X} (hq : q ∈ O) (hqE : q ∈ E) (hrims : Disjoint O D.rims)
    (hiso : ∀ r ∈ O, r ∉ Pm ∪ Pp ∧ (r ∈ E → r = q) ∧ u r ∈ H.endChart.source)
    (hrel : ∀ r ∈ O, M.curve η r ∈ V ∧ ∃ w : ℂ, ‖w‖ < δ ∧
      M.curve η r ∈ H.endChart.source ∧
        H.endChart (M.curve η r) = H.endChart (u r) * Complex.exp w)
    {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u q c) :
    H.HasChord (D.gluedCurve s η i j) (i q) c := by
  have : Nonempty X := ⟨q⟩
  have := h.surface.1
  have := h.surface.2
  set U := D.gluedCurve s η i j with hUdef
  have hout : O ⊆ D.outer := fun r hr =>
    (D.of_notMem_rims (p := p) (disjoint_left.1 hrims hr)).1
  have hUi : ∀ r ∈ O, U (i r) = M.curve η r := fun r hr => by
    rw [hUdef, h.gluedCurve_left η (hout hr),
      (D.of_notMem_rims (disjoint_left.1 hrims hr)).2 s η]
  have hio : ∀ O' ⊆ O, IsOpen O' → IsOpen (i '' O') := fun O' hO' hO'o =>
    h.isOpen_left O' hO'o fun l => (hrims.mono_left hO').mono_right <|
      subset_trans (image_mono (inter_subset_inter_left _ (closedBall_subset_closedBall (by
        obtain ⟨h1, h3, -⟩ := D.gluingRadius_spec
        linarith [D.cut.rIn_lt_rOut]))))
        (subset_iUnion (fun k => D.sheet k '' (closedBall 0 D.cut.rOut ∩ {w | 0 ≤ w.im})) l)
  have hinj : InjOn i O := h.injOn_left.mono hout
  have hinv : ∀ r ∈ O, Function.invFunOn i O (i r) = r := fun r hr => hinj.leftInvOn_invFunOn hr
  have hib : ∀ r ∈ O, i r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X := fun r hr =>
    h.mem_boundary_left hv hre (hout hr) (hiso r hr).1
  have hN : i '' O ∈ 𝓝 (i q) := (hio O subset_rfl hO).mem_nhds ⟨q, hq, rfl⟩
  refine hasChord_of_exp (u := u ∘ Function.invFunOn i O) (N := i '' O)
    ((hib q hq).2 (hd.punctures.2.1 (.inr hqE)))
    (hasChord_image hO hq hinj (h.continuousOn_left.mono hout) hio hib
      (fun r hr => congrArg u (hinv r hr)) hc) hU
    ((hUi q hq).trans ((hpunct q).2 hqE)) hδ hray hN
    (hd.continuous.1.comp_continuousOn (continuousOn_invFunOn hO hinj hio)) ?_ ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    simp only [Function.comp_apply, hinv r hr, hUi r hr]
    refine ⟨(hiso r hr).2.2, fun hne e => hne ?_, (hrel r hr).2⟩
    rw [(hiso r hr).2.1 ((hd.eq_puncture_iff r).1 e)]
  · rintro _ ⟨r, hr, rfl⟩ hne hb
    simp only [Function.comp_apply, hinv r hr, hUi r hr]
    have hn : r ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E) := ⟨(hib r hr).1 hb, fun h' => h'.elim
      (hiso r hr).1 fun hrE => hne (congrArg i ((hiso r hr).2.1 hrE))⟩
    constructor
    · rcases hbd r hn with h' | h'
      exacts [.inl h'.2, .inr h'.2]
    · rcases hside r hn with h' | h'
      exacts [.inl h'.2, .inr h'.2]
  · intro e he z hz ht hzO
    obtain ⟨r, hr, hrz⟩ := hzO
    have hW : IsStripMap (gluedProj f) (i '' Pm) (i '' Pp) :=
      h.isDiscMap.1.isStripMap_stripInv h.isDiscMap.2 (fun _ => rfl)
        (fun _ => h.map_eq_one_iff.symm) fun _ => h.map_eq_neg_one_iff.symm
    have hc' := isSurfaceCurveOn_param_of_sections hW hU hK hB hsec he
    have hmem : U (param e z) ∈ V ∧ U (param e z) ∈ H.endChart.source := by
      rw [← hrz, hUi r hr]
      obtain ⟨hV', w, -, hs, -⟩ := hrel r hr
      exact ⟨hV', hs⟩
    exact EastInfinity.differentiableAt_endChart_comp_of_eq (J := K) (U := U ∘ param e)
      ((hc'.smooth z ⟨hz, ht⟩).contMDiffAt (hc'.isOpen.mem_nhds ⟨hz, ht⟩))
      ((hK.2 _ (Ioo_subset_Icc_self (hc'.strip z ⟨hz, ht⟩))).2 _ hmem.1)
      (hc'.equation z ⟨hz, ht⟩) hmem.2

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- **The chords at the punctures of the piece.** -/
private theorem hasChord_right (h : D.IsGlued b β s f i j)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    {σ τ : Finset (Fin (4 * k) × Fin (4 * k))} {cs : Bool → Fin (4 * k) × Fin (4 * k)}
    (hD : D.HasChords σ τ cs)
    (hη : ∀ k, DifferentiableOn ℂ (D.reading η k) (ball 0 D.cut.rIn))
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η)
    (hsmall : ∀ z ∈ D.piece s, ‖D.innerValue s η z‖ < M.size * Real.exp M.radius) :
    H.HasChord (D.gluedCurve s η i j) (j (s.1 : ℂ)) ((cs false).1, (cs true).2) ∧
      (D.right ≠ 0 →
        H.HasChord (D.gluedCurve s η i j) (j (-(s.2 : ℂ))) ((cs true).1, (cs false).2)) := by
  have := h.surface.2.toT2Space
  obtain ⟨hp, hq, -, -⟩ := h.small
  refine D.hasChord_innerCurve hη (cs := cs) (fun b => ?_) (fun b => ?_) hp hq h.continuousOn_right
    h.injOn_right h.isOpen_right (fun z hz _ => ?_) (fun z hz => h.gluedCurve_right hmatch hz)
    hsmall
  · cases b
    · simpa using hD.angle_eq.2.symm
    · simpa using hD.angle_eq.1.symm
  · cases b
    · simpa using hD.exponent_sheet.2
    · simpa using hD.exponent_sheet.1
  · have hw := h.doubleCover_mem hz
    have h2 := h.radius_le
    have hwn := mem_ball_zero_iff.1 hw.1
    have hwi := abs_le.1 (Complex.abs_im_le_norm (doubleCover s.1 s.2 z))
    have hre : (eastPoint (t₀ + β) (doubleCover s.1 s.2 z)).re =
        1 - (doubleCover s.1 s.2 z).im := by simp [eastPoint]; ring
    rw [h.boundary_iff, h.map_right z hz, (toDisc_near_one (by
      rw [hre]; constructor <;> linarith [hwi.1, hwi.2])).2.2.2, hre, sub_eq_self,
      doubleCover_im_eq_zero_iff hp.le hq.le]

omit [BorderedRiemannSurface X] [CompactSpace X] in
open scoped Classical in
/-- The labels of the punctures of the glued surface. -/
private theorem exists_labels {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))} (hg : D.IsGlued b β s f i j)
    {lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k))}
    (hlab : BijOn lab univ {e | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]})
    {i₀ : Fin (ρs.set l τ).length} (hi₀ : (i₀ : ℕ) = l)
    {cs : Bool → Fin (4 * k) × Fin (4 * k)} (hD : D.HasChords ρs[l] τ cs)
    (hpair : ∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b)) :
    let c := fun m : Fin (ρs.set l τ).length => m.cast (List.length_set : _ = ρs.length)
    ∃ lab' : D.gluedEast s i j → Fin ρs.length × (Fin (4 * k) × Fin (4 * k)),
      BijOn lab' univ {e | e.2 ∈ ρs[(e.1 : ℕ)]} ∧ ∀ q : D.gluedEast s i j,
        (∃ r : E, (r : X) ∈ D.outer ∧ i r = q ∧ lab' q = (c (lab r).1, (lab r).2)) ∨
        ((q : X') = j (s.1 : ℂ) ∧ lab' q = (c i₀, (cs false).1, (cs true).2)) ∨
        (D.right ≠ 0 ∧ (q : X') = j (-(s.2 : ℂ)) ∧
          lab' q = (c i₀, (cs true).1, (cs false).2)) := by
  intro c
  have hlen : (ρs.set l τ).length = ρs.length := List.length_set
  -- the two new chords
  set c₁ := ((cs false).1, (cs true).2) with hc₁
  set c₂ := ((cs true).1, (cs false).2) with hc₂
  set lab' : D.gluedEast s i j → Fin ρs.length × (Fin (4 * k) × Fin (4 * k)) := fun q =>
    if hq : ∃ r : E, (r : X) ∈ D.outer ∧ i r = q then
      ((lab hq.choose).1.cast hlen, (lab hq.choose).2)
    else if (q : X') = j (s.1 : ℂ) then (i₀.cast hlen, c₁) else (i₀.cast hlen, c₂) with hlab'
  have hold : ∀ (r : E) (q : D.gluedEast s i j), (r : X) ∈ D.outer → i r = q →
      lab' q = ((lab r).1.cast hlen, (lab r).2) := fun r q hr he => by
    have hex : ∃ r : E, (r : X) ∈ D.outer ∧ i r = q := ⟨r, hr, he⟩
    simp only [hlab', dif_pos hex]
    rw [show hex.choose = r from Subtype.ext
      (hg.injOn_left hex.choose_spec.1 hr (hex.choose_spec.2.trans he.symm))]
  have hnold : ∀ z, z = (s.1 : ℂ) ∨ z = -(s.2 : ℂ) → ¬ ∃ r : E, (r : X) ∈ D.outer ∧ i r = j z :=
    fun z hz' ⟨r, hr, he⟩ => hg.ne_of_root hz' hr he
  have hne12 : j (-(s.2 : ℂ)) ≠ j (s.1 : ℂ) := fun e => by
    have := hg.injOn_right (hg.root_mem (.inr rfl)).1 (hg.root_mem (.inl rfl)).1 e
    have := congrArg Complex.re this
    simp at this
    linarith [hg.small.1, hg.small.2.1]
  have hlab₁ : ∀ q : D.gluedEast s i j, (q : X') = j (s.1 : ℂ) → lab' q = (i₀.cast hlen, c₁) :=
    fun q hq => by
      simp only [hlab']
      rw [dif_neg (hq ▸ hnold _ (.inl rfl)), if_pos hq]
  have hlab₂ : ∀ q : D.gluedEast s i j, (q : X') = j (-(s.2 : ℂ)) → lab' q = (i₀.cast hlen, c₂) :=
    fun q hq => by
      simp only [hlab']
      rw [dif_neg (hq ▸ hnold _ (.inr rfl)), if_neg (hq ▸ hne12)]
  have hcases : ∀ q : D.gluedEast s i j, (∃ r : E, (r : X) ∈ D.outer ∧ i r = q) ∨
      (q : X') = j (s.1 : ℂ) ∨ (D.right ≠ 0 ∧ (q : X') = j (-(s.2 : ℂ))) := by
    rintro ⟨q, ⟨r, hr, rfl⟩ | ⟨z, hz', rfl⟩⟩
    · exact .inl ⟨⟨r, hr.1⟩, hr.2, rfl⟩
    · rcases hz' with rfl | ⟨h0, rfl⟩
      exacts [.inr (.inl rfl), .inr (.inr ⟨h0, rfl⟩)]
  -- chords that stay
  have hset : ∀ m : Fin (ρs.set l τ).length, (m : ℕ) ≠ l →
      (ρs.set l τ)[(m : ℕ)] = ρs[((m.cast hlen : Fin ρs.length) : ℕ)] := fun m hm => by
    simp [Ne.symm hm]
  have hstay : ∀ r : E, (r : X) ∈ D.outer →
      (lab r).2 ∈ ρs[(((lab r).1.cast hlen : Fin ρs.length) : ℕ)] := fun r hr => by
    have hm := hlab.mapsTo (mem_univ r)
    simp only [mem_ofPred_eq] at hm
    by_cases hl' : ((lab r).1 : ℕ) = l
    · simp only [hl', List.getElem_set_self] at hm
      have hi : (lab r).1 = i₀ := Fin.ext (hl'.trans hi₀.symm)
      simp only [Fin.val_cast, hl']
      refine (hD.mem_iff _).2 (.inl ⟨hm, ?_, ?_⟩) <;> intro e
      · obtain ⟨hbE, hbl⟩ := hpair true
        have : r = ⟨D.puncture true, hbE⟩ :=
          hlab.injOn (mem_univ _) (mem_univ _) (by rw [hbl]; exact Prod.ext hi e)
        exact ((D.mem_east_outer_iff.1 ⟨r.2, hr⟩).2 true) (congrArg Subtype.val this)
      · obtain ⟨hbE, hbl⟩ := hpair false
        have : r = ⟨D.puncture false, hbE⟩ :=
          hlab.injOn (mem_univ _) (mem_univ _) (by rw [hbl]; exact Prod.ext hi e)
        exact ((D.mem_east_outer_iff.1 ⟨r.2, hr⟩).2 false) (congrArg Subtype.val this)
    · rwa [← hset _ hl']
  -- the new chords differ from the old ones
  have hfresh : ∀ (r : E) c', c' ∉ τ → ((lab r).1.cast hlen, (lab r).2) ≠
      ((i₀.cast hlen, c') : Fin ρs.length × _) := fun r c' hc' e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have hm := hlab.mapsTo (mem_univ r)
    rw [Fin.cast_inj] at e1
    simp only [mem_ofPred_eq, e1, hi₀, List.getElem_set_self] at hm
    exact hc' (e2 ▸ hm)
  refine ⟨lab', ⟨fun q _ => ?_, fun q _ q' _ e => ?_, ?_⟩, fun q => ?_⟩
  · rcases hcases q with ⟨r, hr, he⟩ | he | ⟨h0, he⟩
    · simpa [hold r q hr he] using hstay r hr
    · simp only [mem_ofPred_eq, hlab₁ q he, Fin.val_cast, hi₀]
      exact (hD.mem_iff _).2 (.inr (.inl rfl))
    · simp only [mem_ofPred_eq, hlab₂ q he, Fin.val_cast, hi₀]
      exact (hD.mem_iff _).2 (.inr (.inr ⟨h0, rfl⟩))
  · refine Subtype.ext ?_
    rcases hcases q with ⟨r, hr, he⟩ | he | ⟨h0, he⟩ <;>
      rcases hcases q' with ⟨r', hr', he'⟩ | he' | ⟨h0', he'⟩
    · rw [hold r q hr he, hold r' q' hr' he'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      rw [← he, ← he',
        hlab.injOn (mem_univ r) (mem_univ r') (Prod.ext (Fin.cast_injective hlen e1) e2)]
    · rw [hold r q hr he, hlab₁ q' he'] at e
      exact absurd e (hfresh r _ hD.fresh.1)
    · rw [hold r q hr he, hlab₂ q' he'] at e
      exact absurd e (hfresh r _ (hD.fresh.2 h0').1)
    · rw [hlab₁ q he, hold r' q' hr' he'] at e
      exact absurd e.symm (hfresh r' _ hD.fresh.1)
    · rw [he, he']
    · rw [hlab₁ q he, hlab₂ q' he'] at e
      exact absurd (Prod.ext_iff.1 e).2.symm (hD.fresh.2 h0').2
    · rw [hlab₂ q he, hold r' q' hr' he'] at e
      exact absurd e.symm (hfresh r' _ (hD.fresh.2 h0).1)
    · rw [hlab₂ q he, hlab₁ q' he'] at e
      exact absurd (Prod.ext_iff.1 e).2 (hD.fresh.2 h0).2
    · rw [he, he']
  · rintro ⟨m, c'⟩ hm
    simp only [mem_ofPred_eq] at hm
    have hpre : ∀ hc' : c' ∈ (ρs.set l τ)[((m.cast hlen.symm : Fin (ρs.set l τ).length) : ℕ)],
        (∀ b, (m.cast hlen.symm, c') ≠ (i₀, cs b)) → (m, c') ∈ lab' '' univ := fun hc' hne => by
      obtain ⟨r, -, hr⟩ := hlab.surjOn
        (show (m.cast hlen.symm, c') ∈
          {e : Fin (ρs.set l τ).length × _ | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]} from hc')
      have hrout : (r : X) ∈ D.outer := (D.mem_east_outer_iff.2 ⟨r.2, fun b e => by
        obtain ⟨hbE, hbl⟩ := hpair b
        refine hne b ?_
        rw [← hr, ← hbl]
        exact congrArg lab (Subtype.ext e)⟩).2
      exact ⟨⟨i r, .inl ⟨r, ⟨r.2, hrout⟩, rfl⟩⟩, mem_univ _, by
        rw [hold r _ hrout rfl, hr]; rfl⟩
    by_cases hml : (m : ℕ) = l
    · have hm' : m = i₀.cast hlen := Fin.ext (by simp [hml, hi₀])
      simp only [hml] at hm
      rcases (hD.mem_iff c').1 hm with ⟨hτ', h1, h2⟩ | rfl | ⟨h0, rfl⟩
      · refine hpre (by simpa [hml] using hτ') fun b e => ?_
        cases b
        exacts [h2 (Prod.ext_iff.1 e).2, h1 (Prod.ext_iff.1 e).2]
      · exact ⟨⟨j (s.1 : ℂ), .inr ⟨_, .inl rfl, rfl⟩⟩, mem_univ _, by rw [hlab₁ _ rfl, hm']⟩
      · exact ⟨⟨j (-(s.2 : ℂ)), .inr ⟨_, .inr ⟨h0, rfl⟩, rfl⟩⟩, mem_univ _, by
          rw [hlab₂ _ rfl, hm']⟩
    · refine hpre (by rw [hset _ (by simpa using hml)]; simpa using hm) fun b e => hml ?_
      simpa [hi₀] using congrArg Fin.val (Prod.ext_iff.1 e).1
  · rcases hcases q with ⟨r, hr, he⟩ | he | ⟨h0, he⟩
    exacts [.inl ⟨r, hr, he, hold r q hr he⟩, .inr (.inl ⟨he, hlab₁ q he⟩),
      .inr (.inr ⟨h0, he, hlab₂ q he⟩)]

end IsGlued

end DoublePair

/-- **The glued map carries the chords of the set which the pair resolves**: near the parameter
and family of the curve, at every matched zero whose glued map is continuous, solves the equation
on the sections and is small on the piece. -/
theorem DoublePair.eventually_glued_chords {l : ℕ} {hl : l < ρs.length}
    {τ : Finset (Fin (4 * k) × Fin (4 * k))}
    (h : IsCurveData H Js x y (ρs.set l τ) Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hp : 2 < p) (hp' : p ≠ ⊤) {t : Fin (ρs.set l τ).length → ℝ}
    {lab : E → Fin (ρs.set l τ).length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {e | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    {i₀ : Fin (ρs.set l τ).length} (hi₀ : (i₀ : ℕ) = l) (D : DoublePair M (t i₀))
    {cs : Bool → Fin (4 * k) × Fin (4 * k)} (hD : D.HasChords ρs[l] τ cs)
    (hpair : ∀ b, ∃ hb : D.puncture b ∈ E, lab ⟨D.puncture b, hb⟩ = (i₀, cs b))
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsMatchedZero hv hbd a.1 a.2 →
        (∀ z ∈ D.piece a.1, ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius) →
        ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
          Continuous (D.gluedCurve a.1 a.2.2 i j) →
          ∀ B : Set ℂ, B.Finite →
          (∀ O : Set ℂ, IsOpen O → (∀ z ∈ O, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ sec : ℂ → X',
            ContinuousOn sec O → (∀ z ∈ O, sec z ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f (sec z) = z) →
              CauchyTransform.IsSurfaceCurveOn (J a.2.1.1)
                (D.gluedCurve a.1 a.2.2 i j ∘ sec) id O) →
          ∃ (t' : Fin ρs.length → ℝ)
            (lab' : D.gluedEast a.1 i j → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
            StrictMono t' ∧ BijOn lab' univ {e | e.2 ∈ ρs[(e.1 : ℕ)]} ∧
              ∀ q : D.gluedEast a.1 i j, gluedProj f q = 1 + t' (lab' q).1 * Complex.I ∧
                H.HasChord (D.gluedCurve a.1 a.2.2 i j) q (lab' q).2 := by
  have := ‹BorderedRiemannSurface X›.toT2Space
  obtain ⟨r₀, hr₀, hr₁, hray⟩ := exists_ray_of_exp H
  obtain ⟨hglobal, hold⟩ := exists_exp_nhd hv hbd h hV hp hp' hδ hc hη₀ hu
  choose O hOo hqO hOiso hOev using fun q : E => hold q q.2 r₀ hr₀
  have := (h.punctures.1.subset (subset_union_right : E ⊆ _)).to_subtype
  have hη : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.2) (𝓝 (0, (M.base, η₀))) (𝓝 η₀) :=
    (continuous_snd.comp continuous_snd).tendsto' _ _ rfl
  have hbz : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1.2.2) (𝓝 (0, (M.base, η₀))) (𝓝 0) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).tendsto'
      _ _ rfl
  filter_upwards [hη.eventually (hglobal.and (eventually_all.2 hOev)),
    hbz.eventually (eventually_strictMono_heightShift M.data.bump)]
    with a ⟨⟨hpunct, hside⟩, hrel⟩ hmono hz hsmall β X' _ _ f i j hg hU B hB hsec
  have hlen : (ρs.set l τ).length = ρs.length := List.length_set
  -- the levels of the old punctures and of the new ones
  have hlevel : ∀ q : E, (q : X) ∈ D.outer → gluedProj f (i q) =
      1 + ((heightShift M.data.bump a.2.1.2.2 (1 + t (lab q).1 * Complex.I)).im : ℂ) * Complex.I :=
    fun q hq => by
      rw [hg.gluedProj_left hq fun hP => disjoint_left.1 h.punctures.2.2.2 hP q.2,
        M.data.deform_of_mem_boundary _ (h.punctures.2.1 (.inr q.2)), (hch q).1]
      exact Complex.ext (by simp) (by simp)
  have hβ : (heightShift M.data.bump a.2.1.2.2 (1 + t i₀ * Complex.I)).im = t i₀ + β := by
    obtain ⟨hbE, -⟩ := hpair true
    have h1 := hg.shift true 0 ⟨mem_ball_self (D.spec true).radius.1,
      show (0 : ℝ) ≤ (0 : ℂ).im from le_rfl⟩
    rw [D.sheet_zero_eq true, M.data.deform_of_mem_boundary _ (h.punctures.2.1 (.inr hbE)),
      (D.spec true).puncture.2.2] at h1
    simp [h1, eastPoint]
  have hnew : ∀ z, z = (a.1.1 : ℂ) ∨ z = -(a.1.2 : ℂ) → gluedProj f (j z) =
      1 + ((heightShift M.data.bump a.2.1.2.2 (1 + t i₀ * Complex.I)).im : ℂ) * Complex.I :=
    fun z hz' => by
      obtain ⟨hzp, -, hc⟩ := hg.root_mem hz'
      rw [hg.gluedProj_right hzp, hc, hβ]
      simp [eastPoint]
  obtain ⟨hR, hR'⟩ := hg.hasChord_right hD (hz.differentiableOn_reading hp hp') hz.matched hsmall
  obtain ⟨lab', hbij, hspec⟩ := hg.exists_labels hlab hi₀ hD hpair
  refine ⟨fun m => (heightShift M.data.bump a.2.1.2.2 (1 + t (m.cast hlen.symm) * Complex.I)).im,
    lab', fun m m' hm => hmono (ht hm), hbij, fun q => ?_⟩
  rcases hspec q with ⟨r, hr, he, hq⟩ | ⟨he, hq⟩ | ⟨h0, he, hq⟩
  · obtain ⟨hrE, hrne⟩ := D.mem_east_outer_iff.1 ⟨r.2, hr⟩
    rw [hq, ← he]
    refine ⟨hlevel r hr, ?_⟩
    exact hg.hasChord_left hv hbd h (M.split _ hz.regular.1.1) hz.re_mem hU hB hsec hpunct hside
        hr₁ hray (O := O r ∩ D.rimsᶜ) ((hOo r).inter D.isClosed_rims.isOpen_compl)
        ⟨hqO r, D.notMem_rims hrE hrne⟩ r.2 (disjoint_left.2 fun _ hx => hx.2)
        (fun x hx => hOiso r x hx.1) (fun x hx => hrel r x hx.1) (hch r).2
  · rw [hq, he]
    exact ⟨hnew _ (.inl rfl), hR⟩
  · rw [hq, he]
    exact ⟨hnew _ (.inr rfl), hR' h0⟩

end BorderedFloer.Strips.East
