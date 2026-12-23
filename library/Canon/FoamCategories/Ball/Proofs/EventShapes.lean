/-
Columns about events with the arcs of a move differ in their discs by a step.
-/
import Canon.FoamCategories.Ball.Proofs.AdaptedDrawings
import Canon.FoamCategories.Ball.Proofs.MoveGenerators
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventArcs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn

/-!
# Steps over the discs of events

The place of the event of a moving slice is the one point over which the picture is not in general
position.  If over small discs about it the slices before and after lie in arcs that carry the
double points of a positive move, then small columns about it have adapted drawings that differ in
the disc as the two sides of the move: the ends of the arcs go along with the marks on the rim.

## Main results

* `FloerLinks.LocalMaps.not_isGenericOver_cusp`, `not_isGenericOver_tangency`,
  `not_isGenericOver_triple`: the places of the events.
* `FloerLinks.LocalMaps.exists_stepShape_column`: **small columns about a place with the arcs
  of a move differ by a step.**
-/

noncomputable section

open Set Filter FoamCat Canon.LinkCobordism
open scoped Topology Manifold

open Diagram.PlaneDiagram (onArc_of_mem not_inArc_left not_inArc_right)

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}

section Place

variable {τ : ℝ} {L : Canon.Link}

/-- The point of a slice at a parameter is on the surface over the shadow. -/
theorem mem_over_shadow (hL : T.IsSliceAt τ L) (i : Fin L.numComponents) (u : ℝ) :
    ((L.curve i u, τ) : Canon.SpaceTime) ∈
      {p ∈ T.carrier | p.2 = τ ∧ Canon.shadowPoint p ∈ ({L.shadow i u} : Set (ℝ × ℝ))} :=
  ⟨hL.1.ge (mem_iUnion.2 ⟨i, u, rfl⟩), rfl, rfl⟩

/-- Parameters that are not the same name different points of the surface. -/
theorem curve_ne_of_not_sameParam {p q : Fin L.numComponents × ℝ} (h : ¬ Canon.SameParam p q) :
    ((L.curve p.1 p.2, τ) : Canon.SpaceTime) ≠ (L.curve q.1 q.2, τ) := fun he =>
  h (L.eq_imp _ _ _ _ (congrArg Prod.fst he))

/-- The shadow of the velocity is the velocity of the shadow. -/
theorem shadowPoint_deriv (i : Fin L.numComponents) (u : ℝ) :
    Canon.shadowPoint (deriv (L.curve i) u, (0 : ℝ)) = deriv (L.shadow i) u := by
  have hd := ((L.smooth i).differentiable (by simp) u).hasDerivAt
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd)).deriv.symm

/-- Two parameters over one point with dependent velocities are over no place in general
position. -/
theorem not_isGenericOver_of_planeCross (hL : T.IsSliceAt τ L) {p q : Fin L.numComponents × ℝ}
    (hne : ¬ Canon.SameParam p q) (he : L.shadow p.1 p.2 = L.shadow q.1 q.2)
    (h : Canon.Link.planeCross (deriv (L.shadow p.1) p.2) (deriv (L.shadow q.1) q.2) = 0) :
    ¬ T.IsGenericOver τ {L.shadow p.1 p.2} := fun hgen => by
  obtain ⟨_, _, hp⟩ := hL.2 p.1 p.2
  obtain ⟨_, _, hq⟩ := hL.2 q.1 q.2
  have hmem := mem_over_shadow hL q.1 q.2
  rw [← he] at hmem
  rcases hgen.2.1 _ (mem_over_shadow hL p.1 p.2) _ hmem he (curve_ne_of_not_sameParam hne) _
    (mem_tangentSpan_of_isPositiveFrame T hp).2 _ (mem_tangentSpan_of_isPositiveFrame T hq).2
    rfl rfl (by rw [shadowPoint_deriv, shadowPoint_deriv]; exact h) with e | e
  exacts [L.deriv_ne_zero _ _ (congrArg Prod.fst e), L.deriv_ne_zero _ _ (congrArg Prod.fst e)]

/-- Three parameters over one point are over no place in general position. -/
theorem not_isGenericOver_of_three (hL : T.IsSliceAt τ L) {p q w : Fin L.numComponents × ℝ}
    (hpq : ¬ Canon.SameParam p q) (hpw : ¬ Canon.SameParam p w) (hqw : ¬ Canon.SameParam q w)
    (hq : L.shadow p.1 p.2 = L.shadow q.1 q.2) (hw : L.shadow p.1 p.2 = L.shadow w.1 w.2) :
    ¬ T.IsGenericOver τ {L.shadow p.1 p.2} := fun hgen => by
  have hmem := mem_over_shadow hL q.1 q.2
  have hmem' := mem_over_shadow hL w.1 w.2
  rw [← hq] at hmem
  rw [← hw] at hmem'
  rcases hgen.2.2 _ (mem_over_shadow hL p.1 p.2) _ hmem _ hmem' hq hw with e | e | e
  exacts [curve_ne_of_not_sameParam hpq e, curve_ne_of_not_sameParam hpw e,
    curve_ne_of_not_sameParam hqw e]

/-- A parameter with vanishing velocity of the shadow is over no place in general position. -/
theorem not_isGenericOver_of_deriv_shadow (hL : T.IsSliceAt τ L) {i : Fin L.numComponents}
    {u : ℝ} (h : deriv (L.shadow i) u = 0) : ¬ T.IsGenericOver τ {L.shadow i u} := fun hgen => by
  obtain ⟨_, _, hw⟩ := hL.2 i u
  exact L.deriv_ne_zero i u (congrArg Prod.fst ((hgen.1 (L.curve i u, τ)
    ⟨hL.1.ge (mem_iUnion.2 ⟨i, u, rfl⟩), rfl, rfl⟩).2 _
      (mem_tangentSpan_of_isPositiveFrame T hw).2 rfl ((shadowPoint_deriv i u).trans h)))

end Place

variable {a₀ b₀ s : ℝ} {F : Canon.CurveFamily}

/-- The place of a cusp is not in general position. -/
theorem not_isGenericOver_cusp (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1)
    {x : Fin F.numComponents × ℝ} (h : F.IsCuspAt s x) :
    ¬ T.IsGenericOver (a₀ + s * (b₀ - a₀)) {F.plane x.1 (s, x.2)} := by
  have hI := Ioo_subset_Icc_self hs
  have := not_isGenericOver_of_deriv_shadow (hF.2 s hI) (i := x.1) (u := x.2)
    ((Canon.CurveFamily.deriv_link_shadow hI x.1 x.2).trans h.eq_zero)
  rwa [congrFun (Canon.CurveFamily.link_shadow hI x.1) x.2] at this

/-- The place of a tangency is not in general position. -/
theorem not_isGenericOver_tangency (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1)
    {x y : Fin F.numComponents × ℝ} (h : F.IsTangencyAt s x y) :
    ¬ T.IsGenericOver (a₀ + s * (b₀ - a₀)) {F.plane x.1 (s, x.2)} := by
  have hI := Ioo_subset_Icc_self hs
  have := not_isGenericOver_of_planeCross (hF.2 s hI) (p := x) (q := y) h.isMeeting.2
    ((Canon.CurveFamily.link_shadow_eq_iff hI x y).2 h.isMeeting.1)
    ((Canon.CurveFamily.planeCross_link hI x y).trans h.cross_eq_zero)
  rwa [congrFun (Canon.CurveFamily.link_shadow hI x.1) x.2] at this

/-- The place of a triple point is not in general position. -/
theorem not_isGenericOver_triple (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1)
    {x y z : Fin F.numComponents × ℝ} (h : F.IsTripleAt s x y z) :
    ¬ T.IsGenericOver (a₀ + s * (b₀ - a₀)) {F.plane x.1 (s, x.2)} := by
  have hI := Ioo_subset_Icc_self hs
  have := not_isGenericOver_of_three (hF.2 s hI) (p := x) (q := y) (w := z)
    h.isMeeting_top_middle.2 h.isMeeting_top_bottom.2 h.isMeeting_middle_bottom.2
    ((Canon.CurveFamily.link_shadow_eq_iff hI x y).2 h.isMeeting_top_middle.1)
    ((Canon.CurveFamily.link_shadow_eq_iff hI x z).2 h.isMeeting_top_bottom.1)
  rwa [congrFun (Canon.CurveFamily.link_shadow hI x.1) x.2] at this

/-- A family of ends covers the values of a path on the rim, so one of them goes along with it. -/
theorem exists_eq_left_right {ι Y : Type*} [Finite ι] [TopologicalSpace Y] [T2Space Y] {σ τ : ℝ}
    (hle : σ ≤ τ) {P : ℝ → Y} {Q : ι → ℝ → Y} (hP : ContinuousOn P (Icc σ τ))
    (hQ : ∀ j, ContinuousOn (Q j) (Icc σ τ)) (hex : ∀ u ∈ Icc σ τ, ∃ j, P u = Q j u)
    (hne : ∀ u ∈ Icc σ τ, Function.Injective fun j => Q j u) :
    ∃ j, P σ = Q j σ ∧ P τ = Q j τ := by
  obtain ⟨j, hj⟩ := hex σ (left_mem_Icc.2 hle)
  refine ⟨j, hj, by_contra fun hτ => ?_⟩
  obtain ⟨i, hi⟩ := hex τ (right_mem_Icc.2 hle)
  have hcl : ∀ k, IsClosed {u ∈ Icc σ τ | P u = Q k u} := fun k => by
    obtain ⟨C, hC, hCeq⟩ := continuousOn_iff_isClosed.1 (hP.prodMk (hQ k)) _ isClosed_diagonal
    rw [show {u ∈ Icc σ τ | P u = Q k u} = C ∩ Icc σ τ from ?_]
    · exact hC.inter isClosed_Icc
    rw [← hCeq]
    ext u
    exact and_comm
  obtain ⟨u, hu, hu₁, hu₂⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc
    {u ∈ Icc σ τ | P u = Q j u} (⋃ k : {k // k ≠ j}, {u ∈ Icc σ τ | P u = Q k.1 u}) (hcl j)
    (isClosed_iUnion_of_finite fun k => hcl k.1)
    (fun u hu => by
      obtain ⟨k, hk⟩ := hex u hu
      rcases eq_or_ne k j with rfl | hkj
      exacts [.inl ⟨hu, hk⟩, .inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hu, hk⟩)])
    ⟨σ, left_mem_Icc.2 hle, left_mem_Icc.2 hle, hj⟩
    ⟨τ, right_mem_Icc.2 hle, mem_iUnion.2
      ⟨⟨i, fun hij => hτ (hij ▸ hi)⟩, right_mem_Icc.2 hle, hi⟩⟩
  obtain ⟨⟨k, hkj⟩, -, hk⟩ := mem_iUnion.1 hu₂
  exact hkj (hne u hu (hk.symm.trans hu₁.2))

/-- The ends on the rim of a round disc are over different points. -/
theorem injective_shadow_of_isRimList {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) {k : ℕ}
    {e : Fin k → Canon.PictureEnd} (h : L.IsRimList c r e) :
    Function.Injective fun j => planeProj (e j).1 := by
  obtain ⟨θ, hmono, hturn, hθ⟩ := h.2.2
  intro i j hij
  have he := (hθ i).symm.trans (hij.trans (hθ j))
  simp only [Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hr, or_false] at he
  refine hmono.injective (sub_eq_zero.1 ((Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [hturn i j]) (by linarith [hturn j i])).1 ?_))
  rw [Real.cos_sub, he.1, he.2, ← sq, ← sq, Real.cos_sq_add_sin_sq]

variable {t : ℝ} {y : ℝ × ℝ}

/-- The ends of the arcs of a disc are over the rim. -/
theorem mem_frontier_of_isDiscArcs {n a : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {c : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) {I : Fin a → Fin n} {lo hi : Fin a → ℝ}
    (H : DiscArcs.IsDiscArcs L (FoamCat.roundDisc c r) I lo hi) {q : Fin a} {v : ℝ}
    (hv : v = lo q ∨ v = hi q) :
    ((planeProj (L (I q) v)).1 - c.1) ^ 2 + ((planeProj (L (I q) v)).2 - c.2) ^ 2 = r ^ 2 := by
  have hmem : v ∈ Icc (lo q) (hi q) := by
    rcases hv with rfl | rfl
    exacts [⟨le_rfl, (H.lt q).le⟩, ⟨(H.lt q).le, le_rfl⟩]
  have hout : planeProj (L (I q) v) ∉ interior (FoamCat.roundDisc c r) := fun h => by
    obtain ⟨q', hq'⟩ := (H.open_iff _ _).1 h
    obtain rfl := H.disjoint q' q _ _ hq'.onArc (onArc_of_mem hmem)
    rcases hv with rfl | rfl
    exacts [not_inArc_left (H.short q') hq', not_inArc_right (H.short q') hq']
  exact sub_eq_zero.1 ((MorseFlat.mem_frontier_iff_discFun hr).1
    ((isCompact_roundDisc c r).isClosed.frontier_eq ▸
      ⟨(H.closed_iff _ _).2 ⟨q, onArc_of_mem hmem⟩, hout⟩))

/-- An end of an arc that moves continuously over the rim is under the chart of each of two
adapted drawings at one point. -/
theorem end_eq_end {c : ℝ × ℝ} {r a b : ℝ} {X Y : Canon.DrawnDiagram}
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hF : T.IsSliceFamily a₀ b₀ F)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) {A : Drawn X.link} {B : Drawn Y.link}
    {o : ℝ × ℝ} {ρ : ℝ} {m : ℕ} (hAB : SectionsAdapted K a b A B o ρ m) {σ τ : ℝ} (hle : σ ≤ τ)
    (hσt : a₀ + σ * (b₀ - a₀) = a) (hτt : a₀ + τ * (b₀ - a₀) = b)
    (htime : ∀ u ∈ Icc σ τ, a₀ + u * (b₀ - a₀) ∈ Icc a b)
    (hI : ∀ u ∈ Icc σ τ, u ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc σ τ))
    (hrim : ∀ u (hu : u ∈ Icc σ τ),
      ((planeProj (DiscArcs.linkAt F (hI u hu) i (f u))).1 - c.1) ^ 2 +
        ((planeProj (DiscArcs.linkAt F (hI u hu) i (f u))).2 - c.2) ^ 2 = r ^ 2) :
    A.chart.symm (planeProj (DiscArcs.linkAt F (hI σ (left_mem_Icc.2 hle)) i (f σ))) =
      B.chart.symm (planeProj (DiscArcs.linkAt F (hI τ (right_mem_Icc.2 hle)) i (f τ))) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set P : ℝ → ℝ × ℝ := fun u => F.plane i (u, f u / (2 * Real.pi))
  have hP : ∀ u (hu : u ∈ Icc σ τ), planeProj (DiscArcs.linkAt F (hI u hu) i (f u)) = P u :=
    fun u hu => by
      rw [show f u = 2 * Real.pi * (f u / (2 * Real.pi)) by field_simp, DiscArcs.planeProj_linkAt]
  have hlist : ∀ u (hu : u ∈ Icc σ τ), (F.link (hI u hu)).IsRimList c r
      (K.holeAt (a₀ + u * (b₀ - a₀)) K.discHole) := fun u hu =>
    K.isRimList_at hcol hX (htime u hu) (hF.2 u (hI u hu))
  set Q : Fin (K.numEnds K.discHole) → ℝ → ℝ × ℝ := fun j u =>
    planeProj (K.holeAt (a₀ + u * (b₀ - a₀)) K.discHole j).1
  have hc : ∀ j, Continuous (Q j) := fun j =>
    (show Continuous fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1) by fun_prop).comp
      ((K.motion.continuous_spaceAt _).comp (by fun_prop))
  obtain ⟨j, hjσ, hjτ⟩ := exists_eq_left_right (P := P) (Q := Q) hle
    ((F.contDiff_plane i).continuous.comp_continuousOn
      (continuousOn_id.prodMk (hf.div_const _)))
    (fun j => (hc j).continuousOn)
    (fun u hu => by
      have hsh := congrFun (Canon.CurveFamily.link_shadow (hI u hu) i) (f u / (2 * Real.pi))
      obtain ⟨j, hj⟩ := (hlist u hu).2.1 i (f u / (2 * Real.pi)) (by
        rw [hsh]; have h := hrim u hu; rwa [hP u hu] at h)
      exact ⟨j, hsh.symm.trans (congrArg planeProj hj).symm⟩)
    fun u hu => injective_shadow_of_isRimList hcol.radius_pos.ne' (hlist u hu)
  rw [hP σ (left_mem_Icc.2 hle), hP τ (right_mem_Icc.2 hle), hjσ, hjτ]
  simp only [Q, hσt, hτt]
  rw [← hAB.end_eq ⟨K.discHole, j⟩, B.chart.symm_apply_apply]

/-- Small discs about the place of an event of the moving slices are discs of short columns, with
no other event in their times. -/
theorem exists_eventWindows (hfine : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hev : ¬ T.IsGenericOver t univ) (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hst : a₀ + s * (b₀ - a₀) = t) (hy : ¬ T.IsGenericOver t {y}) {δ : ℝ} (hδ : 0 < δ) :
    T.IsGenericOver t {y}ᶜ ∧ ∃ (r θ : ℝ), r < δ ∧ 0 < θ ∧ ∀ d ∈ Ioo 0 θ,
      T.IsElementaryColumn y r (t - d) (t + d) 0 ∧
        ∀ τ ∈ Icc (t - d) (t + d), τ ≠ t → T.IsGenericOver τ univ := by
  obtain ⟨hinner, x, hgen, -, -⟩ := hfine.exists_eventPlace ht hev
  obtain rfl : y = x := by_contra fun hne => hy (hgen.mono (singleton_subset_iff.2 hne))
  subst hst
  set t := a₀ + s * (b₀ - a₀) with htdef
  obtain ⟨r, hrδ, θ, hθ, hwin⟩ := T.exists_isIsotopyWindow_near (t := t) (x := y)
    (fun p _ hp _ => hF.not_isCriticalPoint hs hp) (fun p _ _ _ c hc => hfine.cusp hc)
    (fun p q c d hc hd => hfine.contact hc hd) hδ
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 (hfine.eventually_isGenericOver hinner)
  refine ⟨hgen, r, min η θ, hrδ, lt_min hη hθ, fun d hd => ?_⟩
  have hdη : d < η := hd.2.trans_le (min_le_left _ _)
  have hdθ : d < θ := hd.2.trans_le (min_le_right _ _)
  have htime : ∀ τ ∈ Icc (t - d) (t + d),
      τ ∈ Ioo (0 : ℝ) 1 ∧ (τ ≠ t → T.IsGenericOver τ univ) := fun τ hτ =>
    hnear (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.1, hτ.2, hd.1])
  have hw := hwin (t - d) (t + d) (by linarith [hd.1])
    (fun τ hτ => Ioo_subset_Icc_self (htime τ hτ).1)
    (Icc_subset_Icc (by linarith) (by linarith))
  refine ⟨⟨hw.toIsWindow.isColumn
    ((htime _ (left_mem_Icc.2 (by linarith [hd.1]))).2 (by linarith [hd.1]))
    ((htime _ (right_mem_Icc.2 (by linarith [hd.1]))).2 (by linarith [hd.1])) fun τ hτ => ?_,
    .inl ⟨rfl, hw⟩⟩, fun τ hτ => (htime τ hτ).2⟩
  rcases eq_or_ne τ t with rfl | hne
  exacts [hgen, ((htime τ hτ).2 hne).mono (subset_univ _)]

/-- **Small columns about a place with the arcs of a move differ by a step.** -/
theorem exists_stepShape_column (hfine : T.IsFine) (ht : t ∈ Icc (0 : ℝ) 1)
    (hev : ¬ T.IsGenericOver t univ) (hF : T.IsSliceFamily a₀ b₀ F) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hst : a₀ + s * (b₀ - a₀) = t) (hy : ¬ T.IsGenericOver t {y})
    (hshape : DiscArcs.HasEventShapes F s y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      T.IsElementaryColumn y r a b 0 ∧
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut y r a b X.drawing Y.drawing, HasStepShape K := by
  obtain ⟨r₀, hr₀, hshape⟩ := hshape
  obtain ⟨-, r, θ, hrδ, hθ, hwindow⟩ :=
    exists_eventWindows hfine ht hev hF hs hst hy (lt_min hδ hr₀)
  subst hst
  set t := a₀ + s * (b₀ - a₀) with htdef
  have hlen : 0 < b₀ - a₀ := sub_pos.2 hF.1
  have hr : 0 < r := (hwindow (θ / 2) ⟨half_pos hθ, half_lt_self hθ⟩).1.radius_pos
  obtain ⟨n, I, lo, hi, η', hη', hcont, harcs, hmove⟩ :=
    hshape r ⟨hr, hrδ.trans_le (min_le_right _ _)⟩
  obtain ⟨d, hd, hdθ, hdδ, hdη', hd₀, hd₁⟩ : ∃ d > 0, d < θ ∧ d < δ ∧
      d / (b₀ - a₀) < η' ∧ d / (b₀ - a₀) < s ∧ d / (b₀ - a₀) < 1 - s := by
    have hlim : ∀ {c : ℝ}, 0 < c → ∀ᶠ d in 𝓝[>] (0 : ℝ), d / (b₀ - a₀) < c := fun {c} hc =>
      (((continuous_id.div_const _).continuousAt).eventually
        (gt_mem_nhds (by simpa using hc))).filter_mono nhdsWithin_le_nhds
    obtain ⟨d, ⟨hd, hdb⟩, h⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioo 0 (min θ δ) from
      Ioo_mem_nhdsGT (lt_min hθ hδ)).and
      ((hlim hη').and ((hlim hs.1).and (hlim (sub_pos.2 hs.2))))).exists
    exact ⟨d, hd, hdb.trans_le (min_le_left _ _), hdb.trans_le (min_le_right _ _), h⟩
  obtain ⟨hel, -⟩ := hwindow d ⟨hd, hdθ⟩
  have hcol := hel.toIsColumn
  refine ⟨r, t - d, t + d, hrδ.trans_le (min_le_left _ _), by linarith, by linarith, by linarith,
    by linarith, hel, fun {X Y} hX hY K => ?_⟩
  set κ := d / (b₀ - a₀)
  have hκ : 0 < κ := div_pos hd hlen
  have hκd : κ * (b₀ - a₀) = d := div_mul_cancel₀ d hlen.ne'
  have htime : ∀ u ∈ Icc (s - κ) (s + κ),
      a₀ + u * (b₀ - a₀) ∈ Icc (t - d) (t + d) := fun u hu => by
    constructor <;> nlinarith [hu.1, hu.2]
  have hball : ∀ u ∈ Icc (s - κ) (s + κ), u ∈ Metric.ball s η' ∧ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2],
      by linarith [hu.1], by linarith [hu.2]⟩
  have hσ := hball (s - κ) (left_mem_Icc.2 (by linarith))
  have hτ := hball (s + κ) (right_mem_Icc.2 (by linarith))
  have hσt : a₀ + (s - κ) * (b₀ - a₀) = t - d := by rw [sub_mul, hκd]; ring
  have hτt : a₀ + (s + κ) * (b₀ - a₀) = t + d := by rw [add_mul, hκd]; ring
  have hXF : T.IsSliceAt (t - d) (F.link hσ.2) := hσt ▸ hF.2 _ hσ.2
  have hYF : T.IsSliceAt (t + d) (F.link hτ.2) := hτt ▸ hF.2 _ hτ.2
  obtain ⟨A, B, o, ρ, m, hAB⟩ := hasAdaptedDrawings.exists_pair hcol hX hY K
  set A' := A.congr (hX.exists_reparam hXF) (hXF.isGeneric hcol.generic_start)
  set B' := B.congr (hY.exists_reparam hYF) (hYF.isGeneric hcol.generic_end)
  obtain ⟨cA, uA, hA⟩ := DrawingCode.exists_isTracing A'.draws
  obtain ⟨cB, uB, hB⟩ := DrawingCode.exists_isTracing B'.draws
  have HA : DiscArcs.IsDrawnArcs A.diagram (DiscArcs.linkAt F hσ.2) A.chart cA uA
      (Canon.roundDisc o ρ) m I (fun q => lo q (s - κ)) fun q => hi q (s - κ) :=
    ⟨hA, hAB.agree.2.2.2.2.2.1, strictConvex_roundDisc o ρ, by
      rw [hAB.chart_disc]; exact harcs _ hσ.1 hσ.2⟩
  have HB : DiscArcs.IsDrawnArcs B.diagram (DiscArcs.linkAt F hτ.2) B.chart cB uB
      (Canon.roundDisc o ρ) m I (fun q => lo q (s + κ)) fun q => hi q (s + κ) :=
    ⟨hB, hAB.agree.symm.2.2.2.2.2.1, strictConvex_roundDisc o ρ, by
      rw [hAB.chart_disc']; exact harcs _ hτ.1 hτ.2⟩
  refine ⟨A, B, o, ρ, m, hAB, HA.isCleanRim, HA.isStepShape HB
    (hmove _ hσ.1 _ hτ.1 (by linarith) (by linarith) hσ.2 hτ.2) ?_ ?_⟩
  all_goals
    intro q
  -- an end of an arc goes along with one of the marks on the rim
  · exact end_eq_end hcol hX hF K hAB (by linarith) hσt hτt htime (fun u hu => (hball u hu).2)
      (I q) ((hcont q).1.mono fun u hu => (hball u hu).1) fun u hu =>
      mem_frontier_of_isDiscArcs hr.ne' (harcs u (hball u hu).1 (hball u hu).2) (.inl rfl)
  · exact end_eq_end hcol hX hF K hAB (by linarith) hσt hτt htime (fun u hu => (hball u hu).2)
      (I q) ((hcont q).2.mono fun u hu => (hball u hu).1) fun u hu =>
      mem_frontier_of_isDiscArcs hr.ne' (harcs u (hball u hu).1 (hball u hu).2) (.inr rfl)

end FloerLinks.LocalMaps

end
