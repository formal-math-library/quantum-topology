/-
The two bodies of a represented bordered manifold as cut balls over the parts of its boundary.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Conjugation
import Canon.Lemmas.BorderedFloer.Gluing.Connectivity
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.HandlebodyCut
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamDiscs
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamLiftExists

/-!
# The bodies of a piece

In a bordered manifold represented by a diagram both handlebodies are cut into balls along the
curves of the diagram, and the two parts of the boundary lift to these balls as seamed discs.

## Main definitions

* `BorderedFloer.Gluing.IsOutsideDisc`, `BorderedFloer.Gluing.IsMarkedDisc`: seamed discs onto the
  parts of the surface.
* `BorderedFloer.Gluing.IsPiece`: the splitting of a represented manifold.
* `BorderedFloer.Gluing.alphaCurve`, `BorderedFloer.Gluing.betaCurve`: the curves of the bodies.
* `BorderedFloer.Gluing.IsCutPiece`: the splitting with its cut balls and lifts.

## Main results

* `BorderedFloer.Gluing.IsPiece.disjoint_alphaCurve`,
  `BorderedFloer.Gluing.IsPiece.isConnected_sdiff_alphaCurve`: the curves are disjoint and cut the
  surface of the first body into one piece; likewise for the second.
* `BorderedFloer.Gluing.exists_isCutPiece`: the splitting exists with its cut balls and lifts.
-/

noncomputable section

open scoped Manifold Real
open Set Metric Function Topology Filter BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

/-- A seamed disc onto the outside region, its seams on the cores. -/
structure IsOutsideDisc (Z : PointedMatchedCircle k) (κ : E2 → Z.Surface)
    (e : Fin (2 * k) × Bool → ℝ → E2) : Prop where
  /-- It is a seamed disc. -/
  isSeamDisc : IsSeamDisc κ e
  /-- It is onto the outside region. -/
  image_eq : κ '' closedBall 0 1 = Surface.markedComplement Z
  /-- Its free rim covers the marked circle. -/
  freeRim_eq : κ '' freeRim e = range (Surface.markedCircle Z)
  /-- The seams are the cores. -/
  edge_eq : ∀ i, κ '' (e (i, true) '' Icc 0 1) = Surface.handleCore Z i

/-- A disc without seams onto the marked disc. -/
structure IsMarkedDisc (Z : PointedMatchedCircle k) (κ : E2 → Z.Surface) : Prop where
  /-- It is a seamed disc without seams. -/
  isSeamDisc : IsSeamDisc (J := Empty) κ (fun _ _ => 0)
  /-- It is onto the marked disc. -/
  image_eq : κ '' closedBall 0 1 = Surface.markedDisc Z
  /-- Its rim covers the marked circle. -/
  freeRim_eq : κ '' freeRim (fun (_ : Empty × Bool) _ => (0 : E2)) = range (Surface.markedCircle Z)

variable {Z : PointedMatchedCircle k}

/-- Conjugation carries a polar set to the reversed one. -/
theorem image_conj_polar (I : Set ℝ) :
    Surface.conj Z '' {x | ∃ r t, r ∈ I ∧ x = Surface.polar Z r t} =
      {x | ∃ r t, r ∈ I ∧ x = Surface.polar Z.reverse r t} := by
  ext x
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    exact ⟨r, -t, hr, conj_polar Z r t⟩
  · rintro ⟨r, t, hr, rfl⟩
    exact ⟨_, ⟨r, -t, hr, rfl⟩, by rw [conj_polar, neg_neg]⟩

/-- Conjugation carries the marked circle to the reversed one. -/
theorem image_conj_markedCircle :
    Surface.conj Z '' range (Surface.markedCircle Z) = range (Surface.markedCircle Z.reverse) := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨-t, (conj_polar Z _ t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨-t, rfl⟩, by rw [Surface.markedCircle, conj_polar, neg_neg]; rfl⟩

/-- Conjugation carries the cores to the cores of the same pairs. -/
theorem image_conj_handleCore (i : Fin (2 * k)) :
    Surface.conj Z '' Surface.handleCore Z i = Surface.handleCore Z.reverse i := by
  have hturn : ∀ (q : Fin (4 * k)) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) 1 →
      Surface.conj Z (Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k))) =
        Surface.polar Z.reverse r (((q.rev : ℕ) + 1 / 2 : ℝ) / (4 * k)) := by
    intro q r hr
    rw [conj_polar, Surface.polar, Surface.polar, dif_pos ⟨by linarith [hr.1], hr.2⟩,
      dif_pos ⟨by linarith [hr.1], hr.2⟩]
    refine congrArg Surface.mk (Subtype.ext ?_)
    show (r : ℂ) * _ = (r : ℂ) * _
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    have hk : (k : ℝ) ≠ 0 := by
      have := q.2
      exact_mod_cast show k ≠ 0 by omega
    have hr' : ((q.rev : ℕ) : ℝ) = 4 * k - q - 1 := by
      have h : (q.rev : ℕ) + q + 1 = 4 * k := by rw [Fin.val_rev]; omega
      have := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast at this
      linarith
    rw [hr', show 2 * π * -(((q : ℝ) + 1 / 2) / (4 * k)) =
      2 * π * ((4 * (k : ℝ) - q - 1 + 1 / 2) / (4 * k)) - 2 * π by field_simp; ring]
    push_cast
    ring
  ext x
  constructor
  · rintro ⟨_, ⟨q, r, hq, hr, rfl⟩, rfl⟩
    exact ⟨q.rev, r, by simpa [PointedMatchedCircle.reverse] using hq, hr, hturn q r hr⟩
  · rintro ⟨q, r, hq, hr, rfl⟩
    exact ⟨_, ⟨q.rev, r, hq, hr, rfl⟩, by rw [hturn q.rev r hr, Fin.rev_rev]⟩

/-- An outside disc seen in the reversed surface. -/
theorem IsOutsideDisc.conj {κ : E2 → Z.Surface} {e : Fin (2 * k) × Bool → ℝ → E2}
    (h : IsOutsideDisc Z κ e) : IsOutsideDisc Z.reverse (Surface.conj Z ∘ κ) e := by
  obtain ⟨c, hc⟩ := conj_homeomorph Z
  refine ⟨h.isSeamDisc.comp (hc ▸ c.continuous.continuousOn) (hc ▸ c.injective.injOn), ?_, ?_,
    fun i => ?_⟩
  · rw [image_comp, h.image_eq]
    exact image_conj_polar _
  · rw [image_comp, h.freeRim_eq, image_conj_markedCircle]
  · rw [image_comp, h.edge_eq, image_conj_handleCore]

/-- A marked disc seen in the reversed surface. -/
theorem IsMarkedDisc.conj {κ : E2 → Z.Surface} (h : IsMarkedDisc Z κ) :
    IsMarkedDisc Z.reverse (Surface.conj Z ∘ κ) := by
  obtain ⟨c, hc⟩ := conj_homeomorph Z
  refine ⟨h.isSeamDisc.comp (hc ▸ c.continuous.continuousOn) (hc ▸ c.injective.injOn), ?_, ?_⟩
  · rw [image_comp, h.image_eq]
    exact image_conj_polar _
  · rw [image_comp, h.freeRim_eq, image_conj_markedCircle]

/-- The marked circle is in the marked disc and in its complement. -/
theorem markedCircle_mem (t : ℝ) : Surface.markedCircle Z t ∈ Surface.markedDisc Z ∧
    Surface.markedCircle Z t ∈ Surface.markedComplement Z :=
  ⟨⟨1 / 2, t, ⟨by norm_num, le_rfl⟩, rfl⟩, ⟨1 / 2, t, ⟨le_rfl, by norm_num⟩, rfl⟩⟩

variable (H : AnalyticBorderedDiagram Z) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) Y]

/-- The α-circles and the arcs completed by the cores, in the manifold. -/
def alphaCurve (e : H.Surface → Y) (φ : Z.Surface → Y) :
    Fin H.alphaCount ⊕ Fin (2 * k) → Set Y :=
  Sum.elim (fun i => e '' range (H.alpha i)) fun i =>
    e '' (range (H.arc i) \ {H.puncture}) ∪ φ '' Surface.handleCore Z i

/-- The β-circles, in the manifold. -/
def betaCurve (e : H.Surface → Y) : Fin H.genus ⊕ Empty → Set Y :=
  Sum.elim (fun j => e '' range (H.beta j)) Empty.elim

/-- The punctured surface `e` with the marked circle splits the manifold into `Hα` through the
outside region and `Hβ` through the marked disc. -/
structure IsPiece (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) (e : H.Surface → Y)
    (Hα Hβ : Set Y) (turn : ℝ → ℝ) : Prop where
  /-- The manifold is bordered. -/
  bordered : IsBorderedManifold Z o φ
  /-- The punctured surface is in the interior, smoothly immersed. -/
  regular : ∀ x, x ≠ H.puncture → (𝓡∂ 3).IsInteriorPoint (e x) ∧
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (⊤ : ℕ∞) e x ∧
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x)
  /-- It is embedded. -/
  isEmbedding : Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e)
  /-- The turn. -/
  isTurn : AnalyticBorderedDiagram.IsTurn H.angle turn
  /-- The end runs out to the marked circle along the turn. -/
  continuousOn_end : ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
      φ (Surface.markedCircle Z v.1) else e (chartPolar H v.2 (turn v.1)))
    (Icc 0 1 ×ˢ Ico 0 1)
  /-- The bodies cover. -/
  union_eq : Hα ∪ Hβ = univ
  /-- They meet in the surface. -/
  inter_eq : Hα ∩ Hβ =
    e '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle Z t)
  /-- The first body meets the boundary in the outside region. -/
  fst_boundary : Hα ∩ range φ = φ '' Surface.markedComplement Z
  /-- The second body meets the boundary in the marked disc. -/
  snd_boundary : Hβ ∩ range φ = φ '' Surface.markedDisc Z
  /-- The bodies are compact. -/
  isCompact_fst : IsCompact Hα
  /-- The bodies are compact. -/
  isCompact_snd : IsCompact Hβ
  /-- The orientation is that of the surface followed by a vector into the second body. -/
  cooriented : H.IsCooriented o e Hβ

variable {H} {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} {e : H.Surface → Y}
  {Hα Hβ : Set Y} {turn : ℝ → ℝ}

/-- The punctured surface misses the boundary. -/
theorem IsPiece.ne_boundary (h : IsPiece H o φ e Hα Hβ turn) {x : H.Surface}
    (hx : x ≠ H.puncture) (z : Z.Surface) : e x ≠ φ z := fun he => by
  have h1 := (h.regular x hx).1
  have h2 : φ z ∈ (𝓡∂ 3).boundary Y := h.bordered.isEmbedding_boundary.2 ▸ mem_range_self z
  rw [he] at h1
  exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h2) h1

/-- Different points off the puncture are different in the manifold. -/
theorem IsPiece.injOn (h : IsPiece H o φ e Hα Hβ turn) : InjOn e {H.puncture}ᶜ :=
  fun x hx y hy he => congrArg Subtype.val (h.isEmbedding.injective
    (show ({H.puncture}ᶜ : Set H.Surface).domRestrict e ⟨x, hx⟩ =
      ({H.puncture}ᶜ : Set H.Surface).domRestrict e ⟨y, hy⟩ from he))

/-- Two families of sets off the puncture and in the boundary have disjoint images when each is
disjoint. -/
private theorem disjoint_union_image (h : IsPiece H o φ e Hα Hβ turn) {A A' : Set H.Surface}
    {B B' : Set Z.Surface} (hA : A ⊆ {H.puncture}ᶜ) (hA' : A' ⊆ {H.puncture}ᶜ)
    (hAA : Disjoint A A') (hBB : Disjoint B B') :
    Disjoint (e '' A ∪ φ '' B) (e '' A' ∪ φ '' B') := by
  rw [disjoint_left]
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
  · exact disjoint_left.1 hAA hx (h.injOn (hA' hy) (hA hx) hyx ▸ hy)
  · exact h.ne_boundary (hA hx) y hyx.symm
  · exact h.ne_boundary (hA' hy) x hyx
  · exact disjoint_left.1 hBB hx (h.bordered.isEmbedding_boundary.1.injective hyx ▸ hy)

/-- A connected part of the punctured surface containing the direction of the basepoint, with a
connected part of the boundary containing the basepoint, is connected. -/
theorem IsPiece.isConnected_union (h : IsPiece H o φ e Hα Hβ turn) {A : Set H.Surface}
    {B : Set Z.Surface} (hA : IsConnected A) (hAp : A ⊆ {H.puncture}ᶜ) (hB : IsPreconnected B)
    (hray : ∀ r ∈ Ioo (0 : ℝ) 1, chartPolar H r 0 ∈ A) (h0 : Surface.markedCircle Z 0 ∈ B) :
    IsConnected (e '' A ∪ φ '' B) := by
  have hcl : φ (Surface.markedCircle Z 0) ∈ closure (e '' A) := by
    have hc := h.continuousOn_end (0, 0) ⟨left_mem_Icc.2 zero_le_one, left_mem_Ico.2 one_pos⟩
    have hpath : Tendsto (fun r : ℝ => ((0 : ℝ), r)) (𝓝[Ioo 0 1] 0)
        (𝓝[Icc 0 1 ×ˢ Ico 0 1] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun r hr =>
        ⟨left_mem_Icc.2 zero_le_one, hr.1.le, hr.2⟩⟩
      exact ((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
    have ht := hc.tendsto.comp hpath
    simp only [if_true] at ht
    refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun r hr => ?_)
    refine ⟨_, hray r hr, ?_⟩
    show _ = if r = 0 then _ else e (chartPolar H r (turn 0))
    rw [if_neg hr.1.ne', h.isTurn.2.2.1]
  have hc : IsConnected (e '' A) := hA.image e fun x hx =>
    ((h.regular x (hAp hx)).2.1.continuousAt).continuousWithinAt
  have h1 : IsConnected (insert (φ (Surface.markedCircle Z 0)) (e '' A)) :=
    hc.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have h2 : IsConnected (φ '' B) :=
    ⟨⟨_, mem_image_of_mem φ h0⟩,
      hB.image φ h.bordered.isEmbedding_boundary.1.continuous.continuousOn⟩
  have h3 := h1.union ⟨_, mem_insert _ _, mem_image_of_mem φ h0⟩ h2
  rwa [insert_union, insert_eq_of_mem (show φ (Surface.markedCircle Z 0) ∈ e '' A ∪ φ '' B from
    .inr (mem_image_of_mem φ h0))] at h3

/-- The base ray misses the α-curves and the β-circles. -/
theorem chartPolar_zero_notMem {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    chartPolar H r 0 ∉ H.alphaSet ∧ chartPolar H r 0 ∉ {H.puncture} ∪ H.betaSet := by
  have hn : ‖(r : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)‖ = r := norm_polar hr.1.le
  have hs : chartPolar H r 0 ∈ H.endChart.source :=
    H.endChart.map_target (mem_endChart_target H (hn.trans_lt hr.2))
  have hp : chartPolar H r 0 ≠ H.puncture := fun he => by
    have := (chartPolar_mem_ball_iff H (θ := 0) (ρ := r) ⟨hr.1.le, hr.2⟩ hr.2.le).1
      (he ▸ puncture_mem H hr.1)
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rintro ((h | h) | h)
    · exact hp h
    · obtain ⟨i, s, hs'⟩ := mem_iUnion.1 h
      exact alpha_notMem H i s (hs'.symm ▸ hs)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rcases (H.arc_rays i _ (mem_ball_zero_iff.2 (hn.trans_lt hr.2))).1 hi with h0 | ⟨q, -, hq⟩
      · rw [h0, norm_zero] at hn
        exact hr.1.ne hn
      · rw [hn] at hq
        have := eq_of_exp_eq' ⟨neg_lt_zero.2 (by positivity), le_rfl⟩
          ⟨(H.angle_spec.2 q).1, (H.angle_spec.2 q).2.le⟩
          (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') hq)
        exact (H.angle_spec.2 q).2.ne this.symm
  · rintro (h | h)
    · exact hp h
    · obtain ⟨j, s, hs'⟩ := mem_iUnion.1 h
      exact beta_notMem H j s (hs'.symm ▸ hs)

/-- The α-circles miss the puncture. -/
theorem range_alpha_subset (i : Fin H.alphaCount) :
    range (H.alpha i) ⊆ ({H.puncture}ᶜ : Set H.Surface) :=
  range_subset_iff.2 fun s he => alpha_notMem H i s ((mem_singleton_iff.1 he).symm ▸
    H.endChart_spec.1)

/-- The β-circles miss the puncture. -/
theorem range_beta_subset (j : Fin H.genus) :
    range (H.beta j) ⊆ ({H.puncture}ᶜ : Set H.Surface) :=
  range_subset_iff.2 fun s he => beta_notMem H j s ((mem_singleton_iff.1 he).symm ▸
    H.endChart_spec.1)

/-- The cores of different handles are disjoint. -/
theorem disjoint_handleCore : Pairwise fun i i' =>
    Disjoint (Surface.handleCore Z i) (Surface.handleCore Z i') := fun i i' hne => by
  obtain ⟨κ, ed, hκ, -, -, hed⟩ := exists_outsideSeamDisc Z
  show Disjoint _ _
  rw [disjoint_left, ← hed, ← hed]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
  rcases hκ.eq_or_of_apply_eq (sphere_subset_closedBall (hκ.mapsTo_edge _ hv))
    (sphere_subset_closedBall (hκ.mapsTo_edge _ hu)) he with h' | ⟨s, b, w, hw, h1, h2⟩
  · exact hne (congrArg Prod.fst (hκ.edge_injective hv hu h').1).symm
  · exact hne ((congrArg Prod.fst (hκ.edge_injective hu hw h2).1).trans
      (congrArg Prod.fst (hκ.edge_injective hv hw h1).1).symm)

/-- The curves of the first body are disjoint. -/
theorem IsPiece.disjoint_alphaCurve (h : IsPiece H o φ e Hα Hβ turn) :
    Pairwise fun a b => Disjoint (alphaCurve H e φ a) (alphaCurve H e φ b) := by
  have hαarc : ∀ i i', Disjoint (range (H.arc i) \ {H.puncture}) (range (H.alpha i')) :=
    fun i i' => ((H.arc_spec.1 i).2.2.2 i').mono_left sdiff_subset
  have h0 : ∀ A : Set H.Surface, e '' A = e '' A ∪ φ '' (∅ : Set Z.Surface) := fun A => by simp
  rintro (i | i) (i' | i') hne <;> simp only [alphaCurve, Sum.elim_inl, Sum.elim_inr]
  · rw [h0 (range (H.alpha i)), h0 (range (H.alpha i'))]
    exact disjoint_union_image h (range_alpha_subset i) (range_alpha_subset i')
      (H.circle_spec.2.2.2 fun e' => hne (congrArg _ e')) (disjoint_empty _)
  · rw [h0 (range (H.alpha i))]
    exact disjoint_union_image h (range_alpha_subset i) (fun x hx => hx.2) (hαarc i' i).symm
      (empty_disjoint _)
  · rw [h0 (range (H.alpha i'))]
    exact disjoint_union_image h (fun x hx => hx.2) (range_alpha_subset i') (hαarc i i')
      (disjoint_empty _)
  · have hne' : i ≠ i' := fun e' => hne (congrArg _ e')
    refine disjoint_union_image h (fun x hx => hx.2) (fun x hx => hx.2) ?_
      (disjoint_handleCore hne')
    exact disjoint_left.2 fun x hx hx' => hx.2 ((H.arc_spec.2 i i' hne').le ⟨hx.1, hx'.1⟩)

/-- The curves of the second body are disjoint. -/
theorem IsPiece.disjoint_betaCurve (h : IsPiece H o φ e Hα Hβ turn) :
    Pairwise fun a b => Disjoint (betaCurve H e a) (betaCurve H e b) := by
  rintro (i | i) (i' | i') hne
  · exact disjoint_image_of_injOn h.injOn (range_beta_subset i') (range_beta_subset i)
      (H.circle_spec.2.2.1 fun e' => hne (congrArg _ e'.symm)) |>.symm
  all_goals first | exact i.elim | exact i'.elim

/-- The outside region cut along the cores of the handles is connected. -/
theorem isPreconnected_outside_sdiff :
    IsPreconnected (Surface.markedComplement Z \ ⋃ i, Surface.handleCore Z i) := by
  obtain ⟨κ, ed, hκ, hκi, -, hed⟩ := exists_outsideSeamDisc Z
  have hsplit : Surface.markedComplement Z \ ⋃ i, Surface.handleCore Z i =
      κ '' (closedBall 0 1 \ ⋃ p, ed p '' Icc 0 1) := by
    ext y
    rw [← hκi]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      refine ⟨x, ⟨hx, fun hm => hn ?_⟩, rfl⟩
      obtain ⟨⟨i, b⟩, u, hu, rfl⟩ := mem_iUnion.1 hm
      refine mem_iUnion.2 ⟨i, hed i ▸ ⟨_, ⟨u, hu, rfl⟩, ?_⟩⟩
      cases b
      exacts [hκ.apply_edge i u hu, rfl]
    · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, fun hm => hn ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := (hed i).ge hi
      rcases hκ.eq_or_of_apply_eq hx (sphere_subset_closedBall (hκ.mapsTo_edge _ hu)) he.symm with
        rfl | ⟨s, b, v, hv, rfl, -⟩
      · exact mem_iUnion.2 ⟨_, u, hu, rfl⟩
      · exact mem_iUnion.2 ⟨_, v, hv, rfl⟩
  rw [hsplit]
  refine IsPreconnected.image ?_ κ (hκ.continuousOn_map.mono sdiff_subset)
  refine (convex_ball (0 : E2) 1).isPreconnected.subset_closure (fun x hx => ?_)
    (fun x hx => (closure_ball (0 : E2) one_ne_zero).symm ▸ hx.1)
  refine ⟨ball_subset_closedBall hx, fun hm => ?_⟩
  obtain ⟨p, u, hu, rfl⟩ := mem_iUnion.1 hm
  exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 (hκ.mapsTo_edge p hu))

/-- The basepoint is on no core. -/
theorem markedCircle_zero_notMem (i : Fin (2 * k)) :
    Surface.markedCircle Z 0 ∉ Surface.handleCore Z i := by
  rintro ⟨q, r, -, hr, he⟩
  rw [Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩,
    Z.polar_eq_side ⟨by linarith [hr.1], hr.2⟩] at he
  have := Z.eq_of_planePoint_eq (by norm_num) (by
    rw [norm_smul_sidePoint (by linarith [hr.1])]; exact hr.2) he
  have hrn := congrArg norm this
  rw [norm_smul_sidePoint (by linarith [hr.1])] at hrn
  norm_num at hrn
  subst hrn
  rw [mul_right_inj' (by norm_num), show ((2 * π * 0 : ℝ) : ℂ) * Complex.I = 0 by simp,
    Complex.exp_zero] at this
  have hp : (sidePoint q (1 / 2)) ^ (4 * k) = 1 := by rw [← this, one_pow]
  obtain ⟨m, hm'⟩ := (sidePoint_pow_eq_one_iff q _).1 hp
  have h2m : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * m)
  omega

/-- The surface of the first body cut along its curves is connected. -/
theorem IsPiece.isConnected_sdiff_alphaCurve (h : IsPiece H o φ e Hα Hβ turn) :
    IsConnected ((e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z) \
      ⋃ a, alphaCurve H e φ a) := by
  have hC : (⋃ a, alphaCurve H e φ a) = e '' (H.alphaSet \ {H.puncture}) ∪
      φ '' ⋃ i, Surface.handleCore Z i := by
    simp only [alphaCurve, AnalyticBorderedDiagram.alphaSet, iUnion_sum, Sum.elim_inl,
      Sum.elim_inr, iUnion_union_distrib, ← image_iUnion, ← union_assoc, ← image_union]
    congr 2
    ext x
    simp only [mem_union, mem_iUnion, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi, hp⟩)
      · exact ⟨.inl (.inr ⟨i, hi⟩), range_alpha_subset i hi⟩
      · exact ⟨.inr ⟨i, hi⟩, hp⟩
    · rintro ⟨(h' | ⟨i, hi⟩) | ⟨i, hi⟩, hp⟩
      exacts [absurd h' hp, .inl ⟨i, hi⟩, .inr ⟨i, hi, hp⟩]
  rw [hC, show (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z) \
      (e '' (H.alphaSet \ {H.puncture}) ∪ φ '' ⋃ i, Surface.handleCore Z i) =
    e '' H.alphaSetᶜ ∪ φ '' (Surface.markedComplement Z \ ⋃ i, Surface.handleCore Z i) by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hn⟩
        · exact .inl ⟨x, fun hm => hn (.inl ⟨x, ⟨hm, hx⟩, rfl⟩), rfl⟩
        · exact .inr ⟨x, ⟨hx, fun hm => hn (.inr ⟨x, hm, rfl⟩)⟩, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hn⟩, rfl⟩)
        · have hxp : x ≠ H.puncture := fun h' => hx (.inl (.inl h'))
          refine ⟨.inl ⟨x, hxp, rfl⟩, ?_⟩
          rintro (⟨x', hx', he⟩ | ⟨z, -, he⟩)
          · exact hx (h.injOn hxp hx'.2 he.symm ▸ hx'.1)
          · exact h.ne_boundary hxp z he.symm
        · refine ⟨.inr ⟨x, hx, rfl⟩, ?_⟩
          rintro (⟨x', hx', he⟩ | ⟨z, hz, he⟩)
          · exact h.ne_boundary hx'.2 x he
          · exact hn (h.bordered.isEmbedding_boundary.1.injective he ▸ hz)]
  exact h.isConnected_union H.connected.1 (fun x hx h' => hx (.inl (.inl h')))
    isPreconnected_outside_sdiff (fun r hr => (chartPolar_zero_notMem hr).1)
    ⟨(markedCircle_mem 0).2, fun hm =>
      (mem_iUnion.1 hm).elim fun i hi => markedCircle_zero_notMem i hi⟩

/-- The surface of the second body cut along its curves is connected. -/
theorem IsPiece.isConnected_sdiff_betaCurve (h : IsPiece H o φ e Hα Hβ turn) :
    IsConnected ((e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z) \ ⋃ a, betaCurve H e a) := by
  rw [show (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z) \ ⋃ a, betaCurve H e a =
    e '' ({H.puncture} ∪ H.betaSet)ᶜ ∪ φ '' Surface.markedDisc Z by
      ext y
      simp only [betaCurve, iUnion_sum, Sum.elim_inl, iUnion_of_empty, union_empty,
        ← image_iUnion]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩ | hy, hn⟩
        · exact .inl ⟨x, fun hm => hm.elim hx fun hm => hn ⟨x, hm, rfl⟩, rfl⟩
        · exact .inr hy
      · rintro (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
        · have hxp : x ≠ H.puncture := fun h' => hx (.inl h')
          refine ⟨.inl ⟨x, hxp, rfl⟩, ?_⟩
          rintro ⟨x', hx', he⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
          exact hx (.inr (h.injOn hxp (range_beta_subset j hj) he.symm ▸ hx'))
        · refine ⟨.inr ⟨z, hz, rfl⟩, ?_⟩
          rintro ⟨x', hx', he⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
          exact h.ne_boundary (range_beta_subset j hj) z he]
  refine h.isConnected_union H.connected.2 (fun x hx h' => hx (.inl h')) ?_
    (fun r hr => (chartPolar_zero_notMem hr).2) (markedCircle_mem 0).1
  obtain ⟨μ, hμ, hμi, -⟩ := exists_markedSeamDisc Z
  rw [← hμi]
  exact (convex_closedBall (0 : E2) 1).isPreconnected.image μ hμ.continuousOn_map

variable (H) in
/-- A splitting of a represented manifold whose bodies are cut into balls along the curves of the
diagram, with lifts to these balls of a seamed disc `κ` onto the outside region and of a disc `μ`
onto the marked disc. -/
structure IsCutPiece (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (κ μ : E2 → Z.Surface) (ed : Fin (2 * k) × Bool → ℝ → E2) (e : H.Surface → Y)
    (Hα Hβ : Set Y) (turn : ℝ → ℝ) : Prop where
  /-- It is a splitting of the manifold. -/
  isPiece : IsPiece H o φ e Hα Hβ turn
  /-- The first body is cut into a ball, to which `κ` lifts. -/
  fst_cut : ∃ G d l, IsBallCut Hα (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z)
      (alphaCurve H e φ) G d ∧
    IsSeamLift (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z)
      (alphaCurve H e φ) G (φ ∘ κ) ed l
  /-- The second body is cut into a ball, to which `μ` lifts. -/
  snd_cut : ∃ G d l, IsBallCut Hβ (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z)
      (betaCurve H e) G d ∧
    IsSeamLift (J := Empty) (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z)
      (betaCurve H e) G (φ ∘ μ) (fun _ _ => 0) l

/-- **The splitting of a represented manifold with its cut balls and lifts.** -/
theorem exists_isCutPiece (h : H.Represents o φ) {κ μ : E2 → Z.Surface}
    {ed : Fin (2 * k) × Bool → ℝ → E2} (hκ : IsOutsideDisc Z κ ed) (hμ : IsMarkedDisc Z μ) :
    ∃ (e : H.Surface → Y) (Hα Hβ : Set Y) (turn : ℝ → ℝ),
      IsCutPiece H o φ κ μ ed e Hα Hβ turn := by
  obtain ⟨hB, e, Hα, Hβ, turn, hreg, hemb, hturn, hend, hun, hint, ⟨hbα, hbβ⟩, ⟨Φβ, hΦβ⟩,
    ⟨Φα, hΦα⟩, hdβ, hdα, hdarc, hco⟩ := h
  have hcpt : ∀ {g : ℕ} {A : Set Y}, (A ≃ₜ Manifold3.handlebody g) → IsCompact A := fun {g} {A} Φ =>
    have := isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
    isCompact_iff_compactSpace.2 Φ.symm.compactSpace
  have hP : IsPiece H o φ e Hα Hβ turn :=
    ⟨hB, hreg, hemb, hturn, hend, hun, hint, hbα, hbβ, hcpt Φα, hcpt Φβ, hco⟩
  have hSc : IsClosed (e '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle Z t)) :=
    hint ▸ (hcpt Φα).isClosed.inter (hcpt Φβ).isClosed
  have hFeq : ∀ {P : Set Z.Surface}, range (Surface.markedCircle Z) ⊆ P →
      (e '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle Z t)) ∪ φ '' P =
        e '' {H.puncture}ᶜ ∪ φ '' P := fun {P} hP => by
    rw [union_assoc, union_eq_right.2 (show (range fun t => φ (Surface.markedCircle Z t)) ⊆ φ '' P
      from range_subset_iff.2 fun t => mem_image_of_mem φ (hP (mem_range_self t)))]
  have hFα := hFeq (range_subset_iff.2 fun t => (markedCircle_mem (Z := Z) t).2)
  have hFβ := hFeq (range_subset_iff.2 fun t => (markedCircle_mem (Z := Z) t).1)
  have hinj := hB.isEmbedding_boundary.1.injective
  have hint' : e '' {H.puncture}ᶜ ∪ (range fun t => φ (Surface.markedCircle Z t)) ⊆ Hα ∩ Hβ :=
    hint.ge
  refine ⟨e, Hα, Hβ, turn, hP, ?_, ?_⟩
  · have hsub : e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z ⊆ Hα :=
      union_subset ((subset_union_left.trans hint').trans inter_subset_left)
        (hbα.ge.trans inter_subset_left)
    obtain ⟨G, d, hG⟩ := exists_isBallCut_of_discs (c := alphaCurve H e φ) hsub Φα
      (fun y => by rw [← hFα]; exact hΦα y)
      ((finCongr (show H.genus + k = H.alphaCount + 2 * k by
        simp only [AnalyticBorderedDiagram.genus]; omega)).trans finSumFinEquiv.symm)
      (by rw [← hFα]; rintro (i | i); exacts [hdα i, hdarc i]) hP.disjoint_alphaCurve
      hP.isConnected_sdiff_alphaCurve
    refine ⟨G, d, ?_⟩
    have hκY := hκ.isSeamDisc.comp hB.isEmbedding_boundary.1.continuous.continuousOn hinj.injOn
    obtain ⟨l, hl⟩ := hκY.exists_isSeamLift hG
      (fun x hx => .inr (mem_image_of_mem φ (hκ.image_eq ▸ mem_image_of_mem κ hx)))
      (fun ⟨i, b⟩ u hu => .inr (mem_image_of_mem φ (hκ.edge_eq i ▸ ⟨_, ⟨u, hu, rfl⟩, by
        cases b
        exacts [hκ.isSeamDisc.apply_edge i u hu, rfl]⟩)))
      (fun x hx a ha => by
        rcases a with i | i
        · obtain ⟨y, hy, he⟩ := ha
          exact absurd he (hP.ne_boundary (range_alpha_subset i hy) _)
        rcases ha with ⟨y, hy, he⟩ | ⟨z, hz, he⟩
        · exact absurd he (hP.ne_boundary hy.2 _)
        obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (hκ.edge_eq i).ge hz
        rcases hκ.isSeamDisc.eq_or_of_apply_eq hx
          (sphere_subset_closedBall (hκ.isSeamDisc.mapsTo_edge _ hu)) (hinj he).symm with
          rfl | ⟨s, b, v, hv, rfl, h2⟩
        · exact ⟨(i, true), rfl, u, hu, rfl⟩
        · exact ⟨(s, b), by rw [show i = s from
            congrArg Prod.fst (hκ.isSeamDisc.edge_injective hu hv h2).1], v, hv, rfl⟩)
      fun s u hu => by
        have hu' := Ioo_subset_Icc_self hu
        have hb := sphere_subset_closedBall (hκ.isSeamDisc.mapsTo_edge (s, true) hu')
        have hni : (φ ∘ κ) (ed (s, true) u) ∉
            e '' {H.puncture}ᶜ ∪ range fun t => φ (Surface.markedCircle Z t) := by
          rintro (⟨y, hy, he⟩ | ⟨t, he⟩)
          · exact hP.ne_boundary hy _ he
          obtain ⟨y, hy, hyt⟩ := hκ.freeRim_eq.ge (mem_range_self t)
          rcases hκ.isSeamDisc.eq_or_of_apply_eq (sphere_subset_closedBall hy.1) hb
            (hyt.trans (hinj he)) with rfl | ⟨s', b', v, hv, rfl, h2⟩
          · exact hy.2 (mem_iUnion.2 ⟨_, u, hu, rfl⟩)
          · obtain ⟨-, rfl⟩ := hκ.isSeamDisc.edge_injective hu' hv h2
            exact hy.2 (mem_iUnion.2 ⟨_, u, hu, rfl⟩)
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨_, hSc.isOpen_compl.mem_nhds hni, ?_⟩
        rintro y ⟨hy, hyS | ⟨z, hz, rfl⟩⟩
        · exact absurd (Or.inl hyS) hy
        · rw [image_comp, hκ.image_eq]
          exact mem_image_of_mem φ hz
    exact ⟨l, hG, hl⟩
  · have hsub : e '' {H.puncture}ᶜ ∪ φ '' Surface.markedDisc Z ⊆ Hβ :=
      union_subset ((subset_union_left.trans hint').trans inter_subset_right)
        (hbβ.ge.trans inter_subset_left)
    obtain ⟨G, d, hG⟩ := exists_isBallCut_of_discs (c := betaCurve H e) hsub Φβ
      (fun y => by rw [← hFβ]; exact hΦβ y) (Equiv.sumEmpty (Fin H.genus) Empty).symm
      (by rw [← hFβ]; rintro (j | j); exacts [hdβ j, j.elim]) hP.disjoint_betaCurve
      hP.isConnected_sdiff_betaCurve
    refine ⟨G, d, ?_⟩
    obtain ⟨l, hl⟩ := (hμ.isSeamDisc.comp hB.isEmbedding_boundary.1.continuous.continuousOn
        hinj.injOn).exists_isSeamLift hG
      (fun x hx => .inr (mem_image_of_mem φ (hμ.image_eq ▸ mem_image_of_mem μ hx)))
      (fun p => p.1.elim)
      (fun x hx a ha => by
        rcases a with j | j
        · obtain ⟨y, hy, he⟩ := ha
          exact absurd he (hP.ne_boundary (range_beta_subset j hy) _)
        · exact j.elim)
      fun s => s.elim
    exact ⟨l, hG, hl⟩

end BorderedFloer.Gluing
