/-
Surgery presentations of a ribbon graph from those of the graph with reversed ribbons.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.ReversedRibbons.Manifold
import Canon.Lemmas.RibbonGraph.Edge

/-!
# Presentations of a ribbon graph from those of the reversed graph

A surgery presentation of a ribbon graph with all its ribbons reversed comes from one of the graph:
the ribbons and coupons of the presentation lie on those of the graph, from which they take their
colours.

## Main results

* `CGP.ReversedRibbons.exists_isSurgeryPresentation_reverseWith`: surgery presentations of a graph
  from those of the reversed graph.
-/

universe v u v' u'

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped Manifold ContDiff

noncomputable section

/-- New colours of the ribbons of a diagram, which change the ribbons `κ i` alone, recolour them. -/
theorem RibbonGraphB.Diagram.isRecolouring_of_forall {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {T T' : Diagram A B} {n : ℕ}
    {κ : Fin n → Fin T.graph.ribbons} {V : Fin n → C} {g : Fin T.graph.ribbons → C}
    (hT : T'.figure.2 = T.figure.2)
    (h : ∀ z, z ∈ T'.figure.1 ↔ ∃ r, z.1 ∈ T.strand r '' Icc 0 1 ∧ z.2.2.2 = g r ∧
      (z.1, z.2.1, z.2.2.1, T.colouring.ribbon r) ∈ T.figure.1)
    (hκ : ∀ i, g (κ i) = V i) (hg : ∀ r, (∀ i, κ i ≠ r) → g r = T.colouring.ribbon r) :
    T.IsRecolouring κ V T' := by
  refine ⟨hT, Set.ext fun z => (h z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨r, ⟨s, hs, hz⟩, hc, hm⟩
    by_cases hr : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := hr
      exact ⟨_, hm, Or.inr ⟨i, s, hs, hz.symm, hc.trans (hκ i)⟩⟩
    · rw [not_exists] at hr
      exact ⟨_, hm, Or.inl ⟨fun i t ht e => hr i
        (T.strand_injective _ _ _ _ ht hs (e.symm.trans hz.symm)).1, hc.trans (hg r hr)⟩⟩
  · rintro ⟨X, hX, h⟩
    obtain ⟨r, s, hs, a, ha, b, hb, e, hz⟩ := id hX
    obtain rfl : X = _ := congrArg (·.2.2.2) hz
    have hz1 : T.strand r s = z.1 := (congrArg Prod.fst hz).symm
    refine ⟨r, ⟨s, hs, hz1⟩, ?_, hX⟩
    obtain ⟨h1, h2⟩ | ⟨i, t, ht, h1, h2⟩ := h
    · exact h2.trans (hg r fun i hi => h1 i s hs (by rw [hi, hz1])).symm
    · obtain ⟨rfl, -⟩ := T.strand_injective _ _ _ _ hs ht (hz1.trans h1)
      exact h2.trans (hκ i).symm

namespace CGP.ReversedRibbons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D] [BraidedCategory D]
  {θD : 𝟭 D ≅ 𝟭 D} (hθD : TensorCat.IsRibbon θD) (F : C ⥤ D) [F.Monoidal] {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A curve on the ribbons of a drawing lies on one of them. -/
theorem exists_edge_of_forall_mem [T2Space M] (P : InManifold.Drawing C o) {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ r, γ s ∈ P.edge r) :
    ∃ r, ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ P.edge r := by
  have hclosed : ∀ r, IsClosed (P.edge r) := fun r =>
    ((isCompact_Icc.image (P.diagram.strand_contDiff r).continuous).image_of_continuousOn
      (P.continuousOn_chart.mono (P.image_strand_subset_nhd r))).isClosed
  choose f hf using fun s : Icc (0 : ℝ) 1 => h s s.2
  have hcont : Continuous f := continuous_iff_isClosed.2 fun t _ => by
    have e : f ⁻¹' t = ⋃ r ∈ t, (Icc 0 1).domRestrict γ ⁻¹' P.edge r := by
      ext s
      simp only [mem_preimage, mem_iUnion]
      exact ⟨fun hs => ⟨f s, hs, hf s⟩, fun ⟨r, hr, hs⟩ => P.eq_of_mem_edge (hf s) hs ▸ hr⟩
    rw [e]
    exact (toFinite t).isClosed_biUnion fun r _ => (hclosed r).preimage hγ.domRestrict
  exact ⟨f ⟨0, by simp⟩, fun s hs =>
    PreconnectedSpace.constant inferInstance hcont (x := ⟨s, hs⟩) (y := ⟨0, by simp⟩) ▸ hf ⟨s, hs⟩⟩

variable {P : InManifold.Drawing C o} {Λ : Diagram (Boundary.empty : Boundary D) Boundary.empty}
  {N : Set (ℝ × ℝ × ℝ)} {ψ : ℝ × ℝ × ℝ → M}

/-- The ribbons of a diagram that shows the reversed graph. -/
theorem image_strands_eq (h : (reverseDrawing hθD F ι P).graph.figure =
    Figure.image I ψ (partFigure Λ N)) :
    (fun z => ⟨z.1, -z.2.1, z.2.2.1, c z.2.2.2⟩) '' P.graph.strands =
      (Figure.image I ψ (partFigure Λ N)).1 := by
  have e : P.graph.strands = (Figure.image I P.chart (partFigure P.diagram P.nhd)).1 :=
    congrArg Prod.fst (figure_graph_eq P)
  rw [e, ← image_partFigure_reverse_fst hθD F ι]
  exact (congrArg Prod.fst (figure_graph_eq (reverseDrawing hθD F ι P)).symm).trans
    (congrArg Prod.fst h)

/-- A ribbon of a diagram that shows the reversed graph lies on a ribbon of the graph. -/
theorem exists_edge_of_isPlacement [T2Space M] (hψ : IsPlacement I Λ N ψ)
    (h : (reverseDrawing hθD F ι P).graph.figure = Figure.image I ψ (partFigure Λ N))
    {r : Fin Λ.graph.ribbons} (hr : ∀ s ∈ Icc (0 : ℝ) 1, Λ.strand r s ∈ N) :
    ∃ ρ, (∀ s ∈ Icc (0 : ℝ) 1, ψ (Λ.strand r s) ∈ P.edge ρ) ∧
      Λ.colouring.ribbon r = c (P.diagram.colouring.ribbon ρ) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ρ, ψ (Λ.strand r s) ∈ P.edge ρ ∧
      Λ.colouring.ribbon r = c (P.diagram.colouring.ribbon ρ) := fun s hs => by
    obtain ⟨w, hw, e⟩ := (image_strands_eq hθD F ι h).ge
      ⟨_, ⟨⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hr s hs⟩, rfl⟩
    obtain ⟨ρ, h1, h2⟩ := P.exists_mem_edge_of_mem_strands hw
    have e1 : w.1 = ψ (Λ.strand r s) := congrArg Sigma.fst e
    refine ⟨ρ, e1 ▸ h1, ?_⟩
    rw [← h2]
    exact (congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × D => z.2.2.2) e).symm
  obtain ⟨ρ, hρ⟩ := exists_edge_of_forall_mem P (γ := fun s => ψ (Λ.strand r s))
    (fun s hs => ((hψ.mdifferentiableAt _ (hr s hs)).continuousAt.comp
      (Λ.strand_contDiff r).continuous.continuousAt).continuousWithinAt)
    fun s hs => (key s hs).imp fun _ => And.left
  obtain ⟨ρ', h1, h2⟩ := key 0 (by simp)
  exact ⟨ρ, hρ, P.eq_of_mem_edge (hρ 0 (by simp)) h1 ▸ h2⟩

/-- A coupon of a diagram that shows the reversed graph is a coupon of the graph. -/
theorem exists_coupon_of_figure_eq
    (h : (reverseDrawing hθD F ι P).graph.figure = Figure.image I ψ (partFigure Λ N))
    (k : Fin Λ.graph.coupons) : ∃ k' : Fin P.diagram.graph.coupons,
      Arrow.mk (Λ.colouring.coupon k) = Arrow.mk ((reverseColouring hθD F ι P.diagram.graph
        P.diagram.colouring).coupon k') ∧
      IsSameCoupon (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque k'))
        (ψ ∘ unitSquare.domRestrict (Λ.plaque k)) := by
  have hk : (ψ ∘ unitSquare.domRestrict (Λ.plaque k), Arrow.mk (Λ.colouring.coupon k)) ∈
      (Figure.image I ψ (partFigure Λ N)).2 := ⟨_, ⟨k, rfl⟩, rfl, IsSameCoupon.refl _⟩
  rw [← h] at hk
  obtain ⟨_, ⟨k', rfl⟩, hcol, hsame⟩ := hk
  exact ⟨k', hcol, hsame⟩

/-- A coupon of a diagram that shows the reversed graph has the legs of the coupon of the graph,
when the ribbons of the diagram take their colours from the graph. -/
theorem legEnds_reverseGraph_eq (hψ : IsPlacement I Λ N ψ)
    (h : (reverseDrawing hθD F ι P).graph.figure = Figure.image I ψ (partFigure Λ N))
    {k : Fin Λ.graph.coupons} {k' : Fin P.diagram.graph.coupons}
    (hk : IsSameCoupon (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque k'))
      (ψ ∘ unitSquare.domRestrict (Λ.plaque k))) {g : Fin Λ.graph.ribbons → C}
    (hg : ∀ r, Λ.graph.annular r = false → ∃ ρ, (∀ s ∈ Icc (0 : ℝ) 1,
      ψ (Λ.strand r s) ∈ P.edge ρ) ∧ g r = P.diagram.colouring.ribbon ρ) (top : Bool) :
    legEnds (reverseGraph Λ.graph) g k top =
      legEnds P.diagram.graph P.diagram.colouring.ribbon k' top := by
  have hP := isPlacement_drawing (reverseDrawing hθD F ι P)
  have h' := (figure_graph_eq (reverseDrawing hθD F ι P)).symm.trans h
  have key : legEnds Λ.graph g k top =
      legEnds (reverseGraph P.diagram.graph) P.diagram.colouring.ribbon k' top := by
    refine Diagram.map_legs_eq_of_label (D := (reverseDrawing hθD F ι P).diagram) (lab' := g) hk
      (hP.plaque_mem k') hP.injOn (hψ.plaque_mem k) hψ.injOn
      (fun q hq => ⟨hP.mdifferentiableAt _ (hP.plaque_mem k' q hq),
        hP.injective_mfderiv _ (hP.plaque_mem k' q hq)⟩)
      (fun q hq => hψ.mdifferentiableAt _ (hψ.plaque_mem k q hq))
      (fun z hz hn _ => ?_) (fun z hz hn _ => ?_) top fun b _ b' hb' e => ?_
    · obtain ⟨y, hy, e⟩ := (congrArg Prod.fst h').le ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨y, hy.1, hy.2, congrArg Sigma.fst e⟩
    · obtain ⟨y, hy, e⟩ := (congrArg Prod.fst h').ge ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨y, hy.1, hy.2, congrArg Sigma.fst e, congrArg
        (fun w : Σ x : M, TangentSpace I x × TangentSpace I x × D => (w.2.1 : E)) e⟩
    · obtain ⟨ρ, h1, h2⟩ := hg b'.1 (Λ.annular_eq_false_of_mem_legs hb')
      have h3 : ψ (Λ.strand b'.1 (level b'.2)) ∈ P.edge b.1 :=
        e ▸ ⟨_, ⟨_, flipParam_mem_Icc (Diagram.level_mem b.2), rfl⟩, rfl⟩
      rw [h2, P.eq_of_mem_edge h3 (h1 _ (Diagram.level_mem _))]
  have e (l : List (C × Bool)) : (l.map (turnEnd id)).map (turnEnd id) = l := by
    simp [turnEnd, Function.comp_def]
  exact (legEnds_reverseGraph id Λ.graph g k top).trans ((congrArg _ (key.trans
    (legEnds_reverseGraph id P.diagram.graph _ k' top))).trans (e _))

/-- The ribbons of the graph, from a diagram that shows the reversed graph. -/
theorem strands_eq_image_reverseWith
    (h : (reverseDrawing hθD F ι P).graph.figure = Figure.image I ψ (partFigure Λ N))
    {k : (reverseGraph Λ.graph).Colouring C} (hk : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, Λ.strand r s ∈ N →
      ∃ ρ, ψ (Λ.strand r s) ∈ P.edge ρ ∧ k.ribbon r = P.diagram.colouring.ribbon ρ) :
    P.graph.strands = (Figure.image I ψ (partFigure (reverseWith Λ k) N)).1 := by
  -- a point `y` of the diagram over a point `w` of the graph
  have key : ∀ w ∈ P.graph.strands, ∀ r, ∀ y ∈ (partFigure Λ N).1, y.1 ∈ Λ.strand r '' Icc 0 1 →
      (⟨w.1, -w.2.1, w.2.2.1, c w.2.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × D) =
        ⟨ψ y.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ y.1 y.2.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ y.1 y.2.2.1,
          y.2.2.2⟩ →
      (⟨ψ y.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ y.1 (-y.2.1), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ y.1 y.2.2.1,
        k.ribbon r⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) = w := by
    rintro w hw r y ⟨-, hn⟩ ⟨s, hs, hy⟩ e
    have e1 : w.1 = ψ y.1 := congrArg Sigma.fst e
    obtain ⟨ρ, h1, h2⟩ := hk r s hs (hy ▸ hn)
    obtain ⟨ρ', h3, h4⟩ := P.exists_mem_edge_of_mem_strands hw
    rw [hy, ← e1] at h1
    refine sigma_tangent_ext e1.symm (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have e2 : -(w.2.1 : E) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ y.1 y.2.1 :=
        congrArg (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × D => (z.2.1 : E)) e
      exact (ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ y.1) y.2.1).trans
        (neg_eq_iff_eq_neg.2 e2.symm)
    · exact congrArg
        (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × D => (z.2.2.1 : E)) e.symm
    · exact h2.trans (P.eq_of_mem_edge h1 h3 ▸ h4.symm)
  refine Set.ext fun w => ⟨fun hw => ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := (image_strands_eq hθD F ι h).le ⟨w, hw, rfl⟩
    obtain ⟨r, s, hs, hr⟩ : ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, Λ.strand r s = y.1 ∧
        Λ.colouring.ribbon r = y.2.2.2 := by
      obtain ⟨r, s, hs, a, -, b, -, t, rfl⟩ := hy.1
      exact ⟨r, s, hs, rfl, rfl⟩
    exact ⟨(y.1, -y.2.1, y.2.2.1, k.ribbon r), ⟨mem_strandFigure_reverseWith_iff.2
      ⟨r, ⟨s, hs, hr.1⟩, rfl, by rw [neg_neg, hr.2]; exact hy.1⟩, hy.2⟩,
      key w hw r y hy ⟨s, hs, hr.1⟩ e.symm⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    obtain ⟨r, hr, hk, hy⟩ := mem_strandFigure_reverseWith_iff.1 hx
    obtain ⟨w, hw, e⟩ := (image_strands_eq hθD F ι h).ge ⟨_, ⟨hy, hn⟩, rfl⟩
    have h1 := key w hw r _ ⟨hy, hn⟩ hr e
    rw [neg_neg, ← hk] at h1
    exact (congrArg (· ∈ P.graph.strands) h1).mpr hw

/-- The coupons of the graph, from a diagram that shows the reversed graph. -/
theorem coupons_eq_image_reverseWith
    (h : (reverseDrawing hθD F ι P).graph.figure = Figure.image I ψ (partFigure Λ N))
    {k : (reverseGraph Λ.graph).Colouring C} {f : Fin Λ.graph.coupons → Fin P.diagram.graph.coupons}
    (hf : ∀ i, IsSameCoupon (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque (f i)))
      (ψ ∘ unitSquare.domRestrict (Λ.plaque i)))
    (hk : ∀ i, Arrow.mk (k.coupon i) = Arrow.mk (P.diagram.colouring.coupon (f i))) :
    P.graph.coupons = (Figure.image I ψ (partFigure (reverseWith Λ k) N)).2 := by
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j, rfl⟩, hw, hs⟩
    have hj : (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque j),
        Arrow.mk ((reverseColouring hθD F ι P.diagram.graph P.diagram.colouring).coupon j)) ∈
          (reverseDrawing hθD F ι P).graph.figure.2 := ⟨_, ⟨j, rfl⟩, rfl, IsSameCoupon.refl _⟩
    rw [h] at hj
    obtain ⟨_, ⟨i, rfl⟩, -, hi⟩ := hj
    obtain ⟨ρ, hρ, -⟩ := (hf i).trans hi
    have hP := isPlacement_drawing P
    let q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
    obtain rfl : j = f i := (P.diagram.plaque_injective _ _ _ _ q.2 (ρ q).2
      (hP.injOn (hP.plaque_mem _ _ q.2) (hP.plaque_mem _ _ (ρ q).2) (hρ q))).1
    exact ⟨_, ⟨i, rfl⟩, hw.trans (hk i).symm, (hf i).symm.trans hs⟩
  · rintro ⟨_, ⟨i, rfl⟩, hw, hs⟩
    exact ⟨_, ⟨f i, rfl⟩, hw.trans (hk i), (hf i).trans hs⟩

omit [BraidedCategory D] in
/-- The points of a ribbon of a reversed diagram. -/
theorem mem_strandFigure_reverseWith_iff_of_mem {k : (reverseGraph Λ.graph).Colouring C}
    {r : Fin Λ.graph.ribbons} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hz : z.1 ∈ Λ.strand r '' Icc 0 1) :
    (z.1, z.2.1, z.2.2, k.ribbon r) ∈ (reverseWith Λ k).strandFigure ↔
      (z.1, -z.2.1, z.2.2, Λ.colouring.ribbon r) ∈ Λ.strandFigure := by
  refine mem_strandFigure_reverseWith_iff.trans ⟨?_, fun h => ⟨r, hz, rfl, h⟩⟩
  rintro ⟨r', ⟨s', hs', h1⟩, -, h2⟩
  obtain ⟨s, hs, h3⟩ := hz
  obtain rfl := (Λ.strand_injective _ _ _ _ hs hs' (h3.trans h1.symm)).1
  exact h2

section Surgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {P : InManifold.Drawing C o} {n : ℕ}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {κ : Fin n → Fin Λ.graph.ribbons}

/-- **Surgery presentations from those of the reversed graph.** A surgery presentation of the graph
with all its ribbons reversed comes from one of the graph, in which the ribbons over the link can
have any colours. -/
theorem exists_isSurgeryPresentation_reverseWith
    (h : IsSurgeryPresentation Tb φ Λ κ (reverseDrawing hθD F ι P).graph) :
    ∃ K : (Fin n → C) → (reverseGraph Λ.graph).Colouring C, ∀ W,
      IsSurgeryPresentation Tb.rev φ (reverseWith Λ (K W)) κ P.graph ∧
        Λ.IsRecolouring κ (fun i => c (W i)) (reverse hθD F ι (reverseWith Λ (K W))) ∧
          ∀ W', (reverseWith Λ (K W)).IsRecolouring κ W' (reverseWith Λ (K W')) := by
  have hψ := isPlacement_isSurgeryPresentation h
  obtain ⟨-, hinj, hann, -⟩ := id h
  have hfig : (reverseDrawing hθD F ι P).graph.figure = Figure.image I (φ ∘ sphereChart)
      (partFigure Λ {p | ∀ i s, p ≠ Λ.strand (κ i) s}) := h.2.2.2
  -- the colours of the ribbons
  have hV : ∀ r, ∃ V : (Fin n → C) → C, (∀ i, κ i = r → ∀ W, V W = W i) ∧
      ((∀ i, κ i ≠ r) → ∃ ρ, (∀ s ∈ Icc (0 : ℝ) 1, φ (sphereChart (Λ.strand r s)) ∈ P.edge ρ) ∧
        Λ.colouring.ribbon r = c (P.diagram.colouring.ribbon ρ) ∧
          ∀ W, V W = P.diagram.colouring.ribbon ρ) := fun r => by
    by_cases hr : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := hr
      exact ⟨fun W => W i, fun j hj W => congrArg W (hinj hj).symm, fun h => absurd rfl (h i)⟩
    · rw [not_exists] at hr
      obtain ⟨ρ, h1, h2⟩ := exists_edge_of_isPlacement hθD F ι hψ hfig (r := r)
        fun s hs i t e => by
          have ht := (Λ.annular_periodic (κ i) (hann i).1).1.sub_int_mul_eq (x := t) ⌊t⌋
          rw [mul_one] at ht
          exact hr i (Λ.strand_injective _ _ (t - ⌊t⌋) s ⟨Int.fract_nonneg t,
            (Int.fract_lt_one t).le⟩ hs (ht.trans e.symm)).1
      exact ⟨fun _ => P.diagram.colouring.ribbon ρ, fun i hi => absurd hi (hr i),
        fun _ => ⟨ρ, h1, h2, fun _ => rfl⟩⟩
  choose V hV hV' using hV
  -- the colours of the coupons
  choose f hcol hf using exists_coupon_of_figure_eq hθD F ι hfig
  have hl : ∀ W k top, legEnds (reverseGraph Λ.graph) (fun r => V r W) k top =
      legEnds P.diagram.graph P.diagram.colouring.ribbon (f k) top := fun W k top =>
    legEnds_reverseGraph_eq hθD F ι hψ hfig (hf k) (fun r hr => by
      obtain ⟨ρ, h1, -, h2⟩ := hV' r fun i hi =>
        Bool.false_ne_true (hr.symm.trans (hi ▸ (hann i).1))
      exact ⟨ρ, h1, h2 W⟩) top
  have hb : ∀ W k top, (reverseGraph Λ.graph).baseColour (fun r => V r W) k top =
      P.diagram.graph.baseColour P.diagram.colouring.ribbon (f k) top := fun W k top =>
    (baseColour_eq_obj _ _ k top).trans ((congrArg (fun l => RibbonDiagramB.obj (listRow l))
      (hl W k top)).trans (baseColour_eq_obj _ _ (f k) top).symm)
  let K (W : Fin n → C) : (reverseGraph Λ.graph).Colouring C :=
    ⟨fun r => V r W, fun k => eqToHom (hb W k false) ≫ P.diagram.colouring.coupon (f k) ≫
      eqToHom (hb W k true).symm⟩
  have hK : ∀ W k, Arrow.mk ((K W).coupon k) = Arrow.mk (P.diagram.colouring.coupon (f k)) :=
    fun W k => arrow_eqToHom_conj _ _ _
  refine ⟨K, fun W => ⟨isSurgeryPresentation_reverseWith h (Prod.ext ?_ ?_), ?_, fun W' => ?_⟩⟩
  · refine strands_eq_image_reverseWith hθD F ι hfig fun r s hs hn => ?_
    obtain ⟨ρ, h1, -, h2⟩ := hV' r fun i hi => hn i s (hi ▸ rfl)
    exact ⟨ρ, h1 s hs, h2 W⟩
  · exact coupons_eq_image_reverseWith hθD F ι hfig hf (hK W)
  · refine Diagram.isRecolouring_of_forall (g := fun r => c (V r W)) ?_ (fun z => ?_)
      (fun i => congrArg c (hV _ i rfl W)) fun r hr => ?_
    · exact congrArg range (funext fun k => Prod.ext rfl
        ((arrow_reverseColouring hθD F ι _ _ _).trans ((arrow_turnHom_congr hθD F ι (hl W k false)
          (hl W k true) ((arrow_eqToHom_conj _ _ _).trans ((hK W k).trans
            (arrow_eqToHom_conj _ _ _).symm))).trans
              ((hcol k).trans (arrow_reverseColouring hθD F ι _ _ _)).symm)))
    · refine mem_strandFigure_reverseWith_iff.trans (exists_congr fun r => (and_congr_left'
        (Set.ext_iff.1 (image_strand_reverseWith (K W) r) z.1)).trans <| and_congr_right fun hz =>
        and_congr_right fun _ => (mem_strandFigure_reverseWith_iff_of_mem
          (z := (z.1, -z.2.1, z.2.2.1)) hz).trans ?_)
      rw [neg_neg]
      rfl
    · obtain ⟨ρ, -, h1, h2⟩ := hV' r hr
      exact (congrArg c (h2 W)).trans h1.symm
  · refine Diagram.isRecolouring_of_forall (g := fun r => V r W') ?_ (fun z => ?_)
      (fun i => hV _ i rfl W') fun r hr => ?_
    · exact congrArg range (funext fun k => Prod.ext rfl ((hK W' k).trans (hK W k).symm))
    · exact mem_strandFigure_reverseWith_iff.trans (exists_congr fun r => (and_congr_right fun hz =>
        and_congr_right fun _ => (mem_strandFigure_reverseWith_iff_of_mem
          (z := (z.1, z.2.1, z.2.2.1)) hz).symm).trans (and_congr_left'
            (Set.ext_iff.1 (image_strand_reverseWith (K W) r) z.1)).symm)
    · obtain ⟨ρ, -, -, h2⟩ := hV' r hr
      exact (h2 W').trans (h2 W).symm

end Surgery

end CGP.ReversedRibbons
