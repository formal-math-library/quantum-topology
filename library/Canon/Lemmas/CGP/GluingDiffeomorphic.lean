/-
A gluing of two decorated cobordisms is unique up to diffeomorphism.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.AlgebraicTopology.RelativeSeam
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.CGP.BordismGluingCongr
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.FigureSeam
import Canon.Lemmas.CGP.GraphCompact
import Canon.Lemmas.CGP.Transport
import Canon.Lemmas.Manifold.FiniteComplementJoined
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Gluings of decorated cobordisms are unique up to diffeomorphism

The composition of decorated cobordisms is a relation between representatives.  Two gluings of
the same two decorated cobordisms are diffeomorphic: the comparison of the two glued bordisms
carries the graph of one to the graph of the other, also at the seam, where the ribbons are
determined by continuity; the classes agree because a class of the complement of the glued graph
relative to the base points of the three surfaces is determined by its restrictions to the two
pieces; the weights agree because a surface has one intersection form.

## Main results

* `CGP.DecoratedCobordism.joined_graph_map`: an identification of glued bordisms carries a
  joined graph to a joined graph.
* `CGP.DecoratedCobordism.eq_of_isPullbackOn`: the class is determined by the two pieces.
* `CGP.DecoratedCobordism.IsGluing.isDiffeomorphic_congr`: gluings of diffeomorphic decorated
  cobordisms are diffeomorphic.
* `CGP.DecoratedCobordism.IsGluing.isDiffeomorphic`: two gluings of the same decorated
  cobordisms are diffeomorphic.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 Set Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X X' : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {j₁' : W₁.carrier → X'.carrier} {j₂' : W₂.carrier → X'.carrier}

/-- The first map of a gluing carries the incoming end to the incoming end. -/
theorem IsGluing.apply_inEnd (h : IsGluing W₁ W₂ X j₁ j₂) (x : M.carrier) :
    j₁ (W₁.inEnd x) = X.inEnd x := by
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  exact hc _ (by simpa [Manifold.halfLineMk] using hε)

/-- The second map of a gluing carries the outgoing end to the outgoing end. -/
theorem IsGluing.apply_outEnd (h : IsGluing W₁ W₂ X j₁ j₂) (y : P.carrier) :
    j₂ (W₂.outEnd y) = X.outEnd y := by
  obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
  exact hc _ (by simpa [Manifold.halfLineMk] using hε)

/-- Two gluings of one pair of bordisms are identified by a diffeomorphism of bordisms which
carries the pieces to the pieces. -/
theorem IsGluing.exists_isBordismEquiv (h : IsGluing W₁ W₂ X j₁ j₂)
    (h' : IsGluing W₁ W₂ X' j₁' j₂') :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier,
      CGP.IsBordismEquiv X X' ψ ∧ (∀ w, ψ (j₁ w) = j₁' w) ∧ ∀ w, ψ (j₂ w) = j₂' w := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison h'
  refine ⟨(h.isLocalDiffeomorph_comparison h' hψ₁ hψ₂).diffeomorphOfBijective
    (h.bijective_comparison h' hψ₁ hψ₂),
    ⟨h.preserves_comparison h' hψ₁ hψ₂, ?_, ?_⟩, hψ₁, hψ₂⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := h'.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (X.inCollar p) = X'.inCollar p
    rw [← hc p (hp.trans_le (min_le_left _ _)), hψ₁, hc' p (hp.trans_le (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := h'.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    change ψ (X.outCollar p) = X'.outCollar p
    rw [← hc p (hp.trans_le (min_le_left _ _)), hψ₂, hc' p (hp.trans_le (min_le_right _ _))]

end BordismB

namespace CGP

variable {r : ℕ} [NeZero r] {S S' S'' : DecoratedSurface r}

namespace CobordismGraph

variable {W : BordismB S.surface S'.surface}

/-- The points of a graph on the incoming end are the marked points. -/
theorem inEnd_mem_support_iff (T : CobordismGraph (S := S) (S' := S') W) (y : S.surface.carrier) :
    W.inEnd y ∈ T.support ↔ y ∈ MarkedPoint.pt '' S.marks := by
  refine ⟨?_, fun hy => Or.inl (Or.inr ⟨y, hy, rfl⟩)⟩
  rintro ((hy | ⟨y', hy', he⟩) | ⟨y', -, he⟩)
  · obtain ⟨h, q, ⟨hq, hqc⟩, he⟩ := mem_iUnion.1 hy
    exact absurd he (T.chart_ne_inEnd h (T.support_subset_nhd ⟨hq, hqc⟩) y)
  · obtain rfl : y' = y := (Prod.ext_iff.1 (W.injective_inCollar he)).2
    exact hy'
  · exact absurd he.symm (fun h => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩)

/-- The points of a graph on the outgoing end are the marked points. -/
theorem outEnd_mem_support_iff (T : CobordismGraph (S := S) (S' := S') W)
    (y : S'.surface.carrier) : W.outEnd y ∈ T.support ↔ y ∈ MarkedPoint.pt '' S'.marks := by
  refine ⟨?_, fun hy => Or.inr ⟨y, hy, rfl⟩⟩
  rintro ((hy | ⟨y', -, he⟩) | ⟨y', hy', he⟩)
  · obtain ⟨h, q, ⟨hq, hqc⟩, he⟩ := mem_iUnion.1 hy
    exact absurd he (T.chart_ne_outEnd h (T.support_subset_nhd ⟨hq, hqc⟩) y)
  · exact absurd he (fun h => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩)
  · obtain rfl : y' = y := (Prod.ext_iff.1 (W.injective_outCollar he)).2
    exact hy'

/-- A coloured point of the figure is a point of the graph inside the bordism: it is on neither
end. -/
theorem fst_mem_of_mem_figure (T : CobordismGraph (S := S) (S' := S') W)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1) :
    z.1 ∈ T.support ∧ z.1 ∉ W.inCollar '' {p | p.1.1 0 = 0} ∧
      z.1 ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  have h0 : z.1 ∈ ⋃ h, T.chart h '' (T.diagram.support ∩ RibbonGraphB.openCube) := by
    rw [T.iUnion_chart_image_support_eq]
    exact Or.inl ⟨z, hz, rfl⟩
  obtain ⟨h, q, ⟨hq, hqc⟩, he⟩ := mem_iUnion.1 h0
  have hqN := T.support_subset_nhd ⟨hq, hqc⟩
  refine ⟨Or.inl (Or.inl h0), ?_, ?_⟩
  · rintro ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact T.chart_ne_inEnd h hqN y (he.trans heq.symm)
  · rintro ⟨⟨u, y⟩, hu, heq⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact T.chart_ne_outEnd h hqN y (he.trans heq.symm)

end CobordismGraph

namespace DecoratedCobordism

variable {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}
  {X : BordismB S.surface S''.surface} {j₁ : M₁.toBordismB.carrier → X.carrier}
  {j₂ : M₂.toBordismB.carrier → X.carrier}

/-- The first piece meets the union of the images of the two graphs in its own graph. -/
theorem apply_left_mem_iff (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (w : M₁.toBordismB.carrier) :
    j₁ w ∈ j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ↔ w ∈ M₁.graph.support := by
  refine ⟨?_, fun h => Or.inl ⟨w, h, rfl⟩⟩
  rintro (⟨w', hw', he⟩ | ⟨z, hz, he⟩)
  · rwa [← hg.injective_left he]
  · obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff _ _).1 he.symm
    exact (M₁.graph.outEnd_mem_support_iff y).2 ((M₂.graph.inEnd_mem_support_iff y).1 hz)

/-- The second piece meets the union of the images of the two graphs in its own graph. -/
theorem apply_right_mem_iff (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (z : M₂.toBordismB.carrier) :
    j₂ z ∈ j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support ↔ z ∈ M₂.graph.support := by
  refine ⟨?_, fun h => Or.inr ⟨z, h, rfl⟩⟩
  rintro (⟨w, hw, he⟩ | ⟨z', hz', he⟩)
  · obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff _ _).1 he
    exact (M₂.graph.inEnd_mem_support_iff y).2 ((M₁.graph.outEnd_mem_support_iff y).1 hw)
  · rwa [← hg.injective_right he]

/-- A point of the figure of a joined graph on the seam is over a marked point. -/
theorem fst_mem_of_mem_range_seam (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (T : CobordismGraph (S := S) (S' := S'') X)
    (hT : T.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    {z : Σ x : X.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} (hz : z ∈ T.figure.1)
    (hs : z.1 ∈ range (j₁ ∘ M₁.toBordismB.outEnd)) :
    z.1 ∈ (j₁ ∘ M₁.toBordismB.outEnd) '' (MarkedPoint.pt '' S'.marks) := by
  obtain ⟨y, hy⟩ := hs
  have h1 := (T.fst_mem_of_mem_figure hz).1
  rw [hT, ← hy, Function.comp_apply, apply_left_mem_iff hg,
    M₁.graph.outEnd_mem_support_iff] at h1
  exact ⟨y, h1, hy⟩

/-- An identification of two glued bordisms which carries the pieces to the pieces carries a
joined graph to a joined graph. -/
theorem joined_graph_map (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    (G : CobordismGraph (S := S) (S' := S'') X)
    (hsupp : G.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    (hfig₁ : {z ∈ G.figure.1 | z.1 ∉ range (j₁ ∘ M₁.toBordismB.outEnd)} =
      (M₁.graph.figure.map j₁).1 ∪ (M₂.graph.figure.map j₂).1)
    (hfig₂ : G.figure.2 = (M₁.graph.figure.map j₁).2 ∪ (M₂.graph.figure.map j₂).2)
    {X' : BordismB S.surface S''.surface} {j₁' : M₁.toBordismB.carrier → X'.carrier}
    {j₂' : M₂.toBordismB.carrier → X'.carrier}
    (ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.carrier) (hψ : IsBordismEquiv X X' ψ)
    (hψ₁ : ∀ w, ψ (j₁ w) = j₁' w) (hψ₂ : ∀ w, ψ (j₂ w) = j₂' w) :
    (G.map ψ hψ).support = j₁' '' M₁.graph.support ∪ j₂' '' M₂.graph.support ∧
      {z ∈ (G.map ψ hψ).figure.1 | z.1 ∉ range (j₁' ∘ M₁.toBordismB.outEnd)} =
        (M₁.graph.figure.map j₁').1 ∪ (M₂.graph.figure.map j₂').1 ∧
      (G.map ψ hψ).figure.2 =
        (M₁.graph.figure.map j₁').2 ∪ (M₂.graph.figure.map j₂').2 := by
  have hseamψ : ∀ y, ψ (j₁ (M₁.toBordismB.outEnd y)) = j₁' (M₁.toBordismB.outEnd y) :=
    fun y => hψ₁ _
  have hd₁ : ∀ z ∈ M₁.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 := fun z hz =>
    (hg.isLocalDiffeomorphAt_left _ (M₁.graph.fst_mem_of_mem_figure hz).2.2).mdifferentiableAt
      (by simp)
  have hd₂ : ∀ z ∈ M₂.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ z.1 := fun z hz =>
    (hg.isLocalDiffeomorphAt_right _ (M₂.graph.fst_mem_of_mem_figure hz).2.1).mdifferentiableAt
      (by simp)
  have hmap₁ : (M₁.graph.figure.map j₁).map ψ = M₁.graph.figure.map j₁' := by
    rw [ManifoldFigure.map_map _ _ _ hd₁ fun z _ => ψ.mdifferentiable (by simp) _,
      show ψ ∘ j₁ = j₁' from funext hψ₁]
  have hmap₂ : (M₂.graph.figure.map j₂).map ψ = M₂.graph.figure.map j₂' := by
    rw [ManifoldFigure.map_map _ _ _ hd₂ fun z _ => ψ.mdifferentiable (by simp) _,
      show ψ ∘ j₂ = j₂' from funext hψ₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [G.support_map ψ hψ, hsupp, image_union, image_image, image_image]
    simp only [hψ₁, hψ₂]
  · rw [← hmap₁, ← hmap₂, G.figure_map ψ hψ]
    change _ = (fun z => _) '' (M₁.graph.figure.map j₁).1 ∪
      (fun z => _) '' (M₂.graph.figure.map j₂).1
    rw [← image_union, ← hfig₁]
    ext z
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hzs⟩
      refine ⟨z₀, ⟨hz₀, ?_⟩, rfl⟩
      rintro ⟨y, hy⟩
      exact hzs ⟨y, (hseamψ y).symm.trans (congrArg ψ hy)⟩
    · rintro ⟨z₀, ⟨hz₀, hzs⟩, rfl⟩
      refine ⟨⟨z₀, hz₀, rfl⟩, ?_⟩
      rintro ⟨y, hy⟩
      exact hzs ⟨y, ψ.injective ((hseamψ y).trans hy)⟩
  · rw [G.figure_map ψ hψ]
    change (fun w => (ψ ∘ w.1, w.2)) '' G.figure.2 = _
    rw [hfig₂, image_union, ← hmap₁, ← hmap₂]
    rfl

/-- The image of a path of a simply connected space is homotopic to the image of every broken
path with the same ends. -/
private theorem homotopic_map_cast {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace A] (G : C(A, B)) {a c a' : A} {p x q : B} (γ : Path a a')
    (δ₁ : Path a c) (δ₂ : Path c a') (hp : p = G a) (hx : x = G c) (hq : q = G a') :
    ((γ.map G.continuous).cast hp hq).Homotopic
      (((δ₁.map G.continuous).cast hp hx).trans ((δ₂.map G.continuous).cast hx hq)) := by
  subst hp hx hq
  simpa [Path.map_trans] using
    Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic γ (δ₁.trans δ₂)) G

/-- Near a point of the seam off the graph, every short path is homotopic in the complement of
the graph to the product of a path in one piece and a path in one piece through the seam point,
and elsewhere every short path runs in one piece. -/
private theorem exists_local_decomposition
    (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂) (K : Set X.carrier)
    (hK : IsClosed K) (x : ↥Kᶜ) :
    ∃ O ∈ 𝓝 x, ∀ (p q : ↥Kᶜ) (γ : Path p q), range γ ⊆ O →
      range γ ⊆ Subtype.val ⁻¹' range j₁ ∨ range γ ⊆ Subtype.val ⁻¹' range j₂ ∨
        ∃ (δ₁ : Path p x) (δ₂ : Path x q),
          (range δ₁ ⊆ Subtype.val ⁻¹' range j₁ ∨ range δ₁ ⊆ Subtype.val ⁻¹' range j₂) ∧
          (range δ₂ ⊆ Subtype.val ⁻¹' range j₁ ∨ range δ₂ ⊆ Subtype.val ⁻¹' range j₂) ∧
          γ.Homotopic (δ₁.trans δ₂) := by
  have hcov : ∀ w, w ∉ range j₂ → w ∈ range j₁ := fun w hw =>
    ((hg.range_union ▸ mem_univ w : w ∈ range j₁ ∪ range j₂)).resolve_right hw
  by_cases h2 : (x : X.carrier) ∉ range j₂
  · exact ⟨Subtype.val ⁻¹' (range j₂)ᶜ,
      ((isCompact_range hg.continuous_right).isClosed.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds h2,
      fun p q γ hγ => Or.inl fun w hw => hcov _ (hγ hw)⟩
  by_cases h1 : (x : X.carrier) ∉ range j₁
  · exact ⟨Subtype.val ⁻¹' (range j₁)ᶜ,
      ((isCompact_range hg.continuous_left).isClosed.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds h1,
      fun p q γ hγ => Or.inr (Or.inl fun w hw => by_contra fun h => hγ hw (hcov _ h))⟩
  obtain ⟨z, hz⟩ := not_not.1 h2
  obtain ⟨w, hw⟩ := not_not.1 h1
  obtain ⟨y, rfl, rfl⟩ := (hg.eq_iff w z).1 (hw.trans hz.symm)
  -- the bicollar near the seam point, read in a chart of the surface
  set b := bicollar M₁.toBordismB M₂.toBordismB j₁ j₂
  obtain ⟨Φ, hΦs, hΦ⟩ := hg.isLocalDiffeomorphAt_bicollar y
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) y
  set Ψ := ((OpenPartialHomeomorph.refl ℝ).prod e).symm.trans Φ.toOpenPartialHomeomorph
  have hΨ : ∀ v ∈ Ψ.source, Ψ v = b (v.1, e.symm v.2) := fun v hv => (hΦ hv.2).symm
  have he : e.symm (e y) = y := e.left_inv (mem_chart_source _ y)
  set v₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, e y)
  have hv₀ : v₀ ∈ Ψ.source := by
    refine ⟨⟨trivial, e.map_source (mem_chart_source _ y)⟩, ?_⟩
    show (v₀.1, e.symm v₀.2) ∈ Φ.source
    rw [he]
    exact hΦs
  have hb₀ : Ψ v₀ = x := by
    rw [hΨ v₀ hv₀, he]
    exact (hg.bicollar_zero y).trans hw
  have hopen : IsOpen (Ψ.source ∩ Ψ ⁻¹' Kᶜ) := Ψ.isOpen_inter_preimage hK.isOpen_compl
  obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hopen v₀ ⟨hv₀, by rw [mem_preimage, hb₀]; exact x.2⟩
  set B := Metric.ball v₀ δ
  have hO : IsOpen (Ψ '' B) :=
    Ψ.isOpen_image_of_subset_source Metric.isOpen_ball fun v hv => (hB hv).1
  refine ⟨Subtype.val ⁻¹' (Ψ '' B),
    (hO.preimage continuous_subtype_val).mem_nhds ⟨v₀, Metric.mem_ball_self hδ, hb₀⟩,
    fun p q γ hγ => Or.inr (Or.inr ?_)⟩
  let G : C(↥B, ↥Kᶜ) := ⟨fun v => ⟨Ψ v, (hB v.2).2⟩,
    ((Ψ.continuousOn.mono fun v hv => (hB hv).1).domRestrict).subtype_mk _⟩
  have hsymm : ∀ t, Ψ.symm (γ t : X.carrier) ∈ B := fun t => by
    obtain ⟨v, hv, hvt⟩ := hγ (mem_range_self t)
    rwa [← hvt, Ψ.left_inv (hB hv).1]
  have htarget : ∀ t, (γ t : X.carrier) ∈ Ψ.target := fun t => by
    obtain ⟨v, hv, hvt⟩ := hγ (mem_range_self t)
    rw [← hvt]
    exact Ψ.map_source (hB hv).1
  have hGsymm : ∀ t, G ⟨_, hsymm t⟩ = γ t := fun t => Subtype.ext (Ψ.right_inv (htarget t))
  let c : ↥B := ⟨v₀, Metric.mem_ball_self hδ⟩
  have hGc : G c = x := Subtype.ext hb₀
  have hconv : Convex ℝ B := convex_ball _ _
  have : ContractibleSpace ↥B := hconv.contractibleSpace ⟨v₀, c.2⟩
  let a₀ : ↥B := ⟨_, hsymm 0⟩
  let a₁ : ↥B := ⟨_, hsymm 1⟩
  have ha₀ : p = G a₀ := γ.source.symm.trans (hGsymm 0).symm
  have ha₁ : q = G a₁ := γ.target.symm.trans (hGsymm 1).symm
  let seg : ∀ a a' : ↥B, Path a a' := fun a a' =>
    { toFun := fun t => ⟨AffineMap.lineMap a.1 a'.1 (t : ℝ),
        hconv.lineMap_mem a.2 a'.2 t.2⟩
      continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  let γ' : Path a₀ a₁ :=
    { toFun := fun t => ⟨_, hsymm t⟩
      continuous_toFun := (Ψ.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp γ.continuous) htarget).subtype_mk _
      source' := rfl
      target' := rfl }
  have hγ' : γ = (γ'.map G.continuous).cast ha₀ ha₁ := by
    ext1
    funext t
    exact (hGsymm t).symm
  -- a segment to the centre keeps the sign of the bicollar coordinate
  have hside : ∀ v : ↥B, (v.1.1 ≤ 0 → (G v : X.carrier) ∈ range j₁) ∧
      (0 ≤ v.1.1 → (G v : X.carrier) ∈ range j₂) := fun v => by
    have hv : (G v : X.carrier) = b (v.1.1, e.symm v.1.2) := hΨ _ (hB v.2).1
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hv]
      exact ⟨M₁.toBordismB.outCollar (halfLineMk (-v.1.1), e.symm v.1.2),
        (if_pos h : b (v.1.1, e.symm v.1.2) = _).symm⟩
    · rw [hv]
      rcases h.eq_or_lt with h0 | h0
      · refine ⟨M₂.toBordismB.inCollar (halfLineMk 0, e.symm v.1.2), ?_⟩
        rw [show b (v.1.1, e.symm v.1.2) = _ from if_pos h0.ge, ← h0, neg_zero]
        exact ((hg.eq_iff _ _).2 ⟨_, rfl, rfl⟩).symm
      · exact ⟨M₂.toBordismB.inCollar (halfLineMk v.1.1, e.symm v.1.2),
          (if_neg (not_le.2 h0) : b (v.1.1, e.symm v.1.2) = _).symm⟩
  have hhalf : ∀ a a' : ↥B, ((a.1.1 ≤ 0 ∧ a'.1.1 ≤ 0) →
        range ((seg a a').map G.continuous) ⊆ Subtype.val ⁻¹' range j₁) ∧
      ((0 ≤ a.1.1 ∧ 0 ≤ a'.1.1) →
        range ((seg a a').map G.continuous) ⊆ Subtype.val ⁻¹' range j₂) := fun a a' => by
    have hco : ∀ t : unitInterval, (seg a a' t).1.1 = (1 - (t : ℝ)) * a.1.1 + t * a'.1.1 :=
      fun t => by
        show (AffineMap.lineMap a.1 a'.1 (t : ℝ)).1 = _
        rw [AffineMap.lineMap_apply_module]
        simp
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine (hside (seg a a' t)).1 ?_
      rw [hco]
      nlinarith [t.2.1, t.2.2, h.1, h.2]
    · rintro _ ⟨t, rfl⟩
      refine (hside (seg a a' t)).2 ?_
      rw [hco]
      nlinarith [t.2.1, t.2.2, h.1, h.2]
  refine ⟨((seg a₀ c).map G.continuous).cast ha₀ hGc.symm,
    ((seg c a₁).map G.continuous).cast hGc.symm ha₁, ?_, ?_, ?_⟩
  · rcases le_total a₀.1.1 0 with h | h
    · exact Or.inl ((hhalf a₀ c).1 ⟨h, le_rfl⟩)
    · exact Or.inr ((hhalf a₀ c).2 ⟨h, le_rfl⟩)
  · rcases le_total a₁.1.1 0 with h | h
    · exact Or.inl ((hhalf c a₁).1 ⟨le_rfl, h⟩)
    · exact Or.inr ((hhalf c a₁).2 ⟨le_rfl, h⟩)
  · rw [hγ']
    exact homotopic_map_cast G γ' (seg a₀ c) (seg c a₁) ha₀ hGc.symm ha₁

/-- A class of the complement of a joined graph, relative to some of the base points of the three
surfaces, is determined by its pull-backs to the two pieces. -/
theorem eq_of_isPullbackOn (hg : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X j₁ j₂)
    {G : CobordismGraph (S := S) (S' := S'') X}
    (hsupp : G.support = j₁ '' M₁.graph.support ∪ j₂ '' M₂.graph.support)
    {P : Set ↥(G.support)ᶜ}
    (hP : P ⊆ G.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base))
    {c c' : relativeCohomology ℤ ↥(G.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) P 1}
    (h₁ : relativeCohomology.IsPullbackOn ℤ _ 1 j₁ M₁.cohomologyClass c)
    (h₁' : relativeCohomology.IsPullbackOn ℤ _ 1 j₁ M₁.cohomologyClass c')
    (h₂ : relativeCohomology.IsPullbackOn ℤ _ 1 j₂ M₂.cohomologyClass c)
    (h₂' : relativeCohomology.IsPullbackOn ℤ _ 1 j₂ M₂.cohomologyClass c') : c = c' := by
  obtain ⟨ι₁, hι₁, hv₁, hc₁⟩ := h₁
  obtain ⟨ι₂, hι₂, hv₂, hc₂⟩ := h₂
  obtain ⟨κ₁, hκ₁, hw₁, hd₁⟩ := h₁'
  obtain ⟨κ₂, hκ₂, hw₂, hd₂⟩ := h₂'
  obtain rfl : ι₁ = κ₁ := ContinuousMap.ext fun w => Subtype.ext ((hv₁ w).trans (hw₁ w).symm)
  obtain rfl : ι₂ = κ₂ := ContinuousMap.ext fun w => Subtype.ext ((hv₂ w).trans (hw₂ w).symm)
  refine sub_eq_zero.1 ?_
  have hr₁ : range ι₁ = Subtype.val ⁻¹' range j₁ := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨w, (hv₁ w).symm⟩) ?_
    rintro u ⟨w, hw⟩
    have hwK : w ∈ (M₁.graph.support)ᶜ := fun h =>
      u.2 (hsupp.symm.subset (hw ▸ (apply_left_mem_iff hg w).2 h))
    exact ⟨⟨w, hwK⟩, Subtype.ext ((hv₁ _).trans hw)⟩
  have hr₂ : range ι₂ = Subtype.val ⁻¹' range j₂ := by
    refine Subset.antisymm (range_subset_iff.2 fun w => ⟨w, (hv₂ w).symm⟩) ?_
    rintro u ⟨w, hw⟩
    have hwK : w ∈ (M₂.graph.support)ᶜ := fun h =>
      u.2 (hsupp.symm.subset (hw ▸ (apply_right_mem_iff hg w).2 h))
    exact ⟨⟨w, hwK⟩, Subtype.ext ((hv₂ _).trans hw)⟩
  have hK : IsClosed G.support := by
    rw [hsupp]
    exact (hg.continuous_left.isClosedMap _ M₁.graph.isCompact_support.isClosed).union
      (hg.continuous_right.isClosedMap _ M₂.graph.isCompact_support.isClosed)
  refine relativeCohomology.eq_zero_of_map_eq_zero_of_seam (ι₁ := ι₁) (ι₂ := ι₂)
    ?_ ?_ hι₁ hι₂ ?_ ?_
    (Y := ↥(MarkedPoint.pt '' S'.marks)ᶜ)
    ⟨fun y => ⟨M₁.toBordismB.outEnd y.1,
        fun h => y.2 ((M₁.graph.outEnd_mem_support_iff _).1 h)⟩,
      (M₁.toBordismB.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩
    ⟨fun y => ⟨M₂.toBordismB.inEnd y.1,
        fun h => y.2 ((M₂.graph.inEnd_mem_support_iff _).1 h)⟩,
      (M₂.toBordismB.inEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩
    ?_ ?_ ?_ ?_ _ ?_ ?_
  · refine Topology.IsEmbedding.of_comp ι₁.continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ ι₁ = j₁ ∘ Subtype.val from funext hv₁]
    exact (hg.continuous_left.isClosedEmbedding hg.injective_left).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  · refine Topology.IsEmbedding.of_comp ι₂.continuous continuous_subtype_val ?_
    rw [show Subtype.val ∘ ι₂ = j₂ ∘ Subtype.val from funext hv₂]
    exact (hg.continuous_right.isClosedEmbedding hg.injective_right).isEmbedding.comp
      Topology.IsEmbedding.subtypeVal
  · rw [hr₁, hr₂, ← preimage_union, hg.range_union, preimage_univ]
  · intro u hu
    rcases hP hu with (⟨y, hy, hyu⟩ | ⟨y, hy, hyu⟩) | ⟨y, hy, hyu⟩
    · obtain ⟨w, hw⟩ : u ∈ range ι₁ := hr₁ ▸ ⟨_, (hg.apply_inEnd y).trans hyu⟩
      refine Or.inl ⟨w, Or.inl ⟨y, hy, hg.injective_left ?_⟩, hw⟩
      rw [hg.apply_inEnd, hyu, ← hw, hv₁]
    · obtain ⟨w, hw⟩ : u ∈ range ι₂ := hr₂ ▸ ⟨_, (hg.apply_outEnd y).trans hyu⟩
      refine Or.inr ⟨w, Or.inr ⟨y, hy, hg.injective_right ?_⟩, hw⟩
      rw [hg.apply_outEnd, hyu, ← hw, hv₂]
    · obtain ⟨w, hw⟩ : u ∈ range ι₁ := hr₁ ▸ ⟨_, hyu⟩
      refine Or.inl ⟨w, Or.inr ⟨y, hy, hg.injective_left ?_⟩, hw⟩
      exact hyu.trans (by rw [← hw, hv₁])
  · intro y
    refine Subtype.ext ?_
    rw [hv₁, hv₂]
    exact (hg.eq_iff _ _).2 ⟨y.1, rfl, rfl⟩
  · intro w₁ w₂ hw
    have hw' := congrArg Subtype.val hw
    rw [hv₁, hv₂] at hw'
    obtain ⟨y, hy₁, hy₂⟩ := (hg.eq_iff _ _).1 hw'
    refine ⟨⟨y, fun hy => w₁.2 ?_⟩, Subtype.ext hy₁.symm, Subtype.ext hy₂.symm⟩
    rw [hy₁]
    exact (M₁.graph.outEnd_mem_support_iff y).2 hy
  · intro y
    obtain ⟨i, hi, -⟩ := S'.existsUnique_base y.1
    exact ⟨⟨S'.base i, S'.base_notMem i⟩,
      ((joinedIn_compl_finite (E := EuclideanSpace ℝ (Fin 2))
        (by rw [← Module.finrank_eq_rank]; simp) (S'.finite_marks.image _) y.2 (S'.base_notMem i)
          hi).symm.joined_subtype),
      Or.inr ⟨_, mem_range_self i, rfl⟩, Or.inl ⟨_, mem_range_self i, rfl⟩⟩
  · intro u
    rw [hr₁, hr₂]
    exact exists_local_decomposition hg _ hK u
  · rw [map_sub, sub_eq_zero, hc₁, hd₁]
  · rw [map_sub, sub_eq_zero, hc₂, hd₂]

/-- **Composition of diffeomorphic pieces.**  Gluings of diffeomorphic decorated cobordisms are
diffeomorphic. -/
theorem IsGluing.isDiffeomorphic_congr {M₁' : DecoratedCobordism S S'}
    {M₂' : DecoratedCobordism S' S''} {X X' : DecoratedCobordism S S''}
    (h : M₁.IsGluing M₂ X) (h₁ : M₁.IsDiffeomorphic M₁') (h₂ : M₂.IsDiffeomorphic M₂')
    (h' : M₁'.IsGluing M₂' X') : X.IsDiffeomorphic X' := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂,
    ⟨c, ⟨ι₁, hι₁, hv₁, hc₁⟩, ⟨ι₂, hι₂, hv₂, hc₂⟩, ⟨ι, hι, hv, hc⟩⟩, β, hβ, hw⟩ := h
  obtain ⟨k₁, k₂, hk, hsupp', hfig₁', hfig₂',
    ⟨c', ⟨κ₁, hκ₁, hu₁, hd₁'⟩, ⟨κ₂, hκ₂, hu₂, hd₂'⟩, ⟨ι', hι', hv', hc'⟩⟩, β', hβ', hw'⟩ :=
    h'
  obtain ⟨θ₁, he₁, hS₁, ⟨Q₁, hQ₁, hQv₁, hQc₁⟩, hn₁⟩ := h₁
  obtain ⟨θ₂, he₂, hS₂, ⟨Q₂, hQ₂, hQv₂, hQc₂⟩, hn₂⟩ := h₂
  have hl₁ := image_support_of_isSame he₁ hS₁
  have hl₂ := image_support_of_isSame he₂ hS₂
  set j₁' := k₁ ∘ θ₁ with hj₁'
  set j₂' := k₂ ∘ θ₂ with hj₂'
  have hg' : BordismB.IsGluing M₁.toBordismB M₂.toBordismB X'.toBordismB j₁' j₂' :=
    (hk.congr_left he₁).congr_right he₂
  rw [← hl₁, ← hl₂, image_image, image_image] at hsupp'
  change X'.graph.support = j₁' '' M₁.graph.support ∪ j₂' '' M₂.graph.support at hsupp'
  have hkθ : ∀ y, j₁' (M₁.toBordismB.outEnd y) = k₁ (M₁'.toBordismB.outEnd y) :=
    fun y => congrArg k₁ (he₁.apply_outEnd y)
  let ι₁' := κ₁.comp Q₁
  let ι₂' := κ₂.comp Q₂
  have hv₁' : ∀ w, (ι₁' w : X'.toBordismB.carrier) = j₁' w := fun w =>
    (hu₁ _).trans (congrArg k₁ (hQv₁ w))
  have hv₂' : ∀ w, (ι₂' w : X'.toBordismB.carrier) = j₂' w := fun w =>
    (hu₂ _).trans (congrArg k₂ (hQv₂ w))
  have hι₁' : MapsTo ι₁' M₁.graph.basePoints (X'.graph.basePoints ∪
      Subtype.val ⁻¹' ((k₁ ∘ M₁'.toBordismB.outEnd) '' range S'.base)) := hκ₁.comp hQ₁
  have hι₂' : MapsTo ι₂' M₂.graph.basePoints (X'.graph.basePoints ∪
      Subtype.val ⁻¹' ((k₁ ∘ M₁'.toBordismB.outEnd) '' range S'.base)) := hκ₂.comp hQ₂
  have hc₁' : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₁' hι₁' c' =
      M₁.cohomologyClass := by
    rw [← hQc₁, ← hd₁', relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      κ₁ Q₁ hκ₁ hQ₁ c' hι₁']
  have hc₂' : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι₂' hι₂' c' =
      M₂.cohomologyClass := by
    rw [← hQc₂, ← hd₂', relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      κ₂ Q₂ hκ₂ hQ₂ c' hι₂']
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hg.exists_isBordismEquiv hg'
  -- the graph
  obtain ⟨hTs', hT1, hsnd⟩ := joined_graph_map hg X.graph hsupp hfig₁ hfig₂ ψ hψ hψ₁ hψ₂
  set T := X.graph.map ψ hψ with hT
  have hTs : T.support = X'.graph.support := hTs'.trans hsupp'.symm
  have hs : ψ '' X.graph.support = X'.graph.support := (X.graph.support_map ψ hψ).symm.trans hTs
  have hseamψ : ∀ y, ψ (j₁ (M₁.toBordismB.outEnd y)) = j₁' (M₁.toBordismB.outEnd y) :=
    fun y => hψ₁ _
  set seam' := range (j₁' ∘ M₁.toBordismB.outEnd) with hseam'
  have hoff : ∀ T : CobordismGraph (S := S) (S' := S'') X'.toBordismB,
      T.support = X'.graph.support →
      {z ∈ T.figure.1 | z.1 ∉ (j₁' ∘ M₁.toBordismB.outEnd) '' (MarkedPoint.pt '' S'.marks)} =
        {z ∈ T.figure.1 | z.1 ∉ seam'} := fun T hT => by
    ext z
    exact ⟨fun ⟨hz, hzF⟩ =>
        ⟨hz, fun h0 => hzF (fst_mem_of_mem_range_seam hg' T (hT.trans hsupp') hz h0)⟩,
      fun ⟨hz, hzs⟩ => ⟨hz, fun hzF => hzs (image_subset_range _ _ hzF)⟩⟩
  have hnear₁ : ∀ z ∈ M₁.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₁ (θ₁ z.1) := fun z hz =>
    (hk.isLocalDiffeomorphAt_left _
      (M₁'.graph.fst_mem_of_mem_figure (hS₁.1.subset ⟨z, hz, rfl⟩)).2.2).mdifferentiableAt
      (by simp)
  have hnear₂ : ∀ z ∈ M₂.graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) k₂ (θ₂ z.1) := fun z hz =>
    (hk.isLocalDiffeomorphAt_right _
      (M₂'.graph.fst_mem_of_mem_figure (hS₂.1.subset ⟨z, hz, rfl⟩)).2.1).mdifferentiableAt
      (by simp)
  have hk₁ : (M₁.graph.figure.map j₁').IsSame (M₁'.graph.figure.map k₁) := by
    rw [hj₁',
      ← ManifoldFigure.map_map θ₁ k₁ _ (fun z _ => θ₁.mdifferentiable (by simp) _) hnear₁]
    exact hS₁.map k₁
  have hk₂ : (M₂.graph.figure.map j₂').IsSame (M₂'.graph.figure.map k₂) := by
    rw [hj₂',
      ← ManifoldFigure.map_map θ₂ k₂ _ (fun z _ => θ₂.mdifferentiable (by simp) _) hnear₂]
    exact hS₂.map k₂
  have hseam_eq : seam' = range (k₁ ∘ M₁'.toBordismB.outEnd) :=
    hseam'.trans (congrArg range (funext hkθ))
  rw [← hk₁.1, ← hk₂.1, ← hseam_eq] at hfig₁'
  have hfst : T.figure.1 = X'.graph.figure.1 :=
    T.figure_fst_eq_of_finite X'.graph ((S'.finite_marks.image _).image _) hTs
      (by rw [hoff T hTs, hoff X'.graph rfl, hT1, hfig₁'])
  have hsame : T.figure.IsSame X'.graph.figure := by
    refine ⟨hfst, fun w hw => ?_, fun w hw => ?_⟩
    · rw [hsnd] at hw
      rw [hfig₂']
      rcases hw with hw | hw
      · exact (hk₁.2.1 w hw).imp fun _ h => ⟨Or.inl h.1, h.2⟩
      · exact (hk₂.2.1 w hw).imp fun _ h => ⟨Or.inr h.1, h.2⟩
    · rw [hfig₂'] at hw
      rw [hsnd]
      rcases hw with hw | hw
      · exact (hk₁.2.2 w hw).imp fun _ h => ⟨Or.inl h.1, h.2⟩
      · exact (hk₂.2.2 w hw).imp fun _ h => ⟨Or.inr h.1, h.2⟩
  -- the class
  have hψK : ∀ w : ↥(X'.graph.support)ᶜ, ψ.symm w ∈ (X.graph.support)ᶜ := fun w hw' =>
    w.2 (hs.subset ⟨_, hw', ψ.apply_symm_apply _⟩)
  let R : C(↥(X'.graph.support)ᶜ, ↥(X.graph.support)ᶜ) :=
    ⟨fun w => ⟨ψ.symm w, hψK w⟩,
      (ψ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hR : MapsTo R
      (X'.graph.basePoints ∪ Subtype.val ⁻¹' ((k₁ ∘ M₁'.toBordismB.outEnd) '' range S'.base))
      (X.graph.basePoints ∪ Subtype.val ⁻¹' ((j₁ ∘ M₁.toBordismB.outEnd) '' range S'.base)) := by
    rintro w ((⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩) | ⟨y, hy, hyw⟩)
    · exact Or.inl (Or.inl ⟨y, hy, ψ.injective ((hψ.apply_inEnd y).trans
        (hyw.trans (ψ.apply_symm_apply _).symm))⟩)
    · exact Or.inl (Or.inr ⟨y, hy, ψ.injective ((hψ.apply_outEnd y).trans
        (hyw.trans (ψ.apply_symm_apply _).symm))⟩)
    · exact Or.inr ⟨y, hy, ψ.injective ((hseamψ y).trans
        ((hkθ y).trans (hyw.trans (ψ.apply_symm_apply _).symm)))⟩
  have hR₁ : R.comp ι₁' = ι₁ := by
    ext w
    show ψ.symm (ι₁' w : X'.toBordismB.carrier) = (ι₁ w : X.toBordismB.carrier)
    rw [hv₁', hv₁, ← hψ₁, ψ.symm_apply_apply]
  have hR₂ : R.comp ι₂' = ι₂ := by
    ext w
    show ψ.symm (ι₂' w : X'.toBordismB.carrier) = (ι₂ w : X.toBordismB.carrier)
    rw [hv₂', hv₂, ← hψ₂, ψ.symm_apply_apply]
  have heq : relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 R hR c = c' := by
    refine eq_of_isPullbackOn hg' hsupp' ?_ ⟨ι₁', hι₁', hv₁', ?_⟩ ⟨ι₁', hι₁', hv₁', hc₁'⟩
      ⟨ι₂', hι₂', hv₂', ?_⟩ ⟨ι₂', hι₂', hv₂', hc₂'⟩
    · rw [show j₁' ∘ M₁.toBordismB.outEnd = k₁ ∘ M₁'.toBordismB.outEnd from funext hkθ]
    · rw [relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 R ι₁' hR hι₁' c
        (hR.comp hι₁'), relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _
          hι₁ hR₁, hc₁]
    · rw [relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 R ι₂' hR hι₂' c
        (hR.comp hι₂'), relativeCohomology.map_congr ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _
          hι₂ hR₂, hc₂]
  have hψK' : ∀ w : ↥(X.graph.support)ᶜ, ψ w ∈ (X'.graph.support)ᶜ := fun w hw' => by
    rw [← hs] at hw'
    obtain ⟨a, ha, hae⟩ := hw'
    exact w.2 (ψ.injective hae ▸ ha)
  let Q : C(↥(X.graph.support)ᶜ, ↥(X'.graph.support)ᶜ) :=
    ⟨fun w => ⟨ψ w, hψK' w⟩, (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hQ : MapsTo Q X.graph.basePoints X'.graph.basePoints := by
    rintro w (⟨y, hy, hyw⟩ | ⟨y, hy, hyw⟩)
    · exact Or.inl ⟨y, hy, (hψ.apply_inEnd y).symm.trans (congrArg ψ hyw)⟩
    · exact Or.inr ⟨y, hy, (hψ.apply_outEnd y).symm.trans (congrArg ψ hyw)⟩
  refine ⟨ψ, hψ, ?_, ⟨Q, hQ, fun _ => rfl, ?_⟩, ?_⟩
  · rwa [← X.graph.figure_map ψ hψ]
  · rw [← hc', ← hc, ← heq, relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        R ι' hR hι' c (hR.comp hι'),
      relativeCohomology.map_map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 (R.comp ι') Q
        (hR.comp hι') hQ c
        ((hR.comp hι').comp hQ)]
    refine LinearMap.congr_fun (relativeCohomology.map_congr ℤ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 _ hι ?_) c
    ext w
    show ψ.symm (ι' (Q w) : X'.toBordismB.carrier) = (ι w : X.toBordismB.carrier)
    rw [hv', hv]
    exact ψ.symm_apply_apply _
  · rw [hw, hw', hβ.eq hβ', hn₁, hn₂, he₁.pushLagrangian_eq, he₂.pullLagrangian_eq]

/-- **Uniqueness of composition.**  Two gluings of the decorated cobordisms `M₁` and `M₂` are
diffeomorphic. -/
theorem IsGluing.isDiffeomorphic {X X' : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X)
    (h' : M₁.IsGluing M₂ X') : X.IsDiffeomorphic X' :=
  h.isDiffeomorphic_congr (IsDiffeomorphic.refl M₁) (IsDiffeomorphic.refl M₂) h'

end DecoratedCobordism

end CGP
