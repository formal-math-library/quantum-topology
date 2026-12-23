import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.ValueBox

/-!
# The class of a graph with marked points is local

A graph that agrees, outside a disc off the fixed points, with one that leaves the marked points
leaves them too. So the class in the space of string nets with marked points, extended by zero to
all graphs, depends on the values in the discs off the fixed points only.

## Main definitions

* `BordismPresentation.StringNets.markedClass`: the class as a function of all graphs.

## Main results

* `BordismPresentation.StringNets.IsMarkedGraph.of_agreeOutside`: changes off the fixed points.
* `BordismPresentation.StringNets.isLocalIn_markedClass`: the class is local.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u a

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {A : Type a} {P : Set S} {v : A → ℝ → S} {V : A → C}

omit [Preadditive C] [PivotalCategoryB C] in
/-- Graphs without vertices are equal. -/
theorem eq_of_isEmpty_vertices {U : Set S} {G G' : ColouredGraph C σ U}
    (hG : IsEmpty (Fin G.numVertices)) (hG' : IsEmpty (Fin G'.numVertices)) : G = G' := by
  have hE : IsEmpty (Fin G.numEdges) := ⟨fun e => hG.false (G.source e)⟩
  have hE' : IsEmpty (Fin G'.numEdges) := ⟨fun e => hG'.false (G'.source e)⟩
  obtain ⟨⟨n, m, vx, ed, so, tg, co, he, vc⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := G
  obtain ⟨⟨n', m', vx', ed', so', tg', co', he', vc'⟩, _, _, _, _, _, _, _, _, _, _, _⟩ := G'
  have h0 : ∀ {a : ℕ}, IsEmpty (Fin a) → a = 0 := fun h =>
    Nat.eq_zero_of_not_pos fun ha => h.false ⟨0, ha⟩
  obtain rfl : n = 0 := h0 hG
  obtain rfl : n' = 0 := h0 hG'
  obtain rfl : m = 0 := h0 hE
  obtain rfl : m' = 0 := h0 hE'
  obtain rfl := Subsingleton.elim vx vx'
  obtain rfl := Subsingleton.elim ed ed'
  obtain rfl := Subsingleton.elim so so'
  obtain rfl := Subsingleton.elim tg tg'
  obtain rfl := Subsingleton.elim co co'
  obtain rfl := Subsingleton.elim he he'
  obtain rfl := Subsingleton.elim vc vc'
  rfl

omit [Preadditive C] [PivotalCategoryB C] in
/-- Graphs that agree outside a closed set have the same points outside it. -/
theorem mem_support_of_agreeOutside {U : Set S} {G G' : ColouredGraph C σ U} {K : Set S}
    (hK : IsClosed K) (ha : G.AgreeOutside G'.toGraphData K) {x : S} (hx : x ∉ K)
    (hG : x ∈ G.support) : x ∈ G'.support := by
  rcases hG with ⟨w, rfl⟩ | hG
  · obtain ⟨w', hw', -⟩ := ha.1.2 w hx
    exact .inl ⟨w', hw'⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hG
    -- a short stretch of the edge around the point misses the set
    have hcont : ContinuousWithinAt (G.edge e) (Icc 0 1) t := continuousOn_graph_edge G e t ht
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (hK.isOpen_compl.mem_nhds hx))
    have hlt : max 0 (t - δ / 2) < min 1 (t + δ / 2) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨one_pos, by linarith [ht.1]⟩, by linarith [ht.2], by linarith⟩
    have hmem : t ∈ Icc (max 0 (t - δ / 2)) (min 1 (t + δ / 2)) :=
      ⟨max_le ht.1 (by linarith), le_min ht.2 (by linarith)⟩
    obtain ⟨e', ψ, -, -, -, hm, he⟩ := ha.1.1 e _ ⟨le_max_left _ _, hlt.le.trans (min_le_left _ _)⟩
      _ ⟨(le_max_left _ _).trans hlt.le, min_le_left _ _⟩ hlt fun r hr hrK => hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [(le_max_right _ _).trans hr.1, hr.2.trans (min_le_right _ _)],
          (le_max_left _ _).trans hr.1, hr.2.trans (min_le_left _ _)⟩ hrK
    exact .inr (mem_iUnion.2 ⟨e', ψ t, hm hmem, he t hmem⟩)

omit [PivotalCategoryB C] in
/-- **A change off the fixed points** leaves a graph with marked points one. -/
theorem IsMarkedGraph.of_agreeOutside {G G' : ColouredGraph C σ univ} {K : Set S}
    (hG : IsMarkedGraph P v V G.toGraphData) (hv : ∀ a, v a 0 ∈ P) (hK : IsClosed K)
    (hKP : Disjoint K P) (ha : G.AgreeOutside G'.toGraphData K) :
    IsMarkedGraph P v V G'.toGraphData where
  leg a := by
    obtain ⟨p, e, hp, hh, hc, he, ε, hε, ψ, hψ0, hψm, hψc, hψI, hψe⟩ := hG.leg a
    obtain ⟨p', hp', hends, hcol, hgerm⟩ := ha.1.2 p (hp ▸ disjoint_right.1 hKP (hv a))
    obtain ⟨⟨e', b⟩, hae, ε', hε', χ, hχ0, hχm, hχc, hχI, hχe⟩ := hgerm 0 (e, true) (by simp [hh])
    have hh' : G'.halfEdges p' = [(e', b)] := by
      have hlen : (G'.halfEdges p').length = 1 := by
        have := congrArg List.length hends
        simp only [GraphData.ends, List.length_map, hh, List.length_singleton] at this
        exact this.symm
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hlen
      rw [hx] at hae ⊢
      simpa using hae
    have hcb : (G.colour e, true) = (G'.colour e', b) := by
      simpa [GraphData.ends, hh, hh'] using hends
    obtain ⟨hce, rfl⟩ := Prod.ext_iff.1 hcb
    refine ⟨p', e', hp'.trans hp, hh', ?_, hce.symm.trans he, ?_⟩
    · rw [← hcol, hc, Limits.zero_comp]
    -- the beginnings of the two edges
    obtain ⟨δ, hδ, hδε, hδ'⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ t ∈ Icc 0 δ, ψ t ≤ ε' := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
        (hψc 0 ⟨le_rfl, hε.1.le⟩ (Iio_mem_nhds (hψ0 ▸ hε'.1)))
      refine ⟨min ε (r / 2), lt_min hε.1 (by positivity), min_le_left _ _, fun t ht => ?_⟩
      refine (mem_Iio.1 (hball ⟨?_, ht.1, ht.2.trans (min_le_left _ _)⟩)).le
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2.trans (min_le_right _ _)]
    have hsub : Icc 0 δ ⊆ Icc 0 ε := Icc_subset_Icc_right hδε
    have hmaps : MapsTo ψ (Icc 0 δ) (Icc 0 ε') := fun t ht => ⟨(hψI (hsub ht)).1, hδ' t ht⟩
    refine ⟨δ, ⟨hδ, hδε.trans hε.2⟩, χ ∘ ψ, by simp [hψ0, hχ0],
      hχm.comp (hψm.mono hsub) hmaps, hχc.comp (hψc.mono hsub) hmaps, hχI.comp hmaps, fun t ht => ?_⟩
    have h1 := hχe (ψ t) (hmaps ht)
    simp only [GraphData.germ, cond_true] at h1
    exact h1.trans (hψe t (hsub ht))
  mem_range x hx hx' := hG.mem_range x hx
    (mem_support_of_agreeOutside hK ⟨ha.2, ha.1⟩ (disjoint_right.1 hKP hx) hx')

variable (k P v V) in
open Classical in
/-- The class of a graph with marked points off `P`, as a function of all graphs: it is zero at
those that do not leave the marked points. -/
noncomputable def markedClass (G : ColouredGraph C σ univ) : MarkedSpace k σ P v V :=
  if h : IsMarkedGraph P v V G.toGraphData then markedMk k ⟨G, h⟩ else 0

/-- The class of a graph with marked points is its class. -/
theorem markedClass_of_isMarkedGraph (G : MarkedGraph σ P v V) :
    markedClass k P v V G.1 = markedMk k G :=
  dif_pos G.2

/-- The class of a graph with marked points kills the null combinations of the discs off `P`. -/
theorem killsNullGraphs_markedClass (hv : ∀ a, v a 0 ∈ P) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ Pᶜ h) :
    KillsNullGraphs k (markedClass k P v V : ColouredGraph C σ univ → _) h := by
  intro n x G L y ha hy h0
  have := σ.t2Space
  have hK : IsClosed (h '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  have hKP : Disjoint (h '' unitSquare) P :=
    disjoint_left.2 fun _ ⟨_, hz, e⟩ hP => hd.mapsTo hz (e ▸ hP)
  by_cases hG : ∃ i, IsMarkedGraph P v V (G i).toGraphData
  · obtain ⟨i, hi⟩ := hG
    have hj : ∀ j, IsMarkedGraph P v V (G j).toGraphData := fun j =>
      hi.of_agreeOutside hv hK hKP (ha i j)
    let H : Fin n → MarkedGraph σ P v V := fun j => ⟨G j, hj j⟩
    have key : (markedNull k σ P v V).mkQ (∑ j, Finsupp.single (H j) (x j)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span ⟨n, x, H, L, h, y, hd, hy, ha, h0, rfl⟩)
    rw [← key, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [markedClass_of_isMarkedGraph (H j), markedMk, ← map_smul, Finsupp.smul_single', mul_one]
  · push Not at hG
    exact Finset.sum_eq_zero fun i _ => by rw [markedClass, dif_neg (hG i), smul_zero]

/-- A function that kills the null combinations of all discs off finitely many points is local. -/
theorem isLocalIn_of_killsNullGraphs {M : Type*} [AddCommGroup M] [Module k M] {U : Set S}
    {f : ColouredGraph C σ U → M} (hP : P.Finite)
    (hf : ∀ h, IsEmbeddedDisc σ Pᶜ h → KillsNullGraphs k f h) : IsLocalIn k Pᶜ f := by
  refine ⟨fun h hd => hf h hd, fun G G' ha => ?_⟩
  rcases isEmpty_or_nonempty (Fin G.numVertices) with hG | ⟨⟨w⟩⟩
  · rw [eq_of_isEmpty_vertices hG
      ⟨fun w => (hG.false (ha.2.2 w (notMem_empty _)).choose).elim⟩]
  -- a small disc off the graphs and the fixed points
  have := σ.t2Space
  obtain ⟨h, hd, -⟩ := G.star w
  obtain ⟨hcl, hint⟩ := isClosed_interior_eq_empty_preimage_support G hd
  have hPf : (unitSquare ∩ h ⁻¹' P).Finite := Finite.of_finite_image
    (hP.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2)) (hd.injOn.mono inter_subset_left)
  obtain ⟨m, hm⟩ : ((openUnitSquare \ (unitSquare ∩ h ⁻¹' G.support)) \
      (unitSquare ∩ h ⁻¹' P)).Nonempty := by
    have hO : IsOpen (openUnitSquare \ (unitSquare ∩ h ⁻¹' G.support)) :=
      isOpen_openUnitSquare.sdiff hcl
    obtain ⟨z, hz⟩ : (openUnitSquare \ (unitSquare ∩ h ⁻¹' G.support)).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
      exact (hint ▸ interior_maximal hne isOpen_openUnitSquare
        (interior_unitSquare ▸ squareCentre_mem_interior) : squareCentre ∈ (∅ : Set ℂ))
    exact ((infinite_of_mem_nhds z (hO.mem_nhds hz)).sdiff hPf).nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((isOpen_openUnitSquare.sdiff hcl).sdiff
    hPf.isClosed) m hm
  have hbox : centredBox m (3 * (δ / 12)) ⊆ Metric.ball m δ := fun z hz => by
    refine (Complex.dist_eq z m).trans_lt ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_)
    have h1 : |(z - m).re| ≤ δ / 4 := by
      rw [Complex.sub_re, abs_le]
      constructor <;> linarith [hz.1.1, hz.1.2]
    have h2 : |(z - m).im| ≤ δ / 4 := by
      rw [Complex.sub_im, abs_le]
      constructor <;> linarith [hz.2.1, hz.2.2]
    linarith
  obtain ⟨B, -, hB, -, hg, -⟩ := exists_valueBox hd G (by positivity : 0 < δ / 12)
    fun z hz => (hball (hbox hz)).1.1
  have hmem : ∀ z ∈ unitSquare, B z ∈ openUnitSquare ∧ h (B z) ∉ G.support ∧ h (B z) ∉ P :=
    fun z hz => by
      have := hball (hbox (hB (mem_image_of_mem B hz)))
      exact ⟨this.1.1, fun h => this.1.2 ⟨openUnitSquare_subset this.1.1, h⟩,
        fun h => this.2 ⟨openUnitSquare_subset this.1.1, h⟩⟩
  have key := hf _ ⟨hg.isPLMap, hg.injOn, fun z hz => (hmem z hz).2.2, hg.positive⟩
    ![1, -1] ![G, G'] [] ![𝟙 _, 𝟙 _] (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2
      ⟨agreeOutside_self _ _, agreeOutside_mono (empty_subset _) ha⟩, Fin.forall_fin_two.2
      ⟨agreeOutside_mono (empty_subset _) ⟨ha.2, ha.1⟩, agreeOutside_self _ _⟩⟩)
    (Fin.forall_fin_two.2 ⟨.empty (disjoint_right.2 ?_), .empty (disjoint_right.2 ?_)⟩)
    (by simp [Fin.sum_univ_two])
  · simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using key
  · rintro _ ⟨z, hz, rfl⟩
    exact (hmem z hz).2.1
  · rintro _ ⟨z, hz, rfl⟩ hx
    exact (hmem z hz).2.1 (mem_support_of_agreeOutside isClosed_empty ⟨ha.2, ha.1⟩
      (notMem_empty _) hx)

/-- **The class of a graph with marked points is local** off the fixed points. -/
theorem isLocalIn_markedClass (hP : P.Finite) (hv : ∀ a, v a 0 ∈ P) :
    IsLocalIn k Pᶜ (markedClass k P v V : ColouredGraph C σ univ → _) :=
  isLocalIn_of_killsNullGraphs hP fun _ hd => killsNullGraphs_markedClass hv hd

end BordismPresentation.StringNets
