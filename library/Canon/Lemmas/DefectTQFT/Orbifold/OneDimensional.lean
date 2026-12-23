import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.DefectTQFT.Orbifold.DiscreteChains
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Triangulation.Purity
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.Triangulation.OrientationCycle
import Canon.Lemmas.Triangulation.Segment
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Triangulated bordisms of points

In a triangulated bordism of manifolds of dimension zero the sum of the signs of the edges at a
vertex, each with the sign of the vertex in it, is the sign of the vertex in the target, less
that in the source.  So a vertex off the ends has two edges, with opposite signs, and a vertex of
an end has one.

## Main results

* `DefectTQFT.BordismTriangulation.sum_edgeSign`: the sums of signs.
* `DefectTQFT.BordismTriangulation.exists_two_edges`,
  `DefectTQFT.BordismTriangulation.exists_one_edge`: the edges at a vertex.
-/

open AlgebraicTopology Finset
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT

/-- Two paths from a point, off it at positive times and injective along with each other, cannot
leave it on one side of an injective coordinate. -/
theorem not_both_gt_of_injOn {g g' : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hg : ContinuousOn g (Set.Icc 0 d)) (hg' : ContinuousOn g' (Set.Icc 0 d))
    (h0 : g 0 = g' 0) (hne : ∀ s ∈ Set.Ioc 0 d, ∀ s' ∈ Set.Ioc 0 d, g s ≠ g' s')
    (h : g 0 < g d) (h' : g' 0 < g' d) : False := by
  obtain ⟨y, hy0, hy⟩ := exists_between (lt_min h (h0 ▸ h'))
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hd.le hg
    ⟨hy0.le, hy.le.trans (min_le_left _ _)⟩
  obtain ⟨s', hs', hsy'⟩ := intermediate_value_Icc hd.le hg'
    ⟨(h0 ▸ hy0.le : g' 0 ≤ y), hy.le.trans (min_le_right _ _)⟩
  refine hne s ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩ s' ⟨lt_of_le_of_ne hs'.1 ?_, hs'.2⟩
    (hsy.trans hsy'.symm)
  · rintro rfl
    exact hy0.ne hsy
  · rintro rfl
    exact hy0.ne (h0.trans hsy')

section Edges

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

open Classical in
/-- The point at the time `s` of the segment from the vertex `a` towards the vertex `b`, constant
when they span no edge or the time is not in the unit interval. -/
def edgePath (a b : Fin T.numVertices) (s : ℝ) : X :=
  if h : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces ∧ a ≠ b ∧ s ∈ Set.Icc 0 1 then
    T.toHomeomorph ⟨(1 - s) • Pi.single a 1 + s • Pi.single b 1,
      Set.mem_iUnion₂.2 ⟨{a, b}, h.1, ⟨fun i => by
          have := h.2.2.1
          have : 0 ≤ 1 - s := sub_nonneg.2 h.2.2.2
          rcases eq_or_ne i a with rfl | ha
          · simp [*]
          · rcases eq_or_ne i b with rfl | hb <;> simp [*],
        by simp [sum_add_distrib, ← mul_sum]⟩,
        fun i hi => by
          simp only [mem_insert, mem_singleton, not_or] at hi
          simp [hi.1, hi.2]⟩⟩
  else T.toHomeomorph (T.complex.vertex a)

variable {T} {a b b' : Fin T.numVertices}

theorem edgePath_eq (hb : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) (hab : a ≠ b) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (T.toHomeomorph.symm (edgePath T a b s) : Fin T.numVertices → ℝ) =
      (1 - s) • Pi.single a 1 + s • Pi.single b 1 := by
  rw [edgePath, dif_pos ⟨hb, hab, hs⟩, Homeomorph.symm_apply_apply]

theorem edgePath_zero : edgePath T a b 0 = T.toHomeomorph (T.complex.vertex a) := by
  unfold edgePath
  split_ifs
  · congr 1
    exact Subtype.ext (by simp [AbstractSimplicialComplex.coe_vertex])
  · rfl

theorem continuousOn_edgePath (hb : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces)
    (hab : a ≠ b) : ContinuousOn (edgePath T a b) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict, T.toHomeomorph.symm.isInducing.continuous_iff,
    Topology.IsInducing.subtypeVal.continuous_iff]
  refine Continuous.congr (f := fun s : Set.Icc (0 : ℝ) 1 =>
      ((1 - (s : ℝ)) • Pi.single a (1 : ℝ) + (s : ℝ) • Pi.single b (1 : ℝ) : Fin T.numVertices → ℝ))
    (by fun_prop) fun s => (edgePath_eq hb hab s.2).symm

theorem edgePath_ne (hb : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces)
    (hb' : ({a, b'} : Finset (Fin T.numVertices)) ∈ T.faces) (hab : a ≠ b) (hab' : a ≠ b')
    (hne : b ≠ b') {s s' : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    edgePath T a b s ≠ edgePath T a b' s' := fun h => by
  have := congrArg (fun x => (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) b) h
  simp only [edgePath_eq hb hab (Set.Ioc_subset_Icc_self hs), edgePath_eq hb' hab' hs'] at this
  simp [hab.symm, hne] at this
  exact hs.1.ne' this

/-- At a vertex with a coordinate injective near it there are no three edges, and if the
coordinate is least at the vertex no two. -/
theorem card_edges_le {U : Set X} (hU : IsOpen U) (ha : T.toHomeomorph (T.complex.vertex a) ∈ U)
    {f : X → ℝ} (hf : ContinuousOn f U) (hinj : Set.InjOn f U)
    (S : Finset (Fin T.numVertices))
    (hS : ∀ b ∈ S, b ≠ a ∧ ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) :
    S.card ≤ 2 ∧
      ((∀ x ∈ U, f (T.toHomeomorph (T.complex.vertex a)) ≤ f x) → S.card ≤ 1) := by
  classical
  have key : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d ≤ 1 ∧
      ∀ b ∈ S, ∀ s ∈ Set.Icc 0 d, edgePath T a b s ∈ U := by
    have h1 : ∀ b ∈ S, ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ s ∈ Set.Icc 0 d, edgePath T a b s ∈ U := fun b hb => by
      have := ((continuousOn_edgePath (hS b hb).2 (hS b hb).1.symm) 0 ⟨le_rfl, zero_le_one⟩)
        (hU.mem_nhds (edgePath_zero (b := b) ▸ ha))
      obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := (0 : ℝ))).1
        (nhdsWithin_Icc_eq_nhdsGE (zero_lt_one (α := ℝ)) ▸ this)
      filter_upwards [Ioo_mem_nhdsGT hδ] with d hd s hs
      exact hsub ⟨hs.1, hs.2.trans hd.2.le⟩
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)),
      (Filter.eventually_all_finset S).2 h1] with d hd hd'
    exact ⟨hd.1, hd.2.le, hd'⟩
  obtain ⟨d, hd, hd1, hmem⟩ := key.exists
  set c := f (T.toHomeomorph (T.complex.vertex a)) with hc
  let g : Fin T.numVertices → ℝ → ℝ := fun b s => f (edgePath T a b s)
  have hg : ∀ b ∈ S, ContinuousOn (g b) (Set.Icc 0 d) := fun b hb =>
    hf.comp ((continuousOn_edgePath (hS b hb).2 (hS b hb).1.symm).mono
      (Set.Icc_subset_Icc_right hd1)) (hmem b hb)
  have hg0 : ∀ b, g b 0 = c := fun b => congrArg f edgePath_zero
  have hsep : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → ∀ s ∈ Set.Ioc 0 d, ∀ s' ∈ Set.Ioc 0 d,
      g b s ≠ g b' s' := fun b hb b' hb' hne s hs s' hs' e =>
    edgePath_ne (hS b hb).2 (hS b' hb').2 (hS b hb).1.symm (hS b' hb').1.symm hne
      ⟨hs.1, hs.2.trans hd1⟩ ⟨hs'.1.le, hs'.2.trans hd1⟩
      (hinj (hmem b hb s (Set.Ioc_subset_Icc_self hs))
        (hmem b' hb' s' (Set.Ioc_subset_Icc_self hs')) e)
  have hmoved : ∀ b ∈ S, g b d ≠ c := fun b hb e => by
    have hab := (hS b hb).1.symm
    have h := hinj (hmem b hb d ⟨hd.le, le_rfl⟩) ha e
    have := congrArg (fun x => (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) b) h
    simp [edgePath_eq (hS b hb).2 hab ⟨hd.le, hd1⟩, AbstractSimplicialComplex.coe_vertex,
      hab.symm] at this
    exact hd.ne' this
  have hup : (S.filter fun b => c < g b d).card ≤ 1 := card_le_one.2 fun b hb b' hb' => by
    by_contra hne
    obtain ⟨hbS, hlt⟩ := mem_filter.1 hb
    obtain ⟨hbS', hlt'⟩ := mem_filter.1 hb'
    exact not_both_gt_of_injOn hd (hg b hbS) (hg b' hbS') ((hg0 b).trans (hg0 b').symm)
      (hsep b hbS b' hbS' hne) (by rwa [hg0]) (by rwa [hg0])
  have hdown : (S.filter fun b => ¬ c < g b d).card ≤ 1 := card_le_one.2 fun b hb b' hb' => by
    by_contra hne
    obtain ⟨hbS, hlt⟩ := mem_filter.1 hb
    obtain ⟨hbS', hlt'⟩ := mem_filter.1 hb'
    have h1 := lt_of_le_of_ne (not_lt.1 hlt) (hmoved b hbS)
    have h2 := lt_of_le_of_ne (not_lt.1 hlt') (hmoved b' hbS')
    exact not_both_gt_of_injOn (g := fun s => -g b s) (g' := fun s => -g b' s) hd (hg b hbS).neg
      (hg b' hbS').neg (by simp [hg0]) (fun s hs s' hs' e =>
        hsep b hbS b' hbS' hne s hs s' hs' (neg_injective e))
      (by simp [hg0, h1]) (by simp [hg0, h2])
  have := card_filter_add_card_filter_not (s := S) (fun b => c < g b d)
  refine ⟨by omega, fun hmin => ?_⟩
  have h0 : (S.filter fun b => ¬ c < g b d) = ∅ := filter_eq_empty_iff.2 fun b hb =>
    not_not.2 (lt_of_le_of_ne (hmin _ (hmem b hb d ⟨hd.le, le_rfl⟩)) (hmoved b hb).symm)
  rw [h0, card_empty] at this
  omega

end Edges

namespace BordismTriangulation

variable {X Y : BordismB.ClosedOrientedManifold 0} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

/-- The point of a vertex. -/
abbrev point (a : Fin t.toTriangulation.numVertices) : W.carrier :=
  t.toTriangulation.toHomeomorph (t.toTriangulation.complex.vertex a)

theorem point_injective : Function.Injective t.point := fun a b h => by
  classical
  have := congrFun (congrArg Subtype.val (t.toTriangulation.toHomeomorph.injective h)) a
  by_contra hne
  simp [AbstractSimplicialComplex.coe_vertex, Pi.single_eq_of_ne hne] at this

theorem point_inVertex (i : Fin τ₁.toTriangulation.numVertices) :
    t.point (t.inVertex i) =
      W.inEnd (τ₁.toTriangulation.toHomeomorph (τ₁.toTriangulation.complex.vertex i)) := by
  classical
  exact t.inVertex_apply (τ₁.toTriangulation.complex.vertex i) _ (Manifold.halfLineMk 0)
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl) fun v => by
      simp [AbstractSimplicialComplex.coe_vertex, Pi.single_apply,
        t.strictMono_inVertex.injective.eq_iff]

theorem point_outVertex (i : Fin τ₂.toTriangulation.numVertices) :
    t.point (t.outVertex i) =
      W.outEnd (τ₂.toTriangulation.toHomeomorph (τ₂.toTriangulation.complex.vertex i)) := by
  classical
  exact t.outVertex_apply (τ₂.toTriangulation.complex.vertex i) _ (Manifold.halfLineMk 0)
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl) fun v => by
      simp [AbstractSimplicialComplex.coe_vertex, Pi.single_apply,
        t.strictMono_outVertex.injective.eq_iff]

/-- No vertex lies in both ends. -/
theorem inVertex_ne_outVertex_zero (i : Fin τ₁.toTriangulation.numVertices)
    (j : Fin τ₂.toTriangulation.numVertices) : t.inVertex i ≠ t.outVertex j := fun h =>
  Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩
    ⟨_, ((t.point_inVertex i).symm.trans ((congrArg t.point h).trans (t.point_outVertex j))).symm⟩

/-- The sign of the edge `e` as seen from its vertex `a`: that of the edge at the first, the
opposite at the second, zero off it. -/
def edgeSign (a : Fin t.toTriangulation.numVertices) (e : t.toTriangulation.Simplex 1) : ℤ :=
  if e.vertex 0 = a then (t.sign e : ℤ) else if e.vertex 1 = a then -(t.sign e : ℤ) else 0

end BordismTriangulation

/-- A vertex as a simplex of dimension zero. -/
def vertexFace {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (a : Fin T.numVertices) :
    T.Simplex 0 :=
  ⟨{a}, T.singleton_mem a, card_singleton a⟩

theorem toMap_vertexFace {M : Type} [TopologicalSpace M] (T : TriangulationB M)
    (a : Fin T.numVertices) (q : stdSimplex ℝ (Fin 1)) :
    SingularSimplex.toMap (vertexFace T a).toSSet q = T.toHomeomorph (T.complex.vertex a) := by
  classical
  rw [TriangulationB.Simplex.toMap_toSSet]
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  show (stdSimplex.map (vertexFace T a).vertex q : Fin T.numVertices → ℝ) = _
  have hv : ∀ i, (vertexFace T a).vertex i = a := fun i =>
    mem_singleton.1 (orderEmbOfFin_mem _ _ i)
  rw [stdSimplex.map_coe, AbstractSimplicialComplex.coe_vertex]
  funext v
  have hq : q.1 0 = 1 := by simpa using q.2.2
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rcases eq_or_ne v a with rfl | hne
  · simp [hv]
  · simp [hv, hne, Ne.symm hne]

/-- A fundamental cycle of points takes the sign of the triangulation at the simplex of each. -/
theorem cycle_vertexFace {S : BordismB.ClosedOrientedManifold 0} (τ : OrderedTriangulation S)
    {y : singularChain S.carrier 0} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (r : τ.toTriangulation.Simplex 0) : y r.toSSet = (τ.sign r : ℤ) := by
  classical
  have : DiscreteTopology S.carrier :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero S.carrier
  let b : stdSimplex ℝ (Fin 1) := stdSimplex.barycenter
  have hb : ∀ i, b i ≠ 0 := fun i => by
    show b.1 i ≠ 0
    simp [b, stdSimplex.barycenter_apply]
  set x : S.carrier := r.toSingular b with hx
  have hxi : (𝓡 0).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  have hr : SingularSimplex.toMap r.toSSet b = x := by rw [TriangulationB.Simplex.toMap_toSSet]
  have hsub : y - Finsupp.single r.toSSet (y r.toSSet) ∈ singularChainsIn S.carrier {x}ᶜ 0 := by
    refine (mem_singularChainsIn_iff _).2 fun σ hσ q => Set.mem_compl_singleton_iff.2 fun hq => ?_
    obtain rfl : σ = r.toSSet := SingularSimplex.ext_toMap fun q' => by
      rw [Subsingleton.elim q' q, hq, ← hr, Subsingleton.elim b q]
    simp at hσ
  have hyr : HomologousRel {x}ᶜ y (Finsupp.single r.toSSet (τ.sign r : ℤ)) :=
    (Manifold.IsLocalCycleAt.homologousRel hy.1 hxi (hy.2.2 x hxi)
      (τ.isFundamentalCycle.2.2 x hxi)).trans
      (TriangulationB.homologousRel_signedChain_single τ.sign r hb).symm
  have h1 : HomologousRel {x}ᶜ (Finsupp.single r.toSSet (y r.toSSet)) y :=
    HomologousRel.of_sub (.of_mem hsub)
  have h2 := (h1.trans hyr).add
    (HomologousRel.refl {x}ᶜ (-Finsupp.single r.toSSet (τ.sign r : ℤ)))
  rw [add_neg_cancel, ← sub_eq_add_neg, ← Finsupp.single_sub] at h2
  exact sub_eq_zero.1 (eq_zero_of_homologousRel_zero_of_discrete hr h2)

/-- A chain carried along an injection at the simplex of a vertex of the image. -/
theorem push_vertexFace_eq {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : TriangulationB M} {T' : TriangulationB M'} (j : C(M', M)) (hj : Function.Injective j)
    (y : singularChain M' 0) {a : Fin T.numVertices} {i : Fin T'.numVertices}
    (h : T.toHomeomorph (T.complex.vertex a) = j (T'.toHomeomorph (T'.complex.vertex i))) :
    singularChainPush 0 j y (vertexFace T a).toSSet = y (vertexFace T' i).toSSet := by
  have e : (vertexFace T a).toSSet = singularSimplexMap 0 j (vertexFace T' i).toSSet :=
    SingularSimplex.ext_toMap fun q => by
      rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_vertexFace, toMap_vertexFace]
      exact h
  rw [e, singularChainPush, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_apply (singularSimplexMap_injective 0 hj)]

/-- A chain carried along a map vanishes at a vertex off the image. -/
theorem push_vertexFace_eq_zero {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']
    {T : TriangulationB M} (j : C(M', M)) (y : singularChain M' 0) {a : Fin T.numVertices}
    (h : T.toHomeomorph (T.complex.vertex a) ∉ Set.range j) :
    singularChainPush 0 j y (vertexFace T a).toSSet = 0 := by
  rw [singularChainPush, Finsupp.lmapDomain_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨σ, hσ⟩
  have := congrArg (fun σ => SingularSimplex.toMap σ (default : stdSimplex ℝ (Fin 1))) hσ
  simp only [toMap_singularSimplexMap, toMap_vertexFace] at this
  exact h ⟨_, this⟩

/-- Every point of a triangulated manifold of dimension zero is a vertex. -/
theorem exists_vertex_eq {S : BordismB.ClosedOrientedManifold 0} (τ : OrderedTriangulation S)
    (z : τ.toTriangulation.complex.stdRealization) :
    ∃ i, τ.toTriangulation.toHomeomorph (τ.toTriangulation.complex.vertex i) =
      τ.toTriangulation.toHomeomorph z := by
  classical
  obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.1 z.2
  obtain ⟨i, rfl⟩ := card_eq_one.1 (le_antisymm
    (τ.toTriangulation.card_le_of_chartedSpace (n := 0) hs)
    (τ.toTriangulation.nonempty_of_mem s hs).card_pos)
  refine ⟨i, congrArg _ (Subtype.ext (funext fun v => ?_))⟩
  rcases eq_or_ne v i with rfl | hne
  · have := hz.1.2
    rw [Finset.sum_eq_single v (fun w _ hw => hz.2 w (by simpa using hw))
      (fun h => absurd (mem_univ _) h)] at this
    simp [AbstractSimplicialComplex.coe_vertex, this]
  · simp [AbstractSimplicialComplex.coe_vertex, hne, hz.2 v (by simpa using hne)]

namespace BordismTriangulation

variable {X Y : BordismB.ClosedOrientedManifold 0} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

/-- The sum of the signs at a vertex is read from fundamental cycles of the ends. -/
theorem exists_sum_edgeSign_eq : ∃ (y : singularChain X.carrier 0) (y' : singularChain Y.carrier 0),
    Manifold.IsFundamentalCycle X.orientation y ∧ Manifold.IsFundamentalCycle Y.orientation y' ∧
      ∀ a, ∑ e, t.edgeSign a e =
        singularChainPush 0 W.inEnd y (vertexFace t.toTriangulation a).toSSet -
          singularChainPush 0 W.outEnd y' (vertexFace t.toTriangulation a).toSSet := by
  classical
  obtain ⟨y, y', hy, hy', hbd⟩ := W.exists_isFundamentalCycle_ends t.isFundamentalCycle
  refine ⟨y, y', hy, hy', fun a => ?_⟩
  have h := congrArg (fun c : singularChain W.carrier 0 =>
    c (vertexFace t.toTriangulation a).toSSet) hbd
  simp only [TriangulationB.singularChainBoundary_signedChain, Finsupp.finsetSum_apply,
    Finsupp.sub_apply] at h
  have hinj : ∀ s s' : t.toTriangulation.Simplex 0, s.toSSet = s'.toSSet → s = s' :=
      fun s s' e => by
    refine TriangulationB.Simplex.eq_of_toSingular_eq (b := (default : stdSimplex ℝ (Fin 1)))
      (y := default)
      (fun i => ?_) ?_
    · have h1 : (default : stdSimplex ℝ (Fin 1)).1 0 = 1 := by
        simpa using (default : stdSimplex ℝ (Fin 1)).2.2
      rw [Fin.fin_one_eq_zero i]
      show (default : stdSimplex ℝ (Fin 1)).1 0 ≠ 0
      simp [h1]
    · rw [← TriangulationB.Simplex.toMap_toSSet, ← TriangulationB.Simplex.toMap_toSSet, e]
  rw [Finset.sum_eq_single (vertexFace t.toTriangulation a)
    (fun s _ hs => Finsupp.single_eq_of_ne fun e => hs (hinj _ _ e.symm))
    (fun h => absurd (mem_univ _) h), Finsupp.single_eq_same] at h
  rw [← neg_sub, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : e.1 = {e.vertex 0, e.vertex 1} := TriangulationB.Simplex.coe_eq_pair e
  have hne : e.vertex 0 ≠ e.vertex 1 := (e.vertex.strictMono (show (0 : Fin 2) < 1 by decide)).ne
  rw [Fin.sum_univ_two, TriangulationB.Simplex.erase_vertex_zero,
    TriangulationB.Simplex.erase_vertex_one]
  simp only [vertexFace, singleton_inj, edgeSign, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_mul, neg_mul]
  split_ifs <;> simp_all

/-- A vertex off the ends is carried by neither end. -/
theorem point_notMem_range (a : Fin t.toTriangulation.numVertices) :
    ((∀ i, t.inVertex i ≠ a) → t.point a ∉ Set.range W.inEnd) ∧
      ((∀ i, t.outVertex i ≠ a) → t.point a ∉ Set.range W.outEnd) := by
  classical
  have hv : ∀ {S : BordismB.ClosedOrientedManifold 0} (τ : OrderedTriangulation S) (x : S.carrier),
      ∃ i, τ.toTriangulation.toHomeomorph (τ.toTriangulation.complex.vertex i) = x := by
    intro S τ x
    obtain ⟨z, rfl⟩ := τ.toTriangulation.toHomeomorph.surjective x
    exact exists_vertex_eq τ z
  refine ⟨fun h ⟨x, hx⟩ => ?_, fun h ⟨x, hx⟩ => ?_⟩
  · obtain ⟨i, rfl⟩ := hv τ₁ x
    exact h i (t.point_injective ((t.point_inVertex i).trans hx))
  · obtain ⟨i, rfl⟩ := hv τ₂ x
    exact h i (t.point_injective ((t.point_outVertex i).trans hx))

theorem injective_inEnd : Function.Injective W.inEnd := fun _ _ h =>
  (Prod.ext_iff.1 (W.injective_inCollar h)).2

theorem injective_outEnd : Function.Injective W.outEnd := fun _ _ h =>
  (Prod.ext_iff.1 (W.injective_outCollar h)).2

/-- The sums of signs: zero off the ends, the sign of the source, the opposite of that of the
target. -/
theorem sum_edgeSign :
    (∀ a, (∀ i, t.inVertex i ≠ a) → (∀ i, t.outVertex i ≠ a) → ∑ e, t.edgeSign a e = 0) ∧
      (∀ i, ∑ e, t.edgeSign (t.inVertex i) e = τ₁.sign (vertexFace τ₁.toTriangulation i)) ∧
        ∀ i, ∑ e, t.edgeSign (t.outVertex i) e =
          -(τ₂.sign (vertexFace τ₂.toTriangulation i) : ℤ) := by
  obtain ⟨y, y', hy, hy', h⟩ := t.exists_sum_edgeSign_eq
  refine ⟨fun a hi ho => ?_, fun i => ?_, fun i => ?_⟩
  · rw [h, push_vertexFace_eq_zero _ _ ((t.point_notMem_range a).1 hi),
      push_vertexFace_eq_zero _ _ ((t.point_notMem_range a).2 ho), sub_zero]
  · rw [h, push_vertexFace_eq W.inEnd injective_inEnd y (t.point_inVertex i),
      cycle_vertexFace τ₁ hy, push_vertexFace_eq_zero _ _
        ((t.point_notMem_range _).2 fun j e => t.inVertex_ne_outVertex_zero i j e.symm), sub_zero]
  · rw [h, push_vertexFace_eq W.outEnd injective_outEnd y' (t.point_outVertex i),
      cycle_vertexFace τ₂ hy', push_vertexFace_eq_zero _ _
        ((t.point_notMem_range _).1 fun j e => t.inVertex_ne_outVertex_zero j i e), zero_sub]

/-- The edges at a vertex. -/
abbrev edgesAt (a : Fin t.toTriangulation.numVertices) : Finset (t.toTriangulation.Simplex 1) :=
  univ.filter fun e => a ∈ e.1

/-- The signs off the edges at a vertex vanish and those of these edges are units. -/
theorem edgeSign_cases (a : Fin t.toTriangulation.numVertices) :
    ∑ e, t.edgeSign a e = ∑ e ∈ t.edgesAt a, t.edgeSign a e ∧
      ∀ e ∈ t.edgesAt a, t.edgeSign a e = 1 ∨ t.edgeSign a e = -1 := by
  refine ⟨(sum_subset (subset_univ _) fun e _ he => ?_).symm, fun e he => ?_⟩
  · replace he : a ∉ e.1 := fun h => he (mem_filter.2 ⟨mem_univ e, h⟩)
    rw [TriangulationB.Simplex.coe_eq_pair e, mem_insert, mem_singleton, not_or] at he
    rw [edgeSign, if_neg (Ne.symm he.1), if_neg (Ne.symm he.2)]
  · replace he : a ∈ e.1 := (mem_filter.1 he).2
    rw [TriangulationB.Simplex.coe_eq_pair e, mem_insert, mem_singleton] at he
    rcases Int.units_eq_one_or (t.sign e) with hs | hs <;> unfold edgeSign <;> rw [hs] <;>
      split_ifs with h0 h1 <;>
      first
        | exact absurd he (not_or.2 ⟨Ne.symm h0, Ne.symm h1⟩)
        | simp

/-- There are at most two edges at a vertex, and one if a coordinate is least there. -/
theorem card_edgesAt_le {U : Set W.carrier} (hU : IsOpen U)
    {a : Fin t.toTriangulation.numVertices} (ha : t.point a ∈ U) {f : W.carrier → ℝ}
    (hf : ContinuousOn f U) (hinj : Set.InjOn f U) :
    (t.edgesAt a).card ≤ 2 ∧
      ((∀ x ∈ U, f (t.point a) ≤ f x) → (t.edgesAt a).card ≤ 1) := by
  classical
  let g : t.toTriangulation.Simplex 1 → Fin t.toTriangulation.numVertices := fun e =>
    if e.vertex 0 = a then e.vertex 1 else e.vertex 0
  have hg : ∀ e ∈ t.edgesAt a, g e ≠ a ∧ e.1 = {a, g e} := fun e he => by
    replace he : a ∈ e.1 := (mem_filter.1 he).2
    have hne : e.vertex 0 ≠ e.vertex 1 :=
      (e.vertex.strictMono (show (0 : Fin 2) < 1 by decide)).ne
    rw [TriangulationB.Simplex.coe_eq_pair e] at he ⊢
    simp only [mem_insert, mem_singleton] at he
    show (if e.vertex 0 = a then e.vertex 1 else e.vertex 0) ≠ a ∧ _
    rcases he with h | h
    · subst h
      simp only [g, if_true]
      exact ⟨hne.symm, trivial⟩
    · subst h
      simp only [g, if_neg hne]
      exact ⟨hne, pair_comm _ _⟩
  have hinj' : Set.InjOn g (t.edgesAt a : Set (t.toTriangulation.Simplex 1)) :=
    fun e he e' he' h => Subtype.ext (by rw [(hg e he).2, (hg e' he').2, h])
  rw [← card_image_of_injOn hinj']
  refine DefectTQFT.card_edges_le hU ha hf hinj _ fun b hb => ?_
  obtain ⟨e, he, rfl⟩ := mem_image.1 hb
  exact ⟨(hg e he).1, (hg e he).2 ▸ e.2.1⟩

/-- Near each point a coordinate is injective. -/
theorem exists_coordinate (p : W.carrier) : ∃ (U : Set W.carrier) (f : W.carrier → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContinuousOn f U ∧ Set.InjOn f U := by
  let e := chartAt (EuclideanHalfSpace 1) p
  refine ⟨e.source, fun x => (e x).1 0, e.open_source, mem_chart_source _ p, ?_,
    fun x hx y hy h => ?_⟩
  · exact ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp continuous_subtype_val).comp_continuousOn
      e.continuousOn
  · refine e.injOn hx hy (Subtype.ext ?_)
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact h

/-- A collar gives near a point of its end a coordinate that is least there. -/
theorem exists_coordinate_collar {S : BordismB.ClosedOrientedManifold 0}
    {j : EuclideanHalfSpace 1 × S.carrier → W.carrier}
    (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ j) (hinj : Function.Injective j)
    (x : S.carrier) : ∃ (U : Set W.carrier) (f : W.carrier → ℝ),
      IsOpen U ∧ j (Manifold.halfLineMk 0, x) ∈ U ∧ ContinuousOn f U ∧ Set.InjOn f U ∧
        ∀ y ∈ U, f (j (Manifold.halfLineMk 0, x)) ≤ f y := by
  have : DiscreteTopology S.carrier :=
    Manifold.discreteTopology_of_chartedSpace_euclidean_zero S.carrier
  have : Nonempty (EuclideanHalfSpace 1 × S.carrier) := ⟨(Manifold.halfLineMk 0, x)⟩
  have hemb : Topology.IsOpenEmbedding j :=
    .of_continuous_injective_isOpenMap hj.isLocalHomeomorph.continuous hinj
      hj.isLocalHomeomorph.isOpenMap
  let e := hemb.toOpenPartialHomeomorph j
  have hsymm : ∀ q, e.symm (j q) = q := fun q => hemb.toOpenPartialHomeomorph_left_inv j
  refine ⟨j '' {q | q.2 = x}, fun y => (e.symm y).1.1 0,
    hemb.isOpenMap _ ((isOpen_discrete {x}).preimage continuous_snd), ⟨_, rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine ((PiLp.continuous_apply 2 _ (0 : Fin 1)).comp
      (continuous_subtype_val.comp continuous_fst)).comp_continuousOn
        (e.continuousOn_symm.mono ?_)
    rintro _ ⟨q, -, rfl⟩
    simp [e]
  · rintro _ ⟨⟨s, u⟩, hu, rfl⟩ _ ⟨⟨s', u'⟩, hu', rfl⟩ h
    simp only [hsymm] at h
    obtain rfl : u = x := hu
    obtain rfl : u' = u := hu'
    congr
    refine Subtype.ext ?_
    ext i
    rw [Fin.fin_one_eq_zero i]
    exact h
  · rintro _ ⟨q, -, rfl⟩
    simp only [hsymm]
    exact le_trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).le q.1.2

/-- A vertex off the ends has two edges, with opposite signs. -/
theorem exists_two_edges {a : Fin t.toTriangulation.numVertices} (hi : ∀ i, t.inVertex i ≠ a)
    (ho : ∀ i, t.outVertex i ≠ a) : ∃ e e', e ≠ e' ∧ t.edgesAt a = {e, e'} ∧
      t.edgeSign a e' = -t.edgeSign a e := by
  classical
  obtain ⟨U, f, hU, hp, hf, hinj⟩ := exists_coordinate (t.point a)
  have hle := (t.card_edgesAt_le hU hp hf hinj).1
  have hpos : 0 < (t.edgesAt a).card := by
    obtain ⟨s, hs, hcard, hsub⟩ := t.isOfClass.exists_top_containing
      (show {a} ∈ t.toTriangulation.complex.faces from t.toTriangulation.singleton_mem a)
    rw [finrank_euclideanSpace_fin] at hcard
    exact card_pos.2 ⟨⟨s, hs, hcard⟩, mem_filter.2 ⟨mem_univ _, singleton_subset_iff.1 hsub⟩⟩
  obtain ⟨hsum, hunit⟩ := t.edgeSign_cases a
  have h0 := t.sum_edgeSign.1 a hi ho
  rw [hsum] at h0
  rcases (show (t.edgesAt a).card = 1 ∨ (t.edgesAt a).card = 2 by omega) with h | h
  · obtain ⟨e, he⟩ := card_eq_one.1 h
    rw [he, sum_singleton] at h0
    rcases hunit e (by rw [he]; exact mem_singleton_self e) with h' | h' <;> omega
  · obtain ⟨e, e', hne, he⟩ := card_eq_two.1 h
    rw [he, sum_pair hne] at h0
    exact ⟨e, e', hne, he, by linarith⟩

/-- A vertex with a coordinate that is least there and a sum of signs that is a unit has one
edge, with this sign. -/
theorem exists_one_edge_aux {a : Fin t.toTriangulation.numVertices} {v : ℤˣ}
    (hv : ∑ e, t.edgeSign a e = v) {U : Set W.carrier} (hU : IsOpen U) (ha : t.point a ∈ U)
    {f : W.carrier → ℝ} (hf : ContinuousOn f U) (hinj : Set.InjOn f U)
    (hmin : ∀ x ∈ U, f (t.point a) ≤ f x) :
    ∃ e, t.edgesAt a = {e} ∧ t.edgeSign a e = v := by
  classical
  have hle := (t.card_edgesAt_le hU ha hf hinj).2 hmin
  rw [(t.edgeSign_cases a).1] at hv
  obtain ⟨e, he⟩ := card_eq_one.1 (le_antisymm hle (card_pos.2 (nonempty_iff_ne_empty.2 fun h => by
    rw [h, sum_empty] at hv
    exact v.ne_zero hv.symm)))
  exact ⟨e, he, by rwa [he, sum_singleton] at hv⟩

/-- A vertex of the source has one edge, with the sign of the vertex, and one of the target one
with the opposite sign. -/
theorem exists_one_edge :
    (∀ i, ∃ e, t.edgesAt (t.inVertex i) = {e} ∧ t.edgeSign (t.inVertex i) e =
        τ₁.sign (vertexFace τ₁.toTriangulation i)) ∧
      ∀ i, ∃ e, t.edgesAt (t.outVertex i) = {e} ∧ t.edgeSign (t.outVertex i) e =
        -(τ₂.sign (vertexFace τ₂.toTriangulation i) : ℤ) := by
  obtain ⟨-, h₁, h₂⟩ := t.sum_edgeSign
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨U, f, hU, hp, hf, hinj, hmin⟩ := exists_coordinate_collar
      W.isLocalDiffeomorph_inCollar W.injective_inCollar
      (τ₁.toTriangulation.toHomeomorph (τ₁.toTriangulation.complex.vertex i))
    have e := t.point_inVertex i
    exact t.exists_one_edge_aux (h₁ i) hU (e ▸ hp) hf hinj (e ▸ hmin)
  · obtain ⟨U, f, hU, hp, hf, hinj, hmin⟩ := exists_coordinate_collar
      W.isLocalDiffeomorph_outCollar W.injective_outCollar
      (τ₂.toTriangulation.toHomeomorph (τ₂.toTriangulation.complex.vertex i))
    have e := t.point_outVertex i
    obtain ⟨e', he, hs⟩ := t.exists_one_edge_aux
      (v := -τ₂.sign (vertexFace τ₂.toTriangulation i)) ((h₂ i).trans (Units.val_neg _).symm)
      hU (e ▸ hp) hf hinj (e ▸ hmin)
    exact ⟨e', he, hs.trans (Units.val_neg _)⟩

end BordismTriangulation

end DefectTQFT

end
