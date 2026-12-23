/-
Every triangulation of the circle computes the same torsion.
-/
import Canon.Lemmas.EulerStructure.CirclePointTorsion
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.EulerStructure.TriangulatedCircleField

/-!
# The torsion of the circle does not depend on the triangulation

On the circle `ℝ / ℤ`, consider a triangulation `T` of class `C¹` on every closed simplex, a CW
structure whose closed cells are the closed simplices of `T`, an Euler chain `ξ` whose points are
the barycentres of the simplices and which lies in a ball, and a vector field without zeros that
is homologous to the unit field in the direction of increasing angles and, outside the ball, is
the singular field of `T`.  Then the torsions of the Euler structure of `ξ` are those of the
Euler structure of `UnitAddCircle.spiderEulerChain` on the circle with one vertex and one edge
(`UnitAddCircle.isEulerTorsion_mk_iff_of_singularField`).  These are the data of Turaev's
correspondence between combinatorial and smooth Euler structures, so the torsion of the smooth
Euler structure of the unit field is the same in every triangulation.

## The proof

A field homologous to the unit field points in the direction of increasing angles
(`UnitAddCircle.apply_zero_pos_of_homologous_unit`).  The ball misses a point `p`, where the
singular field of `T` then points in this direction, so `p` lies on the first half of an edge,
between a vertex `v` and the midpoint of the edge.  The Euler chain lies in the complement of
`p`; hence its Euler structure is that of the lifts of the barycentres to the interval from `p`
to `p + 1`, where the vertex `v` lifts to `v + 1` and all other barycentres lie between the
midpoint and `v + 1`.  The CW structure subdivides the circle with the one vertex `v`, and the
Euler structure is the image of the Euler structure of the lift `v + 1` of the vertex and the
lift of the midpoint.  The torsion is invariant under subdivision, and for one vertex it is
computed in `UnitAddCircle.isEulerTorsion_pointCW_iff`.
-/

open Set Topology Metric
open scoped Manifold

namespace UnitAddCircle

open Topology.CWComplex Topology.RelCWComplex AlgebraicTopology AbstractSimplicialComplex

attribute [local instance] UnitAddCircle.chartedSpace UnitAddCircle.isManifold

/-- On the circle `ℝ / ℤ`, a vector field homologous to the unit field in the direction of
increasing angles points in this direction at every point. -/
theorem apply_zero_pos_of_homologous_unit {u : ∀ x : UnitAddCircle, TangentSpace (𝓡 1) x}
    (h : SmoothEulerStructure.Homologous (𝓡 1) u (fun _ : UnitAddCircle =>
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))) (p : UnitAddCircle) :
    0 < (show EuclideanSpace ℝ (Fin 1) from u p) 0 := by
  obtain ⟨x, hx⟩ : ∃ x : UnitAddCircle, p ≠ x := by
    by_cases hp : p = 0
    · exact ⟨((2⁻¹ : ℝ) : UnitAddCircle), hp ▸ half_ne_zero.symm⟩
    · exact ⟨0, hp⟩
  obtain ⟨F, hF, hF', hF''⟩ := h x
  have hp : p ∈ connectedComponent x \ {x} :=
    ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ p, hx⟩
  have h1 : ContinuousOn (fun t : ℝ =>
      (⟨p, F t p⟩ : TangentBundle (𝓡 1) UnitAddCircle)) (Icc 0 1) :=
    hF.comp (f := fun t : ℝ => (t, p)) (by fun_prop) fun t ht => ⟨ht, hp⟩
  have h2 : ContinuousOn (fun t : ℝ => (show EuclideanSpace ℝ (Fin 1) from F t p)) (Icc 0 1) :=
    Manifold.continuousOn_tangent_const_base_iff.1 h1
  have h3 : ContinuousOn (fun t : ℝ => (show EuclideanSpace ℝ (Fin 1) from F t p) 0)
      (Icc 0 1) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn h2
  by_contra hneg
  rw [not_lt] at hneg
  have h0 : (show EuclideanSpace ℝ (Fin 1) from F 0 p) 0 ≤ 0 := by
    rw [(hF'' p hp).1]
    exact hneg
  have h1' : (0 : ℝ) ≤ (show EuclideanSpace ℝ (Fin 1) from F 1 p) 0 := by
    rw [(hF'' p hp).2]
    simp
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one h3 ⟨h0, h1'⟩
  refine (hF' t ht p hp).1 ?_
  show (show EuclideanSpace ℝ (Fin 1) from F t p) = 0
  ext i
  fin_cases i
  exact ht0

/-- The complement of the class of `v` in the circle is the image of the open interval from `v`
to `v + 1`. -/
theorem image_coe_Ioo_add_one (v : ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' Ioo v (v + 1) = {((v : ℝ) : UnitAddCircle)}ᶜ :=
  (image_pointEdgeMap_ball v).symm.trans (image_pointEdgeMap_ball_eq_compl v)

/-- **Every `C¹` triangulation of the circle computes the same torsion.**  On the circle `ℝ / ℤ`
with a CW structure whose closed cells are the closed simplices of a triangulation `T` that is
of class `C¹` on every closed simplex, let `ξ` be an Euler chain whose points are the barycentres
of the simplices and which is carried by the image of the unit ball under an open embedding `φb`
of the line, and let `u` be a vector field pointing everywhere in the direction of increasing
angles which outside this image is the singular field of `T`: the image of the field with
components `y i * (∑ j, y j ^ 2 - y i)` under the derivatives of `T` within the closed simplices.
Then the torsions of the Euler structure of `ξ` are those of the Euler structure of
`spiderEulerChain` on the circle with one vertex and one edge. -/
theorem isEulerTorsion_mk_iff_of_singularField (T : TriangulationB UnitAddCircle)
    [cw : Topology.CWComplex (univ : Set UnitAddCircle)]
    [fin : Topology.RelCWComplex.Finite (univ : Set UnitAddCircle)]
    (hC1 : ∀ s ∈ T.complex.faces, ∃ g : (Fin T.numVertices → ℝ) → UnitAddCircle,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) 1 g (closedFace s))
    (hcells : ∀ n (i : cell (univ : Set UnitAddCircle) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hfaces : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set UnitAddCircle) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (ξ : EulerChain UnitAddCircle)
    (hbary : ∀ (c : Σ n, cell (univ : Set UnitAddCircle) n) (s : Finset (Fin T.numVertices)),
      s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s →
      ∃ y : T.complex.stdRealization,
        (∀ i, (y : Fin T.numVertices → ℝ) i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∧
          T.toHomeomorph y = ξ.point c)
    (φb : EuclideanSpace ℝ (Fin 1) → UnitAddCircle) (hφ : IsOpenEmbedding φb)
    (hζ : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of ↥(φb '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))).X 1,
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(φb '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1), UnitAddCircle)))).f 1).hom ζ =
        ξ.chain)
    (u : ∀ x : UnitAddCircle, TangentSpace (𝓡 1) x)
    (hpos : ∀ x, 0 < (show EuclideanSpace ℝ (Fin 1) from u x) 0)
    (hcan : ∀ s ∈ T.complex.faces, ∀ g : (Fin T.numVertices → ℝ) → UnitAddCircle,
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s → g y = T.toHomeomorph y) →
      ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        T.toHomeomorph y ∈ (φb '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ →
        ∀ L, HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 1) g (closedFace s) y L →
          u (T.toHomeomorph y) = L (fun i => (y : Fin T.numVertices → ℝ) i *
            (∑ j, (y : Fin T.numVertices → ℝ) j ^ 2 - (y : Fin T.numVertices → ℝ) i)))
    {F : Type*} [Field F]
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))) →+* F)
    (ω : HomologyOrientation UnitAddCircle) (t : F) :
    IsEulerTorsion φ (EulerStructure.mk ξ) ω t ↔
      IsEulerTorsion (cw := cwComplex) (fin := finite_cwComplex) φ
        (EulerStructure.mk (cw := cwComplex) (fin := finite_cwComplex) spiderEulerChain) ω t := by
  classical
  -- a point outside the ball
  have hpB : φb (EuclideanSpace.single 0 1) ∉
      φb '' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rintro ⟨x, hx, hxp⟩
    rw [hφ.injective hxp] at hx
    simp at hx
  obtain ⟨a, v, q, hv0, hv1, hvq, hqv, hqp, hbv, hall⟩ :=
    exists_vertex_gap T hC1 u hpos hcan (p := φb (EuclideanSpace.single 0 1)) hpB
  -- the cell of the vertex
  obtain ⟨n₀, i₀, hn₀, hcell₀⟩ := hfaces {a} (T.singleton_mem a)
  have hn₀' : n₀ = 0 := by
    rw [Finset.card_singleton] at hn₀
    omega
  subst hn₀'
  have hsimp : T.simplex {a} = {((v : ℝ) : UnitAddCircle)} := by
    obtain ⟨y, hy, hyv⟩ := hbv
    ext z
    constructor
    · rintro ⟨y', hy', rfl⟩
      rw [mem_singleton_iff, ← hyv]
      congr 1
      apply Subtype.ext
      funext i
      rw [hy i]
      have h1 := hy'.2 i
      by_cases hi : i ∈ ({a} : Finset (Fin T.numVertices))
      · rw [if_pos hi, Finset.card_singleton]
        have hsum := hy'.1.2
        rw [Finset.sum_eq_single i] at hsum
        · simpa using hsum
        · intro j _ hj
          exact hy'.2 j (by
            rw [Finset.mem_singleton] at hi ⊢
            rw [hi] at hj
            exact hj)
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      · rw [if_neg hi]
        exact h1 hi
    · intro hz
      rw [mem_singleton_iff] at hz
      rw [hz, ← hyv]
      refine ⟨y, ?_, rfl⟩
      refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
      · rw [hy i]
        split_ifs <;> simp
      · simp only [hy]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_singleton]
        simp
      · rw [hy i, if_neg hi]
  have hopen₀ : openCell 0 i₀ = {((v : ℝ) : UnitAddCircle)} := by
    rw [← hsimp, ← hcell₀, RelCWComplex.openCell_zero_eq_singleton,
      RelCWComplex.closedCell_zero_eq_singleton]
  -- the other points lie on the arc from `q` to `v + 1`
  have hpt : ∀ c : Σ n, cell (univ : Set UnitAddCircle) n, c ≠ ⟨0, i₀⟩ →
      ξ.point c ∈ ((↑) : ℝ → UnitAddCircle) '' Ioo q (v + 1) := by
    intro c hc
    obtain ⟨s, hs, -, hcs⟩ := hcells c.1 c.2
    rcases hall s hs _ (hbary c s hs hcs) with h1 | h1
    · exfalso
      have hd := RelCWComplex.disjoint_openCell_of_ne hc
      refine Set.disjoint_left.1 hd (ξ.point_mem c) ?_
      rw [hopen₀, h1]
      rfl
    · exact h1
  have hpt₀ : ξ.point ⟨0, i₀⟩ = ((v + 1 : ℝ) : UnitAddCircle) := by
    have h1 := ξ.point_mem ⟨0, i₀⟩
    rw [hopen₀, mem_singleton_iff] at h1
    rw [h1, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  choose! x₁ hx₁I hx₁ using hpt
  let x : (Σ n, cell (univ : Set UnitAddCircle) n) → ℝ := fun c =>
    if c = ⟨0, i₀⟩ then v + 1 else x₁ c
  have hxp : ∀ c, ξ.point c = ((x c : ℝ) : UnitAddCircle) := by
    intro c
    by_cases hc : c = ⟨0, i₀⟩
    · simp only [x, if_pos hc]
      rw [hc, hpt₀]
    · simp only [x, if_neg hc]
      exact (hx₁ c hc).symm
  have hxv : ∀ c, c ≠ ⟨0, i₀⟩ → x c ∈ Ioo q (v + 1) := by
    intro c hc
    simp only [x, if_neg hc]
    exact hx₁I c hc
  have hx : ∀ c, ((x c : ℝ) : UnitAddCircle) ∈ openCell c.1 c.2 := fun c => by
    rw [← hxp c]
    exact ξ.point_mem c
  have hχ := ξ.signedCellSum_one
  set m : ℝ := (q + (v + 1)) / 2 with hm
  have hmq : q < m := by rw [hm]; linarith
  have hmv : m < v + 1 := by rw [hm]; linarith
  -- the Euler structure is that of the lifts
  have h1 : EulerStructure.mk ξ = EulerStructure.mk (liftEulerChain m x hx hχ) := by
    refine mk_eq_mk_liftEulerChain_of_notMem ξ hζ q ?_ m ⟨hmq, by linarith⟩ x ?_ hxp hx hχ
    · rw [hqp]
      exact hpB
    · intro c
      by_cases hc : c = ⟨0, i₀⟩
      · simp only [x, if_pos hc]
        exact ⟨hqv, by linarith⟩
      · exact ⟨(hxv c hc).1, by linarith [(hxv c hc).2]⟩
  -- the structure with one vertex
  have hPx : ∀ c : Σ n, (pointCW v).cell n,
      (((if c.1 = 0 then v + 1 else m : ℝ) : ℝ) : UnitAddCircle) ∈
        (pointCW v).map c.1 c.2 '' ball 0 1 := by
    intro c
    rcases pointCW_cell_cases v c with rfl | rfl
    · rw [image_map_pointVertex_ball, if_pos rfl, mem_singleton_iff, AddCircle.coe_add,
        AddCircle.coe_period, add_zero]
    · rw [image_map_pointEdge_ball, if_neg (by norm_num)]
      exact ⟨m, ⟨by linarith, hmv⟩, rfl⟩
  have hPχ : @signedCellSum _ _ (pointCW v) _ _
      (fun _ : Σ n, (pointCW v).cell n => (1 : ℤ)) = 0 := by
    rw [signedCellSum_pointCW]
    norm_num
  have hsub : IsSubdivision cw (pointCW v) := by
    intro n' i'
    by_cases hc : (⟨n', i'⟩ : Σ n, cell (univ : Set UnitAddCircle) n) = ⟨0, i₀⟩
    · refine ⟨0, pointVertex v, ?_⟩
      rw [image_map_pointVertex_ball]
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 hc
      rw [eq_of_heq h2]
      exact hopen₀.subset
    · refine ⟨1, pointEdge v, ?_⟩
      rw [image_map_pointEdge_ball, image_coe_Ioo_add_one]
      intro z hz hzv
      have hd := RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set UnitAddCircle)) hc
      refine Set.disjoint_left.1 hd hz ?_
      rw [hopen₀]
      exact hzv
  have h2 := isSubdivisionImage_liftEulerChain (cw' := cw) (cw := pointCW v) (fin' := fin)
    (fin := finite_pointCW v) hsub m m (fun c => if c.1 = 0 then v + 1 else m) x hPx hPχ hx hχ
    (by
      intro c'
      by_cases hc : c' = ⟨0, i₀⟩
      · refine ⟨⟨0, pointVertex v⟩, ?_⟩
        rw [image_map_pointVertex_ball]
        simp only [x, if_pos hc, if_pos, uIcc_self, image_singleton]
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      · refine ⟨⟨1, pointEdge v⟩, ?_⟩
        rw [image_map_pointEdge_ball, if_neg (by norm_num)]
        refine image_mono fun z hz => ?_
        have h3 := hxv c' hc
        rcases le_total m (x c') with h4 | h4
        · rw [uIcc_of_le h4] at hz
          exact ⟨by linarith [hz.1], by linarith [hz.2, h3.2]⟩
        · rw [uIcc_of_ge h4] at hz
          exact ⟨by linarith [hz.1, h3.1], by linarith [hz.2]⟩)
  rw [h1, IsEulerTorsion.iff_of_isSubdivisionImage h2 t]
  exact isEulerTorsion_pointCW_iff v m hv0 hv1 (by linarith) hmv m hPx hPχ φ ω t

end UnitAddCircle
