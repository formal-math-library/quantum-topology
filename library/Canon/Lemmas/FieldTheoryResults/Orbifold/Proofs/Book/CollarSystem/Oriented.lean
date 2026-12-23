/-
The straight collar system is oriented.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Straight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegularOriented

/-!
# The orientation of the straight collar system

The free faces of a system lie in the boundary, so on a manifold with connected interior its chain
is a fundamental cycle as soon as one tetrahedron carries the orientation with its sign at one
point.  Under a triangle at the top of the straight collar system the tetrahedron is straight: its
height is one less a multiple of the weight of the vertex off the face and its place is affine in
the triangle.  The determinant of these coordinates has the sign of the parity of the face, and
the smooth germ of the triangle adds the sign of the triangle.

## Main definitions

* `FieldTheoryResults.Orbifold.weighted`: the affine map of space with given values at the four vertices.
* `FieldTheoryResults.Orbifold.SurfacePattern.IsStraightTop`: straight tetrahedra under the top.

## Main results

* `FieldTheoryResults.Orbifold.isOriented_of_preservesAt`: orientation from one point of a system.
* `FieldTheoryResults.Orbifold.SurfacePattern.isOriented_straightCollar`: the straight system is oriented.
-/

open Set Function Filter Module DefectTQFT AlgebraicTopology
open RibbonGraphB (spaceCoord spaceOrientation finrank_space)
open Manifold.WhitneyPlane (planeOrientation)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

section Boundary

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- **A system is oriented by one tetrahedron** when the inside of the manifold is connected. -/
theorem isOriented_of_preservesAt {T : TetraSystem M ((𝓡∂ 3).boundary M)}
    {o : Manifold.Orientation (𝓡∂ 3) M} (hconn : IsPreconnected ((𝓡∂ 3).interior M))
    {t : Fin T.card} {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    (h : (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        o (T.chart t) p) :
    T.IsOriented o := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hzero := T.boundary_chain_mem (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))
  refine Manifold.isFundamentalCycle_iff.2 ⟨hn, hzero, fun x hx => ?_⟩
  refine Manifold.IsLocalCycleAt.of_isPreconnected hn
    (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) hconn (fun y hy => hy) ?_
    ((hd.isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) hx
    (T.isLocalCycleAt_chain hp hd h)
  rwa [ModelWithCorners.compl_interior]

end Boundary

/-- The point with the weights of a point of space on the given points. -/
def weighted {E : Type*} [AddCommGroup E] [Module ℝ E] (z : Fin 4 → E) (p : ℝ × ℝ × ℝ) : E :=
  ∑ a, DualModel.bary p a • z a

/-- The slope of the affine map with given values at the vertices. -/
def weightedSlope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin 4 → E) :
    (ℝ × ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight ((2⁻¹ : ℝ) • (z 1 - z 3)) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      ((2⁻¹ : ℝ) • (z 2 - z 0)) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      ((4⁻¹ : ℝ) • (z 0 - z 1 + z 2 - z 3))

/-- The slope is the derivative. -/
theorem hasFDerivAt_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Fin 4 → E) (p : ℝ × ℝ × ℝ) : HasFDerivAt (weighted z) (weightedSlope z) p := by
  have h : weighted z = fun q => weightedSlope z q + weighted z 0 := funext fun q => by
    simp [weighted, weightedSlope, Fin.sum_univ_four, DualModel.bary]
    module
  rw [h]
  exact (weightedSlope z).hasFDerivAt.add_const _

/-- The determinant of the height and place under a face: the parity of the face. -/
theorem det_weightedSlope {h : Fin 4 → ℝ} {v : Fin 4 → ℝ × ℝ} {l : Fin 4} {c : ℝ}
    (hl : h l = 1 - c) (hm : ∀ m, h (l.succAbove m) = 1)
    (hv : ∀ m, v (l.succAbove m) =
      ![(2 / 3, -(1 / 3)), (-(1 / 3), 2 / 3), (-(1 / 3), -(1 / 3))] m) :
    (Basis.ofEquivFun spaceCoord).det (fun k =>
      ((weightedSlope h) ((Basis.ofEquivFun spaceCoord) k),
        (weightedSlope v) ((Basis.ofEquivFun spaceCoord) k))) =
      (if DualModel.isUpper l then 1 else -1) * c / 8 := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have v0 := hv 0
  have v1 := hv 1
  have v2 := hv 2
  rw [Basis.det_apply, Matrix.det_fin_three]
  fin_cases l <;>
    simp [Fin.succAbove, Fin.lt_def] at h0 h1 h2 v0 v1 v2 hl <;>
    simp [Basis.toMatrix_apply, Basis.ofEquivFun_repr_apply, Basis.coe_ofEquivFun, spaceCoord,
      weightedSlope, DualModel.isUpper, h0, h1, h2, v0, v1, v2, hl] <;>
    ring

/-- The product of the oriented line and plane is oriented space. -/
theorem line_prod_plane_toFun (z : ℝ × ℝ × ℝ) :
    (Manifold.lineOrientation.prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation)).toFun z = spaceOrientation := by
  have hb : ((Basis.singleton (Fin 1) ℝ).prod (Basis.finTwoProd ℝ)).reindex finSumFinEquiv =
      Basis.ofEquivFun spaceCoord := by
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Basis.reindex_apply,
      (by decide : ∀ i : Fin (1 + 2), finSumFinEquiv.symm i =
        (![.inl 0, .inr 0, .inr 1] : Fin 3 → Fin 1 ⊕ Fin 2) i) i]
    fin_cases i <;> simp [spaceCoord, Basis.prod_apply, Prod.ext_iff]
  have h := Orientation.prod_reindex_orientation (finrank_self ℝ)
    (by simp : finrank ℝ (ℝ × ℝ) = 2) (Basis.singleton (Fin 1) ℝ) (Basis.finTwoProd ℝ)
    finrank_space.symm
  rw [hb] at h
  exact h

/-- The coordinates under a face carry space, negated for a lower face, to line times plane. -/
theorem preservesAt_weighted {h : Fin 4 → ℝ} {v : Fin 4 → ℝ × ℝ} {l : Fin 4} {c : ℝ} (hc : 0 < c)
    (hl : h l = 1 - c) (hm : ∀ m, h (l.succAbove m) = 1)
    (hv : ∀ m, v (l.succAbove m) =
      ![(2 / 3, -(1 / 3)), (-(1 / 3), 2 / 3), (-(1 / 3), -(1 / 3))] m) (p : ℝ × ℝ × ℝ) :
    (if DualModel.isUpper l then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.lineOrientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation))
      (fun q => (weighted h q, weighted v q)) p := by
  have hd := ((hasFDerivAt_weighted h p).hasMFDerivAt.prodMk
    (hasFDerivAt_weighted v p).hasMFDerivAt).mfderiv
  have hdet := det_weightedSlope hl hm hv
  cases hu : DualModel.isUpper l <;> simp only [hu, Bool.false_eq_true, if_false, if_true] at hdet ⊢
  · refine Manifold.Orientation.PreservesAt.of_neg_right ?_
    refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space
      finrank_space (Basis.ofEquivFun spaceCoord) (Basis.ofEquivFun spaceCoord) rfl
      (line_prod_plane_toFun _) ?_
    rw [hd]
    exact lt_of_eq_of_lt hdet (by linarith)
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space
      finrank_space (Basis.ofEquivFun spaceCoord) (Basis.ofEquivFun spaceCoord) rfl
      (line_prod_plane_toFun _) ?_
    rw [hd]
    exact lt_of_lt_of_eq (by linarith) hdet.symm

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S)

/-- The tetrahedra under the top are straight. -/
def IsStraightTop {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
    (face : Fin P.card → Fin T.card × Fin 4) : Prop :=
  ∀ i, ∃ (c : ℝ) (V : Fin 4 → stdSimplex ℝ (Fin 3)), 0 < c ∧ c ≤ 1 ∧
    (∀ m, V ((face i).2.succAbove m) = stdSimplex.vertex m) ∧
      ∀ y, T.cell (face i).1 y = cylinderLevel S
        (projIcc 0 1 zero_le_one (1 - c * y (face i).2), P.tri i (spanMap V y))

/-- The cylinder of the flags is straight under its top. -/
theorem isStraightTop_flagCylinder : P.IsStraightTop (T := P.flagCylinder) P.flagTopFace := by
  intro i
  refine ⟨1, labelPoint ∘ pieceLabel 0, one_pos, le_rfl, fun m => Subtype.ext (funext fun r => ?_),
    fun y => ?_⟩
  · show labelCoord (pieceLabel 0 ((3 : Fin 4).succAbove m)) r = stdSimplex.vertex m r
    rw [stdSimplex.vertex_coe]
    fin_cases m <;> fin_cases r <;>
      simp [Fin.succAbove, pieceLabel, labelCoord, Fin.lt_def]
  · show P.flagCell (finProdFinEquiv (i, 0)) y = _
    simp only [flagCell, Equiv.symm_apply_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      prismPoint]
    refine congrArg (cylinderLevel S) (Prod.ext ?_ (congrArg (P.tri i)
      (Subtype.ext (funext fun r => ?_))))
    · refine (Subtype.ext ?_ : (_ : Icc (0 : ℝ) 1) = _)
      show prismHeight (stdSimplex.map (pieceLabel 0) y) =
        (projIcc 0 1 zero_le_one (1 - 1 * y (P.flagTopFace i).2) : ℝ)
      rw [projIcc_of_mem _ (⟨by linarith [stdSimplex.le_one y (P.flagTopFace i).2],
        by linarith [stdSimplex.zero_le y (P.flagTopFace i).2]⟩ : _ ∈ Icc (0 : ℝ) 1),
        prismHeight_map]
      have e := stdSimplex.sum_eq_one y
      rw [Fin.sum_univ_four] at e ⊢
      simp [flagTopFace, pieceLabel]
      linarith
    · show prismBase (stdSimplex.map (pieceLabel 0) y) r = spanMap (labelPoint ∘ pieceLabel 0) y r
      rw [prismBase, spanMap_map, spanMap_apply]
      rfl

/-- A layer keeps the top straight. -/
theorem IsStraightTop.vertexLayer {x : S.carrier} {after : Bool}
    {T : TetraSystem (BordismB.cylinder S).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
    {face : Fin P.card → Fin T.card × Fin 4} (h : P.IsStraightTop face) (hT : P.IsTop T face) :
    P.IsStraightTop (T := P.vertexLayer x after hT) (P.layerTopFace x after face) := by
  intro i
  by_cases hi : ∃ k : P.CornersAt x, k.1.1 = i
  · obtain ⟨k, rfl⟩ := hi
    refine ⟨1 / 2, fun l => stdSimplex.vertex (k.1.2.predAbove l), by norm_num, by norm_num,
      fun m => ?_, fun y => ?_⟩
    · rw [P.layerTopFace_corner]
      exact congrArg stdSimplex.vertex ((position_spec after k.1.2).2.2.2.1 m)
    · rw [P.layerTopFace_corner]
      show P.layerCell x after (P.layerIndex x (.inr k)) y = _
      simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inr, layerPoint,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      refine congrArg (cylinderLevel S) (Prod.ext ?_ (congrArg (P.tri k.1.1)
        (Subtype.ext (funext fun r => ?_))))
      · rw [projIcc_of_mem _ (⟨by linarith [stdSimplex.le_one y (freshPosition after k.1.2)],
          by linarith [stdSimplex.zero_le y (freshPosition after k.1.2)]⟩ : _ ∈ Icc (0 : ℝ) 1)]
        exact Subtype.ext (by show _ = 1 - 1 / 2 * _; ring)
      · show stdSimplex.map k.1.2.predAbove y r =
          spanMap (fun l => stdSimplex.vertex (k.1.2.predAbove l)) y r
        rw [map_coord, spanMap_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [stdSimplex.vertex_coe, Pi.single_apply]
        simp [eq_comm]
  · obtain ⟨c, V, hc, hc1, hV, hcell⟩ := h i
    refine ⟨c, V, hc, hc1, fun m => ?_, fun y => ?_⟩ <;>
      rw [P.layerTopFace_other fun k e => hi ⟨k, e⟩]
    · exact hV m
    show P.layerCell x after (P.layerIndex x (.inl (face i).1)) y = _
    simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply, hcell]
    refine (BordismB.cylinderDiffeomorph S).injective ?_
    obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink x (cylinderLevel S
      (projIcc 0 1 zero_le_one (1 - c * y (face i).2), P.tri i (spanMap V y)))
    rw [cylinderDiffeomorph_level] at g₁ g₂
    show BordismB.cylinderDiffeomorph S _ = BordismB.cylinderDiffeomorph S _
    rw [cylinderDiffeomorph_level]
    refine Prod.ext (Subtype.ext (g₁.trans ?_)) g₂
    show _ * P.roof x (P.tri i (spanMap V y)) = _
    have hw : P.cornerWeight x (P.tri i (spanMap V y)) = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := P.exists_corner_of_pos hne
      exact hi ⟨⟨(i, k), hk⟩, rfl⟩
    simp [roof, hw]

/-- **A straight top is smooth with its sign** at one point inside a tetrahedron. -/
theorem IsStraightTop.exists_preservesAt {T : TetraSystem (BordismB.cylinder S).carrier
      ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
    {face : Fin P.card → Fin T.card × Fin 4} (h : P.IsStraightTop face) (hT : P.IsTop T face)
    (hs : P.IsSmooth) (i : Fin P.card) :
    ∃ p ∈ DualModel.openTetrahedron,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart (face i).1) p ∧
      (if T.positive (face i).1 then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          (BordismB.cylinder S).orientation (T.chart (face i).1) p := by
  obtain ⟨c, V, hc, hc1, hV, hcell⟩ := h i
  have hout : (T.positive (face i).1 == DualModel.isUpper (face i).2) = P.positive i :=
    hT.outgoing_eq i
  generalize hl : (face i).2 = l at hV hcell hout
  generalize (face i).1 = t at hcell hout ⊢
  set ht : Fin 4 → ℝ := fun a => if a = l then 1 - c else 1
  set v : Fin 4 → ℝ × ℝ := fun a => (V a 0 - 1 / 3, V a 1 - 1 / 3)
  set w : ℝ × ℝ × ℝ := (-((V l 0 - 1 / 3) / 96), -((V l 1 - 1 / 3) / 96), 1 / 24)
  set p := TetraSystem.faceDiffeo l w
  have hwball : w ∈ Metric.ball (0 : ℝ × ℝ × ℝ) (1 / 12) := by
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt, w]
    have h0 := stdSimplex.zero_le (V l) 0
    have h0' := stdSimplex.le_one (V l) 0
    have h1 := stdSimplex.zero_le (V l) 1
    have h1' := stdSimplex.le_one (V l) 1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hp : p ∈ DualModel.openTetrahedron :=
    TetraSystem.faceDiffeo_mem_openTetrahedron l hwball (by norm_num [w])
  have hv : ∀ m, v (l.succAbove m) =
      ![(2 / 3, -(1 / 3)), (-(1 / 3), 2 / 3), (-(1 / 3), -(1 / 3))] m := fun m => by
    simp only [v, hV, stdSimplex.vertex_coe]
    fin_cases m <;> simp <;> norm_num
  have hm : ∀ m, ht (l.succAbove m) = 1 := fun m => if_neg (Fin.succAbove_ne l m)
  have hheight : ∀ q, weighted ht q = 1 - c * DualModel.bary q l := fun q => by
    have e : weighted ht q = ∑ a, (DualModel.bary q a - if a = l then c * DualModel.bary q a
        else 0) := Finset.sum_congr rfl fun a _ => by
      simp only [ht, smul_eq_mul]
      split_ifs <;> ring
    rw [e, Finset.sum_sub_distrib, DualModel.sum_bary, Finset.sum_ite_eq']
    simp
  have hp0 : weighted v p = 0 := by
    simp only [weighted, Fin.sum_univ_succAbove _ l, Fin.sum_univ_three, hv]
    simp only [p, TetraSystem.bary_faceDiffeo_self, TetraSystem.bary_faceDiffeo_succAbove]
    simp [TetraSystem.faceWeights, w, v, Prod.ext_iff]
    constructor <;> ring
  have hh : weighted ht p ∈ Ioo (0 : ℝ) 1 := by
    rw [hheight, show DualModel.bary p l = 1 / 96 by
      simp only [p, TetraSystem.bary_faceDiffeo_self, w]; norm_num]
    constructor <;> nlinarith
  -- the chart near the point
  set G : ℝ × ℝ × ℝ → ℝ × (ℝ × ℝ) := fun q => (weighted ht q, weighted v q)
  set g : ℝ × (ℝ × ℝ) → Icc (0 : ℝ) 1 × S.carrier :=
    Prod.map (projIcc 0 1 zero_le_one) (P.centreGerm i)
  have heq : T.chart t =ᶠ[𝓝 p] fun q => (BordismB.cylinderDiffeomorph S).symm (g (G q)) := by
    filter_upwards [DualModel.isOpen_openTetrahedron.mem_nhds hp] with q hq
    rw [T.chart_of_mem ⟨fun a => (hq a).le, DualModel.sum_bary q⟩, hcell]
    show cylinderLevel S _ = cylinderLevel S _
    refine congrArg (cylinderLevel S) (Prod.ext ?_ ?_)
    · exact congrArg (projIcc 0 1 zero_le_one) (hheight q).symm
    · show P.tri i _ = P.centreGerm i (weighted v q)
      set y : stdSimplex ℝ (Fin 3) := spanMap V ⟨_, fun a => (hq a).le, DualModel.sum_bary q⟩
      have hr : ∀ r, ∑ a, DualModel.bary q a * (V a r - 1 / 3) = y r - 1 / 3 := fun r => by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, DualModel.sum_bary, one_mul]
        rfl
      have hz : weighted v q = (y 0 - 1 / 3, y 1 - 1 / 3) := by
        refine Prod.ext ?_ ?_ <;>
          simp only [weighted, v, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;>
          exact hr _
      have hvec : (![1 / 3 + (weighted v q).1, 1 / 3 + (weighted v q).2,
          1 / 3 - (weighted v q).1 - (weighted v q).2] : Fin 3 → ℝ) = (y : Fin 3 → ℝ) := by
        have e := stdSimplex.sum_eq_one y
        rw [Fin.sum_univ_three] at e
        funext r
        rw [hz]
        fin_cases r <;> simp
        linarith
      rw [centreGerm, dif_pos (hvec ▸ y.2)]
      exact congrArg (P.tri i) (Subtype.ext hvec.symm)
  have hG : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) G q := fun q =>
    ((hasFDerivAt_weighted ht q).hasMFDerivAt.prodMk
      (hasFDerivAt_weighted v q).hasMFDerivAt).mdifferentiableAt
  have hgerm : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (P.centreGerm i) (G p).2 := by
    show IsLocalDiffeomorphAt _ _ _ _ (weighted v p)
    rw [hp0]
    exact hs.isLocalDiffeomorphAt i
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (G p).1 :=
    ((contMDiffOn_projIcc (G p).1 (Ioo_subset_Icc_self hh)).contMDiffAt
      (Icc_mem_nhds hh.1 hh.2)).mdifferentiableAt one_ne_zero
  have hfirst : (if T.positive t then
        Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.lineOrientation.prod (if P.positive i then
          Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation
        else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation)) G p := by
    have hu := preservesAt_weighted hc (if_pos rfl : ht l = 1 - c) hm hv p
    rw [← hout]
    cases T.positive t <;> cases hb : DualModel.isUpper l <;> simp [hb] at hu ⊢
    · exact hu
    · rw [Manifold.Orientation.prod_neg]
      exact hu.neg_neg
    · rw [Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.PreservesAt.of_neg_left hu
    · exact hu
  have hsecond := Manifold.Orientation.PreservesAt.prodMap (p := G p)
    (Manifold.Orientation.preservesAt_projIcc hh.1 hh.2)
    (show _ from (show (G p).2 = 0 from hp0) ▸ hs.preservesAt i) hproj
    (hgerm.mdifferentiableAt (by simp))
  have hgd := hproj.prodMap (hgerm.mdifferentiableAt (by simp))
  have hpres : (if T.positive t then
        Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.cylinder S).orientation (T.chart t) p :=
    ((Manifold.Orientation.PreservesAt.comp (f := g ∘ G)
      (BordismB.preserves_cylinderDiffeomorph_symm S _) (hsecond.comp hfirst hgd (hG p))
      ((BordismB.cylinderDiffeomorph S).symm.contMDiff.mdifferentiableAt (by simp))
      (hgd.comp p (hG p))).congr_of_eventuallyEq heq.symm)
  refine ⟨p, hp, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_, hpres⟩
  · -- smoothness near the point
    obtain ⟨Φ, hΦ, hΦeq⟩ := hgerm
    have hsm : ∀ᶠ q in 𝓝 p, G q ∈ Ioo (0 : ℝ) 1 ×ˢ Φ.source :=
      (hG p).continuousAt.preimage_mem_nhds ((isOpen_Ioo.prod Φ.open_source).mem_nhds ⟨hh, hΦ⟩)
    filter_upwards [hsm, heq.eventuallyEq_nhds] with q hq hq'
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hq'
    refine (BordismB.cylinderDiffeomorph S).symm.contMDiff.contMDiffAt.comp q ?_
    have hG' : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Fin 4 → E),
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ (weighted z) q := fun z => by
      refine ContMDiff.contMDiffAt (ContDiff.contMDiff ?_)
      unfold weighted
      exact ContDiff.sum fun a _ => (DualModel.contDiff_bary_apply a).smul contDiff_const
    refine ContMDiffAt.prodMk ?_ ?_
    · exact ((contMDiffOn_projIcc _ (Ioo_subset_Icc_self hq.1)).contMDiffAt
        (Icc_mem_nhds hq.1.1 hq.1.2)).comp q (hG' ht)
    · exact (((Φ.contMDiffOn_toFun.congr hΦeq).contMDiffAt
        (Φ.open_source.mem_nhds hq.2)).comp q (hG' v))
  · obtain ⟨A, hA, -⟩ := hpres
    exact funext hA ▸ A.bijective

/-- The inside of a cylinder over a connected surface is connected. -/
theorem isPreconnected_interior_cylinder [ConnectedSpace S.carrier] :
    IsPreconnected ((𝓡∂ (2 + 1)).interior (BordismB.cylinder S).carrier) := by
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have h : (𝓡∂ (2 + 1)).interior (BordismB.cylinder S).carrier =
      range (cylinderLevel S ∘ Prod.map (Set.inclusion Ioo_subset_Icc_self) id) := by
    rw [← ModelWithCorners.compl_boundary]
    ext z
    obtain ⟨⟨s, x⟩, rfl⟩ := bijective_cylinderLevel.surjective z
    simp only [mem_compl_iff, cylinderLevel_mem_boundary_iff, mem_range, comp_apply,
      bijective_cylinderLevel.injective.eq_iff, not_or]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨(⟨s, lt_of_le_of_ne s.2.1 (Ne.symm h0), lt_of_le_of_ne s.2.2 h1⟩, x), rfl⟩
    · rintro ⟨⟨u, y⟩, e⟩
      obtain rfl : Set.inclusion Ioo_subset_Icc_self u = s := congrArg Prod.fst e
      exact ⟨u.2.1.ne', u.2.2.ne⟩
  rw [h]
  exact isPreconnected_range ((cylinderLevel S).continuous.comp
    ((continuous_inclusion Ioo_subset_Icc_self).prodMap continuous_id))

/-- **The straight collar system is oriented.** -/
theorem isOriented_straightCollar [ConnectedSpace S.carrier] (above below : S.carrier)
    (hs : P.IsSmooth) (i0 : Fin P.card) :
    (P.straightCollar above below).IsOriented (BordismB.cylinder S).orientation := by
  obtain ⟨p, hp, hd, h⟩ := ((P.isStraightTop_flagCylinder.vertexLayer P (x := below) (after := true)
    P.isTop_flagCylinder).vertexLayer P (x := above) (after := false)
      (P.isTop_innerLayer below)).exists_preservesAt P (P.isTop_straightCollar above below) hs i0
  exact isOriented_of_preservesAt isPreconnected_interior_cylinder hp hd h

end SurfacePattern

end FieldTheoryResults.Orbifold
