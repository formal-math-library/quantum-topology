/-
A bordism near a ribbon graph pictured in the cube.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Double
import Canon.Bridge.Proofs.CGP.State.Thickening.Positioning
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.StraightEnds

/-!
# A bordism near a ribbon graph pictured in the cube

In a bordism of surfaces with collars that a ribbon graph crosses in vertical lines, a
neighbourhood of the graph embeds in space, orientation preserving, with the coupons upright,
the inner points of the graph in the open cube and, near the end points, the collars going to
products with the two faces.

## Main definitions

* `CGP.Bridge.FacePicture`: such an embedding.

## Main results

* `CGP.Bridge.exists_facePicture`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open Canon Canon.GraphSplitting
open RibbonGraphB (openCube openSquare)

namespace CGP.Bridge

/-- The plane with coordinates as a Euclidean plane, the first coordinate reversed if `b` asks. -/
def planeCoords (b : Bool) : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[(if b then -1 else 1) * q.1, q.2]
      invFun := fun v => ((if b then -1 else 1) * v 0, v 1)
      map_add' := fun q q' => by
        ext l
        fin_cases l <;> simp [mul_add]
      map_smul' := fun a q => by
        ext l
        fin_cases l <;> simp [mul_left_comm]
      left_inv := fun q => by cases b <;> simp
      right_inv := fun v => by
        ext l
        fin_cases l <;> cases b <;> simp }

theorem planeCoords_apply (b : Bool) (q : ℝ × ℝ) :
    planeCoords b q = !₂[(if b then -1 else 1) * q.1, q.2] := rfl

/-- Space as the plane times the line, with the height multiplied by a sign. -/
def spaceCoords (b top : Bool) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (planeCoords b (w 0, w 1), (if top then -1 else 1) * w 2)
      invFun := fun v => !₂[((planeCoords b).symm v.1).1, ((planeCoords b).symm v.1).2,
        (if top then -1 else 1) * v.2]
      map_add' := fun w w' => by
        refine Prod.ext ?_ (by simp [mul_add])
        exact map_add (planeCoords b) (w 0, w 1) (w' 0, w' 1)
      map_smul' := fun a w => by
        refine Prod.ext ?_ (by simp [mul_left_comm])
        exact map_smul (planeCoords b) a (w 0, w 1)
      left_inv := fun w => by
        ext l
        fin_cases l <;> cases top <;> simp
      right_inv := fun v => by cases top <;> simp }

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {X Y : Canon.ClosedOrientedManifold 2}

/-- An embedding of a neighbourhood of a ribbon graph in a bordism into space: orientation
preserving, with upright coupons and the inner points of the graph in the open cube, and near
the points where the graph ends a product of a chart of the surface with the height. -/
structure FacePicture (B : Canon.Bordism X Y)
    (G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier) (P : EndPoints κ X)
    (Q : EndPoints κ Y) where
  /-- The embedding, which matters on `dom` only. -/
  map : B.carrier → EuclideanSpace ℝ (Fin 3)
  /-- The open set on which it is an embedding. -/
  dom : Set B.carrier
  isOpen_dom : IsOpen dom
  image_subset : G.image ⊆ dom
  contMDiffOn : ContMDiffOn (collarModel 2) (𝓡 3) ∞ map dom
  injOn : InjOn map dom
  bijective : ∀ x ∈ dom, Bijective (mfderiv (collarModel 2) (𝓡 3) map x)
  preserves : ∀ x ∈ dom, (collarModel 2).IsInteriorPoint x →
    PreservesOrientationAt B.orientation (standardOrientation 3) map x
  upward : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 0 < fderiv ℝ (map ∘ G.coupon c) q (0, 1) 2
  mem_openCube : ∀ x ∈ G.image, (collarModel 2).IsInteriorPoint x →
    Knot.coords3 (map x) ∈ openCube
  /-- The positions of the incoming points on the bottom face. -/
  bottom : Fin P.num → ℝ × ℝ
  /-- The positions of the outgoing points on the top face. -/
  top : Fin Q.num → ℝ × ℝ
  bottom_injective : Injective bottom
  top_injective : Injective top
  bottom_mem : ∀ j, bottom j ∈ openSquare
  top_mem : ∀ j, top j ∈ openSquare
  /-- The factor from collar heights to heights in the cube. -/
  scale : ℝ
  scale_pos : 0 < scale
  bottom_product : ∀ j, ∃ (g : ℝ × ℝ → X.carrier) (U : Set (ℝ × ℝ)) (d : ℝ),
    IsOpen U ∧ bottom j ∈ U ∧ 0 < d ∧ scale * d < 1 ∧ g (bottom j) = P.point j ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (bottom j) ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (bottom j)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U ∧ InjOn g U ∧
      ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) d,
        B.inCollar (g q, Canon.Manifold.halfLineMk u) ∈ dom ∧
          Knot.coords3 (map (B.inCollar (g q, Canon.Manifold.halfLineMk u))) =
            (q.1, q.2, scale * u)
  top_product : ∀ j, ∃ (g : ℝ × ℝ → Y.carrier) (U : Set (ℝ × ℝ)) (d : ℝ),
    IsOpen U ∧ top j ∈ U ∧ 0 < d ∧ scale * d < 1 ∧ g (top j) = Q.point j ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (top j) ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (top j)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g U ∧ InjOn g U ∧
      ∀ q ∈ U, ∀ u ∈ Ico (0 : ℝ) d,
        B.outCollar (g q, Canon.Manifold.halfLineMk u) ∈ dom ∧
          Knot.coords3 (map (B.outCollar (g q, Canon.Manifold.halfLineMk u))) =
            (q.1, q.2, 1 - scale * u)

/-- A smooth map of a vector space into another is on a compact set of an open set the
restriction of a smooth map of the whole space. -/
theorem exists_contDiff_eqOn_compact {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : V → F} {O K : Set V}
    (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ f : V → F, ContDiff ℝ ∞ f ∧ EqOn f g K := by
  obtain ⟨W, hW, hKW, hWO⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨χ, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, V)
    (isClosed_compl_iff.2 hW) hK.isClosed (disjoint_compl_left_iff_subset.2 hKW)
  refine ⟨fun q => χ q • g q, contDiff_iff_contDiffAt.2 fun q => ?_,
    fun q hq => by simp [show χ q = 1 from hχ.2.1 hq]⟩
  by_cases hq : q ∈ O
  · exact χ.contMDiff.contDiff.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds hq))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hq (hWO.1 h)] with p hp
    simp [show χ p = 0 from hχ.1 fun h => hp (subset_closure h)]

/-- A straight collar meets the graph over the points only. -/
theorem exists_point_of_mem_image {B : Canon.Bordism X Y}
    {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier} {Q : EndPoints κ Y}
    {c : Y.Collar → B.carrier} (hc : B.HasStraightEnds G Q c) {y : Y.carrier}
    {z : EuclideanHalfSpace 1} (h : c (y, z) ∈ G.image) : ∃ j, y = Q.point j := by
  rcases h with h | h
  · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 h
    obtain ⟨j, z', w, hj, -⟩ := hc.strand e t ht ⟨_, he.symm⟩
    exact ⟨j, congrArg Prod.fst (hc.isOpenEmbedding.injective (he.symm.trans hj))⟩
  · obtain ⟨k, p, hp, hk⟩ := mem_iUnion.1 h
    exact absurd ⟨_, hk.symm⟩ (hc.coupon_notMem k p hp)

/-- The chart of a surface at a point, from coordinates of the plane. -/
def pointChart {Z : Canon.ClosedOrientedManifold 2} (b : Bool) (x : Z.carrier) (q : ℝ × ℝ) :
    Z.carrier :=
  (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm
    (chartAt (EuclideanSpace ℝ (Fin 2)) x x + planeCoords b q)

theorem pointChart_zero {Z : Canon.ClosedOrientedManifold 2} (b : Bool) (x : Z.carrier) :
    pointChart b x 0 = x := by
  simp [pointChart]

/-- The chart at a point is a local diffeomorphism where it lands in the chart. -/
theorem isLocalDiffeomorphAt_pointChart {Z : Canon.ClosedOrientedManifold 2} (b : Bool)
    (x : Z.carrier) {q : ℝ × ℝ}
    (hq : chartAt (EuclideanSpace ℝ (Fin 2)) x x + planeCoords b q ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) x).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (pointChart b x) q := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z.carrier :=
    IsManifold.chart_mem_maximalAtlas x
  exact ⟨{ toFun := pointChart b x
           invFun := fun y => (planeCoords b).symm (φ y - φ x)
           source := {q | φ x + planeCoords b q ∈ φ.target}
           target := φ.source
           map_source' := fun q hq => φ.map_target hq
           map_target' := fun y hy => by
             show φ x + planeCoords b ((planeCoords b).symm (φ y - φ x)) ∈ φ.target
             rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
             exact φ.map_source hy
           left_inv' := fun q hq => by
             show (planeCoords b).symm (φ (φ.symm (φ x + planeCoords b q)) - φ x) = q
             rw [φ.right_inv hq, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
           right_inv' := fun y hy => by
             show φ.symm (φ x + planeCoords b ((planeCoords b).symm (φ y - φ x))) = y
             rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, φ.left_inv hy]
           open_source := φ.open_target.preimage
             (continuous_const.add (planeCoords b).continuous)
           open_target := φ.open_source
           contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
             (contDiff_const.add (planeCoords b).contDiff).contMDiff.contMDiffOn fun _ h => h
           contMDiffOn_invFun := ((planeCoords b).symm.contDiff.comp
             (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
               (contMDiffOn_of_mem_maximalAtlas hφ) }, hq, fun _ _ => rfl⟩

/-- An end germ: space read on a band through a boundary point, in one of the two orientations,
gives a positive local diffeomorphism of space. -/
theorem exists_positive_germ {Z : Canon.ClosedOrientedManifold 2}
    {D : Canon.ClosedOrientedManifold 3} {N : Set D.carrier}
    {D₀ : D.carrier → EuclideanSpace ℝ (Fin 3)} (hN : IsOpen N)
    (hD : ContMDiffOn (𝓡 3) (𝓡 3) ∞ D₀ N)
    (hD' : ∀ x ∈ N, Bijective (mfderiv (𝓡 3) (𝓡 3) D₀ x))
    {σ : Z.carrier × ℝ → D.carrier}
    (hσ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ σ) (x : Z.carrier)
    (hx : σ (x, 0) ∈ N) (top : Bool) :
    ∃ b : Bool,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun w : EuclideanSpace ℝ (Fin 3) =>
        D₀ (σ (pointChart b x (w 0, w 1), (if top then -1 else 1) * w 2))) 0 ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
        (fun w : EuclideanSpace ℝ (Fin 3) =>
          D₀ (σ (pointChart b x (w 0, w 1), (if top then -1 else 1) * w 2))) 0 := by
  let e : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun b w =>
    D₀ (σ (pointChart b x (w 0, w 1), (if top then -1 else 1) * w 2))
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z.carrier :=
    IsManifold.chart_mem_maximalAtlas x
  have hed : ∀ b, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e b) 0 := fun b => by
    have hA : IsLocalDiffeomorphAt (𝓡 3) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)) ∞
        (spaceCoords b top) 0 := (spaceCoords b top).toDiffeomorph.isLocalDiffeomorph 0
    have hp : IsLocalDiffeomorphAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (fun v : EuclideanSpace ℝ (Fin 2) × ℝ => (φ.symm (φ x + v.1), v.2))
        (spaceCoords b top 0) :=
      ⟨{ toFun := fun v => (φ.symm (φ x + v.1), v.2)
         invFun := fun y => (φ y.1 - φ x, y.2)
         source := {v | φ x + v.1 ∈ φ.target}
         target := φ.source ×ˢ univ
         map_source' := fun v hv => ⟨φ.map_target hv, trivial⟩
         map_target' := fun y hy => by
           show φ x + (φ y.1 - φ x) ∈ φ.target
           rw [add_sub_cancel]
           exact φ.map_source hy.1
         left_inv' := fun v hv => by
           show (φ (φ.symm (φ x + v.1)) - φ x, v.2) = v
           rw [φ.right_inv hv, add_sub_cancel_left]
         right_inv' := fun y hy => by
           show (φ.symm (φ x + (φ y.1 - φ x)), y.2) = y
           rw [add_sub_cancel, φ.left_inv hy.1]
         open_source := φ.open_target.preimage (continuous_const.add continuous_fst)
         open_target := φ.open_source.prod isOpen_univ
         contMDiffOn_toFun := ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
           (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn fun _ h => h).prodMk
             contDiff_snd.contMDiff.contMDiffOn
         contMDiffOn_invFun := ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
           ((contMDiffOn_of_mem_maximalAtlas hφ).comp contMDiff_fst.contMDiffOn
             fun _ h => h.1)).prodMk_space contMDiff_snd.contMDiffOn },
        by simp [φ, mem_chart_source], fun _ _ => rfl⟩
    have hz : σ (φ.symm (φ x + (spaceCoords b top 0).1), (spaceCoords b top 0).2) ∈ N := by
      simp [φ, mem_chart_source, hx]
    have hD0 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D₀
        (σ (φ.symm (φ x + (spaceCoords b top 0).1), (spaceCoords b top 0).2)) :=
      isLocalDiffeomorphAt_of_bijective_mfderiv hN hD hz (hD' _ hz)
    exact ((hA.comp _ _ hp).comp _ _ (hσ _)).comp _ _ hD0
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := standardOrientation 3)
    (bijective_differential (hed false) (by simp)) with h | h
  · exact ⟨false, hed false, h⟩
  refine ⟨true, hed true, ?_⟩
  set r : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[-w 0, w 1, w 2]
      map_add' := fun w w' => by ext l; fin_cases l <;> simp [add_comm]
      map_smul' := fun a w => by ext l; fin_cases l <;> simp }
  have hrdet : LinearMap.det r.toLinearMap < 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, r]
  have hrb : Bijective (differential (𝓡 3) (𝓡 3) r 0) := by
    rw [Skein.Closure.differential_eq_fderiv, r.fderiv]
    have hinv : ∀ w : EuclideanSpace ℝ (Fin 3), r (r w) = w := fun w => by
      ext l
      fin_cases l <;> simp [r]
    exact Involutive.bijective hinv
  have hr : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) r 0 := by
    rcases preservesOrientationAt_or_neg (o := standardOrientation 3)
      (o' := standardOrientation 3) hrb with h' | h'
    · rw [preservesOrientationAt_iff_det_pos, r.fderiv] at h'
      exact absurd h' (not_lt.2 hrdet.le)
    · exact h'
  have hcomp : e true = e false ∘ r := funext fun w => by
    simp [e, r, pointChart, planeCoords_apply]
  show PreservesOrientationAt _ _ (e true) 0
  rw [hcomp]
  refine PreservesOrientationAt.comp ?_ hr ?_ r.differentiableAt.mdifferentiableAt
  · rw [map_zero]
    exact preservesOrientationAt_neg_neg_iff.1 (by rw [neg_neg]; exact h)
  · rw [map_zero]
    exact (hed false).mdifferentiableAt (by simp)

variable {B : Canon.Bordism X Y} {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier}
  {P : EndPoints κ X} {Q : EndPoints κ Y}

/-- A neighbourhood of a ribbon graph with straight ends in a bordism has a picture in the
cube. -/
theorem exists_facePicture (hI : B.reverse.HasStraightEnds G P B.inCollar)
    (hO : B.HasStraightEnds G Q B.outCollar) : Nonempty (FacePicture B G P Q) := by
  classical
  obtain ⟨D, j, sI, sO, hj, hji, hjb, hjo, hsI, hsO, hjI, hjO, hsIr, hsOr⟩ :=
    B.exists_closed_superspace
  obtain ⟨N, D₀, hN, hTN, hD, hDinj, hDpos⟩ :=
    RibbonSkein.OtherBridge.exists_spaceMap_image D.orientation
      (G.map hj hji fun x => (hjb x).injective)
  rw [EmbeddedRibbonGraph.image_map] at hTN
  have hD' : ∀ x ∈ N, Bijective (mfderiv (𝓡 3) (𝓡 3) D₀ x) := fun x hx => (hDpos x hx).bijective
  set O : Set B.carrier := j ⁻¹' N
  have hOo : IsOpen O := hN.preimage hj.continuous
  have hGO : G.image ⊆ O := fun x hx => hTN (mem_image_of_mem j hx)
  set Θ : B.carrier → EuclideanSpace ℝ (Fin 3) := D₀ ∘ j
  have hΘ : ContMDiffOn (collarModel 2) (𝓡 3) ∞ Θ O := hD.comp hj.contMDiffOn fun _ h => h
  have hΘi : InjOn Θ O := fun x hx y hy h => hji (hDinj hx hy h)
  -- the curves
  have hdom : ∀ e : G.Strand, Icc (0 : ℝ) 1 ⊆ G.domain e := fun e => by
    rcases e with i | i
    exacts [subset_univ _, subset_rfl]
  have hmem : ∀ (e : G.Strand), ∀ t ∈ G.domain e, G.curve e t ∈ G.image := fun e t ht =>
    Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  have hcs : ∀ e : G.Strand, ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (G.curve e) (G.domain e) := by
    intro e
    rcases e with i | i
    · exact (G.isFramedLinkBand.contMDiff_proj i).contMDiffOn
    · exact (Bundle.contMDiff_proj (IB := collarModel 2)
        (TangentSpace (collarModel 2) : B.carrier → Type _)).comp_contMDiffOn (G.smooth_edge i)
  have hex : ∀ e : G.Strand, ∃ γ, ContDiff ℝ ∞ γ ∧ EqOn γ (Θ ∘ G.curve e) (Icc (0 : ℝ) 1) :=
    fun e => Canon.exists_contDiff_eqOn_Icc zero_lt_one (contMDiffOn_iff_contDiffOn.1
      (hΘ.comp ((hcs e).mono (hdom e)) fun t ht => hGO (hmem e t (hdom e ht))))
  choose γ hγ hγe using hex
  have hex' : ∀ c, ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ f ∧ EqOn f (Θ ∘ G.coupon c) (Icc (0 : ℝ × ℝ) 1) := fun c =>
    exists_contDiff_eqOn_compact (hOo.preimage (G.smooth_coupon c).continuous)
      (contMDiffOn_iff_contDiffOn.1 (hΘ.comp (G.smooth_coupon c).contMDiffOn fun _ h => h))
      isCompact_Icc fun q hq => hGO (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
  choose f hf hfe using hex'
  have hcov : covered γ f = Θ '' G.image := by
    apply Subset.antisymm
    · rintro _ (h | h) <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      · exact ⟨_, hmem i t (hdom i ht), (hγe i ht).symm⟩
      · exact ⟨_, Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩), (hfe i ht).symm⟩
    · rintro _ ⟨x, hx | hx, rfl⟩ <;> obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      · obtain ⟨u, hu, hut⟩ : ∃ u ∈ Icc (0 : ℝ) 1, G.curve i t = G.curve i u := by
          rcases i with i | i
          · obtain ⟨u, hu, htu⟩ :=
              Periodic.exists_mem_Ico₀ (G.isFramedLinkBand.periodic i) one_pos t
            exact ⟨u, Ico_subset_Icc_self hu, congrArg (fun q => q.proj) htu⟩
          · exact ⟨t, ht, rfl⟩
        exact Or.inl (mem_iUnion.2 ⟨i, u, hu, (hγe i hu).trans (congrArg Θ hut).symm⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, t, ht, hfe i ht⟩)
  have hu0 : Canon.Manifold.halfLineMk 0 = 0 := Canon.Manifold.halfLineMk_of_nonpos le_rfl
  have hPI : ∀ k, B.inCollar (P.point k, 0) ∈ G.image := fun k => hI.line_mem k 0
  have hQO : ∀ k, B.outCollar (Q.point k, 0) ∈ G.image := fun k => hO.line_mem k 0
  have hxI : ∀ k, sI (P.point k, 0) ∈ N := fun k => by
    rw [← hjI _ _ le_rfl, hu0]
    exact hGO (hPI k)
  have hxO : ∀ k, sO (Q.point k, 0) ∈ N := fun k => by
    rw [← hjO _ _ le_rfl, hu0]
    exact hGO (hQO k)
  choose bI hbI hbI' using fun k => exists_positive_germ hN hD hD' hsI (P.point k) (hxI k) false
  choose bO hbO hbO' using fun k => exists_positive_germ hN hD hD' hsO (Q.point k) (hxO k) true
  let top : Fin P.num ⊕ Fin Q.num → Bool := Sum.elim (fun _ => false) fun _ => true
  let e : Fin P.num ⊕ Fin Q.num → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim
      (fun k w => D₀ (sI (pointChart (bI k) (P.point k) (w 0, w 1),
        (if false then -1 else 1) * w 2)))
      fun k w => D₀ (sO (pointChart (bO k) (Q.point k) (w 0, w 1), (if true then -1 else 1) * w 2))
  have he0I : ∀ k, e (Sum.inl k) 0 = Θ (B.inCollar (P.point k, 0)) := fun k => by
    have : pointChart (bI k) (P.point k) (0, 0) = P.point k := pointChart_zero _ _
    simp [e, Θ, this, ← hjI _ _ le_rfl, hu0]
  have he0O : ∀ k, e (Sum.inr k) 0 = Θ (B.outCollar (Q.point k, 0)) := fun k => by
    have : pointChart (bO k) (Q.point k) (0, 0) = Q.point k := pointChart_zero _ _
    simp [e, Θ, this, ← hjO _ _ le_rfl, hu0]
  -- near its end point the graph is on the line
  have hline : ∀ {Z : Canon.ClosedOrientedManifold 2} {n : ℕ} (pt : Fin n → Z.carrier),
      Injective pt → ∀ (b : Bool) (k : Fin n), ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
        pointChart b (pt k) q ∈ range pt → q = 0 := by
    intro Z n pt hpt b k
    have hcont : ContinuousAt (pointChart b (pt k)) 0 :=
      (isLocalDiffeomorphAt_pointChart b (pt k)
        (by simp [mem_chart_source])).contMDiffAt.continuousAt
    have h1 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), pointChart b (pt k) q ∉ pt '' {k}ᶜ :=
      hcont.eventually_mem (((toFinite _).image pt).isClosed.isOpen_compl.mem_nhds (by
        rw [pointChart_zero]
        rintro ⟨i, hi, h⟩
        exact hi (hpt h)))
    have h2 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), chartAt (EuclideanSpace ℝ (Fin 2)) (pt k) (pt k) +
        planeCoords b q ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) (pt k)).target :=
      (continuous_const.add (planeCoords b).continuous).continuousAt.eventually_mem
        ((chartAt (EuclideanSpace ℝ (Fin 2)) (pt k)).open_target.mem_nhds
          (by simp [mem_chart_source]))
    filter_upwards [h1, h2] with q hq hq2
    rintro ⟨i, hi⟩
    obtain rfl : i = k := by
      by_contra hne
      exact hq ⟨i, hne, hi⟩
    have h := congrArg (chartAt (EuclideanSpace ℝ (Fin 2)) (pt i)) hi.symm
    simp only [pointChart, OpenPartialHomeomorph.right_inv _ hq2] at h
    exact (planeCoords b).map_eq_zero_iff.1 (add_eq_left.1 h)
  have hxy : Tendsto (fun w : EuclideanSpace ℝ (Fin 3) => ((w 0, w 1) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).tendsto' _ _ (by simp)
  have hG : ∀ k, ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), e k w ∈ covered γ f →
      w 0 = 0 ∧ w 1 = 0 ∧ 0 ≤ (if top k then -1 else 1) * w 2 := by
    rw [hcov]
    rintro (k | k)
    · have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) =>
          sI (pointChart (bI k) (P.point k) (w 0, w 1), (if false then -1 else 1) * w 2)) 0 := by
        refine hsI.contMDiff.continuous.continuousAt.comp (ContinuousAt.prodMk ?_
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2)).continuousAt)
        have h := (isLocalDiffeomorphAt_pointChart (bI k) (P.point k) (q := 0)
          (by simp [mem_chart_source])).contMDiffAt.continuousAt
        exact h.comp_of_eq ((PiLp.continuous_apply 2 _ 0).prodMk
          (PiLp.continuous_apply 2 _ 1)).continuousAt (by simp)
      filter_upwards [hxy.eventually (hline P.point P.injective_point (bI k) k),
        hcont.eventually_mem (hN.mem_nhds (by
          simpa [show pointChart (bI k) (P.point k) (0, 0) = P.point k from pointChart_zero _ _]
            using hxI k))] with w hq hwN
      rintro ⟨x, hx, hxe⟩
      have heq := hDinj (hGO hx) hwN hxe
      have hu := hsIr _ _ ⟨x, heq⟩
      rw [← hjI _ _ hu] at heq
      obtain ⟨i, hi⟩ := exists_point_of_mem_image hI (hji heq ▸ hx)
      have h0 := hq ⟨i, hi.symm⟩
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0, by simpa [top] using hu⟩
    · have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) =>
          sO (pointChart (bO k) (Q.point k) (w 0, w 1), (if true then -1 else 1) * w 2)) 0 := by
        refine hsO.contMDiff.continuous.continuousAt.comp (ContinuousAt.prodMk ?_
          (continuous_const.mul (PiLp.continuous_apply 2 _ 2)).continuousAt)
        have h := (isLocalDiffeomorphAt_pointChart (bO k) (Q.point k) (q := 0)
          (by simp [mem_chart_source])).contMDiffAt.continuousAt
        exact h.comp_of_eq ((PiLp.continuous_apply 2 _ 0).prodMk
          (PiLp.continuous_apply 2 _ 1)).continuousAt (by simp)
      filter_upwards [hxy.eventually (hline Q.point Q.injective_point (bO k) k),
        hcont.eventually_mem (hN.mem_nhds (by
          simpa [show pointChart (bO k) (Q.point k) (0, 0) = Q.point k from pointChart_zero _ _]
            using hxO k))] with w hq hwN
      rintro ⟨x, hx, hxe⟩
      have heq := hDinj (hGO hx) hwN hxe
      have hu := hsOr _ _ ⟨x, heq⟩
      rw [← hjO _ _ hu] at heq
      obtain ⟨i, hi⟩ := exists_point_of_mem_image hO (hji heq ▸ hx)
      have h0 := hq ⟨i, hi.symm⟩
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0, by simpa [top] using hu⟩
  obtain ⟨Ψ, a, c, U, δ, lam, hΨ, hΨi, hΨo, hup, hai, ham, hc, hU, h0U, hδ, hlam, hlδ, hprod,
      hcube⟩ := exists_facePositioning hγ hf
    (fun i q hq => by
      have hd : HasFDerivAt (Θ ∘ G.coupon i) (fderiv ℝ (Θ ∘ G.coupon i) q) q :=
        (mdifferentiableAt_iff_differentiableAt.1 (((hΘ.contMDiffAt (hOo.mem_nhds
          (hGO (Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩))))).mdifferentiableAt (by simp)).comp q
            ((G.smooth_coupon i q).mdifferentiableAt (by simp)))).hasFDerivAt
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) q := by
        rw [← RibbonSkein.OtherBridge.unitSquare_eq]
        exact RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q
          (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
      rw [hu.eq ((hf i).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
        (hd.hasFDerivWithinAt.congr (hfe i) (hfe i hq))]
      have hmO := hGO (Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩) : G.coupon i q ∈ G.image)
      rw [← mfderiv_eq_fderiv, mfderiv_comp q ((hΘ.contMDiffAt (hOo.mem_nhds hmO)).mdifferentiableAt
        (by simp)) ((G.smooth_coupon i q).mdifferentiableAt (by simp)),
        mfderiv_comp (G.coupon i q) ((hD.contMDiffAt (hN.mem_nhds hmO)).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp))]
      exact ((hD' _ hmO).injective.comp (hjb _).injective).comp (G.immersed_coupon i q hq))
    (fun x hx y hy h => by
      refine G.injOn_coupon hx hy (hΘi (hGO (Or.inr (mem_iUnion.2 ⟨x.1, x.2, hx, rfl⟩)))
        (hGO (Or.inr (mem_iUnion.2 ⟨y.1, y.2, hy, rfl⟩))) ?_)
      exact (hfe x.1 hx).symm.trans (h.trans (hfe y.1 hy)))
    (e := e) (Sum.rec hbI hbO) (Sum.rec hbI' hbO')
    (by
      rintro (k | k) (k' | k') h <;> simp only [he0I, he0O] at h
      · exact congrArg Sum.inl (P.injective_point (congrArg Prod.fst
          (B.isOpenEmbedding_inCollar.injective (hΘi (hGO (hPI k)) (hGO (hPI k')) h))))
      · exact absurd ⟨_, rfl⟩ (disjoint_left.1 B.disjoint_collars
          ⟨_, hΘi (hGO (hPI k)) (hGO (hQO k')) h⟩)
      · exact absurd ⟨_, rfl⟩ (disjoint_left.1 B.disjoint_collars
          ⟨_, (hΘi (hGO (hQO k)) (hGO (hPI k')) h).symm⟩)
      · exact congrArg Sum.inr (Q.injective_point (congrArg Prod.fst
          (B.isOpenEmbedding_outCollar.injective (hΘi (hGO (hQO k)) (hGO (hQO k')) h)))))
    (by
      rintro (k | k) i ⟨q, hq, h⟩ <;> rw [hfe i hq] at h
      · rw [he0I] at h
        exact hI.coupon_notMem i q hq ⟨_, (hΘi (hGO (Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩)))
          (hGO (hPI k)) h).symm⟩
      · rw [he0O] at h
        exact hO.coupon_notMem i q hq ⟨_, (hΘi (hGO (Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩)))
          (hGO (hQO k)) h).symm⟩)
    hG
  -- the products at the points
  have hproduct : ∀ (Z : Canon.ClosedOrientedManifold 2) (σ : Z.carrier × ℝ → D.carrier),
      Continuous σ → ∀ (b : Bool) (x : Z.carrier) (a₀ : ℝ × ℝ), σ (x, 0) ∈ N →
      ∃ (g : ℝ × ℝ → Z.carrier) (V : Set (ℝ × ℝ)) (d : ℝ), IsOpen V ∧ a₀ ∈ V ∧ 0 < d ∧ d ≤ δ ∧
        g a₀ = x ∧ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a₀ ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a₀) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g V ∧
        InjOn g V ∧ ∀ p ∈ V, ∃ q ∈ U, g p = pointChart b x q ∧ p = a₀ + c • q ∧
          ∀ u ∈ Ico (0 : ℝ) d, σ (g p, u) ∈ N := by
    intro Z σ hσ b x a₀ hxN
    set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
    set V₀ : Set (ℝ × ℝ) := {q | φ x + planeCoords b q ∈ φ.target}
    have hV₀ : IsOpen V₀ := φ.open_target.preimage
      (continuous_const.add (planeCoords b).continuous)
    have h0V₀ : (0 : ℝ × ℝ) ∈ V₀ := by simp [V₀, φ, mem_chart_source]
    have hld : ∀ q ∈ V₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (pointChart b x) q :=
      fun q hq => isLocalDiffeomorphAt_pointChart b x hq
    have hev : ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), (0 : ℝ)), σ (pointChart b x z.1, z.2) ∈ N := by
      refine (hσ.continuousAt.comp ((ContinuousAt.comp (x := ((0 : ℝ × ℝ), (0 : ℝ)))
        (g := pointChart b x) (hld 0 h0V₀).contMDiffAt.continuousAt continuousAt_fst).prodMk
          continuousAt_snd)).eventually_mem (hN.mem_nhds ?_)
      simpa [pointChart_zero] using hxN
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set L : ℝ × ℝ → ℝ × ℝ := fun p => c⁻¹ • (p - a₀)
    have hL : ContDiff ℝ ∞ L := (contDiff_id.sub contDiff_const).const_smul _
    set V : Set (ℝ × ℝ) := L ⁻¹' (U ∩ V₀ ∩ ball 0 r)
    have hL0 : L a₀ = 0 := by simp [L]
    have hLd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L a₀ :=
      ⟨{ toFun := L
         invFun := fun q => a₀ + c • q
         source := univ
         target := univ
         map_source' := fun _ _ => trivial
         map_target' := fun _ _ => trivial
         left_inv' := fun p _ => by simp [L, smul_smul, mul_inv_cancel₀ hc.ne']
         right_inv' := fun q _ => by simp [L, smul_smul, inv_mul_cancel₀ hc.ne']
         open_source := isOpen_univ
         open_target := isOpen_univ
         contMDiffOn_toFun := hL.contMDiff.contMDiffOn
         contMDiffOn_invFun :=
           (contDiff_const.add (contDiff_id.const_smul c)).contMDiff.contMDiffOn },
        trivial, fun _ _ => rfl⟩
    have hgd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (pointChart b x ∘ L) a₀ :=
      hLd.comp _ _ (by rw [hL0]; exact hld 0 h0V₀)
    refine ⟨pointChart b x ∘ L, V, min δ r,
      ((hU.inter hV₀).inter isOpen_ball).preimage hL.continuous,
      by simp [V, hL0, h0U, h0V₀, hr], lt_min hδ hr, min_le_left _ _,
      by simp [hL0, pointChart_zero],
      hgd.mdifferentiableAt (by simp), (hgd.mfderivToContinuousLinearEquiv (by simp)).bijective,
      fun p hp => ((hld _ hp.1.2).contMDiffAt.comp p hL.contMDiff.contMDiffAt).contMDiffWithinAt,
      fun p hp p' hp' h => ?_, fun p hp => ⟨L p, hp.1.1, rfl, ?_, fun u hu => hball (L p, u) ?_⟩⟩
    · have h' := congrArg φ h
      simp only [comp_apply, pointChart, φ, OpenPartialHomeomorph.right_inv _ hp.1.2,
        OpenPartialHomeomorph.right_inv _ hp'.1.2, add_right_inj] at h'
      exact sub_left_injective (smul_right_injective _ (inv_ne_zero hc.ne')
        ((planeCoords b).injective h'))
    · simp [L, smul_smul, mul_inv_cancel₀ hc.ne']
    · rw [Prod.mk_zero_zero, mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      refine ⟨mem_ball_zero_iff.1 hp.2, ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hu.1]
      exact hu.2.trans_le (min_le_right _ _)
  have hlamd : ∀ d ≤ δ, lam * d < 1 := fun d hd =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd hlam.le) hlδ
  refine ⟨{
    map := Ψ ∘ Θ
    dom := O
    isOpen_dom := hOo
    image_subset := hGO
    contMDiffOn := hΨ.contMDiff.comp_contMDiffOn hΘ
    injOn := fun x hx y hy h => hΘi hx hy (hΨi h)
    bijective := fun x hx => ?_
    preserves := fun x hx hxi => PreservesOrientationAt.comp (hΨo _)
      (PreservesOrientationAt.comp (hDpos _ hx) (hjo x hxi)
        ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp)))
      (hΨ.differentiable (by simp) _).mdifferentiableAt
      ((hΘ.contMDiffAt (hOo.mem_nhds hx)).mdifferentiableAt (by simp))
    upward := fun i q hq => ?_
    mem_openCube := fun x hx hxi => ?_
    bottom := fun k => a (Sum.inl k)
    top := fun k => a (Sum.inr k)
    bottom_injective := hai.comp Sum.inl_injective
    top_injective := hai.comp Sum.inr_injective
    bottom_mem := fun k => ham _
    top_mem := fun k => ham _
    scale := lam
    scale_pos := hlam
    bottom_product := fun k => ?_
    top_product := fun k => ?_ }⟩
  · have h1 : mfderiv (collarModel 2) (𝓡 3) (Ψ ∘ Θ) x =
        (mfderiv (𝓡 3) (𝓡 3) Ψ (Θ x)).comp (mfderiv (collarModel 2) (𝓡 3) Θ x) :=
      mfderiv_comp x (hΨ.differentiable (by simp) _).mdifferentiableAt
        ((hΘ.contMDiffAt (hOo.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [h1, mfderiv_comp x ((hD.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))]
    exact (hΨo _).bijective.comp ((hD' _ hx).comp (hjb x))
  · have hmO : G.coupon i q ∈ O := hGO (Or.inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩))
    have hd : HasFDerivAt ((Ψ ∘ Θ) ∘ G.coupon i) (fderiv ℝ ((Ψ ∘ Θ) ∘ G.coupon i) q) q :=
      (mdifferentiableAt_iff_differentiableAt.1 (((hΨ.contMDiff.comp_contMDiffOn hΘ).contMDiffAt
        (hOo.mem_nhds hmO)).mdifferentiableAt (by simp) |>.comp q
          ((G.smooth_coupon i q).mdifferentiableAt (by simp)))).hasFDerivAt
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) q := by
      rw [← RibbonSkein.OtherBridge.unitSquare_eq]
      exact RibbonSkein.OtherBridge.uniqueDiffOn_unitSquare q
        (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
    rw [hu.eq hd.hasFDerivWithinAt (((hΨ.comp (hf i)).differentiable (by simp) q).hasFDerivAt
      |>.hasFDerivWithinAt.congr (fun p hp => (congrArg Ψ (hfe i hp)).symm)
        (congrArg Ψ (hfe i hq)).symm)]
    exact hup i q hq
  · refine hcube _ (hcov ▸ mem_image_of_mem Θ hx) fun k h => ?_
    have hni := ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hxi
    rcases k with k | k
    · rw [he0I] at h
      exact hni (hΘi (hGO hx) (hGO (hPI k)) h ▸ B.inFace_mem_boundary _)
    · rw [he0O] at h
      exact hni (hΘi (hGO hx) (hGO (hQO k)) h ▸ B.outFace_mem_boundary _)
  · obtain ⟨g, V, d, hV, hVa, hd, hdδ, hg, hgm, hgb, hgs, hgi, hgp⟩ :=
      hproduct X sI hsI.contMDiff.continuous (bI k) (P.point k) (a (Sum.inl k)) (hxI k)
    refine ⟨g, V, d, hV, hVa, hd, hlamd d hdδ, hg, hgm, hgb, hgs, hgi, fun p hp u hu => ?_⟩
    obtain ⟨q, hq, hgq, hpq, hN'⟩ := hgp p hp
    have hj' := hjI (g p) u hu.1
    refine ⟨show j _ ∈ N by rw [hj']; exact hN' u hu, ?_⟩
    have h := hprod (Sum.inl k) q hq u ⟨hu.1, hu.2.trans_le hdδ⟩
    show Knot.coords3 (Ψ (D₀ (j _))) = _
    rw [hj', hgq, hpq]
    simpa [e, top] using h
  · obtain ⟨g, V, d, hV, hVa, hd, hdδ, hg, hgm, hgb, hgs, hgi, hgp⟩ :=
      hproduct Y sO hsO.contMDiff.continuous (bO k) (Q.point k) (a (Sum.inr k)) (hxO k)
    refine ⟨g, V, d, hV, hVa, hd, hlamd d hdδ, hg, hgm, hgb, hgs, hgi, fun p hp u hu => ?_⟩
    obtain ⟨q, hq, hgq, hpq, hN'⟩ := hgp p hp
    have hj' := hjO (g p) u hu.1
    refine ⟨show j _ ∈ N by rw [hj']; exact hN' u hu, ?_⟩
    have h := hprod (Sum.inr k) q hq u ⟨hu.1, hu.2.trans_le hdδ⟩
    show Knot.coords3 (Ψ (D₀ (j _))) = _
    rw [hj', hgq, hpq]
    simpa [e, top] using h

end CGP.Bridge
