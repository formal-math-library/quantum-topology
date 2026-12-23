import Canon.Lemmas.ComplementaryLemmas.CylinderFaces
import Canon.Lemmas.FoamCategories.Ball.UnitBallManifold
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The faces of the product with the unit ball of `ℝ⁴`

## Main definitions and results

* `ComplementaryLemmas.BallTimes m C`: the manifold `C × D⁴`, with charts in the quadrant.
* `ComplementaryLemmas.BallTimes.isOrientedFace_sphere`: the sphere is an oriented face of the ball.
-/

open Function Manifold Module Set Topology Metric FoamCat
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

/-- The manifold `C × D⁴`, with charts in the quadrant. -/
abbrev BallTimes (m : ℕ) (C : Type*) [TopologicalSpace C] [ChartedSpace (EuclideanQuadrant m) C] :
    Type _ :=
  QuadrantProduct m 4 C (OverQuadrant 4 UnitBall.Pt)

namespace BallTimes

/-- The unit sphere of `ℝ⁴`, in the unit ball. -/
def sphereToBall (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : UnitBall.Pt :=
  UnitBall.retract u

/-- The points of the sphere have norm one. -/
theorem val_sphereToBall (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereToBall u : EuclideanSpace ℝ (Fin 4)) = u :=
  UnitBall.coe_retract (mem_sphere_zero_iff_norm.1 u.2).le

/-- The inclusion of the sphere in the ball is smooth. -/
theorem contMDiff_sphereToBall : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ sphereToBall :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  UnitBall.contMDiffOn_retract.comp_contMDiff (contMDiff_coe_sphere.of_le le_top)
    fun u ↦ sphere_subset_closedBall u.2

/-- The differential of the inclusion of the sphere in the space. -/
theorem dVal_mfderiv_sphereToBall (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    UnitBall.dVal (sphereToBall u) (mfderiv (𝓡 3) (𝓡∂ 4) sphereToBall u v) =
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) u v := by
  have h := mfderiv_comp u ((UnitBall.contMDiff_val (sphereToBall u)).mdifferentiableAt (by simp))
    ((contMDiff_sphereToBall u).mdifferentiableAt (by simp))
  rw [show UnitBall.val ∘ sphereToBall = Subtype.val from funext val_sphereToBall] at h
  exact (DFunLike.congr_fun h v).symm

/-- The unit sphere of `ℝ⁴` is an oriented face of the unit ball. -/
theorem isOrientedFace_sphere : IsOrientedFace (𝓡 3) (sphereOrientation 3).toFun univ sphereToBall
    UnitBall.orientation := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  refine ⟨contMDiff_sphereToBall.contMDiffOn, fun u _ ↦ ?_, fun u _ v w hvw ↦ ?_, hd,
    fun u _ b c hc0 hci ↦ ?_⟩
  · refine (UnitBall.isBoundaryPoint_iff _).2 ?_
    rw [val_sphereToBall, mem_sphere_zero_iff_norm.1 u.2]
  · rw [mfderivWithin_univ] at hvw
    refine injective_mvfderiv_subtypeVal_sphere u ((dVal_mfderiv_sphereToBall u v).symm.trans
      (Eq.trans ?_ (dVal_mfderiv_sphereToBall u w)))
    exact congrArg _ hvw
  · rw [mfderivWithin_univ] at hci
    let q := sphereToBall u
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) u
    let ν : EuclideanSpace ℝ (Fin 4) := UnitBall.dVal q (c (Fin.cast hd 0))
    have hL : L.toLinearMap.range = (ℝ ∙ (u : EuclideanSpace ℝ (Fin 4)))ᗮ :=
      range_mvfderiv_subtypeVal u
    have hr : 0 < inner ℝ (u : EuclideanSpace ℝ (Fin 4)) ν := by
      have := UnitBall.inner_pos_of_isOutwardPointing hc0
      rwa [val_sphereToBall] at this
    have hru : ν - inner ℝ (u : EuclideanSpace ℝ (Fin 4)) ν • (u : EuclideanSpace ℝ (Fin 4)) ∈
        L.toLinearMap.range := by
      rw [hL, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2]
      ring
    obtain ⟨w, hw⟩ := hru
    have hu : (u : EuclideanSpace ℝ (Fin 4)) ∉ L.toLinearMap.range := by
      rw [hL, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 u.2]
      norm_num
    let b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b
    let c₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
      c.map (UnitBall.valEquiv q)
    obtain ⟨c₂, hc₂0, hc₂⟩ := OrientedFace.exists_basis_cons hd (L := L.toLinearMap)
      (injective_mvfderiv_subtypeVal_sphere u) hu b₁
    have h1 : c₁.orientation = c₂.orientation := by
      refine (OrientedFace.orientation_iff_of_cons hd L.toLinearMap (b := b₁) (b' := b₁) (c := c₁)
        (c' := c₂) (fun i ↦ ?_) hc₂ hr (u := w) ?_).1 rfl
      · refine ((c.map_apply _ _).trans (congrArg (UnitBall.dVal q) (hci i))).trans ?_
        exact dVal_mfderiv_sphereToBall u _
      · rw [hc₂0, hw, add_sub_cancel]
        exact c.map_apply _ _
    let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    have h2 : c.orientation = UnitBall.orientation.toFun q ↔
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation = (c₂.reindex e).orientation := by
      have h3 : UnitBall.orientation.toFun q = _root_.Orientation.map _ (UnitBall.valEquiv q).symm
          (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) e.symm
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation) := rfl
      rw [h3, ← Orientation.map_symm, Equiv.eq_symm_apply, ← Basis.orientation_map,
        ← Orientation.reindex_symm, Equiv.eq_symm_apply, Basis.orientation_reindex, ← h1, eq_comm]
    rw [basis_orientation_eq_sphereOrientation_iff]
    refine Iff.trans ?_ h2.symm
    rw [Basis.orientation_eq_iff_det_pos]
    have h3 : ⇑(c₂.reindex e) = Fin.cons (u : EuclideanSpace ℝ (Fin 4)) fun j : Fin 3 ↦
        L (b₁ (finCongr finrank_euclideanSpace_fin.symm j)) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Basis.reindex_apply]
        exact hc₂0
      · rw [Basis.reindex_apply]
        exact hc₂ (finCongr finrank_euclideanSpace_fin.symm j)
    rw [h3]
    exact Iff.rfl

variable (m : ℕ) {C : Type*} [TopologicalSpace C] [ChartedSpace (EuclideanQuadrant m) C]

/-- The point `(y, x)` of the product, for `x` in the unit ball. -/
def mk (y : C) (x : EuclideanSpace ℝ (Fin 4)) : BallTimes m C :=
  QuadrantProduct.mk m 4 y (OverQuadrant.mk 4 (UnitBall.retract x))

variable [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ C]

variable (C) in
/-- The product is diffeomorphic to the product of the manifold with the ball. -/
def diffeomorph : (C × UnitBall.Pt) ≃ₘ^∞⟮(modelWithCornersEuclideanQuadrant m).prod (𝓡∂ 4),
    modelWithCornersEuclideanQuadrant (m + 4)⟯ BallTimes m C :=
  ((Diffeomorph.refl (modelWithCornersEuclideanQuadrant m) C ∞).prodCongr
    (OverQuadrant.diffeomorph 4 UnitBall.Pt ∞)).trans
      (QuadrantProduct.diffeomorph m 4 C (OverQuadrant 4 UnitBall.Pt) ∞)

/-- The product orientation. -/
def orientation (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant m) C) :
    Manifold.Orientation (modelWithCornersEuclideanQuadrant (m + 4)) (BallTimes m C) :=
  transportOrientation (diffeomorph m C) (o.prod UnitBall.orientation)

/-- The boundary consists of the products of the boundary with the ball and of the manifold with the
sphere. -/
theorem mk_mem_boundary_iff (y : C) {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    mk m y x ∈ (modelWithCornersEuclideanQuadrant (m + 4)).boundary (BallTimes m C) ↔
      y ∈ (modelWithCornersEuclideanQuadrant m).boundary C ∨ ‖x‖ = 1 := by
  have : IsManifold (modelWithCornersEuclideanQuadrant m) 1 C := .of_le (n := ∞) (by simp)
  refine (QuadrantProduct.mk_mem_boundary_iff m 4 _ _).trans (or_congr_right ?_)
  refine (OverQuadrant.mk_mem_boundary_iff 4 _).trans ((UnitBall.isBoundaryPoint_iff _).trans ?_)
  rw [UnitBall.coe_retract hx]

/-- The product of the sphere with the manifold is an oriented face. -/
theorem isOrientedFace_side (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant m) C) :
    IsOrientedFace ((𝓡 3).prod (modelWithCornersEuclideanQuadrant m))
      ((sphereOrientation 3).prod o).toFun univ
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × C ↦ mk m p.2 p.1) (orientation m o) := by
  have : IsManifold (modelWithCornersEuclideanQuadrant m) 1 C := .of_le (n := ∞) (by simp)
  have h := OrientedFace.prod isOrientedFace_sphere uniqueMDiffOn_univ o
  rw [univ_prod_univ] at h
  refine OrientedFace.diffeomorph_comp h uniqueMDiffOn_univ (by simp [add_comm])
    ((Diffeomorph.prodComm (𝓡∂ 4) (modelWithCornersEuclideanQuadrant m) UnitBall.Pt C ∞).trans
      (diffeomorph m C)) (Orientation.Preserves.diffeomorph_trans ?_
        (preserves_transportOrientation _ _))
  exact Orientation.preserves_prod_swap_of_even _ _ (by
    rw [finrank_euclideanSpace_fin]
    exact (by decide : Even 4).mul_right _)

/-- Derivatives within the ball are unique. -/
theorem uniqueMDiffOn_closedBall :
    UniqueMDiffOn (𝓡 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, mem_interior.2 ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self one_pos⟩⟩)

/-- The product of an oriented face with the ball is an oriented face. -/
theorem isOrientedFace_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {j : N → C}
    {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant m) C}
    (h : IsOrientedFace I oN univ j o) :
    IsOrientedFace (I.prod (𝓡 4)) (fun p : N × EuclideanSpace ℝ (Fin 4) ↦
      _root_.Orientation.prod (R := ℝ) (E := E) (F := EuclideanSpace ℝ (Fin 4)) (oN p.1)
        ((Orientation.euclidean 4).toFun p.2)) (univ ×ˢ closedBall 0 1)
      (fun p ↦ mk m (j p.1) p.2) (orientation m o) := by
  have : IsManifold (modelWithCornersEuclideanQuadrant m) 1 C := .of_le (n := ∞) (by simp)
  have h1 := OrientedFace.prod h uniqueMDiffOn_univ UnitBall.orientation
  rw [univ_prod_univ] at h1
  have hu := uniqueMDiffOn_closedBall
  have h2 := OrientedFace.comp h1 (ψ := Prod.map (id : N → N) UnitBall.retract)
    (A₂ := univ ×ˢ closedBall 0 1) (I₂ := I.prod (𝓡 4))
    (oN₂ := fun p : N × EuclideanSpace ℝ (Fin 4) ↦
      _root_.Orientation.prod (R := ℝ) (E := E) (F := EuclideanSpace ℝ (Fin 4)) (oN p.1)
        ((Orientation.euclidean 4).toFun p.2))
    (contMDiffOn_id.prodMap UnitBall.contMDiffOn_retract) (uniqueMDiffOn_univ.prod hu)
    (mapsTo_univ _ _) rfl fun p hp ↦ ?_
  · exact OrientedFace.diffeomorph_comp h2 (uniqueMDiffOn_univ.prod hu)
      (by simp) (diffeomorph m C) (preserves_transportOrientation _ _)
  · let A : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (UnitBall.valEquiv (UnitBall.retract p.2)).symm
    have hA (v : EuclideanSpace ℝ (Fin 4)) :
        A v = mfderivWithin (𝓡 4) (𝓡∂ 4) UnitBall.retract (closedBall 0 1) p.2 v :=
      ((UnitBall.valEquiv _).symm_apply_eq).2
        (UnitBall.mfderiv_val_retract (mem_closedBall_zero_iff.1 hp.2) v).symm
    refine ⟨(LinearEquiv.refl ℝ E).prodCongr A, fun v ↦ ?_, ?_⟩
    · rw [mfderivWithin_prodMap mdifferentiableWithinAt_id
        ((UnitBall.contMDiffOn_retract _ hp.2).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_univ _) (hu _ hp.2), mfderivWithin_id (uniqueMDiffWithinAt_univ _)]
      exact Prod.ext rfl (hA v.2)
    · refine (Orientation.reindex_finCongr_rfl _ _).trans ?_
      refine (_root_.Orientation.map_prodCongr_prod (LinearEquiv.refl ℝ E) A (oN p.1)
        ((Orientation.euclidean 4).toFun p.2)).trans ?_
      rw [_root_.Orientation.map_refl]
      rfl

/-- The product of the ball with an oriented face is an oriented face. -/
theorem isOrientedFace_ball_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {j : N → C}
    {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant m) C}
    (h : IsOrientedFace I oN univ j o) :
    IsOrientedFace ((𝓡 4).prod I) (fun p : EuclideanSpace ℝ (Fin 4) × N ↦
      _root_.Orientation.prod (R := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (F := E)
        ((Orientation.euclidean 4).toFun p.1) (oN p.2)) (closedBall 0 1 ×ˢ univ)
      (fun p ↦ mk m (j p.2) p.1) (orientation m o) := by
  have hs : ContMDiff ((𝓡 4).prod I) (I.prod (𝓡 4)) ∞
      (Prod.swap : EuclideanSpace ℝ (Fin 4) × N → N × EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hu : UniqueMDiffOn ((𝓡 4).prod I)
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ (univ : Set N)) :=
    uniqueMDiffOn_closedBall.prod uniqueMDiffOn_univ
  refine OrientedFace.comp (isOrientedFace_ball m h) hs.contMDiffOn hu (fun p hp ↦ hp.symm)
    (by simp [add_comm]) fun p hp ↦ ?_
  refine ⟨(LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 4)) E :), fun v ↦ ?_, ?_⟩
  · rw [mfderivWithin_eq_mfderiv (hu p hp) (hs.mdifferentiable (by simp) p), mfderiv_prod_swap]
    rfl
  · have he : Even (finrank ℝ (EuclideanSpace ℝ (Fin 4)) * finrank ℝ E) := by
      rw [finrank_euclideanSpace_fin]
      exact (by decide : Even 4).mul_right _
    exact _root_.Orientation.congr_prodComm_prod_of_even (R := ℝ) he
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) from (Orientation.euclidean 4).toFun p.1)
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from oN p.2)

end BallTimes

end ComplementaryLemmas
