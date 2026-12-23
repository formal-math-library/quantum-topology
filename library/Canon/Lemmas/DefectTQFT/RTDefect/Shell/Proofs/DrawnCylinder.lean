/-
Cylinders over a sphere with a row of points in which a ribbon graph is drawn.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.BallStates
import Canon.Lemmas.Supplements.CollarDrawings.TwoPoints
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusMap

/-!
# Drawn cylinders over a sphere

A ribbon graph between two rows of points is drawn in the cylinder over the sphere with these
points.  In a Reshetikhin–Turaev theory this cylinder composes the states of the sphere, which are
morphisms to the row, with the value of the graph.

## Main definitions

* `DefectTQFT.RTDefect.faceDisc`: a face of the cube as a disc in the sphere.
* `DefectTQFT.RTDefect.drawnCylinder U`: the cylinder with the graph `U`.

## Main results

* `DefectTQFT.RTDefect.fillingVector_eq_coupon`: the state of a ball with a graph.
* `DefectTQFT.RTDefect.map_drawnCylinder`: **the action of the cylinders.**
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning Set Filter
open BordismPresentation.ModularFunctor Supplements
open CGP (planeEuclid)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Disc

/-- The map of a face of the cube to the sphere preserves the orientation. -/
theorem preserves_facePoint : (Manifold.Orientation.euclidean 2).Preserves
    (ClosedOrientedManifold.sphere 2).orientation fun x => facePoint (planeEuclid.symm x) := by
  refine Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x => ?_
  let c (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (√(1 + (y 1 - 1 / 2) ^ 2 + (1 / 2 - y 0) ^ 2))⁻¹
  let v (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
    !₂[y 1 - 1 / 2, -1, 1 / 2 - y 0]
  have hf (y) : (facePoint (planeEuclid.symm y)).1 = c y • v y := by
    have h : (planePoint (planeOfSquare
        (BordismPresentation.ModularFunctor.quarterTurn (planeEuclid.symm y)))).1 = c y • v y := by
      have e : planeOfSquare (BordismPresentation.ModularFunctor.quarterTurn
          (planeEuclid.symm y)) = (y 1 - 1 / 2, 1 / 2 - y 0) := by
        simp [planeOfSquare, BordismPresentation.ModularFunctor.quarterTurn, planeEuclid]
        ring
      rw [e, coe_planePoint]
      ext i
      fin_cases i <;> simp [c, v, div_eq_inv_mul]
    exact h
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 1, 0, -y 0]
      map_add' := fun y z => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a y => by ext i; fin_cases i <;> simp }
  have hv : HasFDerivAt v L x := by
    have : v = fun y => L y + !₂[-1 / 2, -1, 1 / 2] := by
      funext y
      ext i
      fin_cases i <;> simp [v, L] <;> ring
    rw [this]
    exact L.hasFDerivAt.add_const _
  have hpos (y : EuclideanSpace ℝ (Fin 2)) : 0 < 1 + (y 1 - 1 / 2) ^ 2 + (1 / 2 - y 0) ^ 2 := by
    positivity
  have hc : DifferentiableAt ℝ c x :=
    DifferentiableAt.inv (DifferentiableAt.sqrt (by fun_prop) (hpos x).ne')
      (Real.sqrt_pos.2 (hpos x)).ne'
  have hd : fderiv ℝ (fun y => (facePoint (planeEuclid.symm y)).1) x =
      c x • L + (fderiv ℝ c x).smulRight (v x) := by
    rw [funext hf]
    exact (hc.hasFDerivAt.smul hv).fderiv
  have h0 : 0 < c x := inv_pos.2 (Real.sqrt_pos.2 (hpos x))
  refine (Manifold.preservesAt_euclidean_sphereOrientation_iff 2 ?_).2 ?_
  · exact (contMDiff_facePoint.comp planeEuclid.symm.contDiff.contMDiff).mdifferentiableAt (by simp)
  have e : (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.det
      (Fin.cons (facePoint (planeEuclid.symm x)).1 fun j : Fin 2 =>
        fderiv ℝ (fun y => (facePoint (planeEuclid.symm y)).1) x
          (EuclideanSpace.single j (1 : ℝ))) = c x ^ 3 := by
    have h2 (a : EuclideanSpace ℝ (Fin 3)) (f : Fin 2 → EuclideanSpace ℝ (Fin 3)) :
        (Fin.cons a f : Fin (2 + 1) → EuclideanSpace ℝ (Fin 3)) 2 = f 1 := rfl
    rw [hd, hf, Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, L, v, h2]
    ring
  exact e ▸ pow_pos h0 3

/-- A face of the cube as a disc in the sphere. -/
def faceDisc : PlaneDisc (ClosedOrientedManifold.sphere 2) where
  toFun x := facePoint (planeEuclid.symm x)
  injective := injective_facePoint.comp planeEuclid.symm.injective
  contMDiff := contMDiff_facePoint.comp planeEuclid.symm.contDiff.contMDiff
  preserves := preserves_facePoint

/-- Its points are those of the face. -/
theorem coord_faceDisc : faceDisc.coord = facePoint := rfl

end Disc

section Collar

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} (M : CGP.UnitBall.Model)

/-- Near the sphere the cube in the ball is the collar over its face. -/
theorem collarChart_faceDisc {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Ioo (15 / 16 : ℝ) 1) :
    faceDisc.collarChart M.W (fun t => 1 * (1 - t)) p = faceChart M p := by
  have hmem : p ∈ coneSlab := ⟨by linarith [hp.1], hp.2⟩
  have hc : (Manifold.halfLineMk (1 * (1 - p.2.2))).1 0 = 1 - p.2.2 := by
    simp [Manifold.halfLineMk, hp.2.le]
  refine M.isSpaceModel.2.1 ?_
  rw [faceChart, ι_ballChart M (turnSpace_mem_coneSlab hmem), PlaneDisc.collarChart,
    M.ι_outCollar _ (by rw [hc]; linarith [hp.1]), hc, ballCone_eq]
  simp [coneTime, spacePoint, coord_faceDisc, facePoint, squarePoint,
    BordismPresentation.ModularFunctor.quarterTurn, turnSpace]

/-- The ball with a graph drawn in the collar of the sphere. -/
def collarBall (D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary X)) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      (faceSphere (RibbonDiagramB.boundary X)) :=
  ⟨M.W, PlaneDisc.collarGraph StereoSphere.extended faceDisc M.W one_pos D, 0⟩

/-- A graph without lower ends in the upper half of the cube. -/
theorem figure_id_comp (T : RibbonDiagramB C FreeMonoidalCategory.unit X) :
    ((RibbonDiagramB.id _).comp T).figure = T.figure.map (squeeze true) := by
  have h₀ : (RibbonDiagramB.id FreeMonoidalCategory.unit : RibbonDiagramB C _ _).figure = ⊥ :=
    Prod.ext (eq_empty_iff_forall_notMem.2 fun _ ⟨_, ha, _⟩ => ha.elim) rfl
  show (RibbonDiagramB.id _).figure.map (squeeze false) ⊔ T.figure.map (squeeze true) = _
  rw [h₀, (Figure.map_eq_bot_iff _ _).2 rfl, bot_sup_eq]

/-- A graph without lower ends near the top of the cube. -/
def raised (T : RibbonDiagramB C FreeMonoidalCategory.unit X) :
    RibbonDiagramB C FreeMonoidalCategory.unit X :=
  (RibbonDiagramB.id _).comp ((RibbonDiagramB.id _).comp ((RibbonDiagramB.id _).comp
    ((RibbonDiagramB.id _).comp T)))

theorem eval_raised [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (T : RibbonDiagramB C FreeMonoidalCategory.unit X) : (raised T).eval θ = T.eval θ := by
  simp only [raised, RibbonDiagramB.eval_comp, RibbonDiagramB.eval_id]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
    (Category.id_comp _)))

/-- A graph near the top of the cube is in the collar. -/
theorem isDiffeomorphic_collarBall (T : RibbonDiagramB C FreeMonoidalCategory.unit X)
    {D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary X)}
    (hD : D.figure = ((RibbonDiagramB.id _).comp (raised T)).figure) :
    (collarBall M D).IsDiffeomorphic (drawnBall M D) := by
  obtain ⟨D₀, h₀⟩ := T.isDrawn
  have hz {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : 15 / 16 <
      (squeeze true (squeeze true (squeeze true (squeeze true (squeeze true p))))).2.2 := by
    have := hp.1.2.2
    simp only [squeeze, RibbonGraphB.level, if_true]
    norm_num at this ⊢
    linarith
  simp only [raised, figure_id_comp, ← h₀] at hD
  have hfig : (collarBall M D).graph.figure = (drawnBall M D).graph.figure := by
    refine (PlaneDisc.figure_collarGraph StereoSphere.extended faceDisc M.W one_pos D).trans
      ((FurtherTheory.FRSCorrelator.image_congr_of_eventuallyEq ?_ ?_).trans
        (figure_drawnGraph M D).symm)
    · rintro z ⟨hz', hc⟩
      rw [hD] at hz'
      obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨z, hz₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz'
      have ho : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo (15 / 16 : ℝ) 1} :=
        isOpen_Ioo.preimage (by fun_prop)
      filter_upwards [ho.mem_nhds ⟨hz (D₀.figure_subset_cube.1 _ hz₀), hc.2.2⟩] with p hp using
        collarChart_faceDisc M hp
    · intro w hw q
      have hw' : w ∈ D.figure.2 := hw
      have hc := (D.figure_subset_cube.2 w hw' q).2.2
      rw [hD] at hw'
      obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨w, hw₀, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hw'
      exact collarChart_faceDisc M ⟨hz (interior_subset (openCube_subset_interior_cube
        (D₀.figure_subset_cube.2 w hw₀ q))), hc⟩
  obtain ⟨ψ, h₁, h₂, -⟩ := DecoratedCobordism.isDiffeomorphic_refl (collarBall M D)
  exact ⟨ψ, h₁, h₂.trans hfig, rfl⟩

/-- The cylinder over the sphere with the points of a row, with the ribbon graph `U` drawn in it. -/
def drawnCylinder (U : RibbonDiagramB C X Y) :
    DecoratedCobordism (faceSphere (RibbonDiagramB.boundary X))
      (faceSphere (RibbonDiagramB.boundary Y)) where
  toBordismB := .cylinder _
  graph := PlaneDisc.cylinderGraph StereoSphere.extended faceDisc
    exists_isCylinderReparam.choose_spec (drawing (U.comp (.id _)))
  weight := 0

end Collar

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) (M : CGP.UnitBall.Model)
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- The state of a ball with a ribbon graph is that of a coupon with its value. -/
theorem fillingVector_eq_coupon (T : RibbonDiagramB C FreeMonoidalCategory.unit X)
    {D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary X)}
    (hD : D.figure = T.figure) : fillingVector Z.map Z.unit (drawnBall M D) =
      fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id X) (T.eval θ))) := by
  obtain ⟨e, he⟩ := exists_ballState_equiv Z X M
  obtain ⟨u, hu⟩ := e.surjective (fillingVector Z.map Z.unit (drawnBall M D))
  rw [he] at hu
  have h := eval_eq_of_fillingVector_eq Z M hD (figure_couponDrawing (.id X) u) hu.symm
  obtain rfl : T.eval θ = u := h.trans ((Category.id_comp _).trans ((Category.comp_id _).trans
    (Category.comp_id _)))
  exact hu.symm

/-- **The cylinders act by composition** with the values of their ribbon graphs. -/
theorem map_drawnCylinder (U : RibbonDiagramB C X Y) (u : 𝟙_ C ⟶ RibbonDiagramB.obj X) :
    (Z.map (drawnCylinder U)).hom
        (fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id X) u))) =
      fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id Y) (u ≫ U.eval θ))) := by
  have key {X Y : FreeMonoidalCategory (C × Bool)} (P : RibbonDiagramB C .unit X)
      (U : RibbonDiagramB C X Y) : ∃ H : Diagram Boundary.empty _,
      H.figure = (((RibbonDiagramB.id _).comp P).comp (U.comp (.id _))).figure ∧
      Z.map (collarBall M (drawing ((RibbonDiagramB.id _).comp P))) ≫ Z.map (drawnCylinder U) =
        Z.map (S := .empty) (T := faceSphere (RibbonDiagramB.boundary Y))
          ⟨M.W, PlaneDisc.collarGraph StereoSphere.extended faceDisc M.W two_pos H, 0⟩ := by
    obtain ⟨H, hH⟩ := (drawing ((RibbonDiagramB.id _).comp P)).exists_isStack
      (drawing (U.comp (.id _)))
    have hH' : H.figure = (drawing ((RibbonDiagramB.id _).comp P)).figure.map (squeeze false) ⊔
        (drawing (U.comp (.id _))).figure.map (squeeze true) := Prod.ext hH.1 hH.2
    rw [figure_drawing, figure_drawing] at hH'
    exact ⟨H, hH', (Z.isGraphTQFT.1.map_comp _ _ _
      (PlaneDisc.isGluing_collarGraph _ _ _ _ hH 0)).symm⟩
  have hid : Z.map (drawnCylinder (.id Y)) = 𝟙 _ :=
    Z.isGraphTQFT.1.map_id _ _ (PlaneDisc.isMappingCylinder_cylinderGraph StereoSphere.extended
      faceDisc _ ((figure_drawing _).trans (cylinder_sup _)))
  have hu {X : FreeMonoidalCategory (C × Bool)} (u : 𝟙_ C ⟶ RibbonDiagramB.obj X) :
      fillingVector Z.map Z.unit (drawnBall M (couponDrawing (.id X) u)) =
        fillingVector Z.map Z.unit
          (collarBall M (drawing ((RibbonDiagramB.id _).comp (raised (.coupon .unit X u))))) := by
    have h : ((RibbonDiagramB.id _).comp (raised (.coupon .unit X u))).eval θ = u := by
      rw [RibbonDiagramB.eval_comp, eval_raised]
      exact Category.id_comp _
    refine Eq.trans ?_ (congrArg (fun f => (Z.unit.hom ≫ f).hom (1 : k)) (Z.isGraphTQFT.1.map_congr
      _ _ (isDiffeomorphic_collarBall M _ (figure_drawing _)))).symm
    refine Eq.trans ?_ (fillingVector_eq_coupon Z M _ (figure_drawing _)).symm
    rw [h]
  obtain ⟨H, hH, e⟩ := key (raised (.coupon .unit X u)) U
  obtain ⟨H', hH', e'⟩ := key (raised (.coupon .unit Y (u ≫ U.eval θ))) (.id Y)
  rw [hid, Category.comp_id] at e'
  have hrel := PlaneDisc.isSkeinRelation_collarGraph (θ := θ) StereoSphere.extended faceDisc M.W
    two_pos (X := ![X, Y]) (![1, -1] : Fin 2 → k)
    (fun i => match i with
      | 0 => raised (.coupon .unit X u)
      | 1 => raised (.coupon .unit Y (u ≫ U.eval θ)))
    (fun i => match i with | 0 => U | 1 => .id Y) ![H, H']
    (Fin.forall_fin_two.2 ⟨hH, hH'⟩) (by
      have h₁ : ((raised (.coupon .unit X u)).comp U).eval θ = u ≫ U.eval θ := by
        rw [RibbonDiagramB.eval_comp, eval_raised]
        rfl
      have h₂ : ((raised (.coupon .unit Y (u ≫ U.eval θ))).comp (.id Y)).eval θ =
          u ≫ U.eval θ := by
        rw [RibbonDiagramB.eval_comp, eval_raised]
        exact Category.comp_id _
      have h₃ (x : 𝟙_ C ⟶ RibbonDiagramB.obj Y) : (1 : k) • x + (-1 : k) • x = 0 := by simp
      rw [Fin.sum_univ_two]
      exact (congrArg₂ (fun x y : 𝟙_ C ⟶ RibbonDiagramB.obj Y => (1 : k) • x + (-1 : k) • y)
        h₁ h₂).trans (h₃ _))
  have hmap := Z.map_eq_of_isEqualInCalculus Z.isModular Z.sq_eq_premodularDim (S := .empty)
    (S' := faceSphere (RibbonDiagramB.boundary Y))
    (M := ⟨M.W, PlaneDisc.collarGraph StereoSphere.extended faceDisc M.W two_pos H, 0⟩)
    (M' := ⟨M.W, PlaneDisc.collarGraph StereoSphere.extended faceDisc M.W two_pos H', 0⟩)
    ⟨BordismB.Equiv.refl _, Submodule.subset_span (Or.inr ⟨M.W, 0, 2, ![1, -1], _, hrel, by
      simp [sub_eq_add_neg]⟩)⟩
  rw [hu, hu]
  exact congrArg (fun f => (Z.unit.hom ≫ f).hom (1 : k)) (e.trans (hmap.trans e'.symm))

end DefectTQFT.RTDefect

end
