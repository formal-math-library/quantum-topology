/-
Models for tests of three-dimensional homotopy quantum field theories: the torus and cylinders.
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.Manifold.CylinderMaps.Affine
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.SingularCohomology.Chains
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Bordism.Extended
import Mathlib.LinearAlgebra.Determinant

/-!
# The torus and its cylinders as X-surfaces and X-cobordisms

* `DefectTQFT.SurfaceModel.torusX`: the flat torus with a constant map.
* `DefectTQFT.SurfaceModel.cylGluing`: two cylinders glue to a cylinder.
-/

noncomputable section

namespace DefectTQFT.SurfaceModel

open scoped Manifold ContDiff Topology
open Set AlgebraicTopology HQFT

universe v

variable {X : Type v} [TopologicalSpace X] (x : X)

/-- The torus `ℝ² / ℤ²` with all chart signs positive and the origin as base point. -/
def torus : PointedClosedManifold.{0} 2 where
  M := Manifold.FlatTorus 2
  orientation :=
    { sign := fun _ => 1
      eventually_coherent := fun p => by
        filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 2) p] with y hy
        rw [Manifold.FlatTorus.tangentCoordChange_eq_id hy (mem_extChartAt_source y)]
        simp }
  basepoints := {(0 : Manifold.FlatTorus 2)}
  existsUnique_basepoint m := by
    have : PreconnectedSpace (Manifold.FlatTorus 2) :=
      inferInstanceAs (PreconnectedSpace (UnitAddTorus (Fin 2)))
    refine ⟨0, ⟨rfl, ?_⟩, fun p hp => hp.1⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

/-- The torus with the constant map to the base point. -/
def torusX : XManifold.{0} X x 2 :=
  { torus with
    charMap := ContinuousMap.const _ x
    charMap_basepoint := fun _ _ => rfl }

/-- The cylinder projects to its X-surface. -/
def cylProj (M : XManifold.{0} X x 2) : C(InstantonFloer.OrientedCylinder.Space 2 M.M, M.M) :=
  ⟨fun p => (Manifold.ProdOverHalfSpace.toProd p).2,
    continuous_snd.comp (Manifold.ModelChange.homeomorph _ _ _).symm.continuous⟩

/-- The two ends of a cylinder are homotopic. -/
theorem map_incl_eq (M : XManifold.{0} X x 2) :
    singularCohomologyB.map ℝ ℝ 1 (⟨M.cylinderCobordism.incl₀,
        M.cylinderCobordism.isClosedEmbedding₀.continuous⟩ :
        C(M.cylinderCobordism.xBase₀.M, M.cylinderCobordism.W)) =
      singularCohomologyB.map ℝ ℝ 1 (⟨M.cylinderCobordism.incl₁,
        M.cylinderCobordism.isClosedEmbedding₁.continuous⟩ :
        C(M.cylinderCobordism.xBase₁.M, M.cylinderCobordism.W)) := by
  let H : C(unitInterval × M.M, InstantonFloer.OrientedCylinder.Space 2 M.M) :=
    ⟨fun p => Manifold.ProdOverHalfSpace.ofProd p,
      (Manifold.ModelChange.homeomorph _ _ _).continuous⟩
  exact singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 ⟨{
    toContinuousMap := H
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩

/-- Restriction to a retract carries a subspace, extended arbitrarily, back to itself. -/
theorem map_comap_retract {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (j : C(A, B))
    (q : C(B, A)) (h : q.comp j = ContinuousMap.id A)
    (L : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)) :
    (L.comap (singularCohomologyB.map ℝ ℝ 1 j)).map (singularCohomologyB.map ℝ ℝ 1 j) = L :=
  Submodule.map_comap_eq_of_surjective (fun a => ⟨singularCohomologyB.map ℝ ℝ 1 q a, by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_id,
      LinearMap.id_apply]⟩) L

/-- The part between the heights `a` and `a + c` of the cylinder, as a map of cylinders. -/
def sub (M : XManifold.{0} X x 2) (a c : ℝ) :
    InstantonFloer.OrientedCylinder.Space 2 M.M → InstantonFloer.OrientedCylinder.Space 2 M.M :=
  M.cylinderData.toDiffeomorph ∘ Manifold.Cylinder.affine a c ∘ M.cylinderData.toDiffeomorph.symm

/-- Halving the segment keeps it inside itself. -/
theorem half_mem (a : ℝ) (ha : a = 0 ∨ a = 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, a + 1 / 2 * t ∈ Icc (0 : ℝ) 1 := by
  rintro t ⟨h0, h1⟩
  rcases ha with rfl | rfl <;> constructor <;> linarith

/-- A half of a cylinder is embedded in it as a closed set. -/
theorem isClosedEmbedding_sub (M : XManifold.{0} X x 2) (a : ℝ) (ha : a = 0 ∨ a = 1 / 2) :
    Topology.IsClosedEmbedding (sub x M a (1 / 2)) :=
  M.cylinderData.toDiffeomorph.toHomeomorph.isClosedEmbedding.comp
    ((Manifold.Cylinder.isClosedEmbedding_affine (by norm_num) (half_mem a ha)).comp
      M.cylinderData.toDiffeomorph.symm.toHomeomorph.isClosedEmbedding)

/-- The inclusion of a half of a cylinder is smooth. -/
theorem contMDiff_sub (M : XManifold.{0} X x 2) (a : ℝ) (ha : a = 0 ∨ a = 1 / 2) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (sub x M a (1 / 2)) :=
  M.cylinderData.toDiffeomorph.contMDiff.comp
    ((Manifold.Cylinder.contMDiff_affine (half_mem a ha)).comp
      M.cylinderData.toDiffeomorph.symm.contMDiff)

/-- The inclusion of a half of a cylinder preserves the orientation. -/
theorem isPreserving_sub (M : XManifold.{0} X x 2) (a : ℝ) (ha : a = 0 ∨ a = 1 / 2) :
    (InstantonFloer.OrientedCylinder.orientation M.orientation).IsPreserving
      (InstantonFloer.OrientedCylinder.orientation M.orientation) (sub x M a (1 / 2)) := by
  intro p
  set t := (Manifold.ProdOverHalfSpace.toProd p).1 with ht
  set m := (Manifold.ProdOverHalfSpace.toProd p).2 with hm
  let h : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun t => projIcc (0 : ℝ) 1 zero_le_one (a + 1 / 2 * t)
  have hsub : sub x M a (1 / 2) = (Manifold.ProdOverHalfSpace.ofProd ∘ Prod.map h id) ∘
      Manifold.ProdOverHalfSpace.toProd := rfl
  have hh : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) h t := by
    have h1 := ((Manifold.Cylinder.contMDiff_affine (M := M.M) (n := 2) (half_mem a ha)).comp
      (contMDiff_const.prodMk contMDiff_id (f := fun _ : Icc (0 : ℝ) 1 => m)))
    exact ((contMDiff_snd.comp h1).mdifferentiableAt (by simp))
  have hval : ∀ w, mfderiv (𝓡∂ 1) (𝓡∂ 1) h t w = (1 / 2 *
      (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign (h t))) • w := fun w => by
    have h2 := mfderiv_prodMap (I := 𝓡 2) (I' := 𝓡∂ 1) (J := 𝓡 2) (J' := 𝓡∂ 1) (p := (m, t))
      (f := (id : M.M → M.M)) mdifferentiableAt_id hh
    have h3 := (Manifold.Cylinder.mfderiv_affine (n := 2) (half_mem a ha) (m, t)
      ((0 : EuclideanSpace ℝ (Fin 2)), w))
    rw [show Manifold.Cylinder.affine (M := M.M) a (1 / 2) = Prod.map id h from rfl, h2] at h3
    exact (Prod.ext_iff.1 h3).2
  have h4 := (hh.prodMap (mdifferentiableAt_id (I := 𝓡 2) (x := m))).hasMFDerivAt
  rw [mfderiv_prodMap hh mdifferentiableAt_id, mfderiv_id] at h4
  have h5 := ((Manifold.ProdOverHalfSpace.hasMFDerivAt_ofProd (m := 2) (Prod.map h id (t, m))).comp
    (t, m) h4).comp p (Manifold.ProdOverHalfSpace.hasMFDerivAt_toProd p)
  rw [hsub, h5.mfderiv]
  have hdet : LinearMap.det ((Manifold.ProdOverHalfSpace.modelEquiv 2).toLinearEquiv.toLinearMap ∘ₗ
      ((show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) (𝓡∂ 1) h t).toLinearMap.prodMap
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)) ∘ₗ
      (Manifold.ProdOverHalfSpace.modelEquiv 2).toLinearEquiv.symm.toLinearMap) =
      1 / 2 * (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign (h t)) := by
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
      show (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
          mfderiv (𝓡∂ 1) (𝓡∂ 1) h t).toLinearMap = (1 / 2 * (IntervalOverPoint.chartSign t *
            IntervalOverPoint.chartSign (h t))) • LinearMap.id from LinearMap.ext hval,
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, pow_one, mul_one]
  have hsign : ∀ q, (((InstantonFloer.OrientedCylinder.sign M.orientation q : ℤˣ) : ℤ) : ℝ) =
      IntervalOverPoint.chartSign (Manifold.ProdOverHalfSpace.toProd q).1 *
        ((M.orientation.sign (Manifold.ProdOverHalfSpace.toProd q).2 : ℤ) : ℝ) := fun q => by
    unfold InstantonFloer.OrientedCylinder.sign IntervalOverPoint.chartSign
    split_ifs <;> simp
  rw [Units.val_mul, Int.cast_mul]
  refine lt_of_lt_of_eq (show (0 : ℝ) < 1 / 2 by norm_num) (Eq.symm ?_)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hsign p)
    (hsign (sub x M a (1 / 2) p))) hdet).trans ?_
  change IntervalOverPoint.chartSign t * ((M.orientation.sign m : ℤ) : ℝ) *
      (IntervalOverPoint.chartSign (h t) * ((M.orientation.sign m : ℤ) : ℝ)) *
      (1 / 2 * (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign (h t))) = 1 / 2
  have hu : ((M.orientation.sign m : ℤ) : ℝ) * ((M.orientation.sign m : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  linear_combination (1 / 2 * (IntervalOverPoint.chartSign t * IntervalOverPoint.chartSign t) *
      (IntervalOverPoint.chartSign (h t) * IntervalOverPoint.chartSign (h t))) * hu +
    (1 / 2 * (IntervalOverPoint.chartSign (h t) * IntervalOverPoint.chartSign (h t))) *
      IntervalOverPoint.chartSign_mul_self t +
    (1 / 2) * IntervalOverPoint.chartSign_mul_self (h t)

/-- The height of a point of a half of a cylinder. -/
theorem toProd_sub (M : XManifold.{0} X x 2) (a : ℝ) (ha : a = 0 ∨ a = 1 / 2)
    (p : InstantonFloer.OrientedCylinder.Space 2 M.M) :
    ((Manifold.ProdOverHalfSpace.toProd (sub x M a (1 / 2) p)).1 : ℝ) =
        a + 1 / 2 * ((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) ∧
      (Manifold.ProdOverHalfSpace.toProd (sub x M a (1 / 2) p)).2 =
        (Manifold.ProdOverHalfSpace.toProd p).2 :=
  ⟨Manifold.Cylinder.coe_affine_snd (half_mem a ha) (_, _), rfl⟩

/-- A point of a cylinder is given by its height and its place on the surface. -/
theorem ext_cyl {M : XManifold.{0} X x 2} {p q : InstantonFloer.OrientedCylinder.Space 2 M.M}
    (h₁ : ((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) = (Manifold.ProdOverHalfSpace.toProd q).1)
    (h₂ : (Manifold.ProdOverHalfSpace.toProd p).2 = (Manifold.ProdOverHalfSpace.toProd q).2) :
    p = q :=
  (Manifold.ModelChange.homeomorph _ _ _).symm.injective (Prod.ext (Subtype.ext h₁) h₂)

/-- The points of a cylinder in one of its halves. -/
theorem range_sub (M : XManifold.{0} X x 2) (a : ℝ) (ha : a = 0 ∨ a = 1 / 2) :
    range (sub x M a (1 / 2)) = {p | a ≤ ((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) ∧
      ((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) ≤ a + 1 / 2} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have h := (Manifold.ProdOverHalfSpace.toProd q).1.2
    have h' := (toProd_sub x M a ha q).1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro hp
    have ht : 2 * (((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    let q : InstantonFloer.OrientedCylinder.Space 2 M.M :=
      Manifold.ProdOverHalfSpace.ofProd (⟨_, ht⟩, (Manifold.ProdOverHalfSpace.toProd p).2)
    refine ⟨q, ?_⟩
    have h1 : ((Manifold.ProdOverHalfSpace.toProd q).1 : ℝ) =
        2 * (((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) - a) := rfl
    have h2 := (toProd_sub x M a ha q).1
    rw [h1] at h2
    exact ext_cyl x (h2.trans (by ring)) ((toProd_sub x M a ha q).2.trans rfl)

/-- The two halves of a cylinder meet in the middle surface. -/
theorem range_sub_inter (M : XManifold.{0} X x 2) :
    range (sub x M 0 (1 / 2)) ∩ range (sub x M (1 / 2) (1 / 2)) =
      range (sub x M 0 (1 / 2) ∘ M.slice ⊤) := by
  rw [range_sub x M 0 (Or.inl rfl), range_sub x M (1 / 2) (Or.inr rfl)]
  ext p
  constructor
  · rintro ⟨⟨-, h1⟩, h2, -⟩
    refine ⟨(Manifold.ProdOverHalfSpace.toProd p).2, ext_cyl x
      ((toProd_sub x M 0 (Or.inl rfl) (M.slice ⊤ _)).1.trans ?_) rfl⟩
    show (0 : ℝ) + 1 / 2 * 1 = _
    linarith
  · rintro ⟨m, rfl⟩
    have h : ((Manifold.ProdOverHalfSpace.toProd (sub x M 0 (1 / 2) (M.slice ⊤ m))).1 : ℝ) =
        1 / 2 :=
      (toProd_sub x M 0 (Or.inl rfl) (M.slice ⊤ m)).1.trans
        (show (0 : ℝ) + 1 / 2 * 1 = 1 / 2 by norm_num)
    exact ⟨⟨le_of_le_of_eq (by norm_num) h.symm, le_of_eq_of_le h (by norm_num)⟩,
      ⟨le_of_eq h.symm, le_of_eq_of_le h (by norm_num)⟩⟩

/-- The two halves cover a cylinder. -/
theorem range_sub_union (M : XManifold.{0} X x 2) :
    range (sub x M 0 (1 / 2)) ∪ range (sub x M (1 / 2) (1 / 2)) = univ := by
  rw [range_sub x M 0 (Or.inl rfl), range_sub x M (1 / 2) (Or.inr rfl)]
  refine eq_univ_of_forall fun p => ?_
  have h := (Manifold.ProdOverHalfSpace.toProd p).1.2
  rcases le_total ((Manifold.ProdOverHalfSpace.toProd p).1 : ℝ) (1 / 2) with h' | h'
  · exact Or.inl ⟨h.1, by linarith⟩
  · exact Or.inr ⟨h', by linarith [h.2]⟩

/-- Two cylinders glue to a cylinder: the halves below and above the height `1 / 2`. -/
def cylGluing (M : XManifold.{0} X x 2) :
    XCobordism.Gluing M.cylinderCobordism M.cylinderCobordism M.cylinderCobordism
      (XManifold.XHomeomorph.refl M) where
  j₀ := sub x M 0 (1 / 2)
  j₁ := sub x M (1 / 2) (1 / 2)
  isClosedEmbedding₀ := isClosedEmbedding_sub x M 0 (Or.inl rfl)
  isClosedEmbedding₁ := isClosedEmbedding_sub x M (1 / 2) (Or.inr rfl)
  contMDiff₀ := contMDiff_sub x M 0 (Or.inl rfl)
  contMDiff₁ := contMDiff_sub x M (1 / 2) (Or.inr rfl)
  isPreserving₀ := isPreserving_sub x M 0 (Or.inl rfl)
  isPreserving₁ := isPreserving_sub x M (1 / 2) (Or.inr rfl)
  glue m := ext_cyl x
    (((toProd_sub x M 0 (Or.inl rfl) (M.slice ⊤ m)).1.trans
      (show (0 : ℝ) + 1 / 2 * 1 = 1 / 2 + 1 / 2 * 0 by norm_num)).trans
      (toProd_sub x M (1 / 2) (Or.inr rfl) (M.slice ⊥ m)).1.symm) rfl
  range_inter := range_sub_inter x M
  range_union := range_sub_union x M
  base₀ := XManifold.XHomeomorph.refl M
  base₁ := XManifold.XHomeomorph.refl M
  incl₀_comp m := ext_cyl x
    ((toProd_sub x M 0 (Or.inl rfl) (M.slice ⊥ m)).1.trans
      (show (0 : ℝ) + 1 / 2 * 0 = 0 by norm_num)) rfl
  incl₁_comp m := ext_cyl x
    ((toProd_sub x M (1 / 2) (Or.inr rfl) (M.slice ⊤ m)).1.trans
      (show (1 / 2 : ℝ) + 1 / 2 * 1 = 1 by norm_num)) rfl
  charMap₀ p := congrArg M.charMap (toProd_sub x M 0 (Or.inl rfl) p).2
  charMap₁ p := congrArg M.charMap (toProd_sub x M (1 / 2) (Or.inr rfl) p).2

/-- Every line of the first cohomology of the flat torus is Lagrangian. -/
theorem isLagrangian_flatTorus_line {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hu : u ≠ 0) : BordismB.flatTorus.IsLagrangianB (Submodule.span ℝ {u}) :=
  ⟨_, BordismB.isIntersectionForm_flatTorus_periodForm ℝ,
    Manifold.FlatTorus.isLagrangian_periodForm_span_singleton hu⟩

/-- The sum of the two winding classes of the torus is not zero. -/
theorem windingSum_ne_zero :
    Manifold.FlatTorus.windingClassOne ℝ + Manifold.FlatTorus.windingClassTwo ℝ ≠ 0 := fun h => by
  have h1 := congrArg (Manifold.FlatTorus.periodOne ℝ) h
  rw [map_add, Manifold.FlatTorus.periodOne_windingClassOne,
    Manifold.FlatTorus.periodOne_windingClassTwo, map_zero, add_zero] at h1
  exact one_ne_zero h1

end DefectTQFT.SurfaceModel

end
