import Canon.AlgebraicTopology.HQFT.Basic
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.SignedChain
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Manifold.Orientation.ModelChange

/-!
# The three-sphere as a cobordism between empty surfaces

* `DefectTQFT.SphereCobordism.xCobordism`: the 3-sphere, charted over the half-space, as an
  X-cobordism from the empty surface to itself.
-/

open CategoryTheory AlgebraicTopology HQFT
open scoped Manifold ContDiff Topology

universe v'

noncomputable section

namespace DefectTQFT.SphereCobordism

open Classical in
/-- The signs of an orientation with respect to the standard basis of the model space. -/
def ofOrientation {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) :
    ManifoldOrientation I M where
  sign m :=
    if @Eq (Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))) (o.toFun m)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
    then 1 else -1
  eventually_coherent x := by
    set b₀ := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
    filter_upwards [o.eventually_sign_mul_det_pos b₀ x, chart_source_mem_nhds H x] with y hy hys
    have hprod := Manifold.det_tangentCoordChange_mul_det (I := I) (x := x) (x₀ := y) hys
      (mem_chart_source H y)
    have hpos : 0 < o.sign b₀ x * o.sign b₀ y * (tangentCoordChange I x y y).det := by
      have h2 : o.sign b₀ x * o.sign b₀ y * (tangentCoordChange I x y y).det *
          (o.sign b₀ y * o.sign b₀ x * (tangentCoordChange I y x y).det) =
          (o.sign b₀ x * o.sign b₀ y) ^ 2 *
            ((tangentCoordChange I y x y).det * (tangentCoordChange I x y y).det) := by
        ring
      rw [hprod, mul_one] at h2
      have h3 : 0 < (o.sign b₀ x * o.sign b₀ y) ^ 2 := by
        have : o.sign b₀ y * o.sign b₀ x ≠ 0 := left_ne_zero_of_mul hy.ne'
        rw [mul_comm]
        positivity
      exact pos_of_mul_pos_left (h2.symm ▸ h3) hy.le
    convert hpos using 2
    simp only [Manifold.Orientation.sign]
    split_ifs <;> simp

theorem toOrientation_ofOrientation {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) :
    (ofOrientation o).toOrientation = o := by
  obtain ⟨f, hf⟩ := o
  simp only [ManifoldOrientation.toOrientation]
  congr 1
  funext m
  simp only [ofOrientation]
  by_cases h : @Eq (Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))) (f m)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation
  · exact (if_pos (if_pos h)).trans h.symm
  · have key : ∀ w b : Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), w = b ∨ w = -b := fun w b =>
      Orientation.eq_or_eq_neg w b (Fintype.card_fin _)
    refine (if_neg fun he => (by decide : (-1 : ℤˣ) ≠ 1) ((if_neg h).symm.trans he)).trans ?_
    exact ((key (f m) _).resolve_left h).symm

/-- The charts of the empty space. -/
@[reducible] def emptyChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty :=
  ChartedSpace.empty _ _

attribute [local instance] emptyChartedSpace

/-- The empty closed surface. -/
def emptySurface : PointedClosedManifold.{0} 2 where
  M := Empty
  orientation := ⟨fun e => e.elim, fun e => e.elim⟩
  basepoints := ∅
  existsUnique_basepoint e := e.elim

instance : IsEmpty emptySurface.M :=
  inferInstanceAs (IsEmpty Empty)

/-- The 3-sphere charted over the half-space. -/
abbrev Sphere : Type :=
  Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The orientation of the sphere, on the charts over the half-space. -/
def orientation : Manifold.Orientation (𝓡∂ 3) Sphere :=
  Manifold.ModelChange.orientation (Manifold.contMDiffOn_expChart 3 1)
    (Manifold.contMDiffOn_expChart_symm 3 1) (Manifold.sphereOrientation 3)

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The sphere with the constant map, a cobordism from the empty surface to itself. -/
def xCobordism : XCobordism.{0} X x 2 where
  W := Sphere
  orientation := ofOrientation orientation
  base₀ := emptySurface
  base₁ := emptySurface
  incl₀ e := isEmptyElim e
  incl₁ e := isEmptyElim e
  isClosedEmbedding₀ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ e := isEmptyElim e
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    rw [Set.range_eq_empty, Set.union_empty]
    exact (ModelWithCorners.Boundaryless.boundary_eq_empty).symm
  orientation₀ e := isEmptyElim e
  orientation₁ e := isEmptyElim e
  charMap := ContinuousMap.const _ x
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ e := isEmptyElim e

/-- The triangulation of the empty surface. -/
def emptyTriangulation : TriangulationB emptySurface.M where
  numVertices := 0
  faces := ∅
  nonempty_of_mem := fun s hs => absurd hs (Set.notMem_empty s)
  down_closed := fun s hs => absurd hs (Set.notMem_empty s)
  singleton_mem := fun v => v.elim0
  toHomeomorph := @Homeomorph.empty _ _ _ _ ⟨fun x => by
    obtain ⟨x, hx⟩ := x
    simp at hx⟩ _

theorem isOfClass_emptyTriangulation : emptyTriangulation.IsOfClass (𝓡 2) 1 :=
  ⟨le_rfl, fun _ hs => absurd hs (Set.notMem_empty _)⟩

/-- The triangulation of the sphere by the boundary of the 4-simplex. -/
def triangulation : TriangulationB Sphere :=
  (Manifold.sphereTriangulation 3).mapHomeomorph (Manifold.ModelChange.homeomorph _ _ _)

/-- The signs of the tetrahedra: those of the boundary of the simplex. -/
def sign : triangulation.Simplex 3 → ℤˣ :=
  (Manifold.sphereTriangulationOrientation 3).sign

/-- The triangulation of the sphere is of class `C¹`. -/
theorem isOfClass_triangulation : triangulation.IsOfClass (𝓡∂ 3) 1 := by
  have h : (Manifold.sphereTriangulation 3).IsOfClass (𝓡 3) 1 :=
    ⟨le_rfl, fun _ hs => ⟨Manifold.sphereTriangulationMap 3,
      fun y _ => Manifold.sphereTriangulationMap_eq y,
      (Manifold.contMDiffOn_sphereTriangulationMap.of_le (by simp)).mono fun _ hw =>
        Manifold.simplexPoint_ne_zero (Manifold.closedFace_subset_simplexBoundary hs hw),
      fun _ hy _ hL _ hv hsum hLv => Manifold.eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
        (fun w _ => Manifold.sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩⟩
  exact h.map_diffeomorph
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)

theorem signedChain_eq_push : triangulation.signedChain sign =
    singularChainPush 3
      ⟨Manifold.ModelChange.homeomorph _ _ _, (Manifold.ModelChange.homeomorph _ _ _).continuous⟩
      (Manifold.sphereTriangulationOrientation 3).singularChain := by
  rw [TriangulationB.Orientation.singularChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [singularChainPush_single]
  rfl

theorem isFundamentalCycle : Manifold.IsFundamentalCycle
    (xCobordism x).orientation.toOrientation (triangulation.signedChain sign) := by
  show Manifold.IsFundamentalCycle (ofOrientation orientation).toOrientation _
  rw [toOrientation_ofOrientation, signedChain_eq_push]
  obtain ⟨hn, hb, hloc⟩ := Manifold.isFundamentalCycle_iff.1
    (Manifold.isFundamentalCycle_sphereTriangulation 3)
  refine Manifold.isFundamentalCycle_iff.2 ⟨hn, ?_, fun y hy => ?_⟩
  · rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (fun z hz => ?_) hb
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact hz.elim
  · obtain ⟨z, rfl⟩ := (Manifold.ModelChange.homeomorph _ _ _).surjective y
    exact Manifold.IsLocalCycleAt.push hn
      ⟨Manifold.ModelChange.homeomorph _ _ _, (Manifold.ModelChange.homeomorph _ _ _).continuous⟩
      BoundarylessManifold.isInteriorPoint hy
      ((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        1).mdifferentiable one_ne_zero z)
      (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation 3) z)
      (fun w hw => (Manifold.ModelChange.homeomorph _ _ _).injective hw)
      (hloc z BoundarylessManifold.isInteriorPoint)

end DefectTQFT.SphereCobordism

end
