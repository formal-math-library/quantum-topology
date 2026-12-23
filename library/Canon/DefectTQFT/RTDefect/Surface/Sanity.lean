import Canon.Bordism.Extended.Sanity
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.DefectTQFT.Bord.CylinderComp
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.SingleLine
import Canon.Lemmas.DefectTQFT.Orbifold.SquaredTriangulation
import Canon.Lemmas.DefectTQFT.RTDefect.CircleWall
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.Lemmas.DefectTQFT.RTDefect.SphereSurface
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSmooth
import Canon.Lemmas.DefectTQFT.RTDefect.SurfaceCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.WallData
import Canon.Lemmas.FurtherTheory.RTDefect.PiercedSurface
import Canon.Lemmas.FurtherTheory.RTDefect.Retriangulated
import Canon.Lemmas.FurtherTheory.RTDefect.StarSurface
import Canon.Lemmas.FurtherTheory.RTDefect.TorusWallSurface
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# Tests for defect surfaces and cobordisms

* The round sphere, triangulated by a tetrahedron in one region, is a defect surface; with the
  orientations of its strata reversed the complex does not triangulate the oriented sphere, and
  with edges that leave a vertex with velocity zero it does not either.
* The torus with a wall along a circle is a defect surface for every line of its first
  cohomology, for neither the zero subspace nor the whole of it; different lines give different
  defect surfaces over one triangulated decorated torus.
* Triangulations are harmless: cobordisms that differ in the triangulation alone give one morphism,
  and a subdivided surface is isomorphic to the old one by cylinders of weight zero, through which
  the cobordisms of the one are those of the other.
* So an edge can be cut at a new vertex, as for the divided sphere cut on its wall.
* The space of the complex of a defect surface or cobordism is homeomorphic to the manifold, so
  the tetrahedral sphere is the complex of no defect surface on the torus.
* Cylinders compose by the weight rule: over one surface the weights add, and on the torus
  through three different lines they add with the correction `1`.
* A listing has one sign, and exchanging two vertices of a triangle of the sphere changes it.
* The simplices of a defect surface are those of its complex, and its complex is recovered from
  the triangulation.
* The sphere divided by a circle of wall is a defect surface, and the 3-sphere divided by a
  spherical wall a defect cobordism of every weight with two regions and a wall.
* Numbering the vertices of the triangulation otherwise is harmless, also for the cobordisms;
  giving the names of the tetrahedral sphere by an odd permutation is not.
* Every defect surface has its cylinder, of every weight, as a defect cobordism.
* A line without walls pierces every defect surface in the vertices of its region, so the sphere in
  two points of opposite sign, and runs through the cylinders.
* A defect cobordism puts the vertices named on its ends at the points of those vertices in the
  surfaces, and each point of an end is a point of its triangulation; so no cobordism out of the
  sphere with three names moved puts the names of the sphere itself at its incoming end.
* The empty surface is a defect surface, and the bordisms without points between it and itself
  are defect cobordisms of every weight.
-/

noncomputable section

universe u

namespace DefectTQFT.RTDefect.SurfaceSanity

open scoped Manifold
open Finset AbstractSimplicialComplex

variable {D : DefectData.{u} 3}

/-- A listing of vertices has at most one sign. -/
theorem hasSimplexSign_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] (T : TriangulationB X) (o : Manifold.Orientation I X)
    {d : ℕ} (a : Fin (d + 1) → Fin T.numVertices) {ε ε' : ℤˣ} (h : HasSimplexSign T o a ε)
    (h' : HasSimplexSign T o a ε') : ε = ε' := by
  have key : ¬ (T.IsPositiveOrdering o a ∧ T.IsPositiveOrdering (-o) a) := by
    rintro ⟨⟨-, _, F, hF, hFp⟩, ⟨-, _, G, hG, hGp⟩⟩
    obtain rfl : G = F := funext fun t => (hG t).trans (hF t).symm
    obtain ⟨t⟩ : Nonempty (TriangulationB.openSimplex d) := by
      refine ⟨WithLp.toLp 2 fun _ => 1 / (d + 1 : ℝ), fun i => ?_, ?_⟩
      · show (0 : ℝ) < 1 / (d + 1)
        positivity
      · show ∑ _i : Fin d, (1 / (d + 1 : ℝ)) < 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
          div_lt_one (by positivity)]
        linarith
    exact (hFp t).not_neg (hGp t)
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · exact absurd ⟨h, h'⟩ key
  · exact absurd ⟨h', h⟩ key
  · rfl

/-- On the sphere the listing `1, 2, 3` of the triangle without the vertex `0` is positive and
`1, 3, 2` negative. -/
theorem hasSimplexSign_sphere :
    HasSimplexSign (Manifold.sphereTriangulation 2) (Manifold.sphereOrientation 2)
        (![1, 2, 3] : Fin 3 → Fin 4) 1 ∧
      HasSimplexSign (Manifold.sphereTriangulation 2) (Manifold.sphereOrientation 2)
        (![1, 3, 2] : Fin 3 → Fin 4) (-1) :=
  ⟨((Set.ext_iff.1 (Manifold.setOf_isPositiveOrdering_sphereTriangulation
      (Manifold.sphereOrientation 2) (π := id) Function.injective_id (Φ := id)
      (fun _ _ => Iff.rfl) (Homeomorph.refl _) fun _ => rfl)) _).2
      ⟨by decide, by simp only [Manifold.facetDet]; decide⟩,
    isPositiveOrdering_neg_sphere (by decide) (by simp only [Manifold.facetDet]; decide)⟩

/-- The sphere is a defect surface for every label of regions, with four vertices, each in the
region. -/
theorem sphere_example (r : D.Label 3) :
    Nonempty (sphereDefectSurface r).surface.carrier ∧
      (sphereDefectSurface r).triangulation.numVertices = 4 ∧
      ∀ a, (sphereDefectSurface r).shape.complex.label {(sphereDefectSurface r).vertex a} =
        some ⟨3, r⟩ := by
  refine ⟨(⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩ :
    Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)), rfl, fun a => ?_⟩
  change (tetrahedronComplex r).label {2 * (a : ℕ)} = _
  rw [label_tetrahedron, if_pos]
  have ha : (a : ℕ) < 4 := a.2
  interval_cases (a : ℕ) <;> decide

/-- The tetrahedron in one region triangulates the oriented round sphere. -/
theorem isRealisation_sphere (r : D.Label 3) :
    IsRealisation (tetrahedronComplex r) (Manifold.sphereTriangulation 2)
      (fun a => 2 * (a : ℕ)) (Manifold.sphereOrientation 2) 2 :=
  (sphereDefectSurface r).isRealisation

/-- The standard orientation is the one that counts: with the names `0, 2, 4, 6` in the order of
the vertices the tetrahedral round sphere is a defect surface. -/
theorem standard_sphere_example (r : D.Label 3) :
    ∃ S : DefectSurface D, S.toExtendedSurface = BordismB.StereoSphere.extended ∧
      S.shape = sphereObj r ∧ S.triangulation ≍ Manifold.sphereTriangulation 2 ∧
      S.vertex ≍ fun a : Fin 4 => 2 * (a : ℕ) :=
  ⟨sphereDefectSurface r, rfl, rfl, HEq.rfl, HEq.rfl⟩

/-- With all strata reversed the tetrahedron does not triangulate the oriented sphere. -/
theorem not_isRealisation_reverse (r : D.Label 3) :
    ¬ IsRealisation (tetrahedronComplex r).reverse (Manifold.sphereTriangulation 2)
      (fun a => 2 * (a : ℕ)) (Manifold.sphereOrientation 2) 2 := by
  intro h
  have hl : (tetrahedronComplex r).label ({2, 4, 6} : Finset ℕ) = some ⟨3, r⟩ := by
    rw [label_tetrahedron, if_pos (by decide)]
  have hsign := h.2.2.2.2 (![1, 2, 3] : Fin 3 → Fin 4) (by
      intro i j hij
      change 2 * (((![1, 2, 3] : Fin 3 → Fin 4) i : Fin 4) : ℕ) <
        2 * (((![1, 2, 3] : Fin 3 → Fin 4) j : Fin 4) : ℕ)
      revert i j
      decide) (by
      exact Manifold.image_mem_simplexBoundary (n := 2) (s := (![1, 2, 3] : Fin 3 → Fin 4))
        (by decide))
  have himg : (Finset.univ.image ((fun a : Fin 4 => 2 * (a : ℕ)) ∘ (![1, 2, 3] : Fin 3 → Fin 4))) =
      ({2, 4, 6} : Finset ℕ) := by decide
  have e : (tetrahedronComplex r).reverse.orient ({2, 4, 6} : Finset ℕ) = -1 := by
    rw [StratifiedComplex.orient_reverse ⟨_, hl, rfl⟩]
    rw [show (tetrahedronComplex r).orient ({2, 4, 6} : Finset ℕ) = _ from
      orient_joinSphere_empty r (c := 1) (by norm_num) (by decide) (by decide)]
    decide
  have := hasSimplexSign_unique _ _ _ hsign hasSimplexSign_sphere.1
  change (tetrahedronComplex r).reverse.orient _ = 1 at this
  rw [show (tetrahedronComplex r).reverse.orient _ = -1 from himg.symm ▸ e] at this
  exact absurd this (by decide)

/-- So the reversed tetrahedron on the round sphere is no defect surface. -/
theorem not_exists_reversed_sphere (r : D.Label 3) :
    ¬ ∃ (X : DefectObj D) (_ : X.complex = (tetrahedronComplex r).reverse),
      IsRealisation X.complex (Manifold.sphereTriangulation 2) (fun a => 2 * (a : ℕ))
        (Manifold.sphereOrientation 2) 2 := fun ⟨_, hX, h⟩ =>
  not_isRealisation_reverse r (hX ▸ h)

/-- The signs of the triangles count on a defect surface: none is the round sphere with the
reversed tetrahedron. -/
theorem not_exists_reversed_sphereSurface (r : D.Label 3) :
    ¬ ∃ S : DefectSurface D, S.toExtendedSurface = BordismB.StereoSphere.extended ∧
      S.shape.complex = (tetrahedronComplex r).reverse ∧
      S.triangulation ≍ Manifold.sphereTriangulation 2 ∧
      S.vertex ≍ fun a : Fin 4 => 2 * (a : ℕ) := by
  rintro ⟨⟨E, X, T, w, hR⟩, hE, hX, hT, hv⟩
  dsimp only at hE hX
  subst hE
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq hv
  exact not_isRealisation_reverse r (hX ▸ hR)

/-- A triangulation has to be `C¹` up to the boundary of its simplices: the tetrahedron does not
triangulate the round sphere by edges that leave their first vertices with velocity zero. -/
theorem not_isRealisation_squared (r : D.Label 3) :
    ¬ IsRealisation (tetrahedronComplex r) (squared (Manifold.sphereTriangulation 2))
      (fun a : Fin 4 => 2 * (a : ℕ)) (Manifold.sphereOrientation 2) 2 := fun h =>
  not_isOfClass_squared (isRealisation_sphere r).1
    ⟨({0, 1} : Finset (Fin 4)), ((isRealisation_sphere r).2.2.1 _).2 (by
      rw [StratifiedComplex.mem_faces, label_tetrahedron, if_pos (by decide)]; rfl), rfl⟩ h.1

/-- The names of the vertices of a defect surface are exactly the vertices of its complex. -/
theorem vertices_eq (S : DefectSurface D) : S.shape.complex.vertices = Set.range S.vertex := by
  obtain ⟨-, -, hfaces, hrange, -⟩ := S.isRealisation
  refine Set.Subset.antisymm (fun v hv => hrange _ hv (Finset.mem_singleton_self v)) ?_
  rintro _ ⟨a, rfl⟩
  have := (hfaces {a}).1 (S.triangulation.singleton_mem a)
  rwa [Finset.image_singleton] at this

/-- The names of the vertices of a defect cobordism are exactly the vertices of its complex. -/
theorem vertices_eq_cobordism {S S' : DefectSurface D} (M : DefectCobordism S S') :
    M.shape.complex.vertices = Set.range M.vertex := by
  obtain ⟨-, -, hfaces, hrange, -⟩ := M.isRealisation
  refine Set.Subset.antisymm (fun v hv => hrange _ hv (Finset.mem_singleton_self v)) ?_
  rintro _ ⟨a, rfl⟩
  have := (hfaces {a}).1 (M.triangulation.singleton_mem a)
  rwa [Finset.image_singleton] at this

/-- A circle of the wall `x` from the region `a` to the region `b` divides the sphere into a
triangle in `a` and three in `b`. -/
theorem divided_sphere_example {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere a b)) :
    (dividedSphereSurface hx).toExtendedSurface = (sphereDefectSurface a).toExtendedSurface ∧
      (dividedSphereSurface hx).shape.complex.label {0, 2} = some ⟨2, x⟩ ∧
      (dividedSphereSurface hx).shape.complex.label {0, 2, 4} = some ⟨3, a⟩ ∧
      (dividedSphereSurface hx).shape.complex.label {0, 2, 6} = some ⟨3, b⟩ := by
  have h : dividedTetrahedron.label {0, 2} = some wallShade ∧
      dividedTetrahedron.label {0, 2, 4} = some (regionShade false) ∧
      dividedTetrahedron.label {0, 2, 6} = some (regionShade true) := by decide +kernel
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    simp [dividedSphereSurface, dividedSphereObj, StratifiedComplex.mapLabel, h.1, h.2.1, h.2.2,
      shadeMap]

/-- The 3-sphere with a spherical wall is a defect cobordism of every weight from the empty surface
to itself: it has six vertices, a wall on its equator and regions on both of its sides. -/
theorem divided_cobordism_example {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere a b))
    (n : ℤ) :
    Nonempty (wallCobordism hx n).toExtendedBordismB.toBordismB.carrier ∧
      (wallCobordism hx n).weight = n ∧
      (wallCobordism hx n).triangulation.numVertices = 6 ∧
      (wallCobordism hx n).shape.complex.label {0, 2, 4} = some ⟨2, x⟩ ∧
      (wallCobordism hx n).shape.complex.label {0, 2, 4, 10} = some ⟨3, a⟩ ∧
      (wallCobordism hx n).shape.complex.label {0, 2, 4, 8} = some ⟨3, b⟩ := by
  have h : (shadedSphere true).label {0, 2, 4} = some wallShade ∧
      (shadedSphere true).label {0, 2, 4, 10} = some (regionShade false) ∧
      (shadedSphere true).label {0, 2, 4, 8} = some (regionShade true) := by decide +kernel
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact (⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩ :
      Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  all_goals
    simp [wallCobordism, shadedCobordism, wallBordism, StratifiedComplex.mapLabel, h.1, h.2.1,
      h.2.2, shadeMap]

/-- For a single wall with one region on both sides these are examples. -/
theorem exists_stratified_example :
    (∃ S : DefectSurface wallData, S.shape.complex.label {0, 2} = some ⟨2, wallData.wall⟩) ∧
      ∃ M : DefectCobordism (emptyDefectSurface wallData) (emptyDefectSurface wallData),
        M.shape.complex.label {0, 2, 4} = some ⟨2, wallData.wall⟩ :=
  ⟨⟨_, (divided_sphere_example wallData.adjacency_wall).2.1⟩,
    ⟨_, (divided_cobordism_example wallData.adjacency_wall 0).2.2.2.1⟩⟩

/-- The surface without points and its cylinders of every weight. -/
theorem empty_example (n : ℤ) :
    (emptyDefectSurface D).toExtendedSurface = BordismB.ExtendedSurface.empty ∧
      (emptyCylinder (D := D) n).weight = n :=
  ⟨rfl, rfl⟩

/-- Numbering the vertices of the triangulation of a defect surface otherwise, with their names,
gives a defect surface with the same surface and complex and the same point at each name. -/
theorem renumber_example (S : DefectSurface D)
    (σ : Fin S.triangulation.numVertices ≃ Fin S.triangulation.numVertices) :
    IsRealisation S.shape.complex (DefectTQFT.reindex S.triangulation σ)
        (fun x => S.vertex (σ.symm x)) S.surface.orientation 2 ∧
      ∀ (y : S.triangulation.complex.stdRealization)
        (y' : (DefectTQFT.reindex S.triangulation σ).complex.stdRealization),
        (∀ i, y'.1 (σ i) = y.1 i) →
          (DefectTQFT.reindex S.triangulation σ).toHomeomorph y' =
            S.triangulation.toHomeomorph y := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.isRealisation
  exact ⟨triangulates_reindex σ h1 h2 h3 h4 h5, DefectTQFT.reindex_apply _ σ⟩

/-- The same surface with the vertices of its triangulation numbered otherwise. -/
abbrev renumbered (S : DefectSurface D)
    (σ : Fin S.triangulation.numVertices ≃ Fin S.triangulation.numVertices) : DefectSurface D where
  toExtendedSurface := S.toExtendedSurface
  shape := S.shape
  triangulation := DefectTQFT.reindex S.triangulation σ
  vertex x := S.vertex (σ.symm x)
  isRealisation := (renumber_example S σ).1

/-- A point of the renumbered triangulation is one of the triangulation, its coordinates
renumbered. -/
theorem exists_point_renumbered (S : DefectSurface D)
    (σ : Fin S.triangulation.numVertices ≃ Fin S.triangulation.numVertices)
    (y : (DefectTQFT.reindex S.triangulation σ).complex.stdRealization) :
    ∃ y₀ : S.triangulation.complex.stdRealization, ∀ i, y₀.1 i = y.1 (σ i) := by
  obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 y.2
  have h1 := ((renumber_example S σ).1.2.2.1 s).1 hs
  have h2 : (s.image σ.symm) ∈ S.triangulation.faces :=
    (S.isRealisation.2.2.1 _).2 (by
      have key : ∀ t : Finset (Fin S.triangulation.numVertices),
          (t.image σ.symm).image S.vertex = t.image (fun x => S.vertex (σ.symm x)) :=
        fun _ => Finset.image_image
      exact (congrArg (· ∈ S.shape.complex.faces) (key s)).mpr h1)
  refine ⟨⟨fun i => y.1 (σ i), Set.mem_iUnion₂.2 ⟨_, h2,
    ⟨⟨fun i => hy.1.1 _, ((Equiv.sum_comp σ y.1)).trans hy.1.2⟩, fun i hi => hy.2 _
        fun hs' => hi ?_⟩⟩⟩,
    fun i => rfl⟩
  exact Finset.mem_image.2 ⟨σ i, hs', σ.symm_apply_apply i⟩

/-- The numbering is harmless: the defect cobordisms out of a surface are, with the same manifold,
weight and decorated bordism, those out of the surface numbered otherwise. -/
theorem exists_cobordism_renumbered (S T : DefectSurface D)
    (σ : Fin S.triangulation.numVertices ≃ Fin S.triangulation.numVertices)
    (M : DefectCobordism S T) :
    ∃ M' : DefectCobordism (renumbered S σ) T,
      M'.toExtendedBordismB = M.toExtendedBordismB ∧ M'.shape = M.shape ∧
        M'.weight = M.weight := by
  refine ⟨{ toExtendedBordismB := M.toExtendedBordismB
            shape := M.shape
            triangulation := M.triangulation
            vertex := M.vertex
            isRealisation := M.isRealisation
            in_compat := fun y z h => ?_
            out_compat := M.out_compat }, rfl, rfl, rfl⟩
  obtain ⟨y₀, hy⟩ := exists_point_renumbered S σ y
  have hy₀ := (renumber_example S σ).2 y₀ y fun i => (hy i).symm
  exact (M.in_compat y₀ z fun i j hj => (h (σ i) j (hj.trans
    (congrArg M.shape.inMap (congrArg S.vertex (σ.symm_apply_apply i).symm)))).trans
      (hy i).symm).trans (congrArg M.toBordismB.inEnd hy₀.symm)

/-- Re-triangulating is harmless: when an edge of a defect surface is cut at a new vertex, and
the new vertex is modelled on the data, there is a defect surface on the same extended surface
with the cut complex, an equivalent one, in which each point of the complex keeps its place. -/
theorem retriangulated_example (S : DefectSurface D) {p q w : ℕ} (hpq : p ≠ q)
    (hw : w ∉ S.shape.complex.vertices) (hedge : {p, q} ∈ S.shape.complex.faces)
    (hm : StratifiedComplex.IsModelledAt D.adjacency (S.shape.complex.starEdge p q w) w) :
    ∃ (T : TriangulationB S.surface.carrier) (v : Fin T.numVertices → ℕ)
      (X : DefectObj D) (h : IsRealisation (S.shape.complex.starEdge p q w) T v
        S.surface.orientation 2),
      X.complex = S.shape.complex.starEdge p q w ∧
      T.numVertices = S.triangulation.numVertices + 1 ∧
      S.shape.complex.Equivalent (S.shape.complex.starEdge p q w) ∧
      (∃ S' : DefectSurface D, S'.toExtendedSurface = S.toExtendedSurface ∧ S'.shape = X) ∧
      ∀ z : S.shape.complex.Space,
        FieldTheoryResults.RTDefect.realise h
            ((StratifiedComplex.isoStarEdge hpq hw hedge).toHomeomorph z) =
          FieldTheoryResults.RTDefect.surfaceSpace S z := by
  obtain ⟨T, v, h, hn, hz⟩ := FurtherTheory.RTDefect.exists_realise_starEdge S hpq hw hedge
  refine ⟨T, v, ⟨S.shape.complex.starEdge p q w, fun k hk => ?_⟩, h, rfl, hn,
    ⟨StratifiedComplex.isoStarEdge hpq hw hedge⟩,
    ⟨{ toExtendedSurface := S.toExtendedSurface, shape := _, triangulation := T, vertex := v
       isRealisation := h }, rfl, rfl⟩, hz⟩
  by_cases hkw : k = w
  · exact hkw ▸ hm
  · refine FurtherTheory.RTDefect.isModelledAt_starEdge hpq hw hedge hkw (S.shape.isModelled k ?_)
    have hk' := StratifiedComplex.mem_vertexFinset.2 hk
    rw [StratifiedComplex.vertexFinset_starEdge hpq hw hedge] at hk'
    exact StratifiedComplex.mem_vertexFinset.1 ((Finset.mem_insert.1 hk').resolve_left hkw)

/-- So the divided sphere has a defect surface of five vertices, cut on its wall, with the same
extended surface and an equivalent complex. -/
theorem retriangulated_divided_sphere {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere a b)) :
    ∃ S : DefectSurface D,
      S.toExtendedSurface = (dividedSphereSurface hx).toExtendedSurface ∧
      (dividedSphereSurface hx).shape.complex.Equivalent S.shape.complex ∧
      S.shape.complex.label {0, 8} = some ⟨2, x⟩ ∧ S.shape.complex.label {0, 2} = none := by
  have h : dividedTetrahedron.label {0, 2} = some wallShade ∧
      dividedTetrahedron.label {8} = none := by decide +kernel
  have hedge : ({0, 2} : Finset ℕ) ∈ (dividedSphereSurface hx).shape.complex.faces := by
    simp [dividedSphereSurface, dividedSphereObj, StratifiedComplex.mem_faces,
      StratifiedComplex.mapLabel, h.1]
  have hw : 8 ∉ (dividedSphereSurface hx).shape.complex.vertices := by
    simp [dividedSphereSurface, dividedSphereObj, StratifiedComplex.vertices,
      StratifiedComplex.mem_faces, StratifiedComplex.mapLabel, h.2]
  obtain ⟨_, _, _, _, hX, -, he, ⟨S, hS, rfl⟩, -⟩ :=
    retriangulated_example (dividedSphereSurface hx) (p := 0) (q := 2) (by decide) hw hedge
      (FurtherTheory.RTDefect.isModelledAt_dividedTetrahedron_midpoint hx)
  refine ⟨S, hS, hX ▸ he, ?_, ?_⟩ <;>
    rw [hX, StratifiedComplex.label_starEdge, StratifiedComplex.starLabel]
  · rw [if_neg (by decide), show StratifiedComplex.starParent 0 2 8 ({0, 8} : Finset ℕ) = {0, 2}
      from by decide]
    exact (divided_sphere_example hx).2.1
  · exact if_pos subset_rfl

/-- With two names exchanged the tetrahedron does not triangulate the oriented sphere. -/
theorem not_isRealisation_swap (r : D.Label 3) :
    ¬ IsRealisation (tetrahedronComplex r) (Manifold.sphereTriangulation 2)
      (fun a => 2 * (Equiv.swap (2 : Fin 4) 3 a : ℕ)) (Manifold.sphereOrientation 2) 2 := by
  intro h
  have hsign := h.2.2.2.2 (![1, 3, 2] : Fin 3 → Fin 4) (by
      intro i j hij
      change 2 * ((Equiv.swap (2 : Fin 4) 3 ((![1, 3, 2] : Fin 3 → Fin 4) i) : Fin 4) : ℕ) <
        2 * ((Equiv.swap (2 : Fin 4) 3 ((![1, 3, 2] : Fin 3 → Fin 4) j) : Fin 4) : ℕ)
      revert i j
      decide)
    (Manifold.image_mem_simplexBoundary (n := 2) (s := (![1, 3, 2] : Fin 3 → Fin 4)) (by decide))
  have himg : Finset.univ.image ((fun a : Fin 4 => 2 * (Equiv.swap (2 : Fin 4) 3 a : ℕ)) ∘
      (![1, 3, 2] : Fin 3 → Fin 4)) = ({2, 4, 6} : Finset ℕ) := by decide
  have e : (tetrahedronComplex r).orient ({2, 4, 6} : Finset ℕ) = 1 := by
    refine (orient_joinSphere_empty r (c := 1) (by norm_num) (by decide) (by decide)).trans ?_
    decide
  have := hasSimplexSign_unique _ _ _ (himg ▸ hsign) hasSimplexSign_sphere.2
  rw [e] at this
  exact absurd this (by decide)

/-- Every defect surface has its cylinder, of every weight, as a defect cobordism. -/
theorem cylinder_example (S : DefectSurface D) (N : ℤ) :
    ∃ M : DefectCobordism S S, M.toExtendedBordismB = ⟨BordismB.cylinder S.surface, N⟩ ∧
      M.shape = DefectBordism.cylinder S.shape := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.isRealisation
  obtain ⟨T, w, hT, hin, hout⟩ :=
    exists_cylinderTriangulation S.surface S.shape S.triangulation S.vertex h1 h2 h3 h4 h5
  exact ⟨{ toExtendedBordismB := ⟨BordismB.cylinder S.surface, N⟩
           shape := DefectBordism.cylinder S.shape
           triangulation := T
           vertex := w
           isRealisation := hT
           in_compat := hin
           out_compat := hout }, rfl, rfl⟩

/-- A line without walls in a region pierces every defect surface at each vertex of this region, in
a positive or a negative point: the vertex is put on the line and the rest stays. -/
theorem exists_pierced (A : AdjacencyReading D) {x : D.Label 1} {r : D.Label 3}
    (hx : A.fold x = .inl r) (S : DefectSurface D) {v : ℕ}
    (hv : S.shape.complex.label {v} = some ⟨3, r⟩) (ε : ℤˣ) :
    ∃ S' : DefectSurface D, S'.toExtendedSurface = S.toExtendedSurface ∧
      S'.shape.complex.label {v} = some ⟨1, x⟩ ∧ S'.shape.complex.orient {v} = ε ∧
      ∀ u ≠ {v}, S'.shape.complex.label u = S.shape.complex.label u ∧
        S'.shape.complex.orient u = S.shape.complex.orient u :=
  FurtherTheory.RTDefect.exists_pierced x A hx S hv ε

/-- The sphere pierced by a line that leaves it in one vertex and enters it in another is a defect
surface, and its cylinders are defect cobordisms with two segments of the line. -/
theorem pierced_sphere_example (A : AdjacencyReading D) {x : D.Label 1} {r : D.Label 3}
    (hx : A.fold x = .inl r) (N : ℤ) :
    ∃ (S : DefectSurface D) (M : DefectCobordism S S),
      S.toExtendedSurface = BordismB.StereoSphere.extended ∧
      (S.shape.complex.label {0} = some ⟨1, x⟩ ∧ S.shape.complex.orient {0} = 1) ∧
      (S.shape.complex.label {2} = some ⟨1, x⟩ ∧ S.shape.complex.orient {2} = -1) ∧
      S.shape.complex.label {4} = some ⟨3, r⟩ ∧ M.weight = N ∧
      M.shape.complex.label {3 * 0, 3 * 0 + 1} = some ⟨1, x⟩ ∧
      M.shape.complex.label {3 * 2, 3 * 2 + 1} = some ⟨1, x⟩ := by
  have hl : ∀ v < 4, (sphereDefectSurface r).shape.complex.label {2 * v} = some ⟨3, r⟩ :=
    fun v hv => (sphere_example r).2.2 ⟨v, hv⟩
  obtain ⟨S₁, h₁, hl₁, ho₁, hs₁⟩ := exists_pierced A hx (sphereDefectSurface r) (hl 0 (by decide)) 1
  obtain ⟨S₂, h₂, hl₂, ho₂, hs₂⟩ := exists_pierced A hx S₁
    ((hs₁ {2} (by decide)).1.trans (hl 1 (by decide))) (-1)
  obtain ⟨M, hM, hMs⟩ := cylinder_example S₂ N
  have h0 : S₂.shape.complex.label {0} = some ⟨1, x⟩ := (hs₂ {0} (by decide)).1.trans hl₁
  have hseg : ∀ v, M.shape.complex.label {3 * v, 3 * v + 1} = S₂.shape.complex.label {v} :=
    fun v => by
      rw [hMs]
      refine (if_pos ?_).trans (congrArg _ ?_)
      · simp
        omega
      · ext
        simp
        omega
  refine ⟨S₂, M, h₂.trans h₁, ⟨h0, (hs₂ {0} (by decide)).2.trans ho₁⟩, ⟨hl₂, ho₂⟩,
    (hs₂ {4} (by decide)).1.trans ((hs₁ {4} (by decide)).1.trans (hl 2 (by decide))),
    congrArg (·.weight) hM, ?_, ?_⟩
  · exact (hseg 0).trans h0
  · exact (hseg 2).trans hl₂

/-- For a single line in a single region there are such a sphere and such cylinders. -/
theorem exists_line_example :
    ∃ (S : DefectSurface SingleLine.line) (M : DefectCobordism S S),
      S.shape.complex.label {0} = some ⟨1, ()⟩ ∧ M.shape.complex.label {0, 1} = some ⟨1, ()⟩ := by
  obtain ⟨A⟩ := exists_adjacencyReading SingleLine.line
  have hA : A.fold () = .inl () := by
    rcases h : A.fold () with u | c
    · rfl
    · refine absurd ?_ (A.fold_chain _ _ h).1
      induction c using Cycle.induction_on with
      | nil => rfl
      | cons a _ _ => exact a.1.elim
  obtain ⟨S, M, -, h, -, -, -, h', -⟩ := pierced_sphere_example A hA 0
  exact ⟨S, M, h.1, h'⟩

section Retriangulation

open CategoryTheory
open FieldTheoryResults.RTDefect (realise surfaceSpace bordismSpace)

/-- The triangulation of a cobordism is harmless.  If a map `φ` of the manifolds of two defect
cobordisms from `S` to `T`, the identity on both ends, is in their triangulations a piecewise linear
isomorphism `e` of the decorated complexes, then the cobordisms give one morphism. -/
theorem toHom_eq_of_retriangulation {S T : DefectSurface D} (M M' : DefectCobordism S T)
    (φ : M'.toBordismB.carrier → M.toBordismB.carrier)
    (hin : ∀ y, φ (M'.toBordismB.inEnd y) = M.toBordismB.inEnd y)
    (hout : ∀ y, φ (M'.toBordismB.outEnd y) = M.toBordismB.outEnd y)
    (e : StratifiedComplex.Iso M'.shape.complex M.shape.complex)
    (he : ∀ x, φ (bordismSpace M' x) = bordismSpace M (e.toHomeomorph x)) :
    M'.shape.toHom = M.shape.toHom :=
  FurtherTheory.RTDefect.IsRetriangulation.toHom_eq ⟨φ, e, hin, hout, he⟩

/-- The triangulation of a surface is harmless.  Let `N` subdivide the complex of the defect surface
`S`, every point keeping its place in the surface, and let `S'` be the surface triangulated by `N`.
Then the cylinder, of weight `0`, carries defect cobordisms `U` from `S'` to `S` and `V` back that
are inverse to each other.  If `M'` is a cobordism `M` out of `S` triangulated so as to start at
`S'`, then `M'` is `U` followed by `M`. -/
theorem exists_change_of_triangulation (S : DefectSurface D) {N : DefectObj D}
    {T : TriangulationB S.surface.carrier} {v : Fin T.numVertices → ℕ}
    (h : IsRealisation N.complex T v S.surface.orientation 2)
    (e : StratifiedComplex.Iso N.complex S.shape.complex) {g : ℕ → ℕ → ℝ}
    (he : ∀ x, (e.toHomeomorph x).1 = N.complex.evalAt g x)
    (hS : ∀ x, realise h x = surfaceSpace S (e.toHomeomorph x)) :
    let S' : DefectSurface D := { toExtendedSurface := S.toExtendedSurface, shape := N,
                                  triangulation := T, vertex := v, isRealisation := h }
    ∃ (U : DefectCobordism S' S) (V : DefectCobordism S S'),
      U.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩ ∧
      V.toExtendedBordismB = ⟨BordismB.cylinder S.surface, 0⟩ ∧
      U.shape.toHom ≫ V.shape.toHom = 𝟙 N ∧ V.shape.toHom ≫ U.shape.toHom = 𝟙 S.shape ∧
      ∀ (K : DefectSurface D) (M : DefectCobordism S K) (M' : DefectCobordism S' K)
        (φ : M'.toBordismB.carrier → M.toBordismB.carrier)
        (i : StratifiedComplex.Iso M'.shape.complex M.shape.complex),
        (∀ y, φ (M'.toBordismB.inEnd y) = M.toBordismB.inEnd y) →
        (∀ y, φ (M'.toBordismB.outEnd y) = M.toBordismB.outEnd y) →
        (∀ x, φ (bordismSpace M' x) = bordismSpace M (i.toHomeomorph x)) →
          M'.shape.toHom = U.shape.toHom ≫ M.shape.toHom := by
  obtain ⟨I, hI, hIs⟩ := cylinder_example S 0
  obtain ⟨U, V, hU, hV, h₁, h₂, h₃, -⟩ :=
    FurtherTheory.RTDefect.exists_changeCobordisms I hIs h e he hS
  exact ⟨U, V, hU.trans hI, hV.trans hI, h₁, h₂, fun K M M' φ i hin hout hi =>
    h₃ K M M' ⟨φ, i, hin, hout, hi⟩⟩

end Retriangulation

/-- A vertex named on the incoming end is at the point of its vertex in the incoming surface. -/
theorem vertex_inEnd {S S' : DefectSurface D} (M : DefectCobordism S S')
    {i : Fin S.triangulation.numVertices} {j : Fin M.triangulation.numVertices}
    (h : M.vertex j = M.shape.inMap (S.vertex i)) (y : S.triangulation.complex.stdRealization)
    (z : M.triangulation.complex.stdRealization) (hy : y.1 = Pi.single i 1)
    (hz : z.1 = Pi.single j 1) :
    M.triangulation.toHomeomorph z = M.toBordismB.inEnd (S.triangulation.toHomeomorph y) := by
  refine M.in_compat y z fun i' j' h' => ?_
  rw [hy, hz]
  by_cases hi : i' = i
  · subst hi
    rw [M.isRealisation.2.1 (h'.trans h.symm), Pi.single_eq_same, Pi.single_eq_same]
  · have hj : j' ≠ j := fun e => hi (S.isRealisation.2.1 (M.shape.injOn_in
      ((vertices_eq S).ge ⟨i', rfl⟩) ((vertices_eq S).ge ⟨i, rfl⟩)
      (h'.symm.trans ((congrArg M.vertex e).trans h))))
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hi]

/-- A vertex named on the outgoing end is at the point of its vertex in the outgoing surface. -/
theorem vertex_outEnd {S S' : DefectSurface D} (M : DefectCobordism S S')
    {i : Fin S'.triangulation.numVertices} {j : Fin M.triangulation.numVertices}
    (h : M.vertex j = M.shape.outMap (S'.vertex i)) (y : S'.triangulation.complex.stdRealization)
    (z : M.triangulation.complex.stdRealization) (hy : y.1 = Pi.single i 1)
    (hz : z.1 = Pi.single j 1) :
    M.triangulation.toHomeomorph z = M.toBordismB.outEnd (S'.triangulation.toHomeomorph y) := by
  refine M.out_compat y z fun i' j' h' => ?_
  rw [hy, hz]
  by_cases hi : i' = i
  · subst hi
    rw [M.isRealisation.2.1 (h'.trans h.symm), Pi.single_eq_same, Pi.single_eq_same]
  · have hj : j' ≠ j := fun e => hi (S'.isRealisation.2.1 (M.shape.injOn_out
      ((vertices_eq S').ge ⟨i', rfl⟩) ((vertices_eq S').ge ⟨i, rfl⟩)
      (h'.symm.trans ((congrArg M.vertex e).trans h))))
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hi]

/-- A point of the incoming surface has a point of the triangulation at its place in the end,
whose simplex is named as its own, through the map of the end. -/
private theorem exists_point_inEnd_support {S S' : DefectSurface D} (M : DefectCobordism S S')
    (y : S.triangulation.complex.stdRealization) :
    ∃ z : M.triangulation.complex.stdRealization,
      M.triangulation.toHomeomorph z = M.toBordismB.inEnd (S.triangulation.toHomeomorph y) ∧
        (univ.filter fun j => z.1 j ≠ 0).image M.vertex =
          ((univ.filter fun i => y.1 i ≠ 0).image S.vertex).image M.shape.inMap := by
  classical
  have hv : ∀ i, ∃ j, M.vertex j = M.shape.inMap (S.vertex i) := fun i => by
    refine M.isRealisation.2.2.2.1 {M.shape.inMap (S.vertex i)} ?_ (Finset.mem_singleton_self _)
    have hi := (vertices_eq S).ge ⟨i, rfl⟩
    rw [StratifiedComplex.mem_faces, ← Finset.image_singleton, M.shape.label_in _ hi]
    exact hi
  choose ι hι using hv
  have hinj : Function.Injective ι := fun i i' h => S.isRealisation.2.1 (M.shape.injOn_in
    ((vertices_eq S).ge ⟨i, rfl⟩) ((vertices_eq S).ge ⟨i', rfl⟩)
    ((hι i).symm.trans ((congrArg M.vertex h).trans (hι i'))))
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
  have hface : s.image ι ∈ M.triangulation.faces := by
    refine (M.isRealisation.2.2.1 _).2 ?_
    have hs' := (S.isRealisation.2.2.1 s).1 hs
    rw [Finset.image_image, show M.vertex ∘ ι = M.shape.inMap ∘ S.vertex from funext hι,
      ← Finset.image_image, StratifiedComplex.mem_faces, M.shape.label_in _ hs']
    exact hs'
  refine ⟨⟨_, Set.mem_iUnion₂.2 ⟨_, hface, TriangulationB.extend_mem_closedFace hinj hys⟩⟩,
    M.in_compat y _ fun i j h => ?_, ?_⟩
  · rw [M.isRealisation.2.1 (h.trans (hι i).symm)]
    exact hinj.extend_apply _ _ i
  · have hsupp : (univ.filter fun j => Function.extend ι y.1 0 j ≠ 0) =
        (univ.filter fun i => y.1 i ≠ 0).image ι := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hj
        by_cases hb : ∃ b, ι b = j
        · obtain ⟨b, rfl⟩ := hb
          exact ⟨b, by rwa [hinj.extend_apply] at hj, rfl⟩
        · exact absurd (Function.extend_apply' _ _ _ hb) hj
      · rintro ⟨b, hb, rfl⟩
        rwa [hinj.extend_apply]
    refine (congrArg (image M.vertex) hsupp).trans ?_
    rw [Finset.image_image, Finset.image_image]
    exact congrArg (fun g => image g _) (funext hι)

/-- Every point of the incoming surface is carried to the point of the triangulation with the same
coordinates at the names of the end. -/
theorem exists_point_inEnd {S S' : DefectSurface D} (M : DefectCobordism S S')
    (y : S.triangulation.complex.stdRealization) :
    ∃ z : M.triangulation.complex.stdRealization,
      M.triangulation.toHomeomorph z = M.toBordismB.inEnd (S.triangulation.toHomeomorph y) :=
  (exists_point_inEnd_support M y).imp fun _ h => h.1

/-- The strata of a cobordism meet its incoming end in those of the surface: a point of the end
lies in the simplex named as that of the point of the surface, and in the stratum of the same
decoration. -/
theorem stratum_inEnd {S S' : DefectSurface D} (M : DefectCobordism S S')
    (y : S.triangulation.complex.stdRealization) (z : M.triangulation.complex.stdRealization)
    (hz : M.triangulation.toHomeomorph z = M.toBordismB.inEnd (S.triangulation.toHomeomorph y)) :
    (univ.filter fun j => z.1 j ≠ 0).image M.vertex =
        ((univ.filter fun i => y.1 i ≠ 0).image S.vertex).image M.shape.inMap ∧
      M.shape.complex.label ((univ.filter fun j => z.1 j ≠ 0).image M.vertex) =
        S.shape.complex.label ((univ.filter fun i => y.1 i ≠ 0).image S.vertex) := by
  obtain ⟨z', hz', hs⟩ := exists_point_inEnd_support M y
  obtain rfl := M.triangulation.toHomeomorph.injective (hz'.trans hz.symm)
  obtain ⟨s, hs', hys⟩ := Set.mem_iUnion₂.1 y.2
  refine ⟨hs, hs ▸ M.shape.label_in _ ((S.isRealisation.2.2.1 _).1 ?_)⟩
  refine S.triangulation.down_closed s hs' _ (fun i hi => ?_) ?_
  · simp only [mem_filter, mem_univ, true_and] at hi
    by_contra h
    exact hi (hys.2 i h)
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hys.1.2 ▸ one_ne_zero)
    exact ⟨i, by simpa using hi⟩

/-- No defect cobordism out of the sphere with three names moved puts the vertices named as in
the sphere itself at the points of those vertices on its incoming end. -/
theorem not_turned_inEnd (r : D.Label 3) (S' : DefectSurface D)
    (M : DefectCobordism (turnedSphereSurface r) S') :
    ¬ ∀ (a : Fin 4) (j : Fin M.triangulation.numVertices),
      M.vertex j = M.shape.inMap (2 * (a : ℕ)) →
        ∀ (y : (Manifold.sphereTriangulation 2).complex.stdRealization)
          (z : M.triangulation.complex.stdRealization),
          y.1 = Pi.single a 1 → z.1 = Pi.single j 1 →
            M.triangulation.toHomeomorph z =
              M.toBordismB.inEnd ((Manifold.sphereTriangulation 2).toHomeomorph y) := by
  intro h
  have hpoint : ∀ a : Fin 4,
      (Pi.single a 1 : Fin 4 → ℝ) ∈ (Manifold.sphereTriangulation 2).complex.stdRealization :=
    fun a => Set.mem_iUnion₂.2
      ⟨{a}, (Manifold.sphereTriangulation 2).singleton_mem a,
        single_mem_closedFace (Finset.mem_singleton_self a)⟩
  let y₁ : (Manifold.sphereTriangulation 2).complex.stdRealization := ⟨_, hpoint 1⟩
  obtain ⟨j, hj⟩ :
      ∃ j, M.vertex j = M.shape.inMap ((turnedSphereSurface r).vertex (1 : Fin 4)) := by
    refine M.isRealisation.2.2.2.1 {M.shape.inMap ((turnedSphereSurface r).vertex (1 : Fin 4))} ?_
      (Finset.mem_singleton_self _)
    have hi := (vertices_eq (turnedSphereSurface r)).ge ⟨(1 : Fin 4), rfl⟩
    rw [StratifiedComplex.mem_faces, ← Finset.image_singleton, M.shape.label_in _ hi]
    exact hi
  let z₁ : M.triangulation.complex.stdRealization :=
    ⟨Pi.single j 1, Set.mem_iUnion₂.2
      ⟨{j}, M.triangulation.singleton_mem j, single_mem_closedFace (by simp)⟩⟩
  have e1 := vertex_inEnd M hj y₁ z₁ rfl rfl
  have hturn : 2 * (((Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 : Fin 4) :
      ℕ) = 2 * ((2 : Fin 4) : ℕ) := by decide
  have e2 := h 2 j (hj.trans (congrArg M.shape.inMap hturn)) ⟨_, hpoint 2⟩ z₁ rfl rfl
  have hinE : Function.Injective M.toBordismB.inEnd := fun p q hpq =>
    (Prod.mk.inj (M.toBordismB.injective_inCollar hpq)).2
  have := congrFun (congrArg Subtype.val
    ((Manifold.sphereTriangulation 2).toHomeomorph.injective (hinE (e1.symm.trans e2)))) (1 : Fin 4)
  simp [y₁] at this

/-- Two cylinders over a defect surface compose to a cylinder: their extended bordisms glue to
one whose weight is the sum of theirs, as the Maslov index of one Lagrangian subspace three times
vanishes, and their decorated bordisms to the decorated cylinder. -/
theorem exists_cylinder_composite (S : DefectSurface D) (n m : ℤ) :
    ∃ M M' X : DefectCobordism S S, M.weight = n ∧ M'.weight = m ∧ X.weight = n + m ∧
      (∃ j₁ j₂, M.toExtendedBordismB.IsGluing M'.toExtendedBordismB X.toExtendedBordismB j₁ j₂) ∧
      X.shape.toPrebordism.collared.IsoRelEnds
        (M.shape.toPrebordism.comp M'.shape.toPrebordism).collared := by
  obtain ⟨M, hM, hMs⟩ := cylinder_example S n
  obtain ⟨M', hM', hMs'⟩ := cylinder_example S m
  obtain ⟨X, hX, hXs⟩ := cylinder_example S (n + m)
  refine ⟨M, M', X, congrArg (·.weight) hM, congrArg (·.weight) hM', congrArg (·.weight) hX,
    ?_, ?_⟩
  · rw [hM, hM', hX]
    obtain ⟨j₁, j₂, h⟩ := BordismB.exists_isGluing_cylinder_self (BordismB.cylinder S.surface)
    obtain ⟨β, hβ, hL⟩ := S.isLagrangian
    refine ⟨j₁, j₂, h, β, hβ, ?_⟩
    simp only [BordismB.cylinder_pushLagrangian, BordismB.cylinder_pullLagrangian]
    rw [LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β hL.1 fun x hx _ _ _ => hx,
      sub_zero]
  · rw [hMs, hMs', hXs]
    have hc := Prebordism.hasEnds_cylinder S.shape
    exact Prebordism.IsoRelEnds.comp (hc.comp hc) (hc.comp (hc.comp hc)) hc hc
      (Prebordism.IsoRelEnds.comp hc hc hc (hc.comp hc) (.refl hc)
        (Prebordism.isoRelEnds_cylinder_comp_cylinder S.shape).symm) (.refl hc)

/-- The complex of a defect surface is a triangulation of the whole surface: its space is
homeomorphic to the manifold. -/
theorem space_homeomorphic (S : DefectSurface D) :
    Nonempty (S.shape.complex.Space ≃ₜ S.surface.carrier) :=
  ⟨FieldTheoryResults.RTDefect.surfaceSpace S⟩

/-- The complex of a defect cobordism is a triangulation of its whole 3-manifold. -/
theorem space_homeomorphic_cobordism {S S' : DefectSurface D} (M : DefectCobordism S S') :
    Nonempty (M.shape.complex.Space ≃ₜ M.toBordismB.carrier) :=
  ⟨FieldTheoryResults.RTDefect.bordismSpace M⟩

open BordismB Manifold.FlatTorus in
/-- The complex fixes the surface: the tetrahedral sphere is the complex of no defect surface on
the torus, whatever triangulation and names are taken. -/
theorem surface_ne_flatTorus_of_sphereObj (r : D.Label 3) (S : DefectSurface D)
    (h : S.shape = sphereObj r) : S.surface ≠ flatTorus := by
  intro hS
  obtain ⟨e⟩ := space_homeomorphic S
  rw [h, hS] at e
  obtain ⟨e'⟩ := space_homeomorphic (sphereDefectSurface r)
  let f : flatTorus.carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier := e.symm.trans e'
  have hsub : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  let g : C(flatTorus.carrier, (ClosedOrientedManifold.sphere 2).carrier) := ⟨f, f.continuous⟩
  let g' : C((ClosedOrientedManifold.sphere 2).carrier, flatTorus.carrier) :=
    ⟨f.symm, f.symm.continuous⟩
  have key : AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 (g'.comp g) = LinearMap.id := by
    rw [show g'.comp g = ContinuousMap.id _ from ContinuousMap.ext f.symm_apply_apply,
      AlgebraicTopology.singularCohomologyB.map_id]
  rw [AlgebraicTopology.singularCohomologyB.map_comp] at key
  apply windingClassOne_ne_zero ℝ
  have h1 : AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 g
      (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 g' (windingClassOne ℝ)) =
        windingClassOne ℝ :=
    LinearMap.congr_fun key (windingClassOne ℝ)
  rw [Subsingleton.elim (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 g'
      (windingClassOne ℝ)) 0, map_zero] at h1
  exact h1.symm

section Torus

open BordismB Manifold.FlatTorus
open FurtherTheory.RTDefect (torusWallSurface torusWallObj)

variable {x : D.Label 2} {a : D.Label 3}
  (hx : D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere a a))

/-- The torus with a wall along a circle is a defect surface of genus one: its first cohomology is
not zero and its Lagrangian subspace is a line. -/
theorem torus_example {v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hv : v ≠ 0) :
    (torusWallSurface hx hv).surface = flatTorus ∧
      (torusWallSurface hx hv).lagrangian = Submodule.span ℝ {v} ∧
      (torusWallSurface hx hv).lagrangian ≠ ⊥ ∧
      (torusWallSurface hx hv).triangulation.numVertices = 9 ∧
      (torusWallSurface hx hv).shape.complex.label {0, 1} = some ⟨2, x⟩ ∧
      (torusWallSurface hx hv).shape.complex.label {4, 7, 8} = some ⟨3, a⟩ := by
  have h : FurtherTheory.RTDefect.torusWallComplex.label {0, 1} = some wallShade ∧
      FurtherTheory.RTDefect.torusWallComplex.label {4, 7, 8} = some (regionShade true) := by
    decide +kernel
  refine ⟨rfl, rfl, fun e => hv (Submodule.span_singleton_eq_bot.1 e), rfl, ?_, ?_⟩
  all_goals
    simp [torusWallSurface, torusWallObj, StratifiedComplex.mapLabel, h.1, h.2, shadeMap]

/-- One decorated and triangulated torus carries different defect surfaces: those of the lines of
the two winding classes. -/
theorem torus_lagrangians_differ :
    (torusWallSurface hx (windingClassOne_ne_zero ℝ)).shape =
        (torusWallSurface hx (windingClassTwo_ne_zero ℝ)).shape ∧
      torusWallSurface hx (windingClassOne_ne_zero ℝ) ≠
        torusWallSurface hx (windingClassTwo_ne_zero ℝ) := by
  refine ⟨rfl, fun h => ?_⟩
  have h' := congrArg DefectSurface.toExtendedSurface h
  injection h' with _ h''
  exact extendedTorus_lagrangian_ne h''

/-- The Lagrangian condition is felt on the torus: no defect surface on it carries the zero
subspace or the whole first cohomology. -/
theorem torus_lagrangian_ne (S : DefectSurface D) (hS : S.surface = flatTorus) :
    S.lagrangian ≠ ⊥ ∧ S.lagrangian ≠ ⊤ := by
  obtain ⟨⟨F, L, β, hβ, hL⟩, _⟩ := S
  dsimp only at hS
  subst hS
  refine ⟨fun h => not_isLagrangian_flatTorus_bot (h ▸ ⟨β, hβ, hL⟩), fun h => ?_⟩
  change L = ⊤ at h
  subst h
  have h0 := hL.1 (windingClassOne ℝ) Submodule.mem_top (windingClassTwo ℝ) Submodule.mem_top
  rw [hβ.eq (isIntersectionForm_flatTorus_periodForm ℝ)] at h0
  exact one_ne_zero ((periodForm_windingClassOne_windingClassTwo ℝ).symm.trans h0)

/-- Every line and every weight gives a cylinder of the torus, also between different lines. -/
theorem exists_torus_cylinder
    {v w : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (hv : v ≠ 0) (hw : w ≠ 0) (n : ℤ) :
    ∃ M : DefectCobordism (torusWallSurface hx hv) (torusWallSurface hx hw),
      M.toExtendedBordismB = ⟨BordismB.cylinder flatTorus, n⟩ ∧
        M.shape = DefectBordism.cylinder (torusWallObj hx) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (torusWallSurface hx hv).isRealisation
  obtain ⟨T, u, hT, hin, hout⟩ := exists_cylinderTriangulation flatTorus (torusWallObj hx)
    Manifold.torusGridTriangulation (fun k => k.val) h1 h2 h3 h4 h5
  exact ⟨{ toExtendedBordismB := ⟨BordismB.cylinder flatTorus, n⟩
           shape := DefectBordism.cylinder (torusWallObj hx)
           triangulation := T
           vertex := u
           isRealisation := hT
           in_compat := hin
           out_compat := hout }, rfl, rfl⟩

/-- Composition feels the Lagrangian subspaces.  Through the lines of the first winding class, of
the second and of their sum, cylinders of weights `n` and `m` glue to the cylinder of weight
`n + m + 1`, and to that of no other weight. -/
theorem torus_composite_weight (n m : ℤ) :
    ∃ (M : DefectCobordism (torusWallSurface hx (windingClassOne_ne_zero ℝ))
          (torusWallSurface hx (windingClassTwo_ne_zero ℝ)))
      (M' : DefectCobordism (torusWallSurface hx (windingClassTwo_ne_zero ℝ))
          (torusWallSurface hx windingClassOne_add_windingClassTwo_ne_zero)),
      M.weight = n ∧ M'.weight = m ∧
      (∃ X : DefectCobordism (torusWallSurface hx (windingClassOne_ne_zero ℝ))
          (torusWallSurface hx windingClassOne_add_windingClassTwo_ne_zero),
        X.weight = n + m + 1 ∧
        (∃ j₁ j₂,
          M.toExtendedBordismB.IsGluing M'.toExtendedBordismB X.toExtendedBordismB j₁ j₂) ∧
        X.shape.toPrebordism.collared.IsoRelEnds
          (M.shape.toPrebordism.comp M'.shape.toPrebordism).collared) ∧
      ∀ (X : DefectCobordism (torusWallSurface hx (windingClassOne_ne_zero ℝ))
          (torusWallSurface hx windingClassOne_add_windingClassTwo_ne_zero)) j₁ j₂,
        M.toExtendedBordismB.IsGluing M'.toExtendedBordismB X.toExtendedBordismB j₁ j₂ →
          X.weight = n + m + 1 := by
  have key : (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
      (Submodule.span ℝ {windingClassTwo ℝ})
      (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = -1 :=
    LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ)
  obtain ⟨M, hM, hMs⟩ := exists_torus_cylinder hx (windingClassOne_ne_zero ℝ)
    (windingClassTwo_ne_zero ℝ) n
  obtain ⟨M', hM', hMs'⟩ := exists_torus_cylinder hx (windingClassTwo_ne_zero ℝ)
    windingClassOne_add_windingClassTwo_ne_zero m
  obtain ⟨X, hX, hXs⟩ := exists_torus_cylinder hx (windingClassOne_ne_zero ℝ)
    windingClassOne_add_windingClassTwo_ne_zero (n + m + 1)
  refine ⟨M, M', congrArg (·.weight) hM, congrArg (·.weight) hM',
    ⟨X, congrArg (·.weight) hX, ?_, ?_⟩, fun Y => ?_⟩
  · rw [hM, hM', hX]
    obtain ⟨j₁, j₂, h⟩ := exists_isGluing_cylinder_self (BordismB.cylinder flatTorus)
    refine ⟨j₁, j₂, h, _, isIntersectionForm_flatTorus_periodForm ℝ, ?_⟩
    show n + m + 1 = n + m - (periodForm ℝ).maslovIndexB
      ((BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {windingClassOne ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ})
      ((BordismB.cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}))
    rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
    exact ((congrArg (fun z : ℤ => n + m - z) key).trans (by ring)).symm
  · rw [hMs, hMs', hXs]
    have hc := Prebordism.hasEnds_cylinder (torusWallObj hx)
    exact Prebordism.IsoRelEnds.comp (hc.comp hc) (hc.comp (hc.comp hc)) hc hc
      (Prebordism.IsoRelEnds.comp hc hc hc (hc.comp hc) (.refl hc)
        (Prebordism.isoRelEnds_cylinder_comp_cylinder (torusWallObj hx)).symm) (.refl hc)
  · rw [hM, hM']
    intro j₁ j₂ h
    refine (h.weight_eq (isIntersectionForm_flatTorus_periodForm ℝ)).trans ?_
    show n + m - (periodForm ℝ).maslovIndexB
      ((BordismB.cylinder flatTorus).pushLagrangian (Submodule.span ℝ {windingClassOne ℝ}))
      (Submodule.span ℝ {windingClassTwo ℝ})
      ((BordismB.cylinder flatTorus).pullLagrangian
        (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ})) = n + m + 1
    rw [cylinder_pushLagrangian, cylinder_pullLagrangian]
    exact (congrArg (fun z : ℤ => n + m - z) key).trans (by ring)

/-- With one wall between two sides of one region there is such a torus. -/
theorem exists_torus_wallData :
    ∃ S : DefectSurface wallData, S.surface = flatTorus ∧
      S.shape.complex.label {0, 1} = some ⟨2, wallData.wall⟩ :=
  ⟨_, (torus_example wallData.adjacency_wall (windingClassOne_ne_zero ℝ)).1,
    (torus_example wallData.adjacency_wall (windingClassOne_ne_zero ℝ)).2.2.2.2.1⟩

end Torus

end DefectTQFT.RTDefect.SurfaceSanity

end
