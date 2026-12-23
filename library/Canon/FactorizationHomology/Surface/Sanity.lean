import Canon.FactorizationHomology.Surface
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.FactorizationHomology.PruferSurface
import Canon.Lemmas.FactorizationHomology.QuadrantChart
import Canon.Lemmas.FactorizationHomology.Square
import Canon.Lemmas.FactorizationHomology.SumTopology
import Canon.Lemmas.Links2.FactorizationHomology.SigmaManifold
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.FramingSum
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.Orientation.OfFraming
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.TangentFraming.Sanity
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Tests for framed and oriented surfaces with corners

## Examples

* the model disks `Surface.disk s σ`: the plane, the half-planes and the quadrant, with their
  standard framing or orientation; their points are those of the closed subset of the plane
  where the coordinates in `σ` are nonnegative (`Surface.diskHomeomorph`), and their boundary
  points are the points where one of these coordinates vanishes
  (`Surface.isBoundaryPoint_disk_iff`): none for the plane, a line for a half-plane, the two
  half-axes for the quadrant; for the standard orientation the coordinate vectors `e₀`, `e₁`
  are a positive basis at every point (`Surface.orientation_disk`) and `e₁`, `e₀` are not
  (`Surface.orientation_disk_ne_swap`);
* a closed surface with several charts: the torus `ℝ² / ℤ²` with its coordinate framing and
  with its standard orientation (`Surface.torus`); it is compact and has no boundary;
* a compact disc with corners: the unit square, whose boundary consists of its four sides and
  whose corners are its four vertices (`Surface.exists_square`);
* disconnected surfaces: two tori (`Surface.twoTori`), compact, without boundary and not
  connected, with the framing or orientation of the torus on each; one plane for every real
  number (`Surface.uncountablePlanes`), whose topology has no countable basis; and the empty
  surface (`Surface.exists_isEmpty`);
* open subsets: the punctured torus (`Surface.puncturedTorus`); an open subset of a surface
  has the induced topology, its boundary points are the boundary points of the surface that
  lie in it, and its framing or orientation is the restriction of that of the surface
  (`Surface.framing_restrict`, `Surface.preserves_val_restrict`).

## Properties

* the model of a surface is the plane, a half-plane or the quadrant
  (`Surface.range_corners_cases`), so that a surface is locally homeomorphic to
  `ℝ^k × ℝ≥0^(2-k)` (`Surface.exists_homeomorph_opens_range`), and its boundary points are the
  points at which, in a chart, one of the constrained coordinates vanishes
  (`Surface.exists_isBoundaryPoint_iff`);
* the coordinates of a chart have derivatives of all orders in the other charts
  (`Surface.contMDiffOn_chart`);
* surfaces with boundary exist (`Surface.exists_isBoundaryPoint`);
* two surfaces with the same model have a disjoint union whose framing or orientation is that
  of each summand (`Surface.sumOfSameModel`), and any two surfaces, whatever their models, have
  a disjoint union up to homeomorphism (`Surface.exists_sum`): surfaces are closed under the
  disjoint union by which their category is monoidal;
* a surface is a normal space, its tangent spaces have dimension two, and the tangent bundle
  of a framed surface is trivial (`Surface.nonempty_homeomorph_tangentBundle`).

## Non-examples

* a surface has no isolated point (`Surface.not_isOpen_singleton`), so that a point, or any
  non-empty discrete space, is not a surface (`Surface.not_exists_homeomorph_punit`);
* the Prüfer surface with boundary, which is Hausdorff and has a smooth oriented atlas in the
  half-plane but is not paracompact, is not a surface
  (`Surface.not_exists_homeomorph_pruferSurface`).
-/

namespace FactorizationHomology

namespace Surface

universe u

open scoped Manifold ContDiff
open Set TopologicalSpace

variable {s : Bool}

/-! ### The model disks -/

/-- The points of a model disk are the points of the plane whose coordinates in `σ` are
nonnegative. -/
noncomputable def diskHomeomorph (s : Bool) (σ : Finset (Fin 2)) :
    (disk.{u} s σ : Type u) ≃ₜ {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} :=
  ModelDisk.homeomorph

/-- The plane is the model disk without conditions. -/
theorem nonempty_homeomorph_plane (s : Bool) :
    Nonempty ((plane.{u} s : Type u) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ⟨(diskHomeomorph s ∅).trans
    { toFun := fun y => y.1
      invFun := fun y => ⟨y, fun i hi => absurd hi (Finset.notMem_empty i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }⟩

/-- The range of the model with corners of a model disk. -/
theorem range_corners_disk (s : Bool) (σ : Finset (Fin 2)) :
    range (disk.{u} s σ).corners = {y | ∀ i ∈ σ, 0 ≤ y i} :=
  range_orthantCorners σ

/-- Value. The boundary points of a model disk are the points at which one of the coordinates
in `σ` vanishes: the plane has none, the boundary of the half-plane `ℝ × ℝ≥0` is the line
where the second coordinate vanishes, and the boundary of the quadrant is the union of the two
half-axes. -/
theorem isBoundaryPoint_disk_iff (s : Bool) (σ : Finset (Fin 2))
    (p : (disk.{u} s σ : Type u)) :
    (disk.{u} s σ).corners.IsBoundaryPoint p ↔ ∃ i ∈ σ, (diskHomeomorph s σ p).1 i = 0 :=
  ModelDisk.isBoundaryPoint_orthant_iff p

/-- Value. The standard framing of a model disk is given by the two coordinate vector fields:
in the chart of the disk, which identifies the tangent spaces with the plane, the framing sends
a vector of the plane to itself. -/
theorem framing_disk (σ : Finset (Fin 2)) (p : (disk.{u} true σ : Type u))
    (v : EuclideanSpace ℝ (Fin 2)) : (disk.{u} true σ).framing p v = v :=
  rfl

/-- The chart of a model disk carries its standard orientation to the standard orientation of
the plane, for which the two coordinate vectors are a positive basis. -/
theorem preserves_down_disk (σ : Finset (Fin 2)) :
    (disk.{u} false σ).orientation.Preserves
      (Manifold.Orientation.ofModel (orthantCorners σ)
        ((Manifold.Orientation.euclidean 2).toFun 0))
      (ModelDisk.down : (disk.{u} false σ : Type u) → Orthant σ) :=
  ModelDisk.preserves_down _ _

/-- Value. At every point of an oriented model disk the two coordinate vectors `e₀`, `e₁`, in
this order, are a positive basis of the tangent space. -/
theorem orientation_disk (σ : Finset (Fin 2)) (p : (disk.{u} false σ : Type u)) :
    (disk.{u} false σ).orientation.toFun p =
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation :=
  (Module.Basis.orientation_reindex _ _).symm

/-- Non-example. In the other order, `e₁`, `e₀`, the two coordinate vectors are not a positive
basis of the tangent space at a point of an oriented model disk. -/
theorem orientation_disk_ne_swap (σ : Finset (Fin 2)) (p : (disk.{u} false σ : Type u)) :
    (disk.{u} false σ).orientation.toFun p ≠
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
        ((Equiv.swap (0 : Fin 2) 1).trans
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))).orientation := by
  intro h
  have h' : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
          ((Equiv.swap (0 : Fin 2) 1).trans
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm))).orientation :=
    (orientation_disk σ p).symm.trans h
  rw [Module.Basis.orientation_eq_iff_det_pos, Module.Basis.det_apply,
    ← Matrix.det_reindex_self (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))),
    Matrix.det_fin_two] at h'
  norm_num [Module.Basis.toMatrix_apply] at h'

/-- The plane has no boundary point. -/
theorem not_isBoundaryPoint_plane (s : Bool) (p : (plane.{u} s : Type u)) :
    ¬ (plane.{u} s).corners.IsBoundaryPoint p := by
  intro h
  obtain ⟨i, hi, -⟩ := (isBoundaryPoint_disk_iff s ∅ p).1 h
  exact absurd hi (Finset.notMem_empty i)

/-- Surfaces with boundary exist: the origin is a boundary point of the half-plane. -/
theorem exists_isBoundaryPoint (s : Bool) :
    ∃ (M : Surface.{u} s) (p : M), M.corners.IsBoundaryPoint p := by
  refine ⟨disk s {1}, (diskHomeomorph s {1}).symm ⟨0, fun i _ => le_rfl⟩, ?_⟩
  rw [isBoundaryPoint_disk_iff]
  exact ⟨1, Finset.mem_singleton_self 1, by simp⟩

/-! ### The model of a surface -/

/-- The model of a surface is the plane, one of the two half-planes or the quadrant: the
spaces `ℝ^k × ℝ≥0^(2-k)` for `0 ≤ k ≤ 2`. -/
theorem range_corners_cases (M : Surface.{u} s) :
    range M.corners = univ ∨ (∃ i : Fin 2, range M.corners = {y | 0 ≤ y i}) ∨
      range M.corners = {y | 0 ≤ y 0 ∧ 0 ≤ y 1} := by
  obtain ⟨σ, hσ⟩ := M.range_corners
  rw [hσ]
  have h : ∀ τ : Finset (Fin 2), τ = ∅ ∨ τ = {0} ∨ τ = {1} ∨ τ = {0, 1} := by
    decide
  rcases h σ with rfl | rfl | rfl | rfl
  · left
    ext y
    simp
  · right
    left
    exact ⟨0, by ext y; simp⟩
  · right
    left
    exact ⟨1, by ext y; simp⟩
  · right
    right
    ext y
    simp

/-- Value. The boundary of a surface in coordinates: there is a set `σ` of coordinates such
that a point of the surface is a boundary point exactly when, in the chart at this point, one
of its coordinates in `σ` vanishes. -/
theorem exists_isBoundaryPoint_iff (M : Surface.{u} s) :
    ∃ σ : Finset (Fin 2), ∀ p : M,
      M.corners.IsBoundaryPoint p ↔ ∃ i ∈ σ, M.corners (chartAt M.model p p) i = 0 := by
  obtain ⟨σ, hσ⟩ := M.range_corners
  refine ⟨σ, fun p => ?_⟩
  have hmem : M.corners (chartAt M.model p p) ∈
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i ∈ σ, 0 ≤ y i} :=
    hσ ▸ mem_range_self _
  rw [ModelWithCorners.isBoundaryPoint_iff, hσ, Orthant.frontier_setOf_nonneg]
  exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩

/-- A surface is locally homeomorphic to its model: every point has an open neighbourhood that
is homeomorphic to an open subset of the plane, of a half-plane or of the quadrant. -/
theorem exists_homeomorph_opens_range (M : Surface.{u} s) (p : M) :
    ∃ (U : Opens M) (V : Opens (range M.corners)), p ∈ U ∧ Nonempty (U ≃ₜ V) := by
  let φ := chartAt M.model p
  let h : M.model ≃ₜ range M.corners := M.corners.isClosedEmbedding.isEmbedding.toHomeomorph
  exact ⟨⟨φ.source, φ.open_source⟩, ⟨h '' φ.target, h.isOpenMap _ φ.open_target⟩,
    mem_chart_source M.model p, ⟨φ.toHomeomorphSourceTarget.trans (h.image φ.target)⟩⟩

/-- A surface is smooth, and not only continuously differentiable: the coordinates of a chart have
derivatives of all orders in the other charts. -/
theorem contMDiffOn_chart (M : Surface.{u} s) (p : M) :
    ContMDiffOn M.corners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (extChartAt M.corners p)
      (chartAt M.model p).source :=
  contMDiffOn_extChartAt

/-- A surface has no isolated point. -/
theorem not_isOpen_singleton (M : Surface.{u} s) (p : M) : ¬ IsOpen ({p} : Set M) := by
  intro hp
  obtain ⟨σ, hσ⟩ := M.range_corners
  let φ := chartAt M.model p
  have hx : IsOpen ({φ p} : Set M.model) := by
    have h := φ.isOpen_image_of_subset_source hp
      (singleton_subset_iff.2 (mem_chart_source M.model p))
    rwa [image_singleton] at h
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ => 1
  have hmem : ∀ t : ℝ, M.corners (φ p) + |t| • d ∈ range M.corners := fun t => by
    have h0 : M.corners (φ p) ∈ range M.corners := mem_range_self _
    rw [hσ] at h0 ⊢
    intro i hi
    have := h0 i hi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d, mul_one]
    positivity
  have hcont : Continuous fun t : ℝ => M.corners.symm (M.corners (φ p) + |t| • d) :=
    M.corners.continuous_symm.comp (by fun_prop)
  have h0 : (fun t : ℝ => M.corners.symm (M.corners (φ p) + |t| • d)) 0 ∈
      ({φ p} : Set M.model) := by
    simp
  have hnhds := hcont.continuousAt.preimage_mem_nhds (hx.mem_nhds h0)
  have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hnhds).and hpos).exists
  have h1 : M.corners.symm (M.corners (φ p) + |t| • d) = φ p := ht
  have h2 := congrArg M.corners h1
  rw [M.corners.right_inv (hmem t)] at h2
  have h3 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d, mul_one, add_eq_left,
    abs_eq_zero] at h3
  exact ht0.ne' h3

/-- Non-example. A point is not a surface. -/
theorem not_exists_homeomorph_punit (s : Bool) :
    ¬ ∃ M : Surface.{u} s, Nonempty ((M : Type u) ≃ₜ PUnit.{u + 1}) := by
  rintro ⟨M, ⟨e⟩⟩
  have hsub : Subsingleton M := e.injective.subsingleton
  have p : M := e.symm PUnit.unit
  apply not_isOpen_singleton M p
  have h : ({p} : Set M) = univ := eq_univ_of_forall fun x => Subsingleton.elim x p
  rw [h]
  exact isOpen_univ

/-- A surface is a normal space. -/
theorem normalSpace (M : Surface.{u} s) : NormalSpace M :=
  inferInstance

/-- The tangent spaces of a surface have dimension two. -/
theorem finrank_tangentSpace (M : Surface.{u} s) (p : M) :
    Module.finrank ℝ (TangentSpace M.corners p) = 2 :=
  finrank_euclideanSpace_fin

/-- The tangent bundle of a framed surface is trivial: the framing is a homeomorphism from the
product of the surface with the plane onto the tangent bundle, linear on the fibres. -/
theorem nonempty_homeomorph_tangentBundle (M : Surface.{u} true) :
    ∃ e : M × EuclideanSpace ℝ (Fin 2) ≃ₜ TangentBundle M.corners M,
      ∀ q, e q = ⟨q.1, M.framing q.1 q.2⟩ :=
  Manifold.isTangentFraming_iff_exists_homeomorph.1 M.isTangentFraming_framing

/-- The vector fields of the framing of a framed surface are continuous: for every vector `v`
of the plane, `p ↦ framing p v` is a continuous section of the tangent bundle. -/
theorem continuous_framing_apply (M : Surface.{u} true) (v : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun p : M => (⟨p, M.framing p v⟩ : TangentBundle M.corners M) :=
  M.isTangentFraming_framing.1.comp (continuous_id.prodMk continuous_const)

/-- The orientation is a datum of an oriented surface, not a property of it: the plane with its
standard orientation and the plane with the opposite orientation are two different oriented
surfaces with the same points, the same topology, the same model and the same atlas. -/
theorem exists_ne_of_same_atlas :
    ∃ M N : Surface.{u} false, M ≠ N ∧ ∃ (_ : M.carrier = N.carrier) (_ : M.model = N.model),
      HEq M.topologicalSpace N.topologicalSpace ∧
        HEq M.topologicalSpaceModel N.topologicalSpaceModel ∧
          HEq M.corners N.corners ∧ HEq M.chartedSpace N.chartedSpace := by
  refine ⟨plane false, { plane.{u} false with tangential := -(plane.{u} false).orientation }, ?_,
    rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  intro h
  have key : ∀ M N : Surface.{u} false, M = N → HEq M.orientation N.orientation := by
    rintro M _ rfl
    rfl
  have h1 : (plane.{u} false).orientation = -(plane.{u} false).orientation :=
    eq_of_heq (key _ _ h)
  have p : (plane.{u} false : Type u) := (diskHomeomorph false ∅).symm ⟨0, fun i _ => le_rfl⟩
  have h2 := congrArg (fun o : Manifold.Orientation (plane.{u} false).corners (plane.{u} false) =>
    o.toFun p) h1
  exact Module.Ray.ne_neg_self _ h2

/-! ### Open subsets -/

/-- The points of the surface `M.restrict U` are the points of `U`, with the induced
topology. -/
theorem coe_restrict (M : Surface.{u} s) (U : Opens M) :
    ((M.restrict U : Surface.{u} s) : Type u) = U :=
  rfl

/-- The boundary points of an open subset of a surface are the boundary points of the surface
that lie in it. -/
theorem isBoundaryPoint_restrict_iff (M : Surface.{u} s) (U : Opens M) (x : U) :
    (M.restrict U).corners.IsBoundaryPoint (M := ↥(M.restrict U)) x ↔
      M.corners.IsBoundaryPoint (x : M) := by
  change M.corners.IsBoundaryPoint (M := U) x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val]

/-- The framing of an open subset of a framed surface is the restriction of the framing. -/
theorem framing_restrict (M : Surface.{u} true) (U : Opens M) (x : U)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (M.restrict U).framing x v = M.framing (x : M) v :=
  rfl

/-- The inclusion of an open subset of an oriented surface preserves orientation. -/
theorem preserves_val_restrict (M : Surface.{u} false) (U : Opens M) :
    (M.restrict U).orientation.Preserves M.orientation (Subtype.val : U → M) :=
  M.orientation.restrictOpens_preserves U

/-! ### A closed surface: the torus -/

/-- Example. The torus `ℝ² / ℤ²`, a compact surface without boundary covered by several
charts, with the framing by its two coordinate vector fields, respectively with its standard
orientation. -/
noncomputable def torus : (s : Bool) → Surface.{0} s
  | true =>
    { carrier := Manifold.FlatTorus 2
      model := EuclideanSpace ℝ (Fin 2)
      corners := 𝓡 2
      range_corners := ⟨∅, by simp⟩
      tangential := ⟨fun _ => LinearEquiv.refl ℝ _, Manifold.isTangentFraming_flatTorus 2⟩ }
  | false =>
    { carrier := Manifold.FlatTorus 2
      model := EuclideanSpace ℝ (Fin 2)
      corners := 𝓡 2
      range_corners := ⟨∅, by simp⟩
      tangential := Manifold.FlatTorus.orientation 2 }

/-- The points of the torus are those of `ℝ² / ℤ²`. -/
theorem coe_torus (s : Bool) : (torus s : Type) = Manifold.FlatTorus 2 :=
  match s with
  | true => rfl
  | false => rfl

/-- The torus is compact. -/
theorem compactSpace_torus (s : Bool) : CompactSpace (torus s) :=
  match s with
  | true => inferInstanceAs (CompactSpace (Manifold.FlatTorus 2))
  | false => inferInstanceAs (CompactSpace (Manifold.FlatTorus 2))

/-- The torus has no boundary point. -/
theorem not_isBoundaryPoint_torus (s : Bool) (p : torus s) :
    ¬ (torus s).corners.IsBoundaryPoint p := by
  have h : ∀ (M : Surface.{0} s) (p : M), range M.corners = univ →
      ¬ M.corners.IsBoundaryPoint p := fun M p hM hp => by
    rw [ModelWithCorners.isBoundaryPoint_iff, hM, frontier_univ] at hp
    exact hp
  refine h _ p ?_
  match s with
  | true => exact ModelWithCorners.range_eq_univ (𝓡 2)
  | false => exact ModelWithCorners.range_eq_univ (𝓡 2)

/-- Example. The punctured torus: the complement of a point in the torus, an open subset. -/
noncomputable def puncturedTorus (s : Bool) (p : torus s) : Surface.{0} s :=
  (torus s).restrict ⟨{p}ᶜ, isOpen_compl_singleton⟩

/-- The points of the punctured torus are the points of the torus other than the puncture. -/
theorem coe_puncturedTorus (s : Bool) (p : torus s) :
    (puncturedTorus s p : Type) = ↥({p}ᶜ : Set (torus s)) :=
  rfl

/-! ### A compact surface with corners: the square -/

/-- Example. A compact disc with corners: the unit square is a surface. Its boundary points are
the points of its four sides, and both coordinates of the chart at a point vanish exactly at its
four vertices. -/
theorem exists_square (s : Bool) :
    ∃ (M : Surface.{0} s) (f : (M : Type) ≃ₜ unitInterval × unitInterval), ∀ p : M,
      (M.corners.IsBoundaryPoint p ↔
        ((f p).1 = 0 ∨ (f p).1 = 1) ∨ ((f p).2 = 0 ∨ (f p).2 = 1)) ∧
      (M.corners (chartAt M.model p p) = 0 ↔
        ((f p).1 = 0 ∨ (f p).1 = 1) ∧ ((f p).2 = 0 ∨ (f p).2 = 1)) := by
  obtain ⟨t⟩ : Nonempty (TangentialDatum s squareCorners (unitInterval × unitInterval)) :=
    match s with
    | true => ⟨⟨squareFrame, isTangentFraming_squareFrame⟩⟩
    | false => isTangentFraming_squareFrame.nonempty_orientation
  exact ⟨{ carrier := unitInterval × unitInterval
           model := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)
           corners := squareCorners
           range_corners := ⟨Finset.univ, by simpa using range_squareCorners⟩
           tangential := t },
    Homeomorph.refl _, fun p => ⟨isBoundaryPoint_square_iff p, squareCorners_chartAt_eq_zero_iff p⟩⟩

/-! ### Disjoint unions -/

/-- Two manifolds with corners over one model, each framed, respectively oriented, as one
surface on their disjoint union. -/
noncomputable def sumOfSameModel {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
    (hI : ∃ σ : Finset (Fin 2), range I = {y | ∀ i ∈ σ, 0 ≤ y i})
    {X Y : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] :
    {s : Bool} → TangentialDatum s I X → TangentialDatum s I Y → Surface.{u} s
  | true, tX, tY =>
    haveI : ParacompactSpace (X ⊕ Y) := paracompactSpace_sum
    { carrier := X ⊕ Y
      model := H
      corners := I
      range_corners := hI
      tangential :=
        ⟨Manifold.sumFraming tX.1 tY.1, Manifold.isTangentFraming_sumFraming tX.2 tY.2⟩ }
  | false, tX, tY =>
    haveI : ParacompactSpace (X ⊕ Y) := paracompactSpace_sum
    { carrier := X ⊕ Y
      model := H
      corners := I
      range_corners := hI
      tangential := Manifold.Orientation.sum tX tY }

/-- Example. Two tori: a compact surface with two components. -/
noncomputable def twoTori : (s : Bool) → Surface.{0} s
  | true =>
    sumOfSameModel (𝓡 2) ⟨∅, by simp⟩ (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2)
      (s := true)
      ⟨fun _ => LinearEquiv.refl ℝ _, Manifold.isTangentFraming_flatTorus 2⟩
      ⟨fun _ => LinearEquiv.refl ℝ _, Manifold.isTangentFraming_flatTorus 2⟩
  | false =>
    sumOfSameModel (𝓡 2) ⟨∅, by simp⟩ (X := Manifold.FlatTorus 2) (Y := Manifold.FlatTorus 2)
      (s := false) (Manifold.FlatTorus.orientation 2) (Manifold.FlatTorus.orientation 2)

/-- The two tori are compact and not connected. -/
theorem compactSpace_not_preconnectedSpace_twoTori (s : Bool) :
    CompactSpace (twoTori s) ∧ ¬ PreconnectedSpace (twoTori s) := by
  have key : CompactSpace (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ∧
      ¬ PreconnectedSpace (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) := by
    refine ⟨inferInstance, fun h => ?_⟩
    have hcl : IsClopen (range (Sum.inl : Manifold.FlatTorus 2 →
        Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have hr : (Sum.inr (Manifold.FlatTorus.proj 0) :
        Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ∈
          range (Sum.inl : Manifold.FlatTorus 2 → _) := by
      rw [hcl.eq_univ ⟨_, ⟨Manifold.FlatTorus.proj 0, rfl⟩⟩]
      exact mem_univ _
    obtain ⟨a, ha⟩ := hr
    exact Sum.inl_ne_inr ha
  match s with
  | true => exact key
  | false => exact key

/-- Value. On each of the two framed tori the framing is the coordinate framing. -/
theorem framing_twoTori (x : Manifold.FlatTorus 2) (v : EuclideanSpace ℝ (Fin 2)) :
    (twoTori true).framing (Sum.inl x) v = v ∧ (twoTori true).framing (Sum.inr x) v = v :=
  ⟨rfl, rfl⟩

/-- Any two surfaces, whatever their models, have a disjoint union: a surface whose space is the
sum of their spaces. -/
theorem exists_sum (M N : Surface.{u} s) :
    ∃ S : Surface.{u} s, Nonempty ((S : Type u) ≃ₜ (M : Type u) ⊕ (N : Type u)) := by
  obtain ⟨σ, hσ⟩ := M.range_corners
  obtain ⟨τ, hτ⟩ := N.range_corners
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := quadrantChart M.corners hσ
  let φ := quadrantChart N.corners hτ
  have hM : ∀ x : M, chartAt M.model x x ∈ ψ.source := fun _ => mem_univ _
  have hN : ∀ x : N, chartAt N.model x x ∈ φ.source := fun _ => mem_univ _
  have : ParacompactSpace (Manifold.ModelChange ψ M hM) :=
    inferInstanceAs (ParacompactSpace M)
  have : ParacompactSpace (Manifold.ModelChange φ N hN) :=
    inferInstanceAs (ParacompactSpace N)
  have : IsManifold (orthantCorners Finset.univ) ∞ (Manifold.ModelChange ψ M hM) :=
    Manifold.ModelChange.isManifold M.corners (orthantCorners Finset.univ)
      (contMDiffOn_quadrantChart M.corners hσ) (contMDiffOn_quadrantChart_symm M.corners hσ) M hM
  have : IsManifold (orthantCorners Finset.univ) ∞ (Manifold.ModelChange φ N hN) :=
    Manifold.ModelChange.isManifold N.corners (orthantCorners Finset.univ)
      (contMDiffOn_quadrantChart N.corners hτ) (contMDiffOn_quadrantChart_symm N.corners hτ) N hN
  let e := Manifold.ModelChange.diffeomorph M.corners (orthantCorners Finset.univ)
    (contMDiffOn_quadrantChart M.corners hσ) (contMDiffOn_quadrantChart_symm M.corners hσ) M hM
  let f := Manifold.ModelChange.diffeomorph N.corners (orthantCorners Finset.univ)
    (contMDiffOn_quadrantChart N.corners hτ) (contMDiffOn_quadrantChart_symm N.corners hτ) N hN
  have hq : ∃ ρ : Finset (Fin 2),
      range (orthantCorners (Finset.univ : Finset (Fin 2))) = {y | ∀ i ∈ ρ, 0 ≤ y i} :=
    ⟨Finset.univ, range_orthantCorners _⟩
  cases s with
  | true =>
    exact ⟨sumOfSameModel (orthantCorners Finset.univ) hq (s := true)
      ⟨Manifold.mapFraming e h0 M.framing,
        Manifold.isTangentFraming_mapFraming e h1 M.isTangentFraming_framing⟩
      ⟨Manifold.mapFraming f h0 N.framing,
        Manifold.isTangentFraming_mapFraming f h1 N.isTangentFraming_framing⟩,
      ⟨Homeomorph.sumCongr e.toHomeomorph.symm f.toHomeomorph.symm⟩⟩
  | false =>
    exact ⟨sumOfSameModel (orthantCorners Finset.univ) hq (s := false)
      (Manifold.ModelChange.orientation
        ((contMDiffOn_quadrantChart M.corners hσ).of_le h1)
        ((contMDiffOn_quadrantChart_symm M.corners hσ).of_le h1) M.orientation)
      (Manifold.ModelChange.orientation
        ((contMDiffOn_quadrantChart N.corners hτ).of_le h1)
        ((contMDiffOn_quadrantChart_symm N.corners hτ).of_le h1) N.orientation),
      ⟨Homeomorph.sumCongr e.toHomeomorph.symm f.toHomeomorph.symm⟩⟩

/-- Surfaces need not be connected. -/
theorem exists_not_preconnectedSpace (s : Bool) :
    ∃ M : Surface.{0} s, ¬ PreconnectedSpace M :=
  ⟨twoTori s, (compactSpace_not_preconnectedSpace_twoTori s).2⟩

/-- Example. One plane for every real number, each with its standard framing or orientation. -/
noncomputable def uncountablePlanes (s : Bool) : Surface.{0} s :=
  letI := FieldTheoryResults.RTDefect.sigmaChartedSpace (H := EuclideanSpace ℝ (Fin 2))
    fun _ : ℝ => EuclideanSpace ℝ (Fin 2)
  haveI := FieldTheoryResults.RTDefect.isManifold_sigmaChartedSpace
    (fun _ : ℝ => EuclideanSpace ℝ (Fin 2)) (𝓡 2) (n := ∞)
  haveI : ParacompactSpace (Σ _ : ℝ, EuclideanSpace ℝ (Fin 2)) :=
    letI := Metric.Sigma.metricSpace (E := fun _ : ℝ => EuclideanSpace ℝ (Fin 2))
    inferInstance
  { carrier := Σ _ : ℝ, EuclideanSpace ℝ (Fin 2)
    model := EuclideanSpace ℝ (Fin 2)
    corners := 𝓡 2
    range_corners := ⟨∅, by simp⟩
    tangential := match s with
      | true => ⟨fun _ => LinearEquiv.refl ℝ _,
        Manifold.isTangentFraming_sigma fun _ => Manifold.isTangentFraming_euclidean_refl 2⟩
      | false => .sigma fun _ => .euclidean 2 }

/-- A surface may have uncountably many components, so that its topology has no countable
basis. -/
theorem exists_not_secondCountableTopology (s : Bool) :
    ∃ M : Surface.{0} s, ¬ SecondCountableTopology M := by
  refine ⟨uncountablePlanes s, fun h => ?_⟩
  have h' : SecondCountableTopology (Σ _ : ℝ, EuclideanSpace ℝ (Fin 2)) := h
  refine Cardinal.not_countable_real (Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun i : ℝ => range (Sigma.mk (β := fun _ : ℝ => EuclideanSpace ℝ (Fin 2)) i))
    ?_ (fun _ _ => isOpen_range_sigmaMk) fun _ _ => range_nonempty _)
  intro i _ j _ hij
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  exact hij (congrArg Sigma.fst hb).symm

/-- Example. The empty surface, the unit of the disjoint union. -/
theorem exists_isEmpty (s : Bool) : ∃ M : Surface.{u} s, IsEmpty M :=
  ⟨(plane s).restrict ⊥, ⟨fun x => x.2.elim⟩⟩

/-- The Prüfer surface has every other datum of an oriented surface: its smooth half-plane atlas
carries an orientation. -/
theorem nonempty_orientation_pruferSurface :
    T2Space PruferSurface ∧
      Nonempty (Manifold.Orientation (orthantCorners ({1} : Finset (Fin 2))) PruferSurface) :=
  ⟨inferInstance, ⟨PruferSurface.orientation ((Manifold.Orientation.euclidean 2).toFun 0)⟩⟩

/-- Non-example: the Prüfer surface with boundary, a smooth Hausdorff oriented surface with
boundary that is not paracompact, underlies no surface. -/
theorem not_exists_homeomorph_pruferSurface (s : Bool) :
    ¬ ∃ M : Surface.{0} s, Nonempty ((M : Type) ≃ₜ PruferSurface) :=
  fun ⟨M, ⟨e⟩⟩ => PruferSurface.not_paracompactSpace (e.paracompactSpace_iff.1 inferInstance)

end Surface

end FactorizationHomology
