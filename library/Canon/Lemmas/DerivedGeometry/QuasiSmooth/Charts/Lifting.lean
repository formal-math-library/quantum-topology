import Canon.DerivedGeometry.QuasiSmooth.Sing
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.LeftFibrationComposite

/-!
# Pushing dg points forward

The dg points of a prestack are left fibred over dg algebras: a point moves along a strict map of
its algebra to a point whose algebra is exactly the target, and edges of points can be moved to
homotopic maps of algebras.

## Main results

* `DerivedGeometry.Prestack.leftFibrations_algebra`;
* `DerivedGeometry.Prestack.exists_dgPoints_pushforward`;
* `DerivedGeometry.Prestack.exists_edge_comp`, `DerivedGeometry.Prestack.exists_edge_comparison`:
  edges over composites;
* `DerivedGeometry.Prestack.IsChartMap.of_compStruct`: homotopic maps give maps of charts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Every vertex of the dg algebras is that of its algebra. -/
theorem algebraVertex_algebraOf (v : (DGAlgebra k) _⦋0⦌) : algebraVertex (algebraOf v) = v :=
  (CoherentNerve.eq_vertexOf_obj v).symm

namespace Prestack

variable (Y : Prestack k)

/-- The dg points are left fibred over dg algebras. -/
theorem leftFibrations_algebra : SSet.leftFibrations (dgPoints.algebra Y) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2

variable {Y}

/-- A dg point moves along a map of dg algebras to a point over the target algebra. -/
theorem exists_dgPoints_pushforward (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (f : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶ R.1) :
    ∃ (x : Y.points _⦋0⦌) (hx : (x, algebraVertex R) ∈ (dgPoints Y).obj (op ⦋0⦌))
      (e : Edge (X := (dgPoints Y : SSet.{u + 1})) y ⟨(x, algebraVertex R), hx⟩),
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge := by
  have hsrc : (DGAlgebra k).δ 1 (algebraEdge f).edge = y.1.2 :=
    (algebraEdge f).src_eq.trans (algebraVertex_algebraOf _)
  obtain ⟨e, he, hep, -⟩ := (InfinityCat.isCoCartesianFibration_of_leftFibrations Y.2).2 y.1.1
    ((toAnimated k).app _ (algebraEdge f).edge)
    ((δ_naturality_apply (toAnimated k) 1 _).symm.trans
      ((congrArg ((toAnimated k).app _) hsrc).trans y.2.symm))
  have hx : (Y.points.δ 0 e, algebraVertex R) ∈ (dgPoints Y).obj (op ⦋0⦌) := by
    change Y.proj.app _ (Y.points.δ 0 e) = (toAnimated k).app _ (algebraVertex R)
    rw [δ_naturality_apply, hep, ← δ_naturality_apply, (algebraEdge f).tgt_eq]
  refine ⟨_, hx, Edge.mk ⟨(e, (algebraEdge f).edge), hep⟩ (Subtype.ext (Prod.ext he hsrc))
    (Subtype.ext (Prod.ext rfl (algebraEdge f).tgt_eq)), rfl⟩

variable {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f : R.1 ⟶ S.1} {g : S.1 ⟶ T.1}
  {x y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- The algebras at the ends of an edge over a map are those of the map. -/
theorem algebra_src_tgt (e : Edge x y)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge) :
    (dgPoints.algebra Y).app _ x = algebraVertex R ∧
      (dgPoints.algebra Y).app _ y = algebraVertex S := by
  constructor
  · rw [← e.src_eq]
    exact (δ_naturality_apply (dgPoints.algebra Y) (1 : Fin 2) e.edge).trans
      ((congrArg _ he).trans (algebraEdge f).src_eq)
  · rw [← e.tgt_eq]
    exact (δ_naturality_apply (dgPoints.algebra Y) (0 : Fin 2) e.edge).trans
      ((congrArg _ he).trans (algebraEdge f).tgt_eq)

/-- Edges of dg points over two maps of algebras compose over the composite. -/
theorem exists_edge_comp (e : Edge x y) (e' : Edge y z)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge)
    (he' : (dgPoints.algebra Y).app _ e'.edge = (algebraEdge g).edge) :
    ∃ e'' : Edge x z, (dgPoints.algebra Y).app _ e''.edge = (algebraEdge (f ≫ g)).edge := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom f) (algebraMapHom g)
    (algebraMapHom (f ≫ g))).2 (homOfMap_comp f g).symm
  let c' := c.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  let d : Edge ((dgPoints.algebra Y).app _ x) ((dgPoints.algebra Y).app _ z) :=
    Edge.mk (algebraEdge (f ≫ g)).edge
      ((algebraEdge (f ≫ g)).src_eq.trans (algebra_src_tgt e he).1.symm)
      ((algebraEdge (f ≫ g)).tgt_eq.trans (algebra_src_tgt e' he').2.symm)
  obtain ⟨e'', he'', -⟩ := (leftFibrations_algebra Y).exists_composite e e' (b := d)
    (Edge.CompStruct.mk c'.simplex (c'.d₂.trans he.symm) (c'.d₀.trans he'.symm) c'.d₁)
  exact ⟨e'', he''⟩

/-- An edge over a composite factors through any edge over the first map. -/
theorem exists_edge_comparison (e : Edge x y) (e'' : Edge x z)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge f).edge)
    (he'' : (dgPoints.algebra Y).app _ e''.edge = (algebraEdge (f ≫ g)).edge) :
    ∃ e' : Edge y z, (dgPoints.algebra Y).app _ e'.edge = (algebraEdge g).edge := by
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom f) (algebraMapHom g)
    (algebraMapHom (f ≫ g))).2 (homOfMap_comp f g).symm
  let c' := c.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  let d : Edge ((dgPoints.algebra Y).app _ y) ((dgPoints.algebra Y).app _ z) :=
    Edge.mk (algebraEdge g).edge ((algebraEdge g).src_eq.trans (algebra_src_tgt e he).2.symm)
      ((algebraEdge g).tgt_eq.trans (algebra_src_tgt e'' he'').2.symm)
  obtain ⟨e', he', -⟩ := (leftFibrations_algebra Y).exists_comparison e e'' (b := d)
    (Edge.CompStruct.mk c'.simplex (c'.d₂.trans he.symm) c'.d₀ (c'.d₁.trans he''.symm))
  exact ⟨e', he'⟩

/-- Homotopic maps of dg algebras give maps of charts together. -/
theorem IsChartMap.of_compStruct {y y' : AffineChart Y} {f g : y.algebra.1 ⟶ y'.algebra.1}
    (hf : IsChartMap y y' f)
    (c : Edge.CompStruct (algebraEdge f) (Edge.id (algebraVertex y'.algebra)) (algebraEdge g)) :
    IsChartMap y y' g := by
  obtain ⟨e, he⟩ := hf
  let a := dgPoints.algebra Y
  have hy : algebraVertex y.algebra = a.app _ y.1 := algebraVertex_algebraOf _
  have hy' : algebraVertex y'.algebra = a.app _ y'.1 := algebraVertex_algebraOf _
  let b : Edge (a.app _ y.1) (a.app _ y'.1) := Edge.mk (algebraEdge g).edge
    ((algebraEdge g).src_eq.trans hy) ((algebraEdge g).tgt_eq.trans hy')
  obtain ⟨e', he', -⟩ := (leftFibrations_algebra Y).exists_composite e (Edge.id y'.1) (b := b)
    (Edge.CompStruct.mk c.simplex (c.d₂.trans he.symm) (c.d₀.trans (by
      rw [Edge.id_edge, hy', Edge.map_edge, Edge.id_edge, σ_naturality_apply])) c.d₁)
  exact ⟨e', he'⟩

end Prestack

end DerivedGeometry
