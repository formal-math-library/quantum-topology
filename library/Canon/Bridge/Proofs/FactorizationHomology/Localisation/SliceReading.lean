/-
Data on the morphisms over an object that read as a functor on disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceSimplices
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Restriction
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.EdgeCocone

/-!
# Readings of the part over an object

Let `F` be a functor on the objects with a property, with a linear structure, and let `M` be an
object.  A `SliceReading` of data on a simplicial set gives a vertex for every morphism to `M`
from an object with the property, an edge for every morphism over `M` up to a path, and triangles
of such edges that read as the triangles of `F`; these vertices are all the vertices and these
edges generate all the edges.
-/

universe w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P} {K : SSet.{w + 2}}

/-- Data on `K` that read as `F` on the morphisms to `M`. -/
structure SliceReading (L : F.LinearStructure k) (Large : C → Prop)
    (hP : ∀ D : {D : C // P D}, ¬ Large D.1) (M : C) (T : CellMap k K) where
  /-- The vertex of a morphism to `M`. -/
  vertex : ∀ D : {D : C // P D}, (D.1 ⟶ M) → K _⦋0⦌
  vertex_bijective : Function.Bijective fun p : Σ D : {D : C // P D}, (D.1 ⟶ M) => vertex p.1 p.2
  obj_vertex : ∀ D f, T.obj (vertex D f) = single (asPr (L.value D))
  /-- The edge of a morphism over `M` up to a path. -/
  edge : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M},
    Path f (a ≫ f') → SSet.Edge (vertex D f) (vertex D' f')
  map_edge : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')),
    T.map (edge a f' γ) ≍ Hom.ofFunctor (C := asPr (L.value D)) (D := asPr (L.value D'))
      ((F.map D D').obj ⟨a⟩) ⟨L.map_additive a, L.map_linear a, L.map_preservesColimits a⟩
  triangle : ∀ {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1) (c : D.1 ⟶ D''.1)
    (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (α : Path c (a ≫ b))
    (β : Path f' (b ≫ f'')) (γ : Path f (a ≫ f')) (δ : Path f (c ≫ f'')),
    (γ.trans (β.map (f := fun q => a ≫ q)
        ((hC D.1 D'.1 M).comp (continuous_const.prodMk continuous_id)))).Homotopic
      ((δ.trans (α.map (f := fun q => q ≫ f'')
        ((hC D.1 D''.1 M).comp (continuous_id.prodMk continuous_const)))).cast rfl
          (Category.assoc a b f'').symm) →
    ∃ t : SSet.Edge.CompStruct (edge a f' γ) (edge b f'' β) (edge c f'' δ),
      T.tri t = sideTriangle (Pick.taut (L := L) (Large := Large) D'' (hP D''))
        (Path.Homotopic.Quotient.mk α)
  induction : ∀ (S : K _⦋1⦌ → Prop), EdgeClosed S →
    (∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')), S (edge a f' γ).edge) → ∀ e, S e

end FactorizationHomology.Bridge

end
