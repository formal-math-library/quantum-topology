import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothPoints.MapPoint
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.LeftFibrationComposite

/-!
# Edges between the points of an affine over one algebra

An edge between two points of a slice over a degenerate edge identifies the two edges up to
homotopy.  So the points of `Spec R` over an algebra `S`, for ordinary algebras, that two maps from
`R` to `S` give are joined by an edge only if the maps are equal.

## Main results

* `SSet.leftFibrations.nonempty_edge_fibre`: edges in a fibre of a left fibration.
* `DerivedGeometry.map_eq_of_edge_slicePointOfEdge`: the points of a slice read in a category.
* `DerivedGeometry.eq_of_edge_slicePointOfEdge`: the points that maps of ordinary algebras give.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

/-- Two edges of a left fibration with the same source and the same image end in points of the
fibre joined by an edge. -/
theorem SSet.leftFibrations.nonempty_edge_fibre {X S : SSet.{u}} {q : X ⟶ S}
    (hq : SSet.leftFibrations q) {x y z : X _⦋0⦌} (e : Edge x y) (e' : Edge x z)
    (h : q.app _ e.edge = q.app _ e'.edge) {s : S _⦋0⦌}
    (hy : y ∈ (InfinityCat.fibre q s).obj _) (hz : z ∈ (InfinityCat.fibre q s).obj _) :
    Nonempty (Edge (X := InfinityCat.fibre q s) ⟨y, hy⟩ ⟨z, hz⟩) := by
  have hy' := (InfinityCat.vertex_mem_fibre_iff _ _ _).1 hy
  have hz' := (InfinityCat.vertex_mem_fibre_iff _ _ _).1 hz
  obtain ⟨e'', he, -⟩ := hq.exists_comparison e e' (b := (Edge.id s).ofEq hy'.symm hz'.symm)
    ((Edge.CompStruct.compId (e.map q)).ofEq rfl (by subst hy'; rfl) h)
  exact ⟨Edge.mk ⟨e''.edge, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, he.symm⟩⟩
    (Subtype.ext e''.src_eq) (Subtype.ext e''.tgt_eq)⟩

namespace DerivedGeometry

/-- Edges out of a vertex whose objects of the slice are joined over a degenerate edge have the
same image in the nerve of a category. -/
theorem map_eq_of_edge_slicePointOfEdge {X : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
    (G : X ⟶ nerve C) {a b : X _⦋0⦌} {ψ ψ' : Edge a b}
    (e : Edge (slicePointOfEdge ψ) (slicePointOfEdge ψ'))
    (he : (forgetEdge e).edge = (Edge.id b).edge) : ψ.map G = ψ'.map G := by
  have hp (ψ : Edge a b) : (slicePointEdge (slicePointOfEdge ψ)).edge = ψ.edge :=
    (congrArg SSet.yonedaEquiv ((lift_snd_assoc _ _ _).trans (Category.id_comp _))).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv _)
  obtain ⟨D, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_compStruct_slicePointEdge e
  let D' : Edge a b := D.ofEq rfl (SSet.yonedaEquiv_const b)
  have k₁ := nerve.homEquiv_comp ((c₁.ofEq (f₀₁ := ψ) (f₁₂ := Edge.id b) (f₀₂ := D')
    (hp ψ) he rfl).map G)
  have k₂ := nerve.homEquiv_comp ((c₂.ofEq (f₀₁ := Edge.id a) (f₁₂ := ψ') (f₀₂ := D')
    rfl (hp ψ') rfl).map G)
  rw [Edge.map_id] at k₁ k₂
  exact nerve.homEquiv.injective <|
    ((congrArg (_ ≫ ·) (nerve.homEquiv_id (G.app _ b))).trans (Category.comp_id _)).symm.trans
      ((k₁.trans k₂.symm).trans
        ((congrArg (· ≫ _) (nerve.homEquiv_id (G.app _ a))).trans (Category.id_comp _)))

/-- Maps of ordinary algebras whose points are joined over a degenerate edge are equal. -/
theorem eq_of_edge_slicePointOfEdge {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k}
    {φ φ' : R ⟶ S} (e : Edge
      (slicePointOfEdge ((nerve.edgeMk φ).map (animatedAlgebras.ofAlgebraFunctor k)))
      (slicePointOfEdge ((nerve.edgeMk φ').map (animatedAlgebras.ofAlgebraFunctor k))))
    (he : (forgetEdge e).edge =
      (Edge.id ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm S))).edge) :
    φ = φ' := by
  obtain ⟨Φ, ⟨η⟩, hΦ⟩ := exists_functor_ofAlgebraFunctor_piZero k
  have h := map_eq_of_edge_slicePointOfEdge (animatedAlgebras.piZero k) e he
  have hΦ' (χ : R ⟶ S) : (animatedAlgebras.piZero k).app _
      ((nerve.edgeMk χ).map (animatedAlgebras.ofAlgebraFunctor k)).edge =
        (nerveMap Φ).app _ (nerve.edgeMk χ).edge :=
    congrArg (fun F : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ nerve (CommAlgCat.{u} k) =>
      F.app _ (nerve.edgeMk χ).edge) hΦ
  have h' : (nerve.edgeMk φ).map (nerveMap Φ) = (nerve.edgeMk φ').map (nerveMap Φ) :=
    Edge.ext ((hΦ' φ).symm.trans ((congrArg Edge.edge h).trans (hΦ' φ')))
  have := Functor.Faithful.of_iso η.symm
  exact Φ.map_injective ((nerve.homEquiv_edgeMk_map_nerveMap φ Φ).symm.trans
    ((congrArg nerve.homEquiv h').trans (nerve.homEquiv_edgeMk_map_nerveMap φ' Φ)))

end DerivedGeometry
