/-
The incidence system of a lifted piece.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Planes
import Canon.Bridge.Proofs.TorusTheorem.Homology.VertexPotential
import Canon.Lemmas.TorusTheorem.Homology.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Orientation

/-!
# The incidence system of a lifted piece

The lifted faces of a lifted piece, moved by the fundamental group as its deck transformations,
with their signed faces, the signs of an orientation and a plane for each triangle.

## Main definitions

* `TorusTheorem.IsLiftedPiece.orientation`: an orientation of the tetrahedra below.
* `TorusTheorem.IsLiftedPiece.planeOf`: the plane of a lifted face.
* `TorusTheorem.IsLiftedPiece.incidence`: the incidence system.

## Main results

* `TorusTheorem.IsLiftedPiece.rim_cases`: the rim at a boundary triangle and at another one.
-/

open Set Topology Geometry
open Canon (topFaces)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces outside)
open Canon.TriangleSurface (IsTetrahedralOrientation)

variable {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

include h in
omit [FiniteDimensional ℝ E] in
/-- The tetrahedra below have an orientation. -/
theorem exists_orientation :
    ∃ P, IsTetrahedralOrientation (topFaces h.covered.finite_K 3) P :=
  Canon.SphereTheorem.exists_tetrahedralOrientation h.bounded.isOrientableManifold h.covered.finite_K
    h.covered.isPLMapOn.1 h.covered.injOn

/-- An orientation of the tetrahedra below. -/
def orientation : E → E → E → E → Prop :=
  h.exists_orientation.choose

omit [FiniteDimensional ℝ E] in
/-- The chosen orientation is one. -/
theorem orientation_spec :
    IsTetrahedralOrientation (topFaces h.covered.finite_K 3) h.orientation :=
  h.exists_orientation.choose_spec

/-- The plane of a lifted face. -/
def planeOf (a : Finset T) : Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M) :=
  (exists_plane h w₀).choose a

/-- The plane of a lifted face with a vertex over the boundary is that of the vertex. -/
theorem planeOf_eq {a : Finset T} (ha : a ∈ liftedFaces p K ρ) {v : T} (hv : v ∈ a)
    (hb : p v ∈ Canon.manifoldBoundary 3 M) :
    h.planeOf w₀ a = h.universal.pieceAt w₀ _ v hb :=
  (exists_plane h w₀).choose_spec.2 a ha v hv hb

/-- The fundamental group moves the lifted cells as its deck transformations. -/
@[implicit_reducible]
def deckAction (k : ℕ) : MulAction (FundamentalGroup M (p w₀)) (LiftedCell p K ρ k) :=
  have := locallyPathConnectedSpace_cover h
  { smul := fun g x => ⟨x.1.image (((deckLoopEquiv h.universal w₀).symm g) • ·),
      image_deck_mem _ x.2.1, by
        rw [Finset.card_image_of_injective _ (MulAction.injective _), x.2.2]⟩
    one_smul := fun x => Subtype.ext <| by
      show x.1.image (((deckLoopEquiv h.universal w₀).symm 1) • ·) = x.1
      rw [map_one]
      exact (Finset.image_congr fun v _ => one_smul _ v).trans Finset.image_id
    mul_smul := fun g g' x => Subtype.ext <| by
      show x.1.image (((deckLoopEquiv h.universal w₀).symm (g * g')) • ·) =
        (x.1.image (((deckLoopEquiv h.universal w₀).symm g') • ·)).image
          (((deckLoopEquiv h.universal w₀).symm g) • ·)
      rw [Finset.image_image, map_mul]
      exact Finset.image_congr fun v _ => mul_smul _ _ v }

/-- The incidence system of a lifted piece. -/
def incidence :
    Incidence (FundamentalGroup M (p w₀)) (Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M)) where
  Cell k := LiftedCell p K ρ k
  action k := h.deckAction w₀ k
  face k := cellFace p K ρ coord k
  coface k := cellCofaces h.covered k
  weight := cellWeight h.orientation coord
  plane t := h.planeOf w₀ t.1
  free k g x hx := by
    have := locallyPathConnectedSpace_cover h
    have e := eq_one_of_image_deck h.universal h.covered x.2.1 (congrArg Subtype.val hx)
    exact ((deckLoopEquiv h.universal w₀).symm).map_eq_one_iff.1 e
  face_smul k g x := by
    have := locallyPathConnectedSpace_cover h
    let δ := (deckLoopEquiv h.universal w₀).symm g
    have hinj : Function.Injective fun v : T => δ • v := MulAction.injective δ
    unfold cellFace
    rw [Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single]
    refine (Finset.sum_bij
      (fun v _ => (⟨δ • v.1, Finset.mem_image_of_mem _ v.2⟩ :
        {w // w ∈ ((h.deckAction w₀ (k + 1)).smul g x).1}))
      (fun v _ => Finset.mem_attach _ _)
      (fun a _ b _ e => Subtype.ext (hinj (congrArg Subtype.val e)))
      (fun w _ => ?_) fun v _ => ?_).symm
    · obtain ⟨u, hu, e⟩ := Finset.mem_image.1 w.2
      exact ⟨⟨u, hu⟩, Finset.mem_attach _ _, Subtype.ext e⟩
    · refine congrArg₂ Finsupp.single (Subtype.ext ?_) ?_
      · exact Finset.image_erase hinj x.1 v.1
      · exact (vertexSign_image (f := fun u => δ • u) hinj.injOn
          (fun u _ => congrArg coord (δ.2 u)) v.2).symm
  face_face k x := cellFace_cellFace h.covered x
  aug_face x := aug_cellFace h.covered x
  mem_coface k y x := (mem_cellCofaces h.covered).trans cellFace_ne_zero_iff.symm
  weight_smul g q := congrArg (baseWeight h.orientation) (image_deck_coord _ q.1)
  plane_smul g t := by
    have := locallyPathConnectedSpace_cover h
    refine ((exists_plane h w₀).choose_spec.1 _ t.1 t.2.1).trans ?_
    rw [← deckLoopEquiv_apply, MulEquiv.apply_symm_apply]
    rfl

/-- A triangle is on one tetrahedron and has a rim, all its vertices being over the boundary, or
it is on two and has none. -/
theorem rim_cases (t : LiftedCell p K ρ 2) :
    (∃ q : LiftedCell p K ρ 3, cellCofaces h.covered 2 t = {q} ∧
        (h.incidence w₀).rim t =
          cellWeight h.orientation coord q * cellFace p K ρ coord 2 q t ∧
        (h.incidence w₀).rim t ≠ 0 ∧ ∀ v ∈ t.1, p v ∈ Canon.manifoldBoundary 3 M) ∨
      ∃ q q' : LiftedCell p K ρ 3, q ≠ q' ∧ cellCofaces h.covered 2 t = {q, q'} ∧
        (h.incidence w₀).rim t = 0 := by
  have hdef : (h.incidence w₀).rim t = ∑ q ∈ cellCofaces h.covered 2 t,
      cellWeight h.orientation coord q * cellFace p K ρ coord 2 q t := rfl
  rcases exists_cofaces h.covered t with ⟨q, hq, hv⟩ | ⟨q, q', hne, hq⟩
  · have hset : cellCofaces h.covered 2 t = {q} := by
      ext x
      rw [mem_cellCofaces, hq, Finset.mem_singleton]
    rw [hset, Finset.sum_singleton] at hdef
    exact Or.inl ⟨q, hset, hdef, hdef ▸ mul_ne_zero (cellWeight_ne_zero _ q)
      (cellFace_ne_zero_iff.2 ((hq q).2 rfl)), fun v hv' => h.outside_eq ▸ hv v hv'⟩
  · have hset : cellCofaces h.covered 2 t = {q, q'} := by
      ext x
      rw [mem_cellCofaces, hq, Finset.mem_insert, Finset.mem_singleton]
    rw [hset, Finset.sum_pair hne] at hdef
    exact Or.inr ⟨q, q', hne, hset, hdef.trans (cellWeight_mul_cellFace h.covered h.orientation_spec
      ((hq q).2 (Or.inl rfl)) ((hq q').2 (Or.inr rfl)) hne)⟩

end IsLiftedPiece

end TorusTheorem
