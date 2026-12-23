/-
Small unions of marked discs at the marked points of every marked surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDirected
import Canon.Lemmas.FactorizationHomology.InteriorPlanes

/-!
# Small unions of marked discs around the marks

* `FactorizationHomology.Bridge.exists_planeHom_origin`: every interior point of a surface is the
  origin of a plane in any given neighbourhood.
* `FactorizationHomology.Bridge.exists_markedGerm`: the marks of a marked surface lie in a union of
  marked discs inside any given open subset that contains them.
* `FactorizationHomology.Bridge.isCofiltered_markedDiscs`: the unions of marked discs are directed
  downwards and there is one.
-/

universe u w

open CategoryTheory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

/-- An interior point is the origin of a plane in any neighbourhood. -/
theorem exists_planeHom_origin {M : Surface.{u} false} {x : M} (hx : ¬ M.corners.IsBoundaryPoint x)
    {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ f : Surface.plane.{u} false ⟶ M, Hom.toContinuousMap f (ModelDisk.ofPlane 0) = x ∧
      range (Hom.toContinuousMap f) ⊆ O :=
  Surface.exists_hom_plane_origin hx hO hxO

/-- The marks lie in a union of marked discs inside every open subset that contains them. -/
theorem exists_markedGerm (X : CoveredSurface.{u}) (O : Opens X.marked.surface)
    (hO : ∀ q ∈ X.marked.marks, q ∈ O) :
    ∃ U : Opens X.marked.surface, U ≤ O ∧ (∀ q ∈ X.marked.marks, q ∈ U) ∧
      (restrictMarked X U).marked.IsDiskUnion := by
  obtain ⟨W, hW, hWd⟩ := X.marked.marks.finite_toSet.t2_separation
  choose f hf hfr using fun q : X.marked.marks =>
    exists_planeHom_origin (X.marked.not_isBoundaryPoint q.1 q.2) ((hW q.1).2.inter O.isOpen)
      ⟨(hW q.1).1, hO q.1 q.2⟩
  have hmk : ∀ (q : X.marked.marks) (p : MarkedPointSurface.markedPlane.{u}.surface),
      (Surface.forget false).map (f q) p ∈ X.marked.marks ↔
        p ∈ MarkedPointSurface.markedPlane.{u}.marks := fun q p => by
    refine ⟨fun h => Finset.mem_singleton.2 (Hom.injective (f q) ?_), fun h => ?_⟩
    · refine (?_ : Hom.toContinuousMap (f q) p = q.1).trans (hf q).symm
      by_contra hne
      exact disjoint_left.1 (hWd h q.2 hne) ((hW _).1) (hfr q ⟨p, rfl⟩).1
    · obtain rfl := Finset.mem_singleton.1 h
      exact mem_of_eq_of_mem (hf q) q.2
  let g (q : X.marked.marks) : MarkedPointSurface.markedPlane.{u} ⟶ X.marked := ⟨f q, hmk q⟩
  let U : Opens X.marked.surface := ⟨⋃ q, range (Hom.toContinuousMap (g q).1),
    isOpen_iUnion fun q => (Hom.isOpenEmbedding (g q).1).isOpen_range⟩
  refine ⟨U, fun x hx => ?_, fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, _, hf ⟨q, hq⟩⟩,
    isDiskUnion_restrictMarked_iUnion (Y := X) (fun _ => isDiskUnion_markedPlane) g
      (fun q q' hne => ?_) U rfl⟩
  · obtain ⟨q, z, rfl⟩ := mem_iUnion.1 hx
    exact (hfr q ⟨z, rfl⟩).2
  · exact ((hWd q.2 q'.2 fun h => hne (Subtype.ext h)).mono
      (fun x hx => (hfr q hx).1) fun x hx => (hfr q' hx).1)

section Cofiltered

variable {X : CoveredSurface.{u}} {M₀ : Type w} [TopologicalSpace M₀]
  (e : X.marked.surface ≃ₜ M₀)

instance nonempty_markedDiscs : Nonempty (MarkedDiscs e) := by
  obtain ⟨U, -, hU, hd⟩ := exists_markedGerm X ⊤ fun q _ => trivial
  have h : pullOpens e ⟨e '' U, e.isOpenMap _ U.isOpen⟩ = U :=
    Opens.ext (e.injective.preimage_image _)
  exact ⟨⟨⟨e '' U, e.isOpenMap _ U.isOpen⟩, by rw [h]; exact ⟨hU, hd⟩⟩⟩

instance isCofiltered_markedDiscs : IsCofiltered (MarkedDiscs e) :=
  have : IsCodirectedOrder (MarkedDiscs e) := ⟨fun U U' => exists_markedDiscs_le U U'⟩
  inferInstance

end Cofiltered

end FactorizationHomology.Bridge

end
