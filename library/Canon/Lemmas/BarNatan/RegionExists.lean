/-
Every planar wiring diagram is the wiring diagram of a planar arc diagram.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarCheckerboard

/-!
# Regions of a planar wiring diagram

A wiring diagram that passes the count `BarNatan.ArcDiagram.IsDrawable` is the wiring diagram of a
planar arc diagram: regions can be built for it.  One region of every connected piece of the
picture is chosen, the chosen regions are made one region, in which all the pieces and all the
closed arcs lie side by side, and every closed arc gets one more region, its inside.

## Main results

* `BarNatan.ArcDiagram.IsDrawable.exists_planarArcDiagram`: a planar wiring diagram is the wiring
  diagram of a planar arc diagram.
-/

open CombinatorialMapB

namespace BarNatan

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The faces of the arcs between marked points of a wiring diagram: the cycles of the rotation
followed by the arcs, fixed points included. -/
abbrev BoundaryFace (D : ArcDiagram ι ks k) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid (rotPerm ι ks k * D.pairPerm))

/-- The connected pieces of the arcs between marked points of a wiring diagram together with
the circles that carry them. -/
abbrev ArcPiece (D : ArcDiagram ι ks k) : Type :=
  ↥(Finset.univ.image fun x : ArcEnd ι ks k => D.ball (circle x) (Fintype.card ι))

/-- The piece of a wiring diagram on which a marked point lies. -/
def arcPieceOf (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) : D.ArcPiece :=
  ⟨D.ball (circle x) (Fintype.card ι), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

/-- Every piece of a wiring diagram carries a marked point. -/
theorem arcPieceOf_surjective (D : ArcDiagram ι ks k) : Function.Surjective D.arcPieceOf := by
  rintro ⟨P, hP⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
  exact ⟨x, rfl⟩

/-- The two ends of an arc of a wiring diagram lie on one piece. -/
theorem arcPieceOf_pair (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) :
    D.arcPieceOf (D.pair x) = D.arcPieceOf x :=
  Subtype.ext (D.ball_eq_of_adj ⟨x, rfl, rfl⟩).symm

/-- A marked point and the next one on its circle lie on one piece. -/
theorem arcPieceOf_rotPerm (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) :
    D.arcPieceOf (rotPerm ι ks k x) = D.arcPieceOf x :=
  Subtype.ext (congrArg (fun c => D.ball c (Fintype.card ι)) (circle_rotPerm x))

/-- All marked points of one face of a wiring diagram lie on one piece. -/
theorem arcPieceOf_eq_of_sameCycle (D : ArcDiagram ι ks k) {x y : ArcEnd ι ks k}
    (h : (rotPerm ι ks k * D.pairPerm).SameCycle x y) : D.arcPieceOf x = D.arcPieceOf y :=
  Equiv.Perm.sameCycle_one.1 (sameCycle_map (f := rotPerm ι ks k * D.pairPerm) (g := 1)
    D.arcPieceOf (fun a => ((D.arcPieceOf_rotPerm (D.pair a)).trans (D.arcPieceOf_pair a)).symm) h)

/-- A function on the marked points that does not change along the arcs nor along the circles
takes one value on every piece. -/
theorem apply_eq_of_arcPieceOf_eq (D : ArcDiagram ι ks k) {β : Type*} {G : ArcEnd ι ks k → β}
    (hpair : ∀ x, G (D.pair x) = G x) (hrot : ∀ x, G (rotPerm ι ks k x) = G x)
    {x y : ArcEnd ι ks k} (h : D.arcPieceOf x = D.arcPieceOf y) : G x = G y := by
  have h1 := (D.ball_eq_iff_orbitRel x y).1 (congrArg Subtype.val h)
  rw [MulAction.orbitRel_apply] at h1
  obtain ⟨g, rfl⟩ := h1
  refine apply_closure_eq (f := G) ?_ g.2 y
  intro g hg d
  rcases hg with rfl | hg
  · exact hrot d
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    exact hpair d

/-- The piece that a face of a wiring diagram borders. -/
def facePieceOf (D : ArcDiagram ι ks k) : D.BoundaryFace → D.ArcPiece :=
  Quotient.lift D.arcPieceOf fun _ _ h => D.arcPieceOf_eq_of_sameCycle h

/-- Every piece of a wiring diagram borders a face. -/
theorem facePieceOf_surjective (D : ArcDiagram ι ks k) : Function.Surjective D.facePieceOf := by
  intro P
  obtain ⟨x, rfl⟩ := D.arcPieceOf_surjective P
  exact ⟨⟦x⟧, rfl⟩

/-- A face chosen on every piece of a wiring diagram. -/
noncomputable def chosenFace (D : ArcDiagram ι ks k) : D.ArcPiece → D.BoundaryFace :=
  Function.surjInv D.facePieceOf_surjective

/-- The chosen face of a piece borders that piece. -/
theorem facePieceOf_chosenFace (D : ArcDiagram ι ks k) (P : D.ArcPiece) :
    D.facePieceOf (D.chosenFace P) = P :=
  Function.surjInv_eq D.facePieceOf_surjective P

/-- Different pieces have different chosen faces. -/
theorem chosenFace_injective (D : ArcDiagram ι ks k) : Function.Injective D.chosenFace :=
  Function.injective_surjInv D.facePieceOf_surjective

/-- The regions built for a wiring diagram: `none` is the common region made of the chosen
faces, in which all the pieces and all the closed arcs lie side by side; every face that is not
chosen is a region of its own; and every closed arc has one region, its inside. -/
abbrev BuiltRegion (D : ArcDiagram ι ks k) : Type :=
  Option ({a : D.BoundaryFace // a ∉ Set.range D.chosenFace} ⊕ Fin D.loops)

/-- The built region in which a face lies: the common region for a chosen face, and the face
itself otherwise. -/
noncomputable def faceBuiltRegion (D : ArcDiagram ι ks k) (a : D.BoundaryFace) : D.BuiltRegion :=
  haveI := Classical.propDecidable (a ∈ Set.range D.chosenFace)
  if h : a ∈ Set.range D.chosenFace then none else some (Sum.inl ⟨a, h⟩)

/-- The built region that borders the piece of circle ending at a marked point. -/
noncomputable def builtRegionOf (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) : D.BuiltRegion :=
  D.faceBuiltRegion ⟦x⟧

/-- The built region is the same at the two ends of the side of an arc that a face follows. -/
theorem builtRegionOf_rotPerm_pair (D : ArcDiagram ι ks k) (x : ArcEnd ι ks k) :
    D.builtRegionOf (rotPerm ι ks k (D.pair x)) = D.builtRegionOf x :=
  congrArg D.faceBuiltRegion (Quotient.sound
    (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ x)))

/-- The built region at the base point of a circle: for a circle with marked points the region
of the piece of circle between its last and its first marked point, and the common region for a
circle without marked points. -/
noncomputable def builtBaseOf (D : ArcDiagram ι ks k) : Option ι → D.BuiltRegion
  | none =>
    if h : 0 < k then D.builtRegionOf (Sum.inl ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩) else none
  | some i => if h : 0 < ks i then D.builtRegionOf (Sum.inr ⟨i, ⟨0, h⟩⟩) else none

/-- The built region at the base point of a circle with marked points is the region of the piece
of circle between its last and its first marked point. -/
theorem builtRegionOf_eq_builtBaseOf (D : ArcDiagram ι ks k) :
    (∀ q : Fin k, (q : ℕ) + 1 = k → D.builtRegionOf (Sum.inl q) = D.builtBaseOf none) ∧
      ∀ (i : ι) (p : Fin (ks i)), (p : ℕ) = 0 →
        D.builtRegionOf (Sum.inr ⟨i, p⟩) = D.builtBaseOf (some i) := by
  refine ⟨fun q hq => ?_, fun i p hp => ?_⟩
  · have hk : 0 < k := by omega
    have hq' : q = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext (by simp only; omega)
    rw [builtBaseOf, dif_pos hk, hq']
  · have hk : 0 < ks i := by omega
    have hp' : p = ⟨0, hk⟩ := Fin.ext hp
    rw [builtBaseOf, dif_pos hk, hp']

/-- The built regions are connected: a colouring of them that does not change across the arcs
between marked points nor across the closed arcs is constant. -/
theorem apply_builtRegion_eq (D : ArcDiagram ι ks k) {β : Type*} (g : D.BuiltRegion → β)
    (hpair : ∀ x, g (D.builtRegionOf (D.pair x)) = g (D.builtRegionOf x))
    (hloop : ∀ l : Fin D.loops, g (some (Sum.inr l)) = g none) (r : D.BuiltRegion) :
    g r = g none := by
  have hrot : ∀ x, g (D.builtRegionOf (rotPerm ι ks k x)) = g (D.builtRegionOf x) := by
    intro x
    have h := D.builtRegionOf_rotPerm_pair (D.pair x)
    rw [D.pair_pair] at h
    rw [h, hpair]
  rcases r with _ | ⟨a, ha⟩ | l
  · rfl
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, hy⟩ := Quotient.exists_rep (D.chosenFace (D.arcPieceOf x))
    have hpiece : D.arcPieceOf y = D.arcPieceOf x := by
      have h := D.facePieceOf_chosenFace (D.arcPieceOf x)
      rw [← hy] at h
      exact h
    have hy' : D.builtRegionOf y = none := by
      unfold builtRegionOf faceBuiltRegion
      rw [hy]
      exact dif_pos ⟨_, rfl⟩
    have hx' : D.builtRegionOf x = some (Sum.inl ⟨⟦x⟧, ha⟩) := by
      unfold builtRegionOf faceBuiltRegion
      exact dif_neg ha
    rw [← hx', ← hy']
    exact (D.apply_eq_of_arcPieceOf_eq (G := fun z => g (D.builtRegionOf z)) hpair hrot
      hpiece).symm
  · exact hloop l

/-- The count of the built regions: with the faces and the closed arcs they satisfy the count
that makes the regions and the pieces of a picture a tree. -/
theorem card_builtRegion (D : ArcDiagram ι ks k) :
    D.numFaces + D.loops + 1 = D.numPieces + Nat.card D.BuiltRegion := by
  have h1 : Nat.card D.BoundaryFace = D.numFaces := by
    unfold numFaces Diagram.numCycles
    rw [Fintype.card_eq_nat_card]
  have h2 : Nat.card D.ArcPiece = D.numPieces := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  have h3 : (Set.range D.chosenFace).ncard = D.numPieces := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective D.chosenFace_injective, h2]
  have h4 := Set.ncard_add_ncard_compl (Set.range D.chosenFace)
  have h5 : Nat.card {a : D.BoundaryFace // a ∉ Set.range D.chosenFace} =
      (Set.range D.chosenFace)ᶜ.ncard := Nat.card_coe_set_eq _
  rw [Finite.card_option, Nat.card_sum, Nat.card_fin, h5]
  omega

/-- A planar wiring diagram is the wiring diagram of a record of a planar arc diagram. -/
theorem IsDrawable.exists_planarArcCode {D : ArcDiagram ι ks k} (h : D.IsDrawable) :
    ∃ P : PlanarArcCode ι ks k, P.toArcDiagram = D := by
  let e : D.BuiltRegion ≃ Fin (Nat.card D.BuiltRegion) := Finite.equivFin _
  refine ⟨PlanarArcCode.mk D (Nat.card D.BuiltRegion) (fun x => e (D.builtRegionOf x))
    (fun c => e (D.builtBaseOf c)) (fun l => s(e none, e (some (Sum.inr l))))
    ⟨h, fun x => congrArg e (D.builtRegionOf_rotPerm_pair x),
      ⟨fun q hq => congrArg e (D.builtRegionOf_eq_builtBaseOf.1 q hq),
        fun i p hp => congrArg e (D.builtRegionOf_eq_builtBaseOf.2 i p hp)⟩, ?_,
      D.card_builtRegion⟩, rfl⟩
  intro f hf hl r r'
  have key : ∀ s : D.BuiltRegion, f (e s) = f (e none) :=
    D.apply_builtRegion_eq (fun s => f (e s)) hf fun l => by
      have h1 := hl l
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at h1
      exact h1.symm
  have hr := key (e.symm r)
  have hr' := key (e.symm r')
  rw [Equiv.apply_symm_apply] at hr hr'
  rw [hr, hr']

/-- A planar wiring diagram is the wiring diagram of a planar arc diagram. -/
theorem IsDrawable.exists_planarArcDiagram {D : ArcDiagram ι ks k} (h : D.IsDrawable) :
    ∃ P : PlanarArcDiagram ι ks k, P.toArcDiagram = D := by
  obtain ⟨P, rfl⟩ := h.exists_planarArcCode
  exact ⟨PlanarArcDiagram.mk P, rfl⟩

end ArcDiagram

end BarNatan
