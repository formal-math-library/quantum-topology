/-
Parts of world sheets cut down to open sets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartCollar
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartDiffeomorph

/-!
# Smaller parts

An identification of parts of world sheets restricts to an open set which holds the boundary and
the bulk insertions; in particular such a set of a sheet is a part of that sheet and of itself.

## Main definitions

* `DefectTQFT.FRS.SheetPart.restrict`: the restricted identification.
* `DefectTQFT.FRS.SheetPart.ofOpen`: an open set as a part of one sheet twice.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

namespace SheetPart

variable (P : SheetPart X Y) (U : Set X.carrier) (hU : IsOpen U)
  (hbd : (𝓡∂ 2).boundary X.carrier ⊆ U) (hbulk : ∀ b, X.bulkPt b ∈ U)

include hbd in
theorem boundary_subset_restrOpen_target :
    (𝓡∂ 2).boundary Y.carrier ⊆ (P.toPart.restrOpen U hU).target := fun y hy => by
  have h := P.boundary_target hy
  refine ⟨h, hbd ((P.boundary_iff _ (P.toPart.map_target h)).1 ?_)⟩
  rwa [P.toPart.right_inv h]

/-- The identification over the smaller part. -/
def restrict : SheetPart X Y where
  toPart := P.toPart.restrOpen U hU
  isSmoothPart := ⟨P.isSmoothPart.smooth.mono inter_subset_left,
    P.isSmoothPart.smooth_symm.mono inter_subset_left⟩
  preserves x hx := P.preserves x hx.1
  boundary_iff x hx := P.boundary_iff x hx.1
  boundary_source _ hx := ⟨P.boundary_source hx, hbd hx⟩
  boundary_target := P.boundary_subset_restrOpen_target U hU hbd
  bulk := P.bulk
  bulk_injective := P.bulk_injective
  bulk_source b := ⟨P.bulk_source b, hbulk b⟩
  bulk_pt := P.bulk_pt
  bulk_vec := P.bulk_vec
  bulk_left := P.bulk_left
  bulk_right := P.bulk_right
  bulk_field := P.bulk_field
  bdry := (Equiv.subtypeEquivRight fun b => iff_of_true
      ⟨P.boundary_source (X.bdryPt_boundary b), hbd (X.bdryPt_boundary b)⟩
      (P.boundary_source (X.bdryPt_boundary b))).trans
    (P.bdry.trans (Equiv.subtypeEquivRight fun b => iff_of_true
      (P.boundary_target (Y.bdryPt_boundary b))
      (P.boundary_subset_restrOpen_target U hU hbd (Y.bdryPt_boundary b))))
  bdry_pt b := P.bdry_pt ⟨b.1, b.2.1⟩
  bdry_vec b := P.bdry_vec ⟨b.1, b.2.1⟩
  bdry_colour b := P.bdry_colour ⟨b.1, b.2.1⟩
  bdry_source b := P.bdry_source ⟨b.1, b.2.1⟩
  bdry_target b := P.bdry_target ⟨b.1, b.2.1⟩
  bdry_field b := P.bdry_field ⟨b.1, b.2.1⟩
  segment x y hx := P.segment x y hx.1

/-- Doubles which correspond over a part correspond over a smaller one. -/
theorem matches_restrict [RightRigidCategory C] {D : Double X} {D' : Double Y}
    (h : P.toSheetPatch.Matches D D') :
    (P.restrict U hU hbd hbulk).toSheetPatch.Matches D D' :=
  ⟨fun x hx => h.height x hx.1, h.marks⟩

/-- An open set of a sheet as a part of it twice. -/
def ofOpen : SheetPart X X :=
  (ofDiffeomorph (Diffeomorph.refl (𝓡∂ 2) X.carrier ∞) (fun _ => by
      simpa using Manifold.Orientation.preservesAt_id X.orientation _)
    (fun _ _ => rfl) (fun _ => EventuallyEq.rfl) (fun _ => EventuallyEq.rfl)).restrict U hU hbd
      hbulk

theorem ofOpen_source : (ofOpen U hU hbd hbulk).toPart.source = U :=
  univ_inter U

theorem coe_ofOpen : ⇑(ofOpen U hU hbd hbulk).toPart = id :=
  rfl

/-- A double corresponds to itself. -/
theorem matches_ofOpen [RightRigidCategory C] (D : Double X) :
    (ofOpen U hU hbd hbulk).toSheetPatch.Matches D D where
  height _ _ := rfl
  marks b m hm hb := ⟨m, hm, Prod.ext hb rfl, 1, one_pos, by
    rw [coe_ofOpen, mfderiv_id, one_smul]
    rfl⟩

/-- The collar is not changed. -/
theorem mapCollar_ofOpen (c : BoundaryCollar X.carrier)
    (hc : range c.map ⊆ (ofOpen U hU hbd hbulk).toPart.source) :
    (ofOpen U hU hbd hbulk).mapCollar c hc = c :=
  rfl

end SheetPart

end DefectTQFT.FRS

end
