/-
Planar loops of states are twists of segments of their ends and letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# Planar loops from segments

The twist of the first letter of a state is the loop of that letter behind the ends, and a scan
carries automorphisms of the forest of ends and letters to those of the scanned one.  So every
planar loop of a state is given by an element of the subgroup of twists of segments of the forest
of its ends and letters.

## Main definitions

* `Push.HasEndsLaws`: twists and scans commute with the ends.

## Main results

* `Push.IsPlanar.exists_segments`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Twists and scans commute with the ends. -/
structure HasEndsLaws : Prop where
  /-- The twist of the first letter acts behind the ends. -/
  twist {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q) (cs : NestColouring q L)
    (ps : List (Fin q × Fin q)) :
    (endsHom D ps (L := PUnit.unit :: L) (c, cs)
      (endsBehind D ps (L := PUnit.unit :: L) (c, cs)
        (letterLoop (Forest.act D.mul q c) (Forest.openForest D.mul D.unit q cs) D.twist))).hom =
      (twistCell D c cs ps).hom
  /-- A scan carries the automorphisms given behind the ends. -/
  scan {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (t : State L')
    (x : Aut (Forest.openForest D.mul D.unit t.count (endsColouring t.pairs t.colouring))) :
    (endsHom D (scanState f t).pairs (scanState f t).colouring (scanEnds D f t x)).hom =
      (stateCell D f t).inv ≫
        f.eval (letterValue D) (fun g => layerValue D g) ◁
          (endsHom D t.pairs t.colouring x).hom ≫ (stateCell D f t).hom

variable {D}

/-- The twist of the first letter is a twist of a segment behind the ends. -/
theorem endsBehind_letterLoop_mem {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    endsBehind D ps (L := PUnit.unit :: L) (c, cs)
        (letterLoop (Forest.act D.mul q c) (Forest.openForest D.mul D.unit q cs) D.twist) ∈
      segments D (endsColouring ps (L := PUnit.unit :: L) (c, cs)) :=
  endsBehind_mem ps _ (letterLoop_mem PUnit.unit L cs)

/-- **Planar loops of a state are twists of segments of its ends and letters.** -/
theorem IsPlanar.exists_segments (h : HasLayerLaws.{w, v, u₁, u} D)
    (he : HasEndsLaws.{w, v, u₁, u} D) {L : List PUnit.{u + 1}} {s : State L}
    {z : s.value D ⟶ s.value D} (hz : IsPlanar D s z) :
    ∃ x ∈ segments D (endsColouring s.pairs s.colouring),
      z = (endsHom D s.pairs s.colouring x).hom := by
  induction hz with
  | twist c cs ps => exact ⟨_, endsBehind_letterLoop_mem c cs ps, (he.twist c cs ps).symm⟩
  | twistInv c cs ps =>
    refine ⟨_, inv_mem (endsBehind_letterLoop_mem c cs ps), ?_⟩
    rw [map_inv]
    exact congrArg Iso.inv (Iso.ext (he.twist c cs ps)).symm
  | id s => exact ⟨1, one_mem _, by rw [map_one]; rfl⟩
  | comp _ _ ih ih' =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨y, hy, rfl⟩ := ih'
    exact ⟨y * x, mul_mem hy hx, by rw [map_mul]; rfl⟩
  | scan f _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    exact ⟨scanEnds D f _ x, scanEnds_mem h f _ hx, (he.scan f _ x).symm⟩

end BordismPresentation.Push
