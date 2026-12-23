/-
Isomorphisms of maps with fixed lines.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Distance

/-!
# Isomorphisms of maps with fixed lines

A map read off from curves on a surface agrees with the result of a combinatorial move only up to
the names of the darts.  The properties used by the algorithm do not see these names.

## Main definitions

* `Sutured.Nice.LineMap.Iso`: a renaming of the darts.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice.LineMap

/-- A renaming of the darts that keeps the map and the fixed lines. -/
structure Iso (L L' : LineMap) where
  /-- The new name of a dart. -/
  toEquiv : L.toMap.Dart ≃ L'.toMap.Dart
  /-- Alpha edges are kept. -/
  sA : ∀ x, L'.toMap.sA (toEquiv x) = toEquiv (L.toMap.sA x)
  /-- Beta edges are kept. -/
  sB : ∀ x, L'.toMap.sB (toEquiv x) = toEquiv (L.toMap.sB x)
  /-- The alpha axes at the crossings are kept. -/
  fA : ∀ x, L'.toMap.fA (toEquiv x) = toEquiv (L.toMap.fA x)
  /-- The beta axes at the crossings are kept. -/
  fB : ∀ x, L'.toMap.fB (toEquiv x) = toEquiv (L.toMap.fB x)
  /-- The parity is kept. -/
  parity : ∀ x, L'.toMap.parity (toEquiv x) = L.toMap.parity x
  /-- The marking is kept. -/
  marked : ∀ x, L'.toMap.marked (toEquiv x) ↔ L.toMap.marked x
  /-- The fixed alpha lines are kept. -/
  fixedA : ∀ x, L'.fixedA (toEquiv x) ↔ L.fixedA x
  /-- The fixed beta lines are kept. -/
  fixedB : ∀ x, L'.fixedB (toEquiv x) ↔ L.fixedB x

variable {L L' L'' : LineMap}

/-- Keeping all names. -/
protected def Iso.refl (L : LineMap) : Iso L L :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- A renaming after another. -/
protected def Iso.trans (g : Iso L L') (g' : Iso L' L'') : Iso L L'' where
  toEquiv := g.toEquiv.trans g'.toEquiv
  sA x := (g'.sA _).trans (congrArg g'.toEquiv (g.sA x))
  sB x := (g'.sB _).trans (congrArg g'.toEquiv (g.sB x))
  fA x := (g'.fA _).trans (congrArg g'.toEquiv (g.fA x))
  fB x := (g'.fB _).trans (congrArg g'.toEquiv (g.fB x))
  parity x := (g'.parity _).trans (g.parity x)
  marked x := (g'.marked _).trans (g.marked x)
  fixedA x := (g'.fixedA _).trans (g.fixedA x)
  fixedB x := (g'.fixedB _).trans (g.fixedB x)

/-- The renaming of the exchanged maps. -/
protected def Iso.swap (g : Iso L L') : Iso L.swap L'.swap :=
  ⟨g.toEquiv, g.sB, g.sA, g.fB, g.fA, g.parity, g.marked, g.fixedB, g.fixedA⟩

variable (g : Iso L L')
include g

/-- Faces go to faces. -/
theorem Iso.sameFace {x y : L.toMap.Dart} (h : L.toMap.SameFace x y) :
    L'.toMap.SameFace (g.toEquiv x) (g.toEquiv y) :=
  Relation.ReflTransGen.lift g.toEquiv
    (fun a _ hab => hab.imp (fun e => (g.sA a).symm ▸ congrArg g.toEquiv e)
      fun e => (g.sB a).symm ▸ congrArg g.toEquiv e) _ _ h

/-- The sizes of the faces are kept. -/
theorem Iso.half_eq (x : L.toMap.Dart) : L'.toMap.half (g.toEquiv x) = L.toMap.half x := by
  have hrot : Semiconj g.toEquiv L.toMap.rot L'.toMap.rot := fun y => by
    show g.toEquiv (L.toMap.sB (L.toMap.sA y)) = _
    rw [SquareMap.rot, g.sA, g.sB]
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  show L'.toMap.rot^[k] (g.toEquiv x) = g.toEquiv x ↔ L.toMap.rot^[k] x = x
  rw [← (hrot.iterate_right k).eq x, g.toEquiv.apply_eq_iff_eq]

/-- What is reached is kept. -/
theorem Iso.reachAcross {k : ℕ} {x : L.toMap.Dart} (h : L.ReachAcross k x) :
    L'.ReachAcross k (g.toEquiv x) := by
  induction h with
  | marked hm => exact .marked ((g.marked _).2 hm)
  | face _ hs ih => exact ih.face (g.sameFace hs)
  | @crossA k x _ hx ih => exact g.fA x ▸ ih.crossA fun e => hx ((g.fixedA x).1 e)
  | @crossB k x _ hx ih => exact g.fB x ▸ ih.crossB fun e => hx ((g.fixedB x).1 e)

/-- Covering without crossing fixed lines is kept. -/
theorem Iso.isCoveredAcross (h : L.IsCoveredAcross) : L'.IsCoveredAcross := fun x =>
  (h (g.toEquiv.symm x)).imp fun _ hk => g.toEquiv.apply_symm_apply x ▸ g.reachAcross hk

/-- Covering across one kind of edges is kept. -/
theorem Iso.isCovered (h : L.toMap.IsCovered) : L'.toMap.IsCovered := fun x => by
  obtain ⟨k, hk⟩ := h (g.toEquiv.symm x)
  suffices key : ∀ z, L.toMap.Reach k z → L'.toMap.Reach k (g.toEquiv z) from
    ⟨k, g.toEquiv.apply_symm_apply x ▸ key _ hk⟩
  intro z hz
  clear hk
  induction hz with
  | marked hm => exact .marked ((g.marked _).2 hm)
  | @face k a b _ hs ih => exact ih.face (hs.imp (fun e => (g.sA a).symm ▸ congrArg g.toEquiv e)
      fun e => (g.sB a).symm ▸ congrArg g.toEquiv e)
  | @cross k a _ ih => exact g.fB a ▸ ih.cross

/-- A side of a fixed beta line that meets a marked face goes to one that does. -/
theorem Iso.marked_side {x : L.toMap.Dart} (h : ∃ y ∈ L.toMap.side x, L.toMap.marked y) :
    ∃ y ∈ L'.toMap.side (g.toEquiv x), L'.toMap.marked y := by
  obtain ⟨y, hy, hm⟩ := h
  exact ⟨g.toEquiv y, Relation.ReflTransGen.lift g.toEquiv
    (fun a _ hab => hab.imp (fun e => (g.sB a).symm ▸ congrArg g.toEquiv e)
      fun e => (g.fA a).symm ▸ congrArg g.toEquiv e) _ _ hy, (g.marked y).2 hm⟩

end Sutured.Nice.LineMap
