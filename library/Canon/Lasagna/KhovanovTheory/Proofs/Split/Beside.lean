/-
Drawn records side by side.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.DrawnRecord
import Canon.Lemmas.BarNatan.RecordBeside
import Canon.Lemmas.Knot.Beside.Step

/-!
# Drawn records side by side

Two drawn records on the two sides of a line of the plane give a drawn record of any union of
their diagrams.

## Main definitions and results

* `Lasagna.DrawnRecord.beside`;
* `Lasagna.DrawnRecord.exists_isFarRight_avoidsLink`: far records avoid a given cobordism.
-/

noncomputable section

open BarNatan Knot Set
open scoped Manifold

namespace Lasagna.DrawnRecord

variable (X Y : DrawnRecord)

/-- A line `x₀ = c` of the plane has the first diagram on its negative and the second on its
positive side. -/
def IsLeftOf : Prop :=
  ∃ c, (∀ i t, X.frame.diagram i t 0 < c) ∧ ∀ j t, c < Y.frame.diagram j t 0

variable {X Y}

/-- Diagrams on the two sides of a line do not meet. -/
theorem IsLeftOf.apart (h : X.IsLeftOf Y) : X.frame.diagram.Apart Y.frame.diagram := by
  obtain ⟨c, hX, hY⟩ := h
  exact fun i j s t e => lt_asymm (hX i s) (e ▸ hY j t)

variable (X Y)

/-- The two records drawn side by side, read by a union of their diagrams. -/
@[simps diagram frame]
def beside {W : OrientedTangleDiagram []} (u : X.diagram.Union Y.diagram W) (h : X.IsLeftOf Y) :
    DrawnRecord where
  diagram := W
  frame := X.frame.beside u.toCodeUnion Y.frame h.apart
  shows' := by
    obtain ⟨c, hX, hY⟩ := id h
    exact X.shows'.beside Y.shows' u h.apart hX hY

/-- All of the diagram is beyond the line `x₀ = b`. -/
def IsFarRight (b : ℝ) : Prop := ∀ j t, b < Y.frame.diagram j t 0

variable {Y} in
theorem IsFarRight.mono {b b' : ℝ} (h : Y.IsFarRight b) (hb : b' ≤ b) : Y.IsFarRight b' :=
  fun j t => hb.trans_lt (h j t)

/-- A coordinate of the diagram is that coordinate of the link. -/
theorem diagram_apply_zero (j : Fin Y.frame.n) (t : ℝ) :
    Y.frame.diagram j t 0 = Y.frame.link j t 0 :=
  (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (Y.frame.isProjectionOf.1 j t)).trans
    (by simp [Diagram.vertProj])

/-- Records far to the right avoid a compact set of the plane. -/
theorem exists_isFarRight_notMem {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompact A) :
    ∃ b, ∀ Z : DrawnRecord, Z.IsFarRight b → ∀ j t, Z.frame.diagram j t ∉ A := by
  obtain ⟨b, hb⟩ := (hA.image (EuclideanSpace.proj (0 : Fin 2)).continuous).bddAbove
  exact ⟨b, fun Z hZ j t h => not_lt.2 (hb ⟨_, h, rfl⟩) (hZ j t)⟩

/-- Records far to the right avoid a compact set of space. -/
theorem exists_isFarRight_disjoint {B : Set (EuclideanSpace ℝ (Fin 3))} (hB : IsCompact B) :
    ∃ b, ∀ Z : DrawnRecord, Z.IsFarRight b → Disjoint Z.link.carrier B := by
  obtain ⟨b, hb⟩ := exists_isFarRight_notMem (hB.image Diagram.contDiff_vertProj.continuous)
  refine ⟨b, fun Z hZ => disjoint_left.2 fun x hx hxB => ?_⟩
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  exact hb Z hZ j t ⟨_, hxB, (Z.frame.isProjectionOf.1 j t).symm⟩

/-- Records far to the right of a given one are beside it. -/
theorem exists_isFarRight_isLeftOf : ∃ b, ∀ Z : DrawnRecord, Z.IsFarRight b → X.IsLeftOf Z := by
  obtain ⟨b, hb⟩ := ((X.link.isCompact_carrier).image
    (EuclideanSpace.proj (0 : Fin 3)).continuous).bddAbove
  exact ⟨b + 1, fun Z hZ => ⟨b + 1, fun i t => (X.diagram_apply_zero i t).trans_lt
    (lt_add_of_le_of_pos (hb ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩) one_pos), hZ⟩⟩

/-- Records far to the right avoid a given cobordism. -/
theorem exists_isFarRight_avoidsLink {X X' : DrawnRecord}
    (S : LinkCobordism X.link X'.link) :
    ∃ b, ∀ Z : DrawnRecord, Z.IsFarRight b → S.AvoidsLink Z.link := by
  obtain ⟨B, hB, hS⟩ := S.exists_isCompact_levels
  obtain ⟨b, hb⟩ := exists_isFarRight_disjoint hB
  exact ⟨b, fun Z hZ p hp hZp => disjoint_left.1 (hb Z hZ) hZp (hS p hp)⟩

end Lasagna.DrawnRecord

end
