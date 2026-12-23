import Canon.Lemmas.CobordismProgram.Retract.Double
import Canon.CobordismProgram.Retract.Proofs.Formal.Collapse

/-!
# The parts which are collapsed

Among the bordisms with a wall those which lie wholly on the negative side form a subdiagram,
among the bordisms with free boundary the empty ones.  The positive part sends the first into the
second and the double the second into the first.

## Main definitions

* `CobordismProgram.Retract.wallDiagram n`, `bdryDiagram n`: the two diagrams.
* `CobordismProgram.Retract.minusSub n`, `emptySub n`: the two parts.
* `CobordismProgram.Retract.plusCollapse n`, `doubleCollapse n`: the maps of collapsed diagrams.
-/

open CategoryTheory Simplicial Opposite Limits Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable (n : ℕ)

/-- The bordisms with a wall, as a diagram. -/
abbrev wallDiagram : Diagram (n + 1) := Functor.uncurry.obj (PBordFrWallGamma n (n + 1))

/-- The bordisms with free boundary, as a diagram. -/
abbrev bdryDiagram : Diagram (n + 1) := Functor.uncurry.obj (PBordFrBdryGamma n (n + 1))

/-- The bordisms with a wall on the negative side. -/
def minusSub : Sub (wallDiagram n) :=
  Sub.ofMem (fun {_ _} p => ∀ β, ∀ z ∈ p.1.1.2 β, z.1.1.1 0 < 0)
    (fun f p h β z hz => h β (GraphInf.map f.unop.toOrderHom z) hz)
    fun a _ p h β z hz => by
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz.1
      exact h β' z (Set.mem_iUnion.1 hβ').2

/-- The empty bordisms with free boundary. -/
def emptySub : Sub (bdryDiagram n) :=
  Sub.ofMem (fun {_ _} p => ∀ β, p.1.1.2 β = ∅)
    (fun f p h β => by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      have h' : GraphInf.map f.unop.toOrderHom z ∈ p.1.1.2 β := hz
      rw [h β] at h'
      exact h')
    fun a _ p h β => by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz.1
      have h' := (Set.mem_iUnion.1 hβ').2
      rw [h β'] at h'
      exact h'

/-- A bordism lies on the negative side iff all its parts do. -/
theorem mem_minusSub_iff {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    (p : ((wallDiagram n).obj d).obj L) :
    (minusSub n).Mem p ↔ ∀ β, ∀ z ∈ p.1.1.2 β, z.1.1.1 0 < 0 :=
  Iff.rfl

/-- The positive part of a bordism on the negative side is empty. -/
def plusMinus : (minusSub n).toDiagram ⟶ (emptySub n).toDiagram :=
  Sub.lift ((minusSub n).ι ≫ Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1)))
    (emptySub n) fun z β => Set.eq_empty_of_forall_notMem fun x hx =>
      not_le.2 (z.2 β x hx.1) hx.2

/-- The double of an empty bordism is on the negative side. -/
def doubleEmpty : (emptySub n).toDiagram ⟶ (minusSub n).toDiagram :=
  Sub.lift ((emptySub n).ι ≫ Functor.uncurry.map (double n (n + 1))) (minusSub n)
    fun z β x hx => by
      obtain ⟨e, he, -⟩ := hx
      have h := he 0
      have hz : (z.1).1.1.2 β = ∅ := z.2 β
      change _ ∈ (z.1).1.1.2 β at h
      rw [hz] at h
      exact h.elim

/-- The plus part, of the collapsed diagrams. -/
def plusCollapse : collapse (minusSub n).ι ⟶ collapse (emptySub n).ι :=
  collapseMap (plusMinus n) (Functor.uncurry.map (PBordFrWallGamma.plusPart n (n + 1))) rfl

/-- The double, of the collapsed diagrams. -/
def doubleCollapse : collapse (emptySub n).ι ⟶ collapse (minusSub n).ι :=
  collapseMap (doubleEmpty n) (Functor.uncurry.map (double n (n + 1))) rfl

end CobordismProgram.Retract
