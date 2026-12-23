/-
The arcs of the union of two tangle diagrams with four ends.
-/
import Canon.Lemmas.Diagram.CutPairs
import Canon.Lemmas.Knot.SliceRibbon.PretzelBandsDiagram

/-!
# The arcs of a union of two tangle diagrams

The union of two tangle diagrams `S` and `T` with four ends is the numerator closure of their sum:
the ends of `S` are joined to the mirrored ends of `T`.  When the arcs at the ends lead to
crossings, the arcs of the union are the arcs of `S`, the arcs of `T` and four arcs across.

## Main definitions

* `Diagram.unionLeft`, `Diagram.unionRight`: the darts of the union at the crossings of `S` and `T`.

## Main results

* `Diagram.edge_unionLeft`, `Diagram.edge_unionRight`, `Diagram.edge_across`: the arcs.
* `Diagram.loops_union`: the components without crossings.
-/

namespace Diagram

/-- The darts of the union at the crossings of the first tangle diagram. -/
def unionLeft (S T : TangleB.PD 2 2) (x : S.Crossing × ZMod 4) : (numerator (tangleSum S T)).Dart :=
  (Fin.castAdd T.numCrossings x.1, x.2)

/-- The darts of the union at the crossings of the second tangle diagram. -/
def unionRight (S T : TangleB.PD 2 2) (y : T.Crossing × ZMod 4) :
    (numerator (tangleSum S T)).Dart :=
  (Fin.natAdd S.numCrossings y.1, y.2)

variable {S T : TangleB.PD 2 2}

/-- Every dart of the union belongs to one of the tangle diagrams. -/
theorem exists_union_dart (d : (numerator (tangleSum S T)).Dart) :
    (∃ x, d = unionLeft S T x) ∨ ∃ y, d = unionRight S T y := by
  obtain ⟨c, i⟩ := d
  refine Fin.addCases (motive := fun c => (∃ x, (c, i) = unionLeft S T x) ∨
    ∃ y, (c, i) = unionRight S T y) (fun c => Or.inl ⟨(c, i), rfl⟩)
      (fun c => Or.inr ⟨(c, i), rfl⟩) c

/-- The upper strand at the crossings of the first tangle diagram. -/
theorem isOver_unionLeft (x : S.Crossing × ZMod 4) :
    (numerator (tangleSum S T)).isOver (unionLeft S T x) = S.isOver x :=
  congrArg (_ == ·) (oddOver_tangleSum_castAdd x.1)

/-- The upper strand at the crossings of the second tangle diagram. -/
theorem isOver_unionRight (y : T.Crossing × ZMod 4) :
    (numerator (tangleSum S T)).isOver (unionRight S T y) = T.isOver y :=
  congrArg (_ == ·) (oddOver_tangleSum_natAdd y.1)

/-- An arc of the first tangle diagram between two crossings. -/
theorem edge_unionLeft {x x' : S.Crossing × ZMod 4} (h : S.edge (.inl x) = .inl x') :
    (numerator (tangleSum S T)).edge (unionLeft S T x) = unionLeft S T x' :=
  edge_numerator (edge_tangleSum_left h)

/-- An arc of the second tangle diagram between two crossings. -/
theorem edge_unionRight {y y' : T.Crossing × ZMod 4} (h : T.edge (.inl y) = .inl y') :
    (numerator (tangleSum S T)).edge (unionRight S T y) = unionRight S T y' :=
  edge_numerator (edge_tangleSum_right h (sumIncl_natAdd _ _))

/-- An arc from the first to the second tangle diagram. -/
theorem edge_across {p : Fin 2 ⊕ Fin 2} {x : S.Crossing × ZMod 4} {y : T.Crossing × ZMod 4}
    (hS : S.edge (.inr (p.map Fin.rev Fin.rev)) = .inl x) (hT : T.edge (.inr p) = .inl y) :
    (numerator (tangleSum S T)).edge (unionLeft S T x) = unionRight S T y := by
  have hS' : S.edge (.inl x) = .inr (p.map Fin.rev Fin.rev) := by rw [← hS, S.edge_edge]
  have hT' : T.edge (.inl y) = .inr p := by rw [← hT, T.edge_edge]
  have inner : ∀ {a}, (a = endNE ∧ p = endNW ∨ a = endSE ∧ p = endSW) → S.edge (.inl x) = .inr a →
      (numerator (tangleSum S T)).edge (unionLeft S T x) = unionRight S T y :=
    fun ha h => edge_numerator (edge_tangleSum_joined ha h ((sumIncl_natAdd _ _).trans
      (congrArg Sum.inr hT.symm)))
  have outer : ∀ {a b}, (a = endNW ∧ b = endNE ∨ a = endSW ∧ b = endSE) →
      (a = endNW ∨ a = endSW) → S.edge (.inl x) = .inr a → T.edge (.inl y) = .inr b →
      (numerator (tangleSum S T)).edge (unionLeft S T x) = unionRight S T y := fun hab ha h h' => by
    have e : (numerator (tangleSum S T)).edge (unionRight S T y) = unionLeft S T x :=
      edge_numerator_joined hab (edge_tangleSum_west' ha h)
        (edge_tangleSum_right h' (by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [sumIncl]))
    rw [← e, PD.edge_edge]
  rcases p with k | k <;> fin_cases k
  · exact inner (Or.inr ⟨rfl, rfl⟩) hS'
  · exact outer (Or.inr ⟨rfl, rfl⟩) (Or.inr rfl) hS' hT'
  · exact inner (Or.inl ⟨rfl, rfl⟩) hS'
  · exact outer (Or.inl ⟨rfl, rfl⟩) (Or.inl rfl) hS' hT'

/-- No component without crossings arises if the arcs at the ends of the first tangle diagram lead
to crossings. -/
theorem loops_union (hS : ∀ p, ∃ x, S.edge (.inr p) = .inl x) :
    (numerator (tangleSum S T)).loops = S.loops + T.loops := by
  have west : ∀ e, e = endNW ∨ e = endSW → ∃ x, (tangleSum S T).edge (.inr e) = .inl x := by
    intro e he
    obtain ⟨x, hx⟩ := hS e
    have h := edge_tangleSum_west' (T := T) he (c := x.1) (i := x.2) (by rw [← hx, S.edge_edge])
    exact ⟨_, by rw [← h, (tangleSum S T).edge_edge]⟩
  obtain ⟨x, hx⟩ := west endNW (Or.inl rfl)
  obtain ⟨y, hy⟩ := west endSW (Or.inr rfl)
  obtain ⟨z, hz⟩ := hS endNE
  have h1 : ¬(S.edge (.inr endNE) = .inr endSE ∧ T.edge (.inr endNW) = .inr endSW) := by
    simp [hz]
  have h2 : (tangleSum S T).edge (.inr endNW) ≠ .inr endNE := by simp [hx]
  have h3 : detach (tangleSum S T).edge (.inr endNW) (.inr endNE) (.inr endSW) ≠ .inr endSE := by
    rw [detach_of_pair (tangleSum S T).edge_edge hy (by simp) (by simp) (by simp) (by simp)]
    simp
  have e : (tangleSum S T).loops = S.loops + T.loops := by
    show _ + _ + (if _ then 1 else 0) = _
    rw [if_neg h1, add_zero]
  show (tangleSum S T).loops + (if _ then 1 else 0) + (if _ then 1 else 0) = _
  rw [if_neg h2, if_neg h3, add_zero, add_zero, e]

end Diagram
