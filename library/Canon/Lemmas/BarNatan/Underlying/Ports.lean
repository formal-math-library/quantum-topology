/-
The circles that two smoothings make.
-/
import Canon.Lemmas.BarNatan.CompAssoc

/-!
# The circles of two smoothings

The arcs of two smoothings with the same boundary points close up to circles, which are also given
by their ports.

## Main definitions and results

* `BarNatan.Underlying.circleAt O O' x`: the circle at a port.
* `BarNatan.Underlying.eqvGen_neighbours_iff`: two ports are on one circle exactly if a chain of
  arcs leads from one to the other.
* `BarNatan.Underlying.circleCount_eq`: the number of circles in a set of ports.
-/

namespace BarNatan.Underlying

variable {k : ℕ} (O O' : BarNatan.Smoothing k)

/-- Two ports are neighbours if they are the two ends of an arc. -/
def Neighbours (x y : Port O O') : Prop :=
  ∃ i, x = Sum.inl i ∧ (y = Sum.inl (O.pair i) ∨ y = Sum.inl (O'.pair i))

/-- The circle at a port: the set of the boundary points on it, or the loop. -/
def circleAt : Port O O' → Finset (Fin k) ⊕ O.Loop ⊕ O'.Loop
  | Sum.inl i => Sum.inl (Finset.univ.filter (O.SameCircle O' i))
  | Sum.inr l => Sum.inr l

variable {O O'}

/-- Two ports are on one circle exactly if a chain of neighbours leads from one to the other. -/
theorem eqvGen_neighbours_iff {x y : Port O O'} :
    Relation.EqvGen (Neighbours O O') x y ↔ circleAt O O' x = circleAt O O' y := by
  have heq := Smoothing.sameCircle_equivalence O O'
  constructor
  · have key : ∀ i j, O.SameCircle O' i j →
        circleAt O O' (Sum.inl i) = circleAt O O' (Sum.inl j) := fun i j h =>
      congrArg Sum.inl (Finset.filter_congr fun l _ =>
        ⟨fun h' => heq.trans (heq.symm h) h', fun h' => heq.trans h h'⟩)
    refine fun h => Setoid.eqvGen_le (s := Setoid.ker (circleAt O O')) ?_ h
    rintro _ _ ⟨i, rfl, rfl | rfl⟩
    exacts [key _ _ (O.sameCircle_pair O' i), key _ _ (O.sameCircle_pair' O' i)]
  · intro h
    rcases x with i | l <;> rcases y with j | l'
    · have hij : O.SameCircle O' i j := (Finset.mem_filter.1 ((Sum.inl_injective h).symm.subset
        (Finset.mem_filter.2 ⟨Finset.mem_univ j, heq.refl j⟩))).2
      let Z : Cobordism O O' :=
        { rel := Relation.EqvGen.setoid (Neighbours O O')
          decRel := Classical.decRel _
          rel_pair := fun i => .rel _ _ ⟨i, rfl, Or.inl rfl⟩
          rel_pair' := fun i => .rel _ _ ⟨i, rfl, Or.inr rfl⟩
          genus := fun _ => 0
          genus_congr := fun _ _ _ => rfl
          closed := 0 }
      exact Z.rel_of_sameCircle hij
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · rw [Sum.inr_injective h]
      exact .refl _

/-- The number of circles in a set of ports. -/
theorem circleCount_eq (T : Finset (Port O O')) :
    circleCount O O' T = (T.image (circleAt O O')).card := by
  rw [circleCount, ← Finset.card_disjSum]
  congr 1
  ext z
  rcases z with z | z <;> simp [circleAt]

end BarNatan.Underlying
