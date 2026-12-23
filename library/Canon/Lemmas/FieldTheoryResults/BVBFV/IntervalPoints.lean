/-
States of the mixed interval without vertices.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.NoVertices
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalAcyclic
import Canon.Lemmas.FieldTheoryResults.BVBFV.LetterOperators

/-!
# States of the mixed interval

The mixed interval has no cohomology relative to one end, so its residual fields may be zero.  With
the two coordinates of `t` and `dt` the constant one is exact.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.noCoordinates`: the zero space of residual fields.
* `FieldTheoryResults.BVBFV.IntervalWitness.endState`: the value of a field at the left end.
* `FieldTheoryResults.BVBFV.IntervalWitness.pairState`: the product of two coordinates.
-/

open scoped Manifold Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open _root_.BVBFV IntervalModel IntervalPropagator

/-- The mixed interval without coordinates. -/
abbrev noCoordinates : ResidualSpace (interval leftEnd) where
  Res := Empty
  deg := Empty.elim
  deg_le r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  duality r := r.elim
  differential r := r.elim
  differential_eq_zero r := r.elim
  extDeriv_chi r := r.elim
  extDeriv_chiDual r := r.elim
  exists_cycle q α := by
    have := (IntervalPropagator.subsingleton_left q).1
    exact ⟨0, fun r => r.elim, fun s => s.elim, 0, Subsingleton.elim _ _, fun x w => by simp; rfl⟩
  exists_primitive _ _ _ _ _ _ := ⟨0, fun s => s.elim⟩
  propagator := (ResidualSpace.ofBases acyclicBases).propagator
  smooth_propagator := (ResidualSpace.ofBases acyclicBases).smooth_propagator
  propagator_aPart := (ResidualSpace.ofBases acyclicBases).propagator_aPart
  propagator_bPart := (ResidualSpace.ofBases acyclicBases).propagator_bPart
  extDeriv_propagator x hx w := by
    have : IsEmpty (ResidualSpace.ofBases acyclicBases).Res :=
      ⟨fun r => (show Fin 0 from r.2).elim0⟩
    rw [(ResidualSpace.ofBases acyclicBases).extDeriv_propagator x hx w]
    simp
  propagator_sphere := (ResidualSpace.ofBases acyclicBases).propagator_sphere

instance : Finite (interval leftEnd).N :=
  inferInstanceAs (Finite Ends)

instance : DiscreteTopology (interval leftEnd).N :=
  inferInstanceAs (DiscreteTopology Ends)

instance : IsEmpty noCoordinates.Res :=
  inferInstanceAs (IsEmpty Empty)

/-- The left end. -/
abbrev leftPoint : (interval leftEnd).N :=
  (Sum.inl 0 : Ends)

theorem leftPoint_mem : leftPoint ∈ (interval leftEnd).aPart :=
  ⟨0, rfl⟩

/-- The field of the one letter that is one at the left end and zero at the right end. -/
abbrev leftField : (boundarySpace 0 (interval leftEnd).N Unit (interval leftEnd).aPart).Point :=
  fieldVariable true ⟨[()], List.cons_ne_nil _ _⟩ ⟨0, pointField (interval leftEnd).aPart leftPoint⟩

/-- The value of the field at the left end, as a state of the mixed interval. -/
abbrev endState : boundedOrderStates Unit noCoordinates.Res (interval leftEnd).aPart
    noCoordinates.deg (interval leftEnd).boundaryOrientation :=
  letterState _ () leftPoint

theorem endState_leftField : endState.1 [leftField] = 1 :=
  insertionOperator_letterState (interval leftEnd).boundaryOrientation () leftPoint_mem

/-- The product of the coordinate of `dt` and its partner, as a state of the mixed interval. -/
def pairState : boundedOrderStates Unit residual.Res (interval leftEnd).aPart residual.deg
    (interval leftEnd).boundaryOrientation := by
  refine ⟨ResidualStates.pairing (true, (), (1 : Fin 2)) (false, (), (1 : Fin 2)) 1,
    ResidualStates.mem_stateSpace_of_residual _ (ResidualStates.pairing_mem _ _ _ rfl)
      fun pre post c α => ResidualStates.pairing_field _ _ _ pre post c α, 0, fun l e he => ?_⟩
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨w, l⟩⟩⟩ <;> try rfl
  obtain ⟨i | i, a⟩ := x <;> obtain ⟨j | j, b⟩ := y
  · have he' : e ≠ 0 := by
      simp [listWeight] at he
      omega
    simp [ResidualStates.pairing, HahnSeries.coeff_one, he']
  all_goals simp [ResidualStates.pairing, ResidualStates.coordinate]

/-- The Laplacian of the product of the two coordinates is minus one. -/
theorem coordinateLaplacian_pairState : coordinateLaplacian pairState.1 = -one := by
  funext l
  by_cases hl : l = []
  · subst hl
    simp only [coordinateLaplacian, Finset.univ_unique, Finset.sum_singleton]
    refine (Fin.sum_univ_two _).trans ?_
    simp [pairState, one, ResidualStates.pairing, ResidualStates.coordinate, koszulSign]
    exact fun h => zero_ne_one (α := Fin 2) (congrArg Prod.snd h)
  · have h1 : (one l : LaurentSeries ℂ) = 0 := if_neg fun h => hl (List.length_eq_zero_iff.1 h)
    have h2 : coordinateLaplacian pairState.1 l = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _
        (ResidualStates.pairing_of_length _ _ _ _ fun h => hl (by simpa using h))
    rw [h2, Pi.neg_apply, h1, neg_zero]

end FieldTheoryResults.BVBFV.IntervalWitness
