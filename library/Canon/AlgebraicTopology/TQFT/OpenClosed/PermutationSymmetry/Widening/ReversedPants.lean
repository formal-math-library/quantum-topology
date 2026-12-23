import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkProduct.Widening.Pants

/-!
The closed pants with one incoming and two outgoing closed string boundaries, for the tests of
the permutation symmetry axiom of open-closed topological field theories.

* `OpenClosedPants.isEnumeration_pants_reversed`: the first inner circle is incoming, and the
  second inner circle and the outer circle are outgoing.
-/

noncomputable section

namespace OpenClosedPants

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

variable {L : Type}

theorem injective_one_two : Function.Injective (![1, 2] : Fin 2 → Fin 3) := by decide

/-- The pants with the first inner circle incoming and the two other circles outgoing. -/
theorem isEnumeration_pants_reversed :
    IsEnumeration (pants L ![true, false, false]) (fun _ : Fin 1 => none)
      (fun _ : Fin 2 => none) (![0] : Fin 1 → Fin 3) (![1, 2] : Fin 2 → Fin 3) := by
  refine ⟨Function.injective_of_subsingleton _, injective_one_two, fun i => ?_, fun j => ?_,
    fun k s hk => ?_, fun k s hk => ?_⟩
  · refine (isString_pants_iff _ true none _).2 ⟨?_, rfl⟩
    fin_cases i
    rfl
  · refine (isString_pants_iff _ false none _).2 ⟨?_, rfl⟩
    fin_cases j <;> rfl
  · have h := ((isString_pants_iff _ true s k).1 hk).1
    fin_cases k
    · exact ⟨0, rfl⟩
    · have h' : false = true := h
      exact Bool.noConfusion h'
    · have h' : false = true := h
      exact Bool.noConfusion h'
  · have h := ((isString_pants_iff _ false s k).1 hk).1
    fin_cases k
    · have h' : true = false := h
      exact Bool.noConfusion h'
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end OpenClosedPants

end
