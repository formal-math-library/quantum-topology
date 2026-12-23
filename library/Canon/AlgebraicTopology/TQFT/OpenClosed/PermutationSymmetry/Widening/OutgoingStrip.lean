import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Widening.Disc

/-!
The strip with two outgoing open string boundaries, for the tests of the permutation symmetry
axiom of open-closed topological field theories.

* `OpenClosedHalfStrip.isEnumeration_strip_outgoing`: both string boundaries of the strip are
  outgoing, of opposite sectors.
-/

noncomputable section

namespace OpenClosedHalfStrip

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

variable {L : Type}

/-- **The strip with two outgoing open strings.**  Both string boundaries are outgoing: the
piece `0` runs from the curve labelled `a` to the curve labelled `b`, the piece `2` from the
curve labelled `b` to the curve labelled `a`. -/
theorem isEnumeration_strip_outgoing (a b : L) (c : Fin 0 → Option (L × L)) :
    IsEnumeration (strip a b ![false, false]) c ![some (a, b), some (b, a)]
      (Fin.elim0 : Fin 0 → Fin 4) (![0, 2] : Fin 2 → Fin 4) := by
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 4) := by decide
  refine ⟨fun i => i.elim0, hinj, fun i => i.elim0, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨rfl, hasDirection_strip_zero a b ![false, false],
        isOpenStringBoundary_strip_zero_rev a b (δ := ![false, false]) rfl⟩
    · exact ⟨rfl, hasDirection_strip_two a b ![false, false],
        isOpenStringBoundary_strip_two_rev a b (δ := ![false, false]) rfl⟩
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · intro k s hk
    rcases eq_of_isString_strip hk with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end OpenClosedHalfStrip

end
