/-
Finitely many identifications leave each boundary object.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Reindex

/-!
# Identifications out of a boundary object

A boundary object is identified with only finitely many others, each in finitely many ways: an
identification is determined by two permutations.

* `ChainFactorization.BoundaryIso.ofPerms`: the identification with the permuted object.
* `ChainFactorization.BoundaryIso.surjective_ofPerms`: every identification arises so.
-/

universe u

namespace ChainFactorization.BoundaryIso

variable {L : Type u}

/-- The identification of `α` with the object obtained by permuting its boundaries. -/
def ofPerms (α : OpenClosedBoundary L)
    (p : Equiv.Perm (Fin α.numClosed) × Equiv.Perm (Fin α.numOpen)) :
    Σ β, BoundaryIso α β :=
  ⟨⟨α.numClosed, α.numOpen, α.src ∘ p.2.symm, α.tgt ∘ p.2.symm⟩,
    ⟨p.1, p.2, fun o => congrArg α.src (p.2.symm_apply_apply o),
      fun o => congrArg α.tgt (p.2.symm_apply_apply o)⟩⟩

/-- Every identification out of `α` is obtained by permuting its boundaries. -/
theorem surjective_ofPerms (α : OpenClosedBoundary L) : Function.Surjective (ofPerms α) := by
  rintro ⟨⟨C, O, s, t⟩, e, f, hs, ht⟩
  obtain rfl : C = α.numClosed := by simpa using (Fintype.card_congr e).symm
  obtain rfl : O = α.numOpen := by simpa using (Fintype.card_congr f).symm
  change Fin α.numClosed ≃ Fin α.numClosed at e
  change Fin α.numOpen ≃ Fin α.numOpen at f
  change ∀ o, s (f o) = α.src o at hs
  change ∀ o, t (f o) = α.tgt o at ht
  obtain rfl : s = α.src ∘ f.symm := funext fun o => by simpa using hs (f.symm o)
  obtain rfl : t = α.tgt ∘ f.symm := funext fun o => by simpa using ht (f.symm o)
  exact ⟨(e, f), rfl⟩

instance (α : OpenClosedBoundary L) : Finite (Σ β, BoundaryIso α β) :=
  Finite.of_surjective _ (surjective_ofPerms α)

end ChainFactorization.BoundaryIso
