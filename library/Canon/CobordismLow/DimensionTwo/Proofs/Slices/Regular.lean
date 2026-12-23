import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Bordisms without critical points of the last time

The bordisms with a structure all of whose members project submersively to the last time at each
point form a subdiagram.

## Main definitions

* `CobordismLow.Slices.regularSub S`: the bordisms without critical points of the last time.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat

namespace CobordismLow.Slices

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A family of bordisms has no critical point of the last time when each of its members projects
submersively to that time at each point. -/
def IsRegular {l : ℕ} (σ : BordismFamily (n + 1) m k l) : Prop :=
  ∀ p ∈ σ.total, SurjectsOntoTimesFrom (verticalTangent σ.total p) (Fin.last n)

/-- Reindexing keeps families without critical points of the last time. -/
theorem IsRegular.reindex {σ : BordismFamily (n + 1) m k b.len} (h : IsRegular σ) {m' : ℕ}
    {k' : Fin (n + 1) → ℕ} (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) : IsRegular (σ.reindex φ g f) :=
  fun p hp ↦ by
    rw [(σ.isOpenPullback_reindex φ g f).verticalTangent_eq hp]
    exact h _ ((σ.isOpenPullback_reindex φ g f).toBase ⟨p, hp⟩).2

/-- The bordisms with a kind of structure without critical points of the last time. -/
noncomputable def regularSub (S : FamilyPresheaf (n + 1)) :
    Local.Sub (Functor.uncurry.obj (Bridge.ofGammaSpace (StructuredFamily.gammaSpace S))) :=
  Local.Sub.ofMem (fun {_ _} σ ↦ IsRegular (σ : StructuredFamily S _ _ _).family)
    (fun f _ h ↦ h.reindex some (fun _ ↦ OrderHom.id) f.unop)
    fun _ _ _ h ↦ (h.reindex _ _ _).reindex _ _ _

end CobordismLow.Slices
