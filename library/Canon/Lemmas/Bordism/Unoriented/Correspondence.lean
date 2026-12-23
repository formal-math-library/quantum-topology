import Canon.Bordism.Unoriented.MappingRestriction
import Canon.Lemmas.HomotopyFinite.BordismRestriction

/-!
# The correspondence of a glued bordism

A bordism from `M` to `N` gives a correspondence between the spaces of maps from `M` and from `N`
into a space, by restriction to its ends.  Gluing bordisms composes these correspondences.

## Main results

* `Unoriented.BordismB.exists_homeomorph_fibreProduct`
-/

namespace Unoriented.BordismB

/-- **Gluing bordisms composes their correspondences.**  The maps on a glued bordism are the pairs
of maps on the two pieces with the same restriction to the common end, and their restrictions to
the ends are those of the pairs. -/
theorem exists_homeomorph_fibreProduct {m : ℕ} {M N P : ClosedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {W : BordismB M P} {j₁ : W₁.carrier → W.carrier}
    {j₂ : W₂.carrier → W.carrier} (h : IsGluing W₁ W₂ W j₁ j₂) (X : Type*) [TopologicalSpace X] :
    ∃ e : C(W.carrier, X) ≃ₜ {Φ : C(W₁.carrier, X) × C(W₂.carrier, X) //
        W₁.outRestriction X Φ.1 = W₂.inRestriction X Φ.2},
      (∀ Φ, W.inRestriction X Φ = W₁.inRestriction X (e Φ).1.1) ∧
        ∀ Φ, W.outRestriction X Φ = W₂.outRestriction X (e Φ).1.2 := by
  obtain ⟨e, hin, hout⟩ := HomotopyFinite.exists_gluingHomeomorph X h
  exact ⟨e.trans ((Homeomorph.prodComm _ _).subtype fun _ => eq_comm), hin, hout⟩

end Unoriented.BordismB
