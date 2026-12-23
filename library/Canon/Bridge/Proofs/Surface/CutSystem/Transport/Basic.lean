/-
First lemmas: transport of the complex of cut systems.
-/
import Canon.Bridge.Proofs.Surface.StandardModel

/-!
# Transport of the complex of cut systems: first lemmas

## Main results

* `Surface.IsOfType.nonempty_homeomorph_standardCollar`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : ℕ}

/-- A surface of type `(g, 0, 0)` is homeomorphic to the smooth oriented standard surface. -/
theorem IsOfType.nonempty_homeomorph_standardCollar {S : Type*} [TopologicalSpace S]
    (h : IsOfType S g 0 0) : Nonempty ((Canon.StandardCollar.surface g).carrier ≃ₜ S) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hP
  obtain ⟨d⟩ := nonempty_homeomorph_closedModel_standard g
  let e' : S ≃ₜ standard g :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  exact ⟨d.trans e'.symm⟩

end Surface
