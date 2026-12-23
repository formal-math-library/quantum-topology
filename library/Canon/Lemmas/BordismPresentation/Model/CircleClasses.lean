/-
Unfolded forms of the conditions in the classes of the circle.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.ProductLines

/-!
# Fibrewise maps and equivariant classes

The classes of the associator and of the unitors of the circle are described by maps preserving
product structures and by classes commuting with them. The proofs about the model use these
conditions in two forms: a fibrewise map read in a given product structure, and an equivariant
class as the class of an isomorphism of bordisms.

## Main results

* `BordismB.IsFibrewise.exists_apply_eq`: a fibrewise map in a given product structure.
* `BordismB.TwoBordism.Class.IsEquivariant.exists_eq_ofDiffeo`: the isomorphism of bordisms of
  an equivariant class.
-/

open scoped Manifold ContDiff

namespace BordismB

open TwoBordism (Class)

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}

/-- In every product structure of its bordism a fibrewise map has the form `(u, x) ↦ (u, ρ x)`. -/
theorem IsFibrewise.exists_apply_eq {τ : S.carrier → S.carrier} (hτ : IsFibrewise τ)
    {f : M.carrier → N.carrier}
    {c : (Set.Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯ S.carrier}
    (h : IsProduct S f c) :
    ∃ ρ : M.carrier → M.carrier, ∀ u x, τ (c (u, x)) = c (u, ρ x) := by
  obtain ⟨f', c', ρ, hρ⟩ := hτ
  have h' : IsProduct S f' c' := by tauto
  obtain ⟨rfl, rfl⟩ := h.unique h'
  exact ⟨ρ, by tauto⟩

/-- A bordism with a fibrewise map is a product. -/
theorem IsFibrewise.exists_isProduct {τ : S.carrier → S.carrier} (hτ : IsFibrewise τ) :
    ∃ f c, IsProduct S f c := by
  obtain ⟨f, c, ρ, hρ⟩ := hτ
  exact ⟨f, c, by tauto⟩

/-- An equivariant class is the class of an isomorphism of bordisms which commutes with the two
maps. -/
theorem TwoBordism.Class.IsEquivariant.exists_eq_ofDiffeo {a : Class S T}
    {τ : S.carrier → S.carrier} {τ' : T.carrier → T.carrier} (h : a.IsEquivariant τ τ') :
    ∃ p : CollarDiffeo S T, a = Class.ofDiffeo p ∧ ∀ x, p (τ x) = τ' (p x) := by
  obtain ⟨ψ, hψ⟩ := h
  have hmap : a.IsMappingCylinder ψ := by tauto
  have hcomm : ∀ x, ψ (τ x) = τ' (ψ x) := by tauto
  obtain ⟨p, hp, e⟩ := hmap.exists_eq_ofDiffeo
  exact ⟨p, e, fun x => by rw [hp, hp, hcomm]⟩

end BordismB
