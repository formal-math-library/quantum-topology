/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Lemmas.Checks.SeifertForm

/-!
# Abstract Seifert pairings

Livingston takes an abstract Seifert pairing to be a bilinear form `V` on a finitely generated free
abelian group `M` for which `V - Vᵗ` is unimodular: it identifies `M` with its dual. Up to isometry
these are the abstract Seifert forms of the library, which live on the groups `ℤ ^ n`.

## Main results

* `Checks.SeifertPairing.bijective_iff_exists_isometry`: the agreement.
-/

namespace Checks.SeifertPairing

/-- **Abstract Seifert pairings are the abstract Seifert forms of the library**, up to isometry. -/
theorem bijective_iff_exists_isometry {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    [Module.Free ℤ M] (V : LinearMap.BilinForm ℤ M) :
    Function.Bijective (V - V.flip) ↔ ∃ (U : AbstractSeifertForm) (e : M ≃ₗ[ℤ] (Fin U.rank → ℤ)),
      ∀ x y, U.form (e x) (e y) = V x y := by
  constructor
  · intro h
    let b := Module.finBasis ℤ M
    refine ⟨⟨_, V.comp b.equivFun.symm.toLinearMap b.equivFun.symm.toLinearMap, ?_⟩, b.equivFun,
      fun x y => by simp⟩
    exact LinearMap.BilinForm.IsSeifertForm.of_isometry
      ((SeifertForm.isSeifertForm_iff V).2 ⟨inferInstance, inferInstance, h⟩) b.equivFun
      fun x y => by simp
  · rintro ⟨U, e, he⟩
    exact ((SeifertForm.isSeifertForm_iff V).1 (LinearMap.BilinForm.IsSeifertForm.of_isometry
      U.isSeifertForm e.symm fun x y => by simp [← he])).2.2

end Checks.SeifertPairing
