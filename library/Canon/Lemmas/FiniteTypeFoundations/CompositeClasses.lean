/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition

/-!
# Representatives of a composite of classes of cobordisms

The composite of the classes of two cobordisms consists of the cobordisms that arise when the one
is stacked on the other.

## Main results

* `FiniteTypeFoundations.CobordismClass.comp_eq_mk_iff`
-/

open Set Topology

namespace FiniteTypeFoundations.CobordismClass

variable {g h f : ℕ} {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}

/-- **The composite of the classes of `M` and `N`** is the class of `P` exactly when `P` is `M`
stacked on `N`. -/
theorem comp_eq_mk_iff : comp (mk M) (mk N) = mk P ↔ Cobordism.IsComposite M N P := by
  refine ⟨fun e => ?_, comp_mk⟩
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite M N
  obtain ⟨F, hF, -⟩ := Cobordism.equivalent_of_mk_eq ((comp_mk hQ).symm.trans e)
  obtain ⟨i, j, hi, hj, hr, hij, ht, hb, hs, hs'⟩ := hQ
  refine ⟨(F : C(Q.carrier, P.carrier)).comp i, (F : C(Q.carrier, P.carrier)).comp j,
    F.isEmbedding.comp hi, F.isEmbedding.comp hj, ?_, fun a b => F.injective.eq_iff.trans (hij a b),
    fun x => (hF _).symm.trans (congrArg F (ht x)), fun x => (hF _).symm.trans (congrArg F (hb x)),
    fun p q h₀ h₁ h₂ => (hF _).symm.trans (congrArg F (hs p q h₀ h₁ h₂)),
    fun p q h₀ h₁ h₂ => (hF _).symm.trans (congrArg F (hs' p q h₀ h₁ h₂))⟩
  show range (F ∘ i) ∪ range (F ∘ j) = univ
  rw [range_comp, range_comp, ← image_union, hr, image_univ, F.surjective.range_eq]

end FiniteTypeFoundations.CobordismClass
