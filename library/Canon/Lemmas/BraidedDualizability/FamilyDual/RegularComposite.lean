/-
Composites of central algebras of families that are regular central algebras.
-/
import Canon.Lemmas.BraidedDualizability.FamilyAdjunction.RegularEq
import Canon.Lemmas.BraidedDualizability.FamilyDual.CentralComposite

/-!
# Regular composites of central algebras of families

* `FamilyDual.nonempty_centralComposite_regular`: for a fibre product with sections `j` and `j'`
  of the outer maps, the composite of the two central algebras of families is presented on the
  regular central algebra.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory PrTensor

universe u

/-- The composite along a fibre product of injective maps whose projections to the outer index
types are the identity, as the regular central algebra. -/
theorem nonempty_centralComposite_regular {k : Type u} [Field k] {S X K K' : Type u} (f : K → S)
    (g : K → X) (f' : K' → X) (g' : K' → S) (j : S → K) (j' : S → K')
    (hj : ∀ s, g (j s) = f' (j' s)) (hf : f ∘ j = id) (hg' : g' ∘ j' = id)
    (hf' : Function.Injective f') (hcart : ∀ r r', g r = f' r' → ∃ s, j s = r) :
    Nonempty (CentralAlg.Composite (famAlg (k := k) f g) (famAlg (k := k) f' g')
      (CentralAlg.regular (famBr k S))) := by
  have h := centralComposite (k := k) f g f' g' j j' hj
    (Function.Injective.of_comp (f := f) (hf ▸ Function.injective_id)) hf' hcart
  rw [hf, hg', ← regular_eq_famAlg] at h
  exact ⟨h⟩

end BraidedDualizability.FamilyDual
