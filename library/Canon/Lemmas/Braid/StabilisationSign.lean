/-
The sign of a labelled stabilisation is read off the exponent sum.
-/
import Canon.Braid.PositiveStabilisation
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.Braid.Stabilisation

/-!
# The sign of a stabilisation

* `Braid.LConjEquiv.positiveMarkovEquiv`: conjugate labelled braids are positive Markov equivalent
  once the labels are forgotten.
* `Braid.LStabEquiv.positiveMarkovEquiv`: a single stabilisation up to conjugation under which the
  exponent sum grows by one is a positive stabilisation up to conjugation.
-/

namespace Braid

variable {ι : Type*}

/-- Forgetting the labels of conjugate labelled braids gives positive Markov equivalent braids. -/
theorem LConjEquiv.positiveMarkovEquiv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LConjEquiv x y) : PositiveMarkovEquiv ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ := by
  induction h with
  | rel x y h =>
    obtain ⟨α, rfl⟩ := h
    exact Relation.EqvGen.rel _ _ (Or.inl ⟨α, rfl⟩)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A stabilisation that raises the exponent sum is positive.** If one stabilisation, up to
conjugation, separates two labelled braids and the exponent sum of the larger one is one more than
that of the smaller one, the braids are positive Markov equivalent. -/
theorem LStabEquiv.positiveMarkovEquiv {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LStabEquiv x y)
    (he : Multiplicative.toAdd (BraidGroup.exponentSum x.1 x.2.1) =
      Multiplicative.toAdd (BraidGroup.exponentSum y.1 y.2.1) + 1) :
    PositiveMarkovEquiv ⟨y.1, y.2.1⟩ ⟨x.1, x.2.1⟩ := by
  obtain ⟨x', y', h₁, ⟨i, hi, hx'⟩, h₃⟩ := h
  rw [h₁.exponentSum_eq, ← h₃.exponentSum_eq] at he
  rcases hx' with rfl | rfl
  · exact Relation.EqvGen.trans _ _ _ h₃.symm.positiveMarkovEquiv
      (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨i, hi, rfl⟩))) h₁.symm.positiveMarkovEquiv)
  · exfalso
    rw [BraidGroup.toAdd_exponentSum_mul, BraidGroup.exponentSum_inclSucc,
      BraidGroup.toAdd_exponentSum_σ_inv] at he
    omega

end Braid
