/-
Resolutions over the cyclotomic quotient of one red strand, in the presentation by positions.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.Setting

/-!
# Resolutions over the quotient of one red strand

The statement that `T^λ` with one red strand has resolutions of a given slope, for finitely
generated modules over the presentation by positions. It is the induction hypothesis of the
layers, and the conclusion drawn from the corner.

## Main definitions

* `FloerLinks.Webster.OneRed.HasQuotientResolutions`: resolutions of the given slope.
-/

noncomputable section

universe u v

open CategoryTheory

namespace FloerLinks.Webster.OneRed

open Canon Canon.Stendhal

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ)

/-- Every finite-dimensional module over the quotient that vanishes up to `m` has a resolution by
finitely generated projectives whose `p`-th term vanishes up to `m - c + p s`, with one `c`. -/
def HasQuotientResolutions (s : ℤ) : Prop :=
  ∃ c : ℤ, ∀ (m : ℤ) (X : GradedModuleCatB (TensorProductAlgebra.degreePiece P lam ν)),
    GradedModuleCatB.isFiniteDimensional k (TensorProductAlgebra.degreePiece P lam ν) X →
      (∀ j ≤ m, X.deg j = ⊥) → FloerLinks.IsResolvable
        (IsLowFinite (TensorProductAlgebra.degreePiece P lam ν)) s (m - c) X

end FloerLinks.Webster.OneRed

end
