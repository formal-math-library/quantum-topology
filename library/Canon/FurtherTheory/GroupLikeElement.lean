import Canon.StatementNotions.CompleteHopfAlgebra

/-!
# Group-like elements of complete Hopf algebras

## Main definition

* `FurtherTheory.IsGroupLike H x`: the element `x` of the complete Hopf algebra `H` is group-like.
-/

namespace FurtherTheory

variable {k A A₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}

/-- An element `x` of a complete Hopf algebra is **group-like** if the counit sends it to `1` and
the comultiplication sends it to `x ⊗ x`, in the completed tensor square.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, cdm-vassiliev-book p.474
Convention: that the counit is `1` says that `x` is invertible, as one source asks, and over a field that it is not zero, as the other asks. -/
def IsGroupLike (H : StatementNotions.CompleteHopfAlgebra F F₂ l r Δ) (x : A) : Prop :=
  H.counit x = 1 ∧ Δ x = l x * r x

end FurtherTheory
