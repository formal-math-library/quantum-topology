import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Order.WithBot

/-!
# The Arf invariant by symplectic bases

Let `Q` be a quadratic form over the field with two elements, and let `R` be the radical of its
polar form. If `Q` vanishes on `R`, it induces a form on `V ⧸ R` with a nondegenerate polar form.
The sum of the products `Q (a i) * Q (b i)` over a symplectic basis `a i`, `b i` of `V ⧸ R` does
not depend on the basis, and it is the Arf invariant of `Q`. The forms that do not vanish on `R`
have the Arf invariant `∞`.

`QuadraticForm.arfInvariant` compares the number of zeros of `Q` with the number of its ones. The
test file of this definition shows that on finite spaces the two agree.

## Main definition

* `FurtherNotions.IsArfInvariant Q r`: the element `r` of `ZMod 2 ∪ {∞}` is the Arf invariant of `Q`.
-/

namespace FurtherNotions

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- `IsArfInvariant Q r` says that `r` is the Arf invariant of the quadratic form `Q` over
`ZMod 2`. There are two cases.

* The form is proper: it vanishes on the radical of its polar form. Then it induces a form `q` on
  the quotient by the radical, and `r` is the sum of the products `q (a i) * q (b i)` over a
  symplectic basis of the quotient that consists of the `a i` and the `b i`.
* The form is not proper. Then `r` is `⊤`, which stands for infinity.

The space may have infinite dimension, but a proper form has an Arf invariant only if the quotient
has finite dimension.

See more: klug-arf-proper-link p.10
See more: klug-arf-proper-link p.3 -/
def IsArfInvariant (Q : QuadraticForm (ZMod 2) V) (r : WithTop (ZMod 2)) : Prop :=
  (∃ h : ∀ x ∈ LinearMap.ker Q.polarBilin, Q x = 0,
    let q := Q.lift (LinearMap.ker Q.polarBilin) fun x hx => ⟨h x hx, hx⟩
    ∃ (n : ℕ) (B : Module.Basis (Fin n ⊕ Fin n) (ZMod 2) (V ⧸ LinearMap.ker Q.polarBilin)),
      LinearMap.BilinForm.IsSymplecticBasis q.polarBilin B ∧
        r = ((∑ i, q (B (Sum.inl i)) * q (B (Sum.inr i)) : ZMod 2) : WithTop (ZMod 2))) ∨
  (∃ x ∈ LinearMap.ker Q.polarBilin, Q x ≠ 0) ∧ r = ⊤

end FurtherNotions
