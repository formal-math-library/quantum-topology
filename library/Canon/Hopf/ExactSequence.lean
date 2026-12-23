/-
Short exact sequences of Hopf algebras.
-/
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Canon.RingTheory.HopfAlgebra.Divisible

/-!
# Short exact sequences of Hopf algebras

A short exact sequence `k → K → A → B → k` of Hopf algebras over a field `k` is given by a Hopf
subalgebra `K` of `A` and a surjective homomorphism of Hopf algebras `π : A → B`, where `K` is
the Hopf kernel of `π` and `B` is the quotient `A / A K⁺`, `K⁺` being the augmentation ideal
of `K`.

## Main definitions

* `Hopf.IsShortExact K π`: the inclusion of `K` and `π` form a short exact sequence.
-/

namespace Hopf

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]

/-- A subalgebra `K` of a Hopf algebra `A` and a homomorphism of Hopf algebras `π : A → B` form
a **short exact sequence of Hopf algebras** `k → K → A → B → k` when

* `K` is a Hopf subalgebra of `A`, so that the inclusion is an injective map of Hopf algebras;
* `π` is surjective;
* the kernel of `π` is `A K⁺`, the span of the products `a y` with `y` in `K` and `ε y = 0`;
* `K` is the algebra of coinvariants of `π`, the `x` with `(1 ⊗ π) (Δ x) = x ⊗ 1`.

See more: standard textbooks
Convention: as in Andruskiewitsch and Devoto's definition of an exact sequence; `K` is given as a subalgebra of `A`, a homomorphism of Hopf algebras is a map of bialgebras, and coinvariants are taken on the right. -/
structure IsShortExact (K : Subalgebra k A) (π : A →ₐc[k] B) : Prop where
  /-- `K` is a Hopf subalgebra. -/
  isHopfSubalgebra : HopfAlgebra.IsHopfSubalgebra K
  /-- `π` is surjective. -/
  surjective : Function.Surjective π
  /-- The kernel of `π` is `A K⁺`. -/
  eq_zero_iff : ∀ x, π x = 0 ↔
    x ∈ Submodule.span k {w | ∃ a, ∃ y ∈ K, Coalgebra.counit (R := k) y = 0 ∧ w = a * y}
  /-- `K` is the Hopf kernel of `π`. -/
  hopfKernel_eq : π.hopfKernel = Subalgebra.toSubmodule K

end Hopf
