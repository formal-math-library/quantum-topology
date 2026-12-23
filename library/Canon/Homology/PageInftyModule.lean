/-
The module structure on the limit terms of the spectral sequence of a filtered complex.
-/
import Canon.Homology.SpectralSequence

/-!
# The limit terms as modules

The terms `E_∞^p` of the spectral sequence of a filtered complex are quotients of submodules; their
structures of abelian groups and of modules are recorded here, so that direct sums of these terms
can be formed without unfolding them.
-/

namespace FilteredComplex

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
  (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ)

instance pageInfty.instAddCommMonoid : AddCommMonoid (pageInfty dIn dOut FA FB FC p) :=
  Submodule.Quotient.addCommMonoid _

instance pageInfty.instAddCommGroup : AddCommGroup (pageInfty dIn dOut FA FB FC p) :=
  Submodule.Quotient.addCommGroup _

instance pageInfty.instModule : Module R (pageInfty dIn dOut FA FB FC p) :=
  Submodule.Quotient.module _

end FilteredComplex
