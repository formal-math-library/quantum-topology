import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Finrank


universe u v w

namespace MultiGraded

noncomputable def eulerChar {Γ : Type w} [AddCommMonoid Γ] (k : Type u) [Ring k]
    (C : ℤ → Γ → Type v) [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)] :
    AddMonoidAlgebra ℤ Γ :=
  ∑ᶠ p : ℤ × Γ,
    AddMonoidAlgebra.single p.2 ((Int.negOnePow p.1 : ℤ) * (Module.finrank k (C p.1 p.2) : ℤ))

noncomputable def eulerCoeff {Γ : Type w} (k : Type u) [Ring k] (C : ℤ → Γ → Type v)
    [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)] (s : Γ) : ℤ :=
  ∑ᶠ i : ℤ, (Int.negOnePow i : ℤ) * (Module.finrank k (C i s) : ℤ)

end MultiGraded
