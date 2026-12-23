import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Canon.AlgebraicTopology.SteenrodAlgebra.Basic


universe u v

namespace SteenrodAlgebra

variable (p : ℕ) [Fact p.Prime]

def powerGenerator (i : ℕ) : SteenrodAlgebra p :=
  power p (if p = 2 then 2 ^ (i + 1) else p ^ i)

def finiteSubalgebra (n : ℕ) : Subalgebra (ZMod p) (SteenrodAlgebra p) :=
  Algebra.adjoin (ZMod p) (insert (bockstein p) (Set.range fun i : Fin n => powerGenerator p i))

def milnorPrimitive : ℕ → SteenrodAlgebra p
  | 0 => bockstein p
  | i + 1 => powerGenerator p i * milnorPrimitive i - milnorPrimitive i * powerGenerator p i

def exteriorSubalgebra (n : ℕ) : Subalgebra (ZMod p) (SteenrodAlgebra p) :=
  Algebra.adjoin (ZMod p) (Set.range fun i : Fin (n + 1) => milnorPrimitive p i)

def reducedPowerSubalgebra (n : ℕ) : Subalgebra (ZMod p) (SteenrodAlgebra p) :=
  Algebra.adjoin (ZMod p) (Set.range fun i : Fin (n + 1) => power p (p ^ (i : ℕ)))

noncomputable def augmentation : SteenrodAlgebra p →ₐ[ZMod p] ZMod p :=
  RingQuot.liftAlgHom (ZMod p) ⟨FreeAlgebra.lift (ZMod p) fun g => if g = .power 0 then 1 else 0,
    fun x y h => by
      have key (a b j : ℕ) (ha : 0 < a) :
          (if Generator.power (a + b - j) = .power 0 then (1 : ZMod p) else 0) *
            (if Generator.power j = .power 0 then 1 else 0) = 0 := by
        by_cases hj : j = 0 <;> simp [hj, ha.ne']
      cases h with
      | power_zero => simp
      | bockstein_two _ => simp
      | bockstein_sq _ => simp
      | adem_odd_bockstein a b _ _ _ => simp
      | adem_two a b _ ha _ =>
        simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
        rw [if_neg (by simp [ha.ne']), zero_mul, eq_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [key a b j ha, smul_zero]
      | adem_odd a b _ ha _ =>
        simp only [map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
        rw [if_neg (by simp [ha.ne']), zero_mul, eq_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [key a b j ha, smul_zero]⟩

end SteenrodAlgebra

namespace Subalgebra

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

def hopfQuotientIdeal (B : Subalgebra R A) (ε : A →ₐ[R] R) : Submodule A A :=
  Submodule.span A {b | b ∈ B ∧ ε b = 0}

abbrev HopfQuotient (B : Subalgebra R A) (ε : A →ₐ[R] R) : Type v :=
  A ⧸ B.hopfQuotientIdeal ε

end Subalgebra
