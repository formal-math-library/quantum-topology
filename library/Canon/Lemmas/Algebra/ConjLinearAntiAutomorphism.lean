/-
Conjugate-linear anti-automorphisms as equivalences with the opposite algebra.
-/
import Canon.Algebra.ConjLinearAntiAutomorphism
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Conjugate-linear anti-automorphisms and the opposite algebra

## Main results

* `Algebra.isConjLinearAntiAutomorphism_iff_existsUnique_equiv`
-/

open MulOpposite

namespace Algebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [Algebra R A]

/-- The conjugate-linear anti-automorphisms of an algebra are the semilinear equivalences, over the
conjugation of the scalars, of the algebra with its opposite that respect products. -/
theorem isConjLinearAntiAutomorphism_iff_existsUnique_equiv (s : A → A) :
    @IsConjLinearAntiAutomorphism R A _ _ _ _ s ↔ ∃! e : A ≃ₛₗ[starRingEnd R] Aᵐᵒᵖ,
      (∀ x, e x = op (s x)) ∧ ∀ x y, e (x * y) = e x * e y := by
  constructor
  · rintro ⟨hb, ha, hs, hm⟩
    refine ⟨⟨⟨⟨fun x => op (s x), fun x y => congrArg op (ha x y)⟩,
      fun c x => congrArg op (hs c x)⟩, (Equiv.ofBijective s hb).symm ∘ unop, fun x =>
        (Equiv.ofBijective s hb).symm_apply_apply x, fun x => unop_injective
          ((Equiv.ofBijective s hb).apply_symm_apply x.unop)⟩, ⟨fun _ => rfl, fun x y =>
            congrArg op (hm x y)⟩, fun e he => LinearEquiv.ext he.1⟩
  · rintro ⟨e, ⟨he, hm⟩, -⟩
    obtain rfl : (fun x => (e x).unop) = s := funext fun x => congrArg unop (he x)
    exact ⟨opEquiv.symm.bijective.comp e.bijective, fun x y => congrArg unop (map_add e x y),
      fun c x => congrArg unop (map_smulₛₗ e c x), fun x y => congrArg unop (hm x y)⟩

end Algebra
