/-
The embeddings of the quantum torus and of the crossed product in the rank-one q-difference algebra.
-/
import Canon.DAHA.RankOne.Localization

/-!
# Embeddings in the algebra of q-difference operators

## Main results

* `DAHA.RankOne.injective_toDifferenceAlgebra`: no nonzero polynomial in `X` is a zero divisor,
  so the crossed product embeds in its localisation.
* `DAHA.RankOne.injective_ofTorus`: the quantum torus embeds in the crossed product.
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The crossed product embeds in its localisation. -/
theorem injective_toDifferenceAlgebra [IsDomain R] : Function.Injective (toDifferenceAlgebra (R := R) q) :=
  OreLocalization.numeratorHom_inj (S := polynomialsInX q) fun a ha => by
    obtain ⟨f, hf, rfl⟩ := (mem_polynomialsInX_iff q).1 ha
    intro y hy
    ext g
    have h1 := congrArg (fun b : CrossedProduct R q => b.coeff g) hy
    rw [evalX_eq, ofTorus_apply] at h1
    simp only [SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    simpa using (mul_eq_zero.1 h1).resolve_left
      (fun e => hf (injective_torusX q (e.trans (map_zero (torusX q)).symm)))

/-- The component of the unit without `s` is the unit. -/
theorem coeff_one_one : (1 : CrossedProduct R q).coeff 1 = 1 := by
  rw [SkewMonoidAlgebra.one_def]
  exact Finsupp.single_eq_same

/-- The quantum torus embeds in the crossed product. -/
theorem injective_ofTorus : Function.Injective (ofTorus (R := R) q) := fun a b h => by
  simpa [ofTorus_apply] using congrArg (fun c : CrossedProduct R q => c.coeff 1) h

end DAHA.RankOne

end
