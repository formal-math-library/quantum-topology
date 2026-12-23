/-
Modules over the crossed product that are free over the Laurent polynomials in `X`.
-/
import Canon.DAHA.RankOne.InducedModule

/-!
# Freeness over the Laurent polynomials in `X`

## Main results

* `DAHA.RankOne.isFreeOverX_iff_existsUnique_sum`
-/

open LaurentPolynomial

namespace DAHA.RankOne

universe v

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- A module over the crossed product is **free over the Laurent polynomials in `X`** exactly when
it has elements `b i` such that each element is `∑ f i (X) • b i` for exactly one finite family of
Laurent polynomials `f i`. -/
theorem isFreeOverX_iff_existsUnique_sum {N : Type v} [AddCommGroup N]
    [Module (CrossedProduct R q) N] :
    IsFreeOverX q N ↔ ∃ (ι : Type v) (b : ι → N), ∀ x, ∃! f : ι →₀ R[T;T⁻¹],
      (f.sum fun i g => evalX q g • b i) = x := by
  let : Module R[T;T⁻¹] N := Module.compHom N (evalX q).toRingHom
  refine ⟨fun (h : Module.Free R[T;T⁻¹] N) => ?_, fun ⟨ι, b, hb⟩ => ?_⟩
  · let b := Module.Free.chooseBasis R[T;T⁻¹] N
    have hb : Function.Bijective b.repr.symm.toLinearMap := b.repr.symm.bijective
    exact ⟨_, b, fun x => (b.coe_repr_symm ▸ hb).existsUnique x⟩
  · exact Module.Free.of_equiv (LinearEquiv.ofBijective (Finsupp.linearCombination R[T;T⁻¹] b)
      ((Function.bijective_iff_existsUnique _).2 hb))

end DAHA.RankOne
