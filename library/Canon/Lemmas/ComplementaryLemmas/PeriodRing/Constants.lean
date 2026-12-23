import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Coordinate
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Elements of a completion that are constant at every level

Let `x` be a coordinate of `C` over `B`, `J` an ideal of `B` and `I = (J, x)`. An element of the
`I`-adic completion of `C` that comes from `B` modulo every power of `I` comes from the `J`-adic
completion of `B`.
-/

namespace ComplementaryLemmas.PeriodRing

variable {B C : Type*} [CommRing B] [CommRing C]

/-- An element of the `(J, x)`-adic completion of `C` that is the class of an element of `B` at
every level is given by an element of the `J`-adic completion of `B`, level by level. -/
theorem IsCoordinate.exists_adicCompletion {f : B →+* C} {x : C} (hx : IsCoordinate f x)
    (J : Ideal B) {I : Ideal C} (hI : I = J.map f ⊔ Ideal.span {x}) (z : AdicCompletion I C)
    (h : ∀ n, ∃ b : B, AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) (f b)) :
    ∃ w : AdicCompletion J B, ∀ (n : ℕ) (b : B),
      AdicCompletion.evalₐ J n w = Ideal.Quotient.mk (J ^ n) b →
        AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) (f b) := by
  subst hI
  choose b hb using h
  have hstep {m n : ℕ} (hmn : m ≤ n) : b m - b n ∈ J ^ m := by
    refine hx.mem_pow_of_map_mem J m _ ?_
    rw [map_sub, ← Ideal.Quotient.eq, ← hb m]
    have h1 : Ideal.Quotient.factorPow (J.map f ⊔ Ideal.span {x}) hmn
        (AdicCompletion.evalₐ (J.map f ⊔ Ideal.span {x}) n z) =
        AdicCompletion.evalₐ (J.map f ⊔ Ideal.span {x}) m z := by
      obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ z
      rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq]
      have hc := c.2 hmn
      rw [← neg_sub]
      refine neg_mem ?_
      simpa only [smul_eq_mul, Ideal.mul_top] using SModEq.sub_mem.mp hc
    rw [← h1, hb n, Ideal.Quotient.factor_mk]
  let s : AdicCompletion.AdicCauchySequence J B := ⟨b, fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact hstep hmn⟩
  refine ⟨AdicCompletion.mk J B s, fun n b' hb' => ?_⟩
  rw [AdicCompletion.evalₐ_mk, Ideal.Quotient.eq] at hb'
  rw [hb n, Ideal.Quotient.eq, ← map_sub]
  refine Ideal.pow_right_mono le_sup_left n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem f hb'

end ComplementaryLemmas.PeriodRing
