import Canon.Associator.ComplexSeries
import Canon.Lemmas.KashiwaraVergne.FreeLie

/-!
# The series in two letters as families of coefficients

`Associator.ComplexSeriesAB` is the algebra of all families of complex numbers indexed by the
words in two letters, with the product that extends the concatenation of words.
-/

open KV

namespace Associator

/-- A series of `ℂ⟨⟨A, B⟩⟩` is the same thing as a family `w ↦ c_w` of complex numbers, indexed
by all words in two letters and with no finiteness condition. The word `w`, as a series, has the
coefficient `1` at `w` and `0` elsewhere, and the product extends the concatenation of words: its
coefficient at `w` is the sum over the ways of cutting `w` into a beginning and an end. -/
theorem ComplexSeriesAB.exists_linearEquiv_words :
    ∃ e : ComplexSeriesAB ≃ₗ[ℂ] (List (Fin 2) → ℂ),
      (∀ w, e (w.map Ass.gen).prod = Pi.single w 1) ∧
        ∀ f g w, e (f * g) w = ∑ i ∈ Finset.range (w.length + 1), e f (w.take i) * e g (w.drop i) :=
  ⟨LinearEquiv.ofBijective (LinearMap.pi fun w => Ass.coeff w)
      ⟨fun _ _ h => Ass.ext (congrFun h), fun c => (Ass.exists_coeff_eq c).imp fun _ => funext⟩,
    fun w => funext fun v => (Ass.coeff_prod_map_gen w v).trans (Pi.single_apply w 1 v).symm,
    Ass.coeff_mul⟩

end Associator
