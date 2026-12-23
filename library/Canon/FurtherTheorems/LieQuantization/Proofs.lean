/-
Quantisation of Lie bialgebras over the power series ring is an equivalence of categories.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.LimitEquivalence
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.UniversalQuantisation
import Canon.FurtherTheorems.LieQuantization.Statements

/-!
# Quantisation over the power series ring is an equivalence

## Main results

* `FurtherTheorems.LieQuantization.exists_quantization_isEquivalence_proved`: the theorem.
-/

universe u v

open CategoryTheory

namespace FurtherTheorems.LieQuantization

/-- **Quantisation is an equivalence of categories.** Over a field `k` of characteristic zero there
is a functor from the category of topologically free Lie bialgebras over `k⟦h⟧` to the category of
QUE algebras over `k` that quantises every Lie bialgebra and is an equivalence of categories.

Route: the plan is that of the second of the papers of Etingof and Kazhdan: a quantisation by
universal formulas that are the identity modulo `h` can be inverted order by order, which is
`EtingofKazhdan.Quantisation.quantise_dequantise`.  The associator is
`Associator.exists_isDrinfeldAssociator_one_of_algebra`.  The formulas are for the co-Poisson Hopf
algebra `U(g)` and not for the Lie bialgebra `g`, and they live in the category
`EtingofKazhdan.Universal` in place of a PROP.  They come from Ševera's construction in the centre
of the category of modules over the deformed Hopf algebra, `EtingofKazhdan.nonempty_quantisation`,
and not from Verma modules of the double.  Lie bialgebras over `k⟦h⟧` are compared with co-Poisson
structures on enveloping algebras by `EtingofKazhdan.exists_primitivePart_envObj`, after Milnor and
Moore, and `EtingofKazhdan.Enveloping.isClassical_maps`. -/
theorem exists_quantization_isEquivalence_proved (k : Type u) [Field k] [CharZero k] :
    ∃ Q : FormalLieBialgCat.{u, v} k ⥤ QUEAlgCat.{u, v} k,
      IsQuantizationFunctor (𝟭 (FormalLieBialgCat.{u, v} k)) Q ∧ Q.IsEquivalence ∧
        ∀ A : QUEAlgCat.{u, v} k, ∃ a : FormalLieBialgCat.{u, v} k, Nonempty (Q.obj a ≅ A) := by
  obtain ⟨Q⟩ := EtingofKazhdan.nonempty_quantisation.{max u v}
  have := Q.isEquivalence_limitFunctor (k := k)
  exact Q.exists_quantization

end FurtherTheorems.LieQuantization
