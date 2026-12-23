/-
The Drinfeld centre of a fusion category is a fusion category: the proof.
-/
import Canon.Agreement.Morita.CentreIsFusion.Statements
import Canon.Lemmas.Agreement.Morita.CentreDualFusion
import Canon.Lemmas.DrinfeldCenter.Regular

/-!
# Proof that the centre is fusion

The inherited structure of the centre is unique, so it is the library's, for which the centre is
known to be a fusion category in characteristic zero without a pivotal structure.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace RefAgreement

/-- **The Drinfeld centre of a fusion category is fusion**, proved.

Route: the source quotes semisimplicity of the centre from the nonvanishing of the global
dimension; the library has both steps, the nonvanishing as
`TensorCat.sum_endScalar_quantumTrace_mul_ne_zero` and semisimplicity by averaging as
`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_isFusion_of_charZero`, assembled with rigidity,
finite morphism spaces and the simple unit in
`TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`. The abelian properties are those of
the resulting locally finite category, by `RefAgreement.isAbelian_of_isLocallyFinite`. Departure:
Müger's averaging replaces the projectivity argument through the induction functor and the weak
Hopf algebras; the additive and linear structures of the centre, which the source takes for
granted, are pinned by `TensorCat.DrinfeldCenter.IsInherited.preadditive_eq` and
`TensorCat.DrinfeldCenter.IsInherited.linear_eq`. -/
theorem centreIsFusion_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [P : Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          HasFiniteProducts (DrinfeldCenter C) ∧ HasKernels (DrinfeldCenter C) ∧
            HasCokernels (DrinfeldCenter C) ∧ IsNormalMonoCategory (DrinfeldCenter C) ∧
            IsNormalEpiCategory (DrinfeldCenter C) ∧
            (∃ a : Abelian (DrinfeldCenter C), a.toPreadditive = P) ∧
            IsFusion k (DrinfeldCenter C) := by
  refine ⟨⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k C⟩, ?_⟩
  intro P L h
  obtain rfl := DrinfeldCenter.IsInherited.preadditive_eq h
  obtain rfl := DrinfeldCenter.IsInherited.linear_eq h
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  obtain ⟨hp, hk, hc, hm, he⟩ := isAbelian_of_isLocallyFinite k (DrinfeldCenter C)
  exact ⟨hp, hk, hc, hm, he, IsLocallyFinite.abelian (k := k), hZ⟩

end RefAgreement
