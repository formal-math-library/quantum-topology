import Canon.FrobeniusSchur.Indicator.Statements
import Canon.Lemmas.FrobeniusSchur.Rotation

/-!
# The Frobenius–Schur exponent of a modular category: proof

For a modular category over the complex numbers, with the pivotal structure of its twist, the
Frobenius–Schur exponent is the order of the T-matrix, the diagonal matrix of the twists of the
simple objects.
-/

universe v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory TensorCat

/-- The Frobenius–Schur exponent of a modular category over `ℂ` is the order of its T-matrix.

Route: the T-matrix has finite order by Vafa's theorem,
`TensorCat.IsModular.isOfFinOrder_diagonal_twistScalar` (from
`TensorCat.IsModular.exists_twistScalar_pow_eq_one`). The published proof of the equality
(Ng-Schauenburg, Frobenius-Schur indicators and exponents of spherical categories, Theorems 5.5
and 7.7) identifies the exponent with the order of the twist of the Drinfeld centre and uses
Müger's equivalence of the centre of a modular category with `C ⊠ C^rev`; departure: the centre
is not used. The rotation operator of the pivotal structure of a ribbon twist is composition
with a braiding and a twist, `FrobeniusSchur.rotation_twistPivotal`; its trace on
`Hom(𝟙, V^{⊗n})` is computed by projecting to the invariants with the sum of the loops coloured by
the simple objects, `TensorCat.IsModular.premodularDim_mul_trace_rightComp`, and by winding the
closed strand through such a loop, `FrobeniusSchur.ribbonTrace_braidRotation_comp_encircle` and
`FrobeniusSchur.endScalar_ribbonTrace_twistedMonodromy_pow`. This gives the formula
`dim C * ν_n(V) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^n` for the indicators of a modular
category (Bantay for `n = 2`; Theorem 7.5 of the same paper) in the form
`FrobeniusSchur.premodularDim_mul_trace_rightComp_braidRotation`. The positivity argument of Theorem
5.5 is then applied to the modular data of the category itself:
`ModularData.indicatorSum_eq_iff_pow_eq_one`, which rests on
`ModularData.div_pow_eq_one_of_indicatorSum_eq` with real dimensions from
`ModularData.conj_apply_eq_apply_dual`, in the form
`TensorCat.IsModular.sum_fusionCoeff_twist_eq_iff`; the conclusion is
`FrobeniusSchur.exponent_eq_orderOf_diagonal_twistScalar`. These lemmas are proved over any
algebraically closed field of characteristic zero and are used here for `ℂ`. -/
theorem exponent_eq_orderOf_twists_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModular ℂ θ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
    IsOfFinOrder (twistMatrix ℂ θ) ∧ exponent ℂ C = orderOf (twistMatrix ℂ θ) :=
  ⟨hC.isOfFinOrder_diagonal_twistScalar ℂ, exponent_eq_orderOf_diagonal_twistScalar hC⟩

end FrobeniusSchur
