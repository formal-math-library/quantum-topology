import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.StatementsAssembly
import Canon.DerivedGeometry.IntegralTransforms.Statements

/-!
# Proof that sheaves on a fibre product of perfect stacks are the relative tensor product

For perfect stacks over any commutative ring, exterior products exhibit sheaves on the fibre
product as the relative tensor product over sheaves on the base.

See more: D. Ben-Zvi, J. Francis, D. Nadler, J. Amer. Math. Soc. 23 (2010), 909–966.
-/

universe u

open CategoryTheory Simplicial SSet MonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **Sheaves on a fibre product of perfect stacks are the relative tensor product**, proved.

Route: sheaves over any commutative ring are the sheaves of a family of modules over animated
algebras (`Prestack.exists_moduleFamily_descendedSheaves`).  Pushforward preserves small colimits
and exterior products of dualisable sheaves detect zero, so fibre products are perfect
(Proposition 3.24: `Prestack.exists_qcPushforward_detection`,
`Prestack.isPerfectQC_fibreProduct_of_detection`), and base change holds (Proposition 3.10:
`Prestack.isExchangeEquivalence_qc_fst`).  Departures from the proof of Theorem 4.7: the
universal property is checked directly over the base, from base change, the projection formula and
generation by exterior products (`Prestack.isStableRelativeTensor_of_baseChange`), in place of
Proposition 4.6 on the absolute product, of Lurie's bar construction, turned into a limit by passing
to right adjoints, and of the comparison of monads by Barr-Beck; the path replacement of `g` stands
for `Z`, with the same sheaves (`Prestack.qc_fibreProduct_relativeTensor_of_exists`). -/
theorem qc_fibreProduct_relativeTensor_proved {X Y Z : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hY : IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (hZ : IsDerivedStack Z.obj ∧ IsPerfectQC Z) (f : X ⟶ Y) (g : Z ⟶ Y) :
    (pathReplacement.incl g ≫ pathReplacement.proj g = g ∧
        InfinityCat.IsEquivalence (qcMonoidalPullback (pathReplacement.incl g))) ∧
      (∃ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
          (qcMonoidalPullback (pathReplacement.proj g))
          (qcMonoidalPullback (fibreProduct.fst f g))
          (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
          (associativeMonoidal (qcProj Y)) P) ∧
      ∀ P, InfinityCat.IsExteriorProduct (associativeMonoidal (qcProj X))
          (associativeMonoidal (qcProj (pathReplacement g)))
            (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
            (qcMonoidalPullback (pathReplacement.proj g))
            (qcMonoidalPullback (fibreProduct.fst f g))
            (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
            (associativeMonoidal (qcProj Y)) P →
          IsStableRelativeTensor.{u} (associativeMonoidal (qcProj Y))
            (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
            (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
              (qcMonoidalPullback (pathReplacement.proj g))) P :=
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  qc_fibreProduct_relativeTensor_of_pushforward hq
    (fun hA hB _ a b => exists_qcPushforward_detection hq hA.2 hB.2 a b)
    (fun _ hB hC a b => isExchangeEquivalence_qc_fst hq hB.2 hC.2 a b) hX hY hZ f g

end DerivedGeometry.Prestack
