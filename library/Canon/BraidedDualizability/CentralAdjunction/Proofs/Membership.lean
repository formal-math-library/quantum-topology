import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BraidedFusion.OppositeMultifusion

/-!
# The cells of `BrFus` that adjunctions of central algebras use

In the sub-4-category `BrFus` the two opposites of a 1-morphism are 1-morphisms, and a centered
bimodule category whose underlying category is that of a 1-morphism is a 2-morphism.

## Main results

* `BraidedDualizability.one_mop`, `BraidedDualizability.one_mopInv`: the opposites.
* `BraidedDualizability.two_of_eq`: the units and counits.
-/

universe u

namespace BraidedDualizability

open CategoryTheory PrTensor Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k] {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj}

include hS

/-- The tensor category of a 1-morphism of `BrFus` is multifusion. -/
theorem isPrMultifusion_of_one (C : S.One X Y) : IsPrMultifusion k C.1.carrier :=
  (hS.2.2.1 C.1).1 C.2

/-- A 1-morphism of `BrFus` is multifusion as a `Canon.CentralAlgebra`. -/
theorem isMultifusion_alg (C : S.One X Y) : (alg C.1).IsMultifusion :=
  (Closure.isOne_iff C.1).1 (isPrMultifusion_of_one hS C)

/-- A multifusion `Canon.CentralAlgebra`, read as a `PrTensor.CentralAlg`, is a 1-morphism of
`BrFus`. -/
theorem one_algBack {Z : Canon.CentralAlgebra (br X.1) (br Y.1)} (hZ : Z.IsMultifusion) :
    S.one (algBack Z) :=
  (hS.2.2.1 _).2 ((Closure.isOne_iff _).2 hZ)

/-- The opposite of a 1-morphism of `BrFus` is a 1-morphism of `BrFus`. -/
theorem one_mop (C : S.One X Y) : S.one (algBack (alg C.1).mop) :=
  one_algBack hS (isMultifusion_alg hS C).mop

/-- The inverse opposite of a 1-morphism of `BrFus` is a 1-morphism of `BrFus`. -/
theorem one_mopInv (C : S.One X Y) : S.one (algBack (alg C.1).mopInv) :=
  one_algBack hS (isMultifusion_alg hS C).mopInv

/-- A centered bimodule category between 1-morphisms of `BrFus` is a 2-morphism of it when its
category is the underlying presentable category of some 1-morphism. -/
theorem two_of_eq {C D : S.One X Y} {X' Y' : S.Obj} (E : S.One X' Y')
    (M : CenteredBimod C.1 D.1)
    (h : (bimod M.toBimodCatB).toPresentableLinearCategory =
      (tens E.1.toTensCat).toPresentableLinearCategory) : S.two M := by
  refine (hS.2.2.2.1 M).2 ?_
  have key : ∀ P Q : Canon.PresentableLinearCategory.{u, u, u + 1} k, P = Q →
      IsFiniteSemisimple k Q.carrier → IsFiniteSemisimple k P.carrier := by
    rintro P Q rfl hP
    exact hP
  exact key _ _ h
    (Closure.isFiniteSemisimple_of_ind (by
      obtain ⟨hab, hmf⟩ :=
        Closure.exists_isIndMultifusionCategory E.1.toTensCat (isPrMultifusion_of_one hS E)
      exact ⟨hab, hmf.toIsIndFiniteSemisimple⟩))

end BraidedDualizability
