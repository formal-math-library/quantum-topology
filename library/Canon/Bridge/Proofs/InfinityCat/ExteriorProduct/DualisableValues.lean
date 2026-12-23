import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.HomotopyValues
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exterior products of dualisable objects

An exterior product carries a pair of dualisable objects to a dualisable one.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
proof of Proposition 3.24.

## Main results

* `InfinityCat.IsExteriorProduct.isDualisable_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

variable {B C E : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}

open functorBar in
/-- **An exterior product of dualisable objects is dualisable.** -/
theorem IsExteriorProduct.isDualisable_value
    {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC p P)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (v : (fibre (IsExteriorProduct.barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌)
    (hb : IsDualisable B.proj ((associativeUnderlying B.proj).app _
      ((rightModuleOfFunctor.markedSource hP.1.1).app _ ((fibreFst p f g _).app _ v))))
    (hc : IsDualisable C.proj ((associativeUnderlying C.proj).app _
      ((leftModuleOfFunctor.fibreSource hP.2.1.1 0).app _ ((fibreSnd p f g _).app _ v)))) :
    IsDualisable E.proj ((associativeUnderlying E.proj).app _
      (((fibre (IsExteriorProduct.barProj f g p) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P).app _ v)) := by
  obtain ⟨O⟩ := nonempty_operations hP hBb hCc
  obtain ⟨b', ⟨pb⟩⟩ := isDualisable_iff_exactPairing.1 hb
  obtain ⟨c', ⟨pc⟩⟩ := isDualisable_iff_exactPairing.1 hc
  let i := Operations.valueIso O hbf hcf hP.1 hP.2.1 v
  let hE := isOperatorCategory_homotopyIndex E
  let Ψb := colourFunctor (isOperatorCategory_homotopyIndex B) hE (ofSymMon hbf)
  let Ψc := colourFunctor (isOperatorCategory_homotopyIndex C) hE (ofSymMon hcf)
  let _ : ExactPairing (Operations.fstColour hbf hP.1 v) (Ψb.obj b') :=
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ Ψb _ _ _ pb
  let _ : ExactPairing (Operations.sndColour hcf hP.2.1 v) (Ψc.obj c') :=
    @Functor.Monoidal.mapExactPairing _ _ _ _ _ _ Ψc _ _ _ pc
  exact isDualisable_iff_exactPairing.2 ⟨Ψc.obj c' ⊗ Ψb.obj b', ⟨exactPairingCongrLeft i⟩⟩

end InfinityCat
