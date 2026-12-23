/-
The counit sector of a finite net is dualisable.
-/
import Canon.Lemmas.ConformalNet.Dual.CounitImages
import Canon.Lemmas.ConformalNet.Dual.FourArcsAdjunction
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate

/-!
# The counit sector is dualisable

As a bimodule over its two halves the counit sector is the vacuum circle cut in four arcs, whose
conjugate is an adjoint for a finite conformal net.

## Main results

* `ConformalNet.Net.IsEvaluation.isDualizable_counitSector`: the counit sector is dualisable.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net.IsEvaluation

variable {A T : Net} {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
  {s : BicolouredNet trivial T} (hr : IsEvaluation τ r) (hs : IsCoevaluation τ.swap s)
  {ρ : TensorProduct T trivial T} {κ : TensorProduct trivial T T} {F : BicolouredNet T T}
  (tp : BicolouredNet.TensorProduct ρ κ r s F) (hA : A.IsConformal) (C : CircleRep A)
  (hu : UnitsStandard ρ κ)

/-- **The counit sector of a finite conformal net is dualisable.** -/
theorem isDualizable_counitSector (hC : C.IsVacuum) (hf : A.IsFinite)
    [TopologicalSpace.SeparableSpace (F.alg BiInterval.standard).space]
    (S : StandardForm (F.alg BiInterval.standard).alg)
    (S' : StandardForm ((BicolouredNet.identity T).alg BiInterval.standard).alg) :
    (counitSector hr hs tp hA C hu).IsDualizable := by
  obtain ⟨j, hj⟩ := exists_conjugation (H := (counitSector hr hs tp hA C hu).space)
  refine (hC.nonempty_adjunction_fourArcs hA hf (a := -1 / 2) (b := 1 / 2) (c := 3 / 2)
    (d := 5 / 2) (hab := by norm_num) (hbc := by norm_num) (hcd := by norm_num)
    (hda := by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) S S'
    (counitSector hr hs tp hA C hu).toBimodule (LinearIsometryEquiv.refl ℂ C.space)
    (fun z => ?_) (fun z => ?_) j hj).elim fun a => Sector.isDualizable_of_adjunction _ a
  · rw [leftImage_counitSector hr hs tp hA C hu]
    exact Iff.rfl
  · rw [rightCommutant_counitSector hr hs tp hA C hu (by norm_num) (by norm_num)]
    norm_num
    exact mem_commutant_iff.symm

end Net.IsEvaluation

end ConformalNet
