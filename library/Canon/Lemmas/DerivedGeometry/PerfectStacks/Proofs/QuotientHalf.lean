import Canon.DerivedGeometry.AmpleQuotient
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AmpleDetection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientPerfectStack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSheaves
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf

/-!
# Quotient stacks with an ample linearisation are perfect

The sheaves on the atlas form a perfect category, being those on a quasi-compact scheme with
affine diagonal, and the duals of the powers of a line bundle that is ample upstairs pull back to
generators.  So the quotient stack is perfect, given affineness of the trivial torsor over
`pt/G`, the affine diagonals and coordinates for the ample bundle.

See more: BFN, Corollary 3.22.

## Main results

* `DerivedGeometry.IsQuotientStack.isPerfectStack_of_coordinates`: the assembly.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace DerivedGeometry

open PerfectStacks

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X Z : Prestack k} {q : X ⟶ Z}

/-- **A quotient stack with a line bundle that has ample coordinates upstairs is perfect.** -/
theorem IsQuotientStack.isPerfectStack_of_coordinates (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)))
    (hZdiag : HasAffineDiagonal Z.proj) (hXdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj)
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsLineBundle Z L)
    (hcoord : ∀ [Preadditive (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X))]
      [MonoidalPreadditive (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X))]
      [HasShift (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X)) ℤ]
      [HasZeroObject (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X))]
      [∀ n : ℤ, (shiftFunctor
        (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X)) n).Additive]
      [Pretriangulated (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X))]
      [HasCoproducts.{u} (HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X))]
      [∀ M : HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X),
        (tensorRight M).CommShift ℤ]
      [∀ M : HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X),
        (tensorRight M).IsTriangulated]
      [HasShift (hoFunctor.obj (Prestack.QCoh X : SSet.{u + 1})) ℤ]
      (φ : SuspensionIso (Prestack.QCoh X : SSet.{u + 1})
        (shiftFunctor (hoFunctor.obj (Prestack.QCoh X : SSet.{u + 1})) (1 : ℤ)))
      (LX : hoFunctor.obj (Prestack.QCoh X : SSet.{u + 1}) ⥤
        HomotopyQCoh X (Prestack.isSymmetricMonoidal_qcohProj hm X)) [LX.CommShift ℤ]
      (hLX : LX = underlyingToColours
        (qcohTensorCategory X (Prestack.isSymmetricMonoidal_qcohProj hm X))),
      Nonempty (AmpleCoordinates
        (schemeChartSheaves (Prestack.isSymmetricMonoidal_qcohProj hm X) hT hXdiag φ LX hLX)
        ((Prestack.pullbackColourMap hm q).obj
          (PerfectStacks.homotopyClass (Prestack.isSymmetricMonoidal_qcohProj hm Z) L)))) :
    Prestack.IsPerfectStack Z := by
  let DX := Prestack.qcohMonoidal hm X
  have hX := isPerfectStack_of_hasFiniteAffineOpenCover X hXdiag hcov
  have hstX : IsStableCategory (underlyingSSet DX) := Prestack.isStableCategory_qcoh X
  have := hstX.quasicategory
  obtain ⟨_, _, _, _, _, φ, htriho, hd⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet DX) hstX
  obtain ⟨_, _, _, _, _, _, _, LX, _, hLX, hLt, hXt, hcop, hJ, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (C := DX) (Prestack.isCocomplete_qcoh X)
      (fun _ hT' => Prestack.preservesColimitsInEachVariable_qcoh_of_field hm X hT')
      hstX.exists_zero φ hd
  have := hLt
  have := hXt
  have := hcop
  have := hJ
  have : LX.IsEquivalence := hLX ▸ isEquivalence_underlyingToColours DX
  let CX := Colours (isOperatorCategory_homotopyIndex DX)
  let _ : ∀ M : CX, (tensorLeft M).CommShift ℤ := fun M =>
    Functor.CommShift.ofIso (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
  have : ∀ M : CX, (tensorLeft M).IsTriangulated := fun M =>
    have := Functor.CommShift.ofIso_compatibility
      (BraidedCategory.tensorLeftIsoTensorRight M).symm ℤ
    Functor.isTriangulated_of_iso (BraidedCategory.tensorLeftIsoTensorRight M).symm
  have : ∀ M : CX, PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (tensorLeft M) := fun M =>
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M).symm
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet DX)) :=
    locallySmall_hoFunctor (exists_small_homSpace_qcoh hT
      (fun s n f hf => descends_unitArrows_toAnimated s n f hf) hcov hXdiag)
  have : LocallySmall.{u} CX :=
    ⟨fun a b => small_map (Functor.FullyFaithful.ofFullyFaithful LX.inv).homEquiv⟩
  obtain ⟨A⟩ := hcoord φ LX hLX
  obtain ⟨G, Gd, hG, hgen⟩ := exists_detecting_duals_of_lineBundle hm hT hXdiag q L hL _ A
    (hX.factorsFiniteSums_of_exactPairing hm LX hLX (𝟙_ CX) (𝟙_ CX))
  exact IsQuotientStack.isPerfectStack hm LX hLX hX φ hd hq hBG hZdiag G
    (fun a => ⟨Gd a, ⟨hG a⟩⟩) hgen

end DerivedGeometry

end
