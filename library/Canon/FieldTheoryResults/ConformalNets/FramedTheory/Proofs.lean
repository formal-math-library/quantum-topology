/-
Framed field theories of finite conformal nets: proof.
-/
import Canon.CobordismGeneral.DimensionThree.Proofs
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.Biequivalence
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.NetDualizable
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.PointValues
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Statements

/-!
# Framed field theories of finite conformal nets

The proof of `FieldTheoryResults.ConformalNets.exists_framedFieldTheory`.

* `FieldTheoryResults.ConformalNets.exists_framedFieldTheory_proved`
-/

namespace FieldTheoryResults.ConformalNets

open CategoryTheory Simplicial Opposite HigherCat HigherBord StatementNotions
open FurtherTheory.FusionLoops.HigherCat.HoCatSanity (nonempty_hoCat_iso_of_isEquivalentObj)

/-- **Framed field theories of finite conformal nets**: each finite net is, up to equivalence, the
value at the point of one framed field theory up to paths, in a symmetric monoidal 3-category that
is equivalent to the one of conformal nets.

Route: the source (BDH V, page 34) applies the framed cobordism hypothesis, here
`CobordismGeneral.cobordism_hypothesis_framed_dimension_three_proved`, to its theorem that the
finite nets, defects and sectors have all duals. Of that theorem, the part on nets (page 32), that
the opposite net is a dual, is `StatementNotions.ConformalNets.exists_exactPairing`. The part on
defects (page 30), that a finite one is adjoint to another on both sides, with finite units and
counits, is `FieldTheoryResults.ConformalNets.exists_separable_adjunctions`, and the part on sectors (page
29), that a finite one has one adjoint on both sides, is
`StatementNotions.ConformalNets.SectorReading.exists_adjoints`. Departures: adjoints are constructed
for the evaluation and the coevaluation of the net alone, not for every finite defect. The duals are
found in the 3-category of nets, and the equivalence with the Segal space, a monoidal biequivalence
of homotopy 2-categories, carries them there (`FieldTheoryResults.isFullyDualizable_of_net`). The source does
not state the uniqueness, which is part of the cobordism hypothesis
(`FieldTheoryResults.π₀_mk_framedTheory_eq_of_isEquivalentObj`). -/
theorem exists_framedFieldTheory_proved {S : SpatialTensor} {O : Operations}
    {C : Dicategory ConcreteTwoCategory.smc.{1, 0}} (hS : HasNetTensorCells S C.toCells)
    (hO : IsNetsDicategory O C.toTransformations)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hT : IsSymmetricMonoidalComplete T)
    {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) C.tricategory} (hE : E.IsTriequivalence)
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (HomotopyTwoCategory.delooping C)
      E.homotopyPseudofunctor)
    (A : FiniteNet) (a : C.tricategory.Obj) (ha : HEq a A) :
    (∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) T).Obj,
        AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z)) a) ∧
      ∀ Z Z' : (symmMonoidalFun (PBordFrGamma 3 3) T).Obj,
        AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z)) a →
          AreEquivalent (E.obj ((PBordFrGamma.evalPoint 3 T).app (op ⦋0⦌) Z')) a →
            SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) T).core) Z =
              SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma 3 3) T).core) Z' := by
  obtain rfl := eq_of_heq (ha.trans
    (StatementNotions.ConformalNets.functorOfEq_obj_heq hO.operations.cells.eq.1.1 A).symm)
  obtain ⟨⟨-, φ, hφ, hw⟩, -⟩ :=
    CobordismGeneral.cobordism_hypothesis_framed_dimension_three_proved T hT
  have hc := hT.2 (1 : ℕ)
  have hF := E.isBiequivalence_homotopyPseudofunctor hc hE
  let F := classFunctor hT E.homotopyPseudofunctor
  have : F.IsEquivalence := HomotopyOneCategory.isEquivalence_map _ hF
  let G := toHoCat (hX := hT.1.1 (1 : ℕ)) hc
  constructor
  · obtain ⟨x, hx⟩ := hE.exists_areEquivalent _
    obtain ⟨i⟩ := areEquivalent_iff.1 hx
    obtain ⟨Z, hZ⟩ := exists_framedTheory_of_isFullyDualizable hT hφ hw
      (isFullyDualizable_of_net hT hF (Trifunctor.isAmbidextrousCell_of_map₂ hc hE) hM hS hO A i)
    obtain ⟨j⟩ := nonempty_hoCat_iso_of_isEquivalentObj hZ
    exact ⟨Z, areEquivalent_iff.2 ⟨F.mapIso (G.preimageIso (X := ⟨⟨_⟩⟩) (Y := ⟨⟨x⟩⟩) j) ≪≫ i⟩⟩
  · intro Z Z' h h'
    obtain ⟨i⟩ := areEquivalent_iff.1 h
    obtain ⟨i'⟩ := areEquivalent_iff.1 h'
    exact π₀_mk_framedTheory_eq_of_isEquivalentObj hT hφ hw (isEquivalentObj_of_hoCat_iso hc
      (G.mapIso (F.preimageIso (X := ⟨⟨_⟩⟩) (Y := ⟨⟨_⟩⟩) (i ≪≫ i'.symm))))

end FieldTheoryResults.ConformalNets
