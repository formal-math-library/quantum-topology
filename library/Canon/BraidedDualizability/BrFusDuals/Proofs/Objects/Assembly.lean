import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Zigzag
import Canon.PrTensor.Presentation.Proofs.DualLabels.Duals

/-!
# Duals of objects from rigidity of endomorphisms fixing point and copoint

If an endomorphism of a labelled object that fixes its labelled point and copoint is invertible,
every object of the monoidal category on points of a presented `BrFus` has a dual, so the
delooping admits adjoints for 1-morphisms.

* `BraidedDualizability.Objects.exists_exactPairing_of_fixing`
* `BraidedDualizability.Objects.admitsAdjoints_one_of_fixing`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor

namespace BraidedDualizability.Objects

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) (hS : S.IsBrFus)
  (hfix : ∀ (X : S.Obj) (W : objLabel P X ⟶ objLabel P X),
    pointLabel P hS X ≫ W = pointLabel P hS X → W ≫ copointLabel P hS X = copointLabel P hS X →
      IsIso W)

include hfix

/-- Every object has a dual when endomorphisms fixing point and copoint are invertible. -/
theorem exists_exactPairing_of_fixing :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram P.monoidal.1) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let hR := DualLabels.hasBopCells_of_isBrFus hS
  refine DualLabels.exists_exactPairing_of_isIso_zigzags P hR fun X => ?_
  obtain ⟨Pc, ⟨π⟩⟩ := exists_brProduct X.1 X.1.bop
  obtain ⟨Rc, ⟨ρ⟩⟩ := exists_brProduct X.1.bop X.1
  obtain ⟨⟨r₁, r₂⟩, l₁, l₂⟩ :=
    (DualLabels.Labels.ofPresentation P (fun hD => hD)).zigzags_fix hR
      (W := ⟨Pc, S.obj_product π X.2 (hR.obj_bop X.2)⟩)
      (W' := ⟨Rc, S.obj_product ρ (hR.obj_bop X.2) X.2⟩) π ρ
  refine ⟨⟨Pc, S.obj_product π X.2 (hR.obj_bop X.2)⟩, ⟨Rc, S.obj_product ρ (hR.obj_bop X.2) X.2⟩,
    π, ρ, ?_, ?_⟩
  · exact hfix X _ r₁ r₂
  · exact hfix (bopObj hS X) _ l₁ l₂

/-- The delooping admits adjoints for 1-morphisms when endomorphisms fixing point and copoint are
invertible. -/
theorem admitsAdjoints_one_of_fixing : AdmitsAdjoints 1 (deloopingSpace A) :=
  admitsAdjoints_one_deloopingSpace P.monoidal.1 (exists_exactPairing_of_fixing P hS hfix)

end BraidedDualizability.Objects
