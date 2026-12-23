/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DualityData
import Canon.Lemmas.StatementNotions.Tricategory.DeloopingEquivalence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.ExactPairing
import Canon.Lemmas.FieldTheoryResults.Dicategory.FullPart.HoCat
import Canon.StandardForms.AnySize.ConformalNets.Proofs.NetDualizable
import Canon.StandardForms.AnySize.Framed.Proofs
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.Biequivalence

/-!
# Only irreducible nets are values of theories with injective defects

In the 3-category of finite conformal nets whose 1-morphisms are the defects that are injective on
the white and the black intervals too, the value of a framed field theory at the point is an
irreducible net that is not zero.

## Main results

* `StandardForms.AnySize.exists_exactPairing_of_isFullyDualizable`: a monoidal pseudofunctor sends
  fully dualizable objects to objects with duals.
* `FieldTheoryResults.ConformalNets.Defect.isIrreducible_of_areEquivalent_value`: the value is irreducible.
-/

universe w

open CategoryTheory Bicategory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open CobordismLurie FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory StatementNotions
open StatementNotions.ConformalNets HomotopyTwoCategory HigherCat.SegalDiagram

namespace StandardForms.AnySize

/-- **The image of a fully dualizable object has a dual** in the homotopy category. -/
theorem exists_exactPairing_of_isFullyDualizable {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (hT : IsSymmetricMonoidalComplete T) {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
    {F : Bicat.of (HomotopyBicategory (T.obj (1 : ℕ)) (hT.2 (1 : ℕ)).1) ⥤ᵖ HomotopyTwoCategory C}
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping C) F) {b : HoCat C}
    {x : (T.obj (1 : ℕ)).Obj} (hx : IsFullyDualizable T x)
    (i : (classFunctor hT F).obj ⟨⟨x⟩⟩ ≅ (HoCat.toDelooping C).obj b) :
    ∃ a : HoCat C, Nonempty (ExactPairing a b) := by
  obtain ⟨D, G, d, hD, hd, hx⟩ := hx
  let hP := segalDiagram_classes hT
  let hP' := FusionFieldTheory.segalDiagram_hoDiagram hT
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let := hP'.monoidalCategory
  let := hP'.symmetricCategory
  obtain ⟨y, p, -⟩ := FusionFieldTheory.exists_exactPairing_of_hasDuals hT hD hd G d hx
  obtain ⟨m⟩ := SegalDiagram.nonempty_braided_map (classDiagramMap hT.2) hP hP'
  let := m.toMonoidal
  have : (levelFunctor (classDiagramMap hT.2) 1).IsEquivalence :=
    isEquivalence_toHoCat (hX := (hT.2 (1 : ℕ)).1) (hT.2 (1 : ℕ))
  obtain ⟨q, -⟩ := exists_exactPairing_of_map (levelFunctor (classDiagramMap hT.2) 1)
    (X := ⟨⟨y.as⟩⟩) (Y := ⟨⟨x⟩⟩) p (Iso.refl _) (Iso.refl _)
  obtain ⟨_⟩ := nonempty_monoidal_classFunctor hT hM
  obtain ⟨q', -⟩ := exists_exactPairing_obj (classFunctor hT F) q
  obtain ⟨_⟩ := HoCat.nonempty_monoidal_toDelooping C
  obtain ⟨a, ⟨j⟩⟩ := (HoCat.isEquivalence_toDelooping C).essSurj.mem_essImage
    ((classFunctor hT F).obj ⟨⟨y.as⟩⟩)
  exact ⟨a, (exists_exactPairing_of_map (HoCat.toDelooping C) q' j i.symm).nonempty⟩

end StandardForms.AnySize

namespace FieldTheoryResults.ConformalNets

variable {S : SpatialTensor} {O : Operations} {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  (hS : HasNetTensorCells S C.toCells) (hO : IsNetsDicategory O C.toTransformations)
  {P : FullPart C.toOperations} (hP : ∀ {A B : FiniteNet} (D : Defect A B) (x),
    HEq x (⟨A, B, D⟩ : DefectObj) → (P.one.prop x ↔ D.net.IsFullyIsotonic))

include hP in
/-- The morphisms of the homotopy category of fully isotonic defects are their classes. -/
theorem exists_arrow_eq_hoCatIncl {X Y : HoCat P.dicategory} (f : X ⟶ Y) :
    ∃ (A B : FiniteNet) (D : Defect A B), D.net.IsFullyIsotonic ∧
      Arrow.mk (defectArrow hO D) = Arrow.mk ((FullPart.hoCatIncl P).map f) := by
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  obtain ⟨A, rfl⟩ : ∃ A, (netCell hO.operations.cells).obj A = X :=
    (bijective_functorOfEq_obj hO.operations.cells.eq.1.1).2 X
  obtain ⟨B, rfl⟩ : ∃ B, (netCell hO.operations.cells).obj B = Y :=
    (bijective_functorOfEq_obj hO.operations.cells.eq.1.1).2 Y
  obtain ⟨F, rfl⟩ := Quot.exists_rep f
  obtain ⟨D, hD⟩ := exists_defectMor hO (FullPart.inclOne F)
  refine ⟨A, B, D, (hP D F.1.obj ?_).1 F.1.property, ?_⟩
  · exact (heq_of_eq (congrArg Subtype.val hD).symm).trans (functorOfEq_obj_heq _ _)
  · exact congrArg (fun G => Arrow.mk (HoCat.oneClass G)) hD

include hS hO hP in
/-- **Only irreducible nets are values of framed field theories with injective defects.** -/
theorem Defect.isIrreducible_of_areEquivalent_value {T : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
    (hT : IsSymmetricMonoidalComplete T) {hV : ∀ m, IsNFoldSegal (T.obj m)}
    {E : Trifunctor (homotopyTricategory (hV (1 : ℕ))) P.dicategory.tricategory}
    (hM : IsMonoidalPseudofunctor (homotopyWeakMonoid hT.1) (delooping P.dicategory)
      E.homotopyPseudofunctor)
    (A : FiniteNet) (a : P.dicategory.tricategory.Obj) (ha : HEq a A)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) T).Obj)
    (hZ : AreEquivalent (E.obj ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z)) a) :
    A.net.IsIrreducible ∧ ∀ I, Nontrivial (A.net.alg I).space := by
  obtain rfl := eq_of_heq (ha.trans
    (functorOfEq_obj_heq hO.operations.cells.eq.1.1 A).symm)
  obtain ⟨-, φ, hφ, -⟩ :=
    (StandardForms.AnySize.cobordism_hypothesis_framed_proved 3 T hT).1 (by decide)
  have hx : IsFullyDualizable T ((liftedEvalPoint 3 T).app (op ⦋0⦌) Z) := by
    rw [← hφ]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff (P := {x | IsFullyDualizable T x}) _).1
      (φ.app (op ⦋0⦌) Z).2
  obtain ⟨i⟩ := areEquivalent_iff.1 hZ
  obtain ⟨b, ⟨p⟩⟩ :=
    StandardForms.AnySize.exists_exactPairing_of_isFullyDualizable hT hM (b := ⟨_⟩) hx i
  obtain ⟨q, ⟨e⟩, ⟨e'⟩⟩ := exists_exactPairing_obj (FullPart.hoCatIncl P) p
  obtain ⟨X, Y, r, hr, er⟩ := exists_arrow_eq_hoCatIncl hO hP p.evaluation'
  obtain ⟨X', Y', s, hs, es⟩ := exists_arrow_eq_hoCatIncl hO hP p.coevaluation'
  obtain ⟨b⟩ := b
  obtain ⟨B, rfl⟩ : ∃ B, (netCell hO.operations.cells).obj B = b :=
    (bijective_functorOfEq_obj hO.operations.cells.eq.1.1).2 b
  exact isIrreducible_of_exactPairing hO hS (A := A) (B := B) q hr hs (eqToIso er ≪≫ e'.symm)
    (eqToIso es ≪≫ e.symm)

end FieldTheoryResults.ConformalNets
