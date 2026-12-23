import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.LabelEquiv
import Canon.BraidedDualizability.Invertible.Proofs.Morita

/-!
# Equivalences of central algebras by finite semisimple bimodules

Two central algebras are finitely equivalent when some equivalence between them consists of
finite semisimple bimodules. In a sub-4-category that is `BrFus` two 1-morphisms label one
morphism of the homotopy category on points exactly when they are finitely equivalent.

## Main definitions and results

* `BraidedDualizability.Objects.AreFiniteEquivalent`
* `BraidedDualizability.Objects.arrLabel_eq_iff`: the labels are equal exactly for those.
-/

universe v u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.Objects

variable {k : Type u} [Field k]

section Algebras

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {C D : Canon.CentralAlgebra A B}

/-- Two central algebras are finitely equivalent when some equivalence between them is made of
finite semisimple bimodules. -/
def AreFiniteEquivalent (C D : Canon.CentralAlgebra A B) : Prop :=
  ∃ e : Canon.CentralAlgebraEquivalence C D, e.hom.IsFiniteSemisimple ∧ e.inv.IsFiniteSemisimple

/-- Finite equivalence is an equivalence of central algebras. -/
theorem AreFiniteEquivalent.areEquivalent (h : AreFiniteEquivalent C D) : C.AreEquivalent D :=
  h.elim fun e _ => ⟨e⟩

/-- Finite equivalence is symmetric. -/
theorem AreFiniteEquivalent.symm (h : AreFiniteEquivalent C D) : AreFiniteEquivalent D C :=
  h.elim fun e he => ⟨⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩, he.2, he.1⟩

variable {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- Finite equivalence depends on the central structure of the first algebra only up to
isomorphism. -/
theorem AreFiniteEquivalent.of_iso_left (e : CentralStructureIso s t)
    {D : Canon.CentralAlgebra A B}
    (h : AreFiniteEquivalent (⟨T, s⟩ : Canon.CentralAlgebra A B) D) :
    AreFiniteEquivalent (⟨T, t⟩ : Canon.CentralAlgebra A B) D := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨e.source f.hom, e.target f.inv, ?_, e.isComposite_middle f.inv_hom⟩, hf⟩
  rw [← e.target_source_identityBimodule]
  exact e.isComposite_target (e.isComposite_source f.hom_inv)

/-- Finite equivalence depends on the central structure of the second algebra only up to
isomorphism. -/
theorem AreFiniteEquivalent.of_iso_right (e : CentralStructureIso s t)
    {C : Canon.CentralAlgebra A B}
    (h : AreFiniteEquivalent C (⟨T, s⟩ : Canon.CentralAlgebra A B)) :
    AreFiniteEquivalent C (⟨T, t⟩ : Canon.CentralAlgebra A B) :=
  (h.symm.of_iso_left e).symm

end Algebras

variable {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y}

include hS

/-- Equivalent 1-morphisms of `BrFus` are finitely equivalent. -/
theorem areFiniteEquivalent_of_isEquivalentOne (h : IsEquivalentOne S C D) :
    AreFiniteEquivalent (alg C.1) (alg D.1) := by
  obtain ⟨M, N, P, Q, ⟨p⟩, ⟨e, -, -⟩, ⟨q⟩, ⟨f, -, -⟩⟩ := h
  exact ⟨⟨centered M.1, centered N.1,
    centered_regular (C := C.1) ▸ (isComposite_centered p).of_areEquivalent
      (Invertible.areEquivalent_centered e),
    centered_regular (C := D.1) ▸ (isComposite_centered q).of_areEquivalent
      (Invertible.areEquivalent_centered f)⟩,
    Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 M.1).1 M.2),
    Closure.exists_isIndFiniteSemisimple ((hS.2.2.2.1 N.1).1 N.2)⟩

/-- Finitely equivalent 1-morphisms of `BrFus` are equivalent in it. -/
theorem isEquivalentOne_of_areFiniteEquivalent (h : AreFiniteEquivalent (alg C.1) (alg D.1)) :
    IsEquivalentOne S C D := by
  obtain ⟨f, hM, hN⟩ := h
  obtain ⟨p⟩ := nonempty_centeredComposite_centeredBack f.hom_inv
  obtain ⟨q⟩ := nonempty_centeredComposite_centeredBack f.inv_hom
  rw [centeredBack_identityBimodule] at p q
  exact ⟨⟨centeredBack f.hom, (hS.2.2.2.1 _).2 (Closure.isFiniteSemisimple_of_ind hM)⟩,
    ⟨centeredBack f.inv,
      (hS.2.2.2.1 (C := D) (D := C) _).2 (Closure.isFiniteSemisimple_of_ind hN)⟩,
    ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩, ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩,
    ⟨p⟩, ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular C.2),
      S.three_id (S.two_regular C.2)⟩,
    ⟨q⟩, ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular D.2),
      S.three_id (S.two_regular D.2)⟩⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

omit hS in
/-- Centred bimodule categories equivalent in the sub-4-category have one class. -/
theorem twoClass_eq_of_isEquivalentTwo {M N : S.Two C D} (h : IsEquivalentTwo S M N) :
    Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨e, he, he'⟩ := h
  refine (Reading.twoClass_eq_iff P M N).2 ⟨⟨Reading.threeClass P ⟨e.hom, he⟩,
    Reading.threeClass P ⟨e.inv, he'⟩, ?_, ?_⟩⟩
  · rw [Reading.threeClass_comp, ← Reading.threeClass_id P M]
    exact (Reading.threeClass_eq_iff P _ _).2 ⟨e.unit.symm⟩
  · rw [Reading.threeClass_comp, ← Reading.threeClass_id P N]
    exact (Reading.threeClass_eq_iff P _ _).2 ⟨e.counit⟩

omit hS in
/-- Equivalent 1-morphisms have one label. -/
theorem arrLabel_eq_of_isEquivalentOne (h : IsEquivalentOne S C D) :
    arrLabel P C = arrLabel P D := by
  obtain ⟨M, N, U, V, ⟨p⟩, hU, ⟨q⟩, hV⟩ := h
  refine congrArg (hoPointsFunctor P.monoidal 1).map
    (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
    (Reading.isComplete_oneHom P X Y) ⟨Reading.twoClass P M, Reading.twoClass P N, ?_, ?_⟩))
  · rw [Reading.twoClass_composite P p, twoClass_eq_of_isEquivalentTwo P hU,
      Reading.twoClass_regular]
  · rw [Reading.twoClass_composite P q, twoClass_eq_of_isEquivalentTwo P hV,
      Reading.twoClass_regular]

/-- Two 1-morphisms of `BrFus` label one morphism exactly when they are finitely equivalent. -/
theorem arrLabel_eq_iff :
    arrLabel P C = arrLabel P D ↔ AreFiniteEquivalent (alg C.1) (alg D.1) :=
  ⟨fun h => areFiniteEquivalent_of_isEquivalentOne hS (isEquivalentOne_of_arrLabel_eq P h),
    fun h => arrLabel_eq_of_isEquivalentOne P (isEquivalentOne_of_areFiniteEquivalent hS h)⟩

end BraidedDualizability.Objects
