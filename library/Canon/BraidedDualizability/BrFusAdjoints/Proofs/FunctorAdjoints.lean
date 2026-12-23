import Canon.BraidedDualizability.Base.Proofs.CenteredHom
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Adjoint
import Canon.PrTensor.SubBrTens

/-!
# Adjoints of the 3-morphisms of `BrFus`

In the 2-category of centered bimodule categories between two multifusion central algebras, a
functor between finite semisimple objects that preserves compact objects has a left and a right
adjoint, both preserving compact objects.

* `BraidedDualizability.FunctorAdjoints.exists_adjoints_three`: the adjoints, as 3-morphisms.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

universe u

namespace BraidedDualizability.FunctorAdjoints

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided bimoduleCategory
  carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal rightFunctorMonoidal
  algLeftMonoidal algRightMonoidal

/-- An adjunction of centered bimodule functors of the other part of the library between translated finite
semisimple bimodule categories is an adjunction in the bicategory of centered bimodule
categories. -/
theorem nonempty_adjunction {M N : CenteredBimod C D}
    (hM : (centered M).IsFiniteSemisimple) (hN : (centered N).IsFiniteSemisimple)
    {T : (⟨centered M, hM⟩ : Canon.FiniteSemisimpleBimodule (alg C) (alg D)) ⟶ ⟨centered N, hN⟩}
    {T' : (⟨centered N, hN⟩ : Canon.FiniteSemisimpleBimodule (alg C) (alg D)) ⟶ ⟨centered M, hM⟩}
    (h : Bicategory.Adjunction T T') :
    Nonempty (Bicategory.Adjunction (centeredHomBack T.toHom) (centeredHomBack T'.toHom)) := by
  refine ⟨{ unit := transEquiv.symm h.unit, counit := transEquiv.symm h.counit,
            left_triangle := ?_, right_triangle := ?_ }⟩
  · apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    have := congrArg (fun t => t.toNatTrans.app m) h.left_triangle
    simp only [Bicategory.leftZigzag, bicategoricalComp] at this ⊢
    exact this
  · apply TensorCat.BimoduleFunctor.hom_ext
    ext m
    have := congrArg (fun t => t.toNatTrans.app m) h.right_triangle
    simp only [Bicategory.rightZigzag, bicategoricalComp] at this ⊢
    exact this

/-- A centered bimodule functor between finite semisimple centered bimodule categories over
multifusion central algebras that preserves compact objects has a left and a right adjoint in
the bicategory of centered bimodule categories, both preserving compact objects. -/
theorem exists_adjoints (hC : SubBrTens.IsBrFus.IsOne C) (hD : SubBrTens.IsBrFus.IsOne D)
    {M N : CenteredBimod C D} (hM : SubBrTens.IsBrFus.IsTwo M) (hN : SubBrTens.IsBrFus.IsTwo N)
    (F : M ⟶ N) (hF : SubBrTens.IsBrFus.IsThree F) :
    (∃ G : N ⟶ M, SubBrTens.IsBrFus.IsThree G ∧ Nonempty (Bicategory.Adjunction G F)) ∧
      ∃ G : N ⟶ M, SubBrTens.IsBrFus.IsThree G ∧ Nonempty (Bicategory.Adjunction F G) := by
  have hM' : (centered M).IsFiniteSemisimple := Closure.exists_isIndFiniteSemisimple hM
  have hN' : (centered N).IsFiniteSemisimple := Closure.exists_isIndFiniteSemisimple hN
  let S : (⟨centered M, hM'⟩ : Canon.FiniteSemisimpleBimodule (alg C) (alg D)) ⟶
      ⟨centered N, hN'⟩ :=
    { toHom := centeredHom F, compactPreserving := hF }
  obtain ⟨T, T', ⟨hT⟩, ⟨hT'⟩⟩ := Canon.exists_bicategoryAdjunctions S
    ((Closure.isOne_iff C).1 hC) ((Closure.isOne_iff D).1 hD)
  exact ⟨⟨centeredHomBack T.toHom, T.compactPreserving, nonempty_adjunction hN' hM' hT⟩,
    ⟨centeredHomBack T'.toHom, T'.compactPreserving, nonempty_adjunction hM' hN' hT'⟩⟩

/-- In a sub-4-category that is `BrFus`, every 3-morphism has a left and a right adjoint, and
these are 3-morphisms of it. -/
theorem exists_adjoints_three {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {E E' : S.One X Y}
    {M N : S.Two E E'} (F : S.Three M N) :
    (∃ G : S.Three N M, Nonempty (Bicategory.Adjunction G.1 F.1)) ∧
      ∃ G : S.Three N M, Nonempty (Bicategory.Adjunction F.1 G.1) := by
  obtain ⟨-, -, hone, htwo, hthree⟩ := hS
  obtain ⟨⟨G, hG, h⟩, G', hG', h'⟩ := exists_adjoints ((hone E.1).1 E.2) ((hone E'.1).1 E'.2)
    ((htwo M.1).1 M.2) ((htwo N.1).1 N.2) F.1 ((hthree F.1).1 F.2)
  exact ⟨⟨⟨G, (hthree G).2 hG⟩, h⟩, ⟨G', (hthree G').2 hG'⟩, h'⟩

end BraidedDualizability.FunctorAdjoints
