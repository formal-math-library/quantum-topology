import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositionTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.RegularIso
import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion
import Canon.BraidedDualizability.Invertible.Proofs.Morita
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Invertible.Proofs

/-!
# Inverses by cells and the Müger centre

A product of a braided tensor category with another one is Morita equivalent, by cells, to the
category of vector spaces exactly when the translation to the library under `Canon.Other` is
invertible. For the ind-completion of a braided fusion category this means trivial Müger centre.
-/

universe u

open CategoryTheory Canon.Bridge.PrTensorCells

namespace BraidedDualizability.Invertible

variable {k : Type u} [Field k]

/-- Cells which exhibit a product of a braided tensor category with some other one as Morita
equivalent to the category of vector spaces are the same as invertibility of its translation in
the Morita theory under `Canon.Other`. -/
theorem exists_inverse_cells_iff (X : PrTensor.BrTensCat k) :
    (∃ (Y P : PrTensor.BrTensCat k) (_ : PrTensor.BrTensCat.Product X Y P)
      (C : PrTensor.CentralAlg P (PrTensor.BrTensCat.vect k))
      (D : PrTensor.CentralAlg (PrTensor.BrTensCat.vect k) P) (E : PrTensor.CentralAlg P P)
      (F : PrTensor.CentralAlg (PrTensor.BrTensCat.vect k) (PrTensor.BrTensCat.vect k)),
      Nonempty (PrTensor.CentralAlg.Composite C D E) ∧
        IsEquivalentOne ⊤ (X := ⟨P, trivial⟩) (Y := ⟨P, trivial⟩) ⟨E, trivial⟩
          ⟨PrTensor.CentralAlg.regular P, trivial⟩ ∧
        Nonempty (PrTensor.CentralAlg.Composite D C F) ∧
          IsEquivalentOne ⊤ (X := ⟨PrTensor.BrTensCat.vect k, trivial⟩)
            (Y := ⟨PrTensor.BrTensCat.vect k, trivial⟩)
            ⟨F, trivial⟩ ⟨PrTensor.CentralAlg.regular (PrTensor.BrTensCat.vect k), trivial⟩) ↔
      (br X).IsInvertible := by
  constructor
  · rintro ⟨Y, P, T, C, D, E, F, ⟨c⟩, hE, ⟨d⟩, hF⟩
    refine ⟨br Y, br P, brProduct T, alg C, alg D, alg E, alg F, ⟨algComposition c⟩, ?_,
      ⟨algComposition d⟩, ?_⟩
    · exact (regularIso P).symm.areEquivalent_right ((isEquivalentOne_iff _ _).1 hE)
    · exact (regularIso (PrTensor.BrTensCat.vect k)).symm.areEquivalent_right
        ((isEquivalentOne_iff _ _).1 hF)
  · rintro ⟨Y, P, T, C, D, E, F, ⟨c⟩, hE, ⟨d⟩, hF⟩
    let P' : PrTensor.BrTensCat k := brBack P
    let V : PrTensor.BrTensCat k := PrTensor.BrTensCat.vect k
    let eC := (algBackIso (A := P') (B := V) C).symm
    let eD := (algBackIso (A := V) (B := P') D).symm
    let eE := (algBackIso (A := P') (B := P') E).symm
    let eF := (algBackIso (A := V) (B := V) F).symm
    refine ⟨brBack Y, P', brProductBack T, algBack C, algBack D, algBack E, algBack F,
      ⟨compositeBack (eE.compositionTarget (eD.compositionSnd (eC.compositionFst c)))⟩, ?_,
      ⟨compositeBack (eF.compositionTarget (eC.compositionSnd (eD.compositionFst d)))⟩, ?_⟩
    · exact (isEquivalentOne_iff _ _).2 ((regularIso P').areEquivalent_right
        (eE.areEquivalent_left hE))
    · exact (isEquivalentOne_iff _ _).2 ((regularIso V).areEquivalent_right
        (eF.areEquivalent_left hF))

/-- The translation of the ind-completion of a braided fusion category over an algebraically
closed field of characteristic zero is invertible exactly when the Müger centre is trivial. -/
theorem isInvertible_br_iff [IsAlgClosed k] [CharZero k] {A₀ : Type (u + 1)} [Category.{u} A₀]
    [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀] [BraidedCategory A₀]
    [TensorCat.IsFusion k A₀] (X : PrTensor.BrTensCat k) (I : A₀ ⥤ X.carrier) [I.Braided]
    [I.Additive] [I.Linear k] (hI : PrTensor.IsIndCompletion I) :
    (br X).IsInvertible ↔ TensorCat.HasTrivialMugerCenter A₀ :=
  (Canon.isInvertible_iff_isNondegenerate_proved k (br X) (isBraidedFusion X I hI)).trans
    (mugerCenter_iff X I hI)

end BraidedDualizability.Invertible
