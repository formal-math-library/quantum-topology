/-
In the Morita 4-category of braided fusion categories every object has a dual.
-/
import Canon.BraidedDualizability.BrTensDuality.Proofs.Assembly
import Canon.BraidedDualizability.BrTensDuality.Proofs.Chain
import Canon.BraidedDualizability.BrTensDuality.Proofs.Composite
import Canon.BraidedDualizability.BrTensDuality.Proofs.Evaluation
import Canon.BraidedDualizability.BrTensDuality.Proofs.Frames
import Canon.Lemmas.BraidedDualizability.BopDual.Zigzag

/-!
# Existence of duals in `BrFus`

* `BraidedDualizability.isBopZigzag_regular`: with the regular evaluation and coevaluation
  the two zigzag composites are the regular central algebras.
* `BraidedDualizability.exists_brTensDuality`: every object of `BrFus` has a dual.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k]

/-- The regular evaluation and coevaluation satisfy the zigzag condition: the regular central
algebra is the composite in both zigzags. -/
theorem isBopZigzag_regular {A P Q : BrTensCat k} (π : BrTensCat.Product A A.bop P)
    (ρ : BrTensCat.Product A.bop A Q) : IsBopZigzag π ρ (evaluation π) (coevaluation ρ) :=
  ⟨fun _ T T' U U' _ _ hT hU hU' pI pJ =>
      (BrDual.nonempty_zigzagFrame π ρ T T' U U' hT hU hU' pI pJ).elim
        nonempty_composite_of_frame,
    fun _ T T' U U' _ _ hT hU hU' pI pJ =>
      (BrDual.nonempty_zigzagFrame' π ρ T T' U U' hT hU hU' pI pJ).elim
        nonempty_composite_of_frame⟩

/-- In `BrFus` every object has a dual, its braiding reverse. -/
theorem exists_brTensDuality {S : SubBrTens k} (hS : S.IsBrFus) (A : BrTensCat k)
    (hA : S.obj A) :
    ∃ (D : BrTensCat k) (hD : S.obj D), Nonempty (BrTensDuality S ⟨A, hA⟩ ⟨D, hD⟩) := by
  have hD := obj_bop_of_isBrFus hS hA
  obtain ⟨P, ⟨π⟩⟩ := exists_brProduct A A.bop
  obtain ⟨Q, ⟨ρ⟩⟩ := exists_brProduct A.bop A
  exact ⟨A.bop, hD, nonempty_brTensDuality_bop S hA hD π ρ
    (one_of_toTensCat_eq hS hA (S.obj_product π hA hD) S.obj_vect rfl)
    (one_of_toTensCat_eq hS hA S.obj_vect (S.obj_product ρ hD hA) rfl)
    (isBopZigzag_regular π ρ)⟩

end BraidedDualizability
