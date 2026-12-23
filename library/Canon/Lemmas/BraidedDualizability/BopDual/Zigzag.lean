/-
The two zigzags of a braided tensor category with its braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain
import Canon.Lemmas.BraidedDualizability.BopDual.Composite
import Canon.Lemmas.BraidedDualizability.BopDual.Evaluation
import Canon.Lemmas.BraidedDualizability.BopDual.Frames
import Canon.Lemmas.BraidedDualizability.ProductExtension.CentralProduct
import Canon.Lemmas.BraidedDualizability.UnitProduct

/-!
# The zigzags of the braiding reverse

* `BraidedDualizability.nonempty_composite_of_frame`: a zigzag frame presents the regular
  central algebra as a composite.
* `BraidedDualizability.exists_bopZigzag`, `exists_bopZigzag'`: over an associated pair of
  triple products the two zigzags of the regular evaluation and coevaluation exist and compose
  to the regular central algebras.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

universe u

variable {k : Type u} [Field k]

/-- A zigzag frame presents the regular central algebra as the composite of its two factors:
it carries a chain, whose balanced functor is universal. -/
theorem nonempty_composite_of_frame {A X : BrTensCat k} {I : CentralAlg A X} {J : CentralAlg X A}
    (fr : BrDual.ZigzagFrame A X I J) :
    Nonempty (CentralAlg.Composite I J (CentralAlg.regular A)) :=
  (BrDual.exists_zigzagChain fr).elim BrDual.nonempty_composite_of_chain

variable {A P Q W : BrTensCat k} (π : BrTensCat.Product A A.bop P)
  (ρ : BrTensCat.Product A.bop A Q)

/-- The zigzag on `A`: the unit constraints and the two products of central algebras exist, and
their composite is the regular central algebra of `A`. -/
theorem exists_bopZigzag (T : BrTensCat.Product A Q W) (T' : BrTensCat.Product P A W)
    (hT : IsAssociatedProduct π.functor ρ.functor T.functor T'.functor) :
    ∃ (U : BrTensCat.Product A (BrTensCat.vect k) A)
      (U' : BrTensCat.Product (BrTensCat.vect k) A A) (I : CentralAlg A W) (J : CentralAlg W A),
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (CentralAlg.Product (CentralAlg.regular A) (coevaluation ρ) U T I) ∧
          Nonempty (CentralAlg.Product (evaluation π) (CentralAlg.regular A) T' U' J) ∧
            Nonempty (CentralAlg.Composite I J (CentralAlg.regular A)) := by
  let B : TensCat.Product A.toTensCat A.toTensCat P.toTensCat :=
    @TensCat.Product.mk k _ A.toTensCat A.toTensCat P.toTensCat π.functor π.monoidal
      π.isDeligneKellyProduct
  obtain ⟨U, hU⟩ := exists_brRightUnitProduct A
  obtain ⟨U', hU'⟩ := exists_brLeftUnitProduct A
  obtain ⟨I, -, ⟨pI⟩⟩ := exists_centralProduct U T (CentralAlg.regular A) (coevaluation ρ) B
  obtain ⟨J, -, ⟨pJ⟩⟩ := exists_centralProduct T' U' (evaluation π) (CentralAlg.regular A) B
  exact ⟨U, U', I, J, hU, hU', ⟨pI⟩, ⟨pJ⟩,
    (BrDual.nonempty_zigzagFrame π ρ T T' U U' hT hU hU' pI pJ).elim nonempty_composite_of_frame⟩

/-- The zigzag on `A.bop`: the unit constraints and the two products of central algebras
exist, and their composite is the regular central algebra of `A.bop`. -/
theorem exists_bopZigzag' (V : BrTensCat.Product A.bop P W) (V' : BrTensCat.Product Q A.bop W)
    (hV : IsAssociatedProduct ρ.functor π.functor V.functor V'.functor) :
    ∃ (U : BrTensCat.Product A.bop (BrTensCat.vect k) A.bop)
      (U' : BrTensCat.Product (BrTensCat.vect k) A.bop A.bop) (I : CentralAlg A.bop W)
      (J : CentralAlg W A.bop),
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (CentralAlg.Product (coevaluation ρ) (CentralAlg.regular A.bop) U' V' I) ∧
          Nonempty (CentralAlg.Product (CentralAlg.regular A.bop) (evaluation π) V U J) ∧
            Nonempty (CentralAlg.Composite I J (CentralAlg.regular A.bop)) := by
  let B : TensCat.Product A.toTensCat A.toTensCat P.toTensCat :=
    @TensCat.Product.mk k _ A.toTensCat A.toTensCat P.toTensCat π.functor π.monoidal
      π.isDeligneKellyProduct
  obtain ⟨U, hU⟩ := exists_brRightUnitProduct A.bop
  obtain ⟨U', hU'⟩ := exists_brLeftUnitProduct A.bop
  obtain ⟨I, -, ⟨pI⟩⟩ :=
    exists_centralProduct U' V' (coevaluation ρ) (CentralAlg.regular A.bop) B
  obtain ⟨J, -, ⟨pJ⟩⟩ := exists_centralProduct V U (CentralAlg.regular A.bop) (evaluation π) B
  exact ⟨U, U', I, J, hU, hU', ⟨pI⟩, ⟨pJ⟩,
    (BrDual.nonempty_zigzagFrame' π ρ V V' U U' hV hU hU' pI pJ).elim
      nonempty_composite_of_frame⟩

end BraidedDualizability
