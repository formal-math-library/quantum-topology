/-
The braiding reverse of an object of a sub-4-category as its dual, from the two zigzags.
-/
import Canon.BraidedDualizability.Base.Proofs.AlgebraProduct
import Canon.BraidedDualizability.Base.Proofs.TripleProduct
import Canon.BraidedDualizability.Base.Proofs.UnitProduct
import Canon.BraidedDualizability.BrTensDuality.Proofs.Cells

/-!
# Assembly of the duality with the braiding reverse

* `BraidedDualizability.IsBopZigzag`: in every presentation of the two zigzags of an
  evaluation and a coevaluation the composite is the regular central algebra.
* `BraidedDualizability.nonempty_brTensDuality_bop`: then, in a sub-4-category that contains
  the evaluation and the coevaluation, the braiding reverse of an object is a dual of it.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k]

/-- The zigzag condition on an evaluation and a coevaluation for `Aᵇᵒᵖ` as a dual of `A`: in
every presentation of the two zigzags the composite of the two factors is the regular central
algebra. -/
def IsBopZigzag {A P Q : BrTensCat k} (π : BrTensCat.Product A A.bop P)
    (ρ : BrTensCat.Product A.bop A Q) (ev : CentralAlg P (BrTensCat.vect k))
    (coev : CentralAlg (BrTensCat.vect k) Q) : Prop :=
  (∀ (W : BrTensCat k) (T : BrTensCat.Product A Q W)
      (T' : BrTensCat.Product P A W) (U : BrTensCat.Product A (BrTensCat.vect k) A)
      (U' : BrTensCat.Product (BrTensCat.vect k) A A) (I : CentralAlg A W)
      (J : CentralAlg W A),
      IsAssociatedProduct π.functor ρ.functor T.functor T'.functor →
      IsRightUnitProduct U.functor → IsLeftUnitProduct U'.functor →
      CentralAlg.Product (CentralAlg.regular A) coev U T I →
      CentralAlg.Product ev (CentralAlg.regular A) T' U' J →
      Nonempty (CentralAlg.Composite I J (CentralAlg.regular A))) ∧
    ∀ (W : BrTensCat k) (T : BrTensCat.Product A.bop P W)
      (T' : BrTensCat.Product Q A.bop W)
      (U : BrTensCat.Product A.bop (BrTensCat.vect k) A.bop)
      (U' : BrTensCat.Product (BrTensCat.vect k) A.bop A.bop) (I : CentralAlg A.bop W)
      (J : CentralAlg W A.bop),
      IsAssociatedProduct ρ.functor π.functor T.functor T'.functor →
      IsRightUnitProduct U.functor → IsLeftUnitProduct U'.functor →
      CentralAlg.Product coev (CentralAlg.regular A.bop) U' T' I →
      CentralAlg.Product (CentralAlg.regular A.bop) ev T U J →
      Nonempty (CentralAlg.Composite I J (CentralAlg.regular A.bop))

/-- The braiding reverse is a dual in a sub-4-category `S` that contains an evaluation and a
coevaluation with the zigzag condition: products of categories and of central algebras exist,
and all the other cells lie in `S` by its closure. -/
theorem nonempty_brTensDuality_bop (S : SubBrTens k) {A : BrTensCat k} (hA : S.obj A)
    (hD : S.obj A.bop) {P Q : BrTensCat k} (π : BrTensCat.Product A A.bop P)
    (ρ : BrTensCat.Product A.bop A Q) {ev : CentralAlg P (BrTensCat.vect k)}
    {coev : CentralAlg (BrTensCat.vect k) Q} (hev : S.one ev) (hcoev : S.one coev)
    (hz : IsBopZigzag π ρ ev coev) :
    Nonempty (BrTensDuality S ⟨A, hA⟩ ⟨A.bop, hD⟩) := by
  have hP : S.obj P := S.obj_product π hA hD
  have hQ : S.obj Q := S.obj_product ρ hD hA
  refine ⟨⟨⟨P, hP⟩, π, ⟨Q, hQ⟩, ρ, ⟨ev, hev⟩, ⟨coev, hcoev⟩, ?_, ?_⟩⟩
  · obtain ⟨W, ⟨T⟩⟩ := exists_brProduct A Q
    obtain ⟨T', hT⟩ := exists_brIsAssociatedProduct π ρ T
    obtain ⟨U, hU⟩ := exists_brRightUnitProduct A
    obtain ⟨U', hU'⟩ := exists_brLeftUnitProduct A
    obtain ⟨I, ⟨pI⟩⟩ := exists_algProduct U T (CentralAlg.regular A) coev
    obtain ⟨J, ⟨pJ⟩⟩ := exists_algProduct T' U' ev (CentralAlg.regular A)
    exact ⟨⟨W, S.obj_product T hA hQ⟩, T, T', U, U',
      ⟨I, S.one_product pI (S.one_regular hA) hcoev⟩,
      ⟨J, S.one_product pJ hev (S.one_regular hA)⟩,
      ⟨_, S.one_regular hA⟩, hT, hU, hU', ⟨pI⟩, ⟨pJ⟩,
      hz.1 W T T' U U' I J hT hU hU' pI pJ, IsEquivalentOne.refl _⟩
  · obtain ⟨W, ⟨T⟩⟩ := exists_brProduct A.bop P
    obtain ⟨T', hT⟩ := exists_brIsAssociatedProduct ρ π T
    obtain ⟨U, hU⟩ := exists_brRightUnitProduct A.bop
    obtain ⟨U', hU'⟩ := exists_brLeftUnitProduct A.bop
    obtain ⟨I, ⟨pI⟩⟩ := exists_algProduct U' T' coev (CentralAlg.regular A.bop)
    obtain ⟨J, ⟨pJ⟩⟩ := exists_algProduct T U (CentralAlg.regular A.bop) ev
    exact ⟨⟨W, S.obj_product T hD hP⟩, T, T', U, U',
      ⟨I, S.one_product pI hcoev (S.one_regular hD)⟩,
      ⟨J, S.one_product pJ (S.one_regular hD) hev⟩,
      ⟨_, S.one_regular hD⟩, hT, hU, hU', ⟨pI⟩, ⟨pJ⟩,
      hz.2 W T T' U U' I J hT hU hU' pI pJ, IsEquivalentOne.refl _⟩

end BraidedDualizability
