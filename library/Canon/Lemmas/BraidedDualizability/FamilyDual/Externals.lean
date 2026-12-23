/-
The two factors of each zigzag of families as external products.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Composite
import Canon.Lemmas.BraidedDualizability.FamilyDual.Products
import Canon.Lemmas.PrTensor.ExternalProductRegular
import Canon.Lemmas.PrTensor.VectProduct

/-!
# The factors of the zigzags as products of bimodule categories

With `ev` and `coev` the families indexed by `I`, acting through the diagonal, the bimodule
categories `zigzagFirst` and `zigzagSecond` present the products of each of them with the
identity, in both orders. The comparison isomorphisms are, in every degree, those of the
vector spaces as a product of themselves with themselves.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor

universe u

variable (k : Type u) [Field k] (I : Type u)

attribute [local instance] famPreadditive famLinear

/-- The diagonal of the index type. -/
abbrev diagMap (i : I) : I × I :=
  (i, i)

/-- The evaluation of the families indexed by `I`. -/
noncomputable abbrev famEv : BimodCatB (famTens k (I × I)) (BrTensCat.vect k).toTensCat :=
  famBimodRight (diagMap I)

/-- The coevaluation of the families indexed by `I`. -/
noncomputable abbrev famCoev : BimodCatB (BrTensCat.vect k).toTensCat (famTens k (I × I)) :=
  famBimodLeft (diagMap I)

/-- The triples, bracketed to the left. -/
abbrev tripleLeft : I × (I × I) ≃ (I × I) × I :=
  (Equiv.prodAssoc I I I).symm

/-- The triples in reverse order, bracketed to the right. -/
abbrev reverseRight : I × (I × I) ≃ I × (I × I) where
  toFun w := (w.2.2, (w.2.1, w.1))
  invFun w := (w.2.2, (w.2.1, w.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The triples in reverse order, bracketed to the left. -/
abbrev reverseLeft : I × (I × I) ≃ (I × I) × I :=
  (reverseRight I).trans (tripleLeft I)

/-- A product presenting `id ⊠ coev`. -/
noncomputable def externalFirst :
    BimodCatB.ExternalProduct (BimodCatB.regular (famTens k I)) (famCoev k I) (famUnitRight k I)
      (famProduct (Equiv.refl _)) (zigzagFirst k I) where
  functor := Functor.curry.obj (famTensor (fun s => (Equiv.refl (I × I) s).1)
      fun s => (Equiv.refl (I × I) s).2)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.refl (I × I))
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ s.1) a₂ (m s.1) (n s.2)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s.1) (n s.2) (b₁ s.1) (b₂ (s.2, s.2))
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ s.1) f₂ (g s.1) (h s.2)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s.1) (h s.2) (f₁ s.1) (f₂ (s.2, s.2))
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ s.1) (a₁' s.1) a₂ a₂' (m s.1) (n s.2)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s.1) (n s.2)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s.1) (n s.2) (b₁ s.1) (b₁' s.1) (b₂ (s.2, s.2)) (b₂' (s.2, s.2))
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s.1) (n s.2)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ s.1) a₂ (m s.1) (n s.2) (b₁ s.1) (b₂ (s.2, s.2))

/-- A product presenting `ev ⊠ id`. -/
noncomputable def externalSecond :
    BimodCatB.ExternalProduct (famEv k I) (BimodCatB.regular (famTens k I))
        (famProduct (tripleLeft I))
      (famUnitLeft k I) (zigzagSecond k I) where
  functor := Functor.curry.obj (famTensor (fun s => (Equiv.refl (I × I) s).1)
      fun s => (Equiv.refl (I × I) s).2)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.refl (I × I))
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ (s.1, s.1)) (a₂ s.2) (m s.1) (n s.2)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s.1) (n s.2) b₁ (b₂ s.2)
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ (s.1, s.1)) (f₂ s.2) (g s.1) (h s.2)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s.1) (h s.2) f₁ (f₂ s.2)
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ (s.1, s.1)) (a₁' (s.1, s.1)) (a₂ s.2) (a₂' s.2) (m s.1) (n s.2)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s.1) (n s.2)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s.1) (n s.2) b₁ b₁' (b₂ s.2) (b₂' s.2)
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s.1) (n s.2)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ (s.1, s.1)) (a₂ s.2) (m s.1) (n s.2) b₁ (b₂ s.2)

/-- A product presenting `coev ⊠ id`, in the reverse order of the indices. -/
noncomputable def externalFirstReverse :
    BimodCatB.ExternalProduct (famCoev k I) (BimodCatB.regular (famTens k I)) (famUnitLeft k I)
      (famProduct (reverseLeft I)) (zigzagFirst k I) where
  functor := Functor.curry.obj (famTensor (fun s => (Equiv.prodComm I I s).1)
      fun s => (Equiv.prodComm I I s).2)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.prodComm I I)
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      a₁ (a₂ s.1) (m s.2) (n s.1)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s.2) (n s.1) (b₁ (s.2, s.2)) (b₂ s.1)
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      f₁ (f₂ s.1) (g s.2) (h s.1)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s.2) (h s.1) (f₁ (s.2, s.2)) (f₂ s.1)
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      a₁ a₁' (a₂ s.1) (a₂' s.1) (m s.2) (n s.1)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s.2) (n s.1)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s.2) (n s.1) (b₁ (s.2, s.2)) (b₁' (s.2, s.2)) (b₂ s.1) (b₂' s.1)
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s.2) (n s.1)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      a₁ (a₂ s.1) (m s.2) (n s.1) (b₁ (s.2, s.2)) (b₂ s.1)

/-- A product presenting `id ⊠ ev`, in the reverse order of the indices. -/
noncomputable def externalSecondReverse :
    BimodCatB.ExternalProduct (BimodCatB.regular (famTens k I)) (famEv k I)
        (famProduct (reverseRight I))
      (famUnitRight k I) (zigzagSecond k I) where
  functor := Functor.curry.obj (famTensor (fun s => (Equiv.prodComm I I s).1)
      fun s => (Equiv.prodComm I I s).2)
  isDeligneKellyProduct := isDeligneKellyProduct_famTensor (Equiv.prodComm I I)
  leftIso a₁ a₂ m n := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso
      (a₁ s.2) (a₂ (s.1, s.1)) (m s.2) (n s.1)
  rightIso m n b₁ b₂ := isoMk fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso
      (m s.2) (n s.1) (b₁ s.2) b₂
  leftIso_naturality f₁ f₂ g h := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_naturality
      (f₁ s.2) (f₂ (s.1, s.1)) (g s.2) (h s.1)
  rightIso_naturality g h f₁ f₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_naturality
      (g s.2) (h s.1) (f₁ s.2) f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_associativity
      (a₁ s.2) (a₁' s.2) (a₂ (s.1, s.1)) (a₂' (s.1, s.1)) (m s.2) (n s.1)
  leftIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).leftIso_unitality
      (m s.2) (n s.1)
  rightIso_associativity m n b₁ b₁' b₂ b₂' := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_associativity
      (m s.2) (n s.1) (b₁ s.2) (b₁' s.2) b₂ b₂'
  rightIso_unitality m n := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).rightIso_unitality
      (m s.2) (n s.1)
  middle a₁ a₂ m n b₁ b₂ := funext fun s =>
    (BimodCatB.ExternalProduct.regular (PrTensorLemmas.vectProduct k)).middle
      (a₁ s.2) (a₂ (s.1, s.1)) (m s.2) (n s.1) (b₁ s.2) b₂

end BraidedDualizability.FamilyDual
