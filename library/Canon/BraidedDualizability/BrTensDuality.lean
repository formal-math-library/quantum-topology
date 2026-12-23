/-
Duals of objects in a sub-4-category of the Morita 4-category of braided tensor categories.
-/
import Canon.BraidedDualizability.Product
import Canon.BraidedDualizability.SubEquivalence
import Canon.PrTensor.CenteredComposite
import Canon.PrTensor.SubBrTens

/-!
# Dual braided tensor categories

In the symmetric monoidal Morita 4-category of braided tensor categories of Brochier, Jordan
and Snyder, and in its sub-4-categories, a dual of an object is given by an evaluation and a
coevaluation 1-morphism with the two zigzag identities, up to equivalence of 1-morphisms.

* `BraidedDualizability.IsEquivalentOne S C D`: the 1-morphisms `C` and `D` of the
  sub-4-category `S` are equivalent in `S`.
* `BraidedDualizability.BrTensDuality S A D`: an evaluation and a coevaluation in `S` that
  exhibit the object `D` as a dual of the object `A`.

Products and composites are not constructed; they enter through their presentations.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k]

/-- Two 1-morphisms `C` and `D` of the sub-4-category `S` are equivalent in `S` when there
are 2-morphisms `M` from `C` to `D` and `N` from `D` to `C` of `S`, with vertical composites
`P` and `Q` in `S`, such that `P` and `Q` are equivalent in `S` to the identity 2-morphisms
of `C` and of `D`. -/
def IsEquivalentOne (S : SubBrTens k) {X Y : S.Obj} (C D : S.One X Y) : Prop :=
  ∃ (M : S.Two C D) (N : S.Two D C) (P : S.Two C C) (Q : S.Two D D),
    Nonempty (CenteredBimod.Composite M.1 N.1 P.1) ∧
      IsEquivalentTwo S P ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ ∧
        Nonempty (CenteredBimod.Composite N.1 M.1 Q.1) ∧
          IsEquivalentTwo S Q ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩

/-- A duality between objects `A` and `D` of a sub-4-category `S` of the symmetric monoidal
Morita 4-category of braided tensor categories, exhibiting `D` as a dual of `A` in `S`. It
consists of
* products `A ⊠ D` and `D ⊠ A`, objects of `S`;
* an evaluation, a 1-morphism of `S` from `A ⊠ D` to the unit object, the category of
  vector spaces, and a coevaluation, a 1-morphism of `S` from the unit object to `D ⊠ A`:
  central algebras;

such that the two zigzag identities hold up to equivalence of 1-morphisms in `S`:
* the composite of `id_A ⊠ coev : A ⊠ Vect → A ⊠ (D ⊠ A)` and
  `ev ⊠ id_A : (A ⊠ D) ⊠ A → Vect ⊠ A` is equivalent in `S` to the regular central algebra
  of `A`, its identity 1-morphism;
* the composite of `coev ⊠ id_D : Vect ⊠ D → (D ⊠ A) ⊠ D` and
  `id_D ⊠ ev : D ⊠ (A ⊠ D) → D ⊠ Vect` is equivalent in `S` to the regular central algebra
  of `D`.

Here a triple product is presented in both bracketings, identified by the associativity
constraint, `A ⊠ Vect` and `Vect ⊠ A` are identified with `A` by the unit constraints, and
every cell named is a cell of `S`.

Convention: the composite of two 1-morphisms takes the first factor first; the zigzag identities hold up to unspecified equivalences, with no coherence among them, as duals of the homotopy category.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.24
See more: dsps-dualizable-tensor-categories p.21 -/
structure BrTensDuality (S : SubBrTens k) (A D : S.Obj) where
  /-- The product `A ⊠ D`. -/
  prod : S.Obj
  /-- `prod` is presented as the Deligne–Kelly product of `A` and `D`. -/
  prodPresentation : BrTensCat.Product A.1 D.1 prod.1
  /-- The product `D ⊠ A`. -/
  prod' : S.Obj
  /-- `prod'` is presented as the Deligne–Kelly product of `D` and `A`. -/
  prodPresentation' : BrTensCat.Product D.1 A.1 prod'.1
  /-- The evaluation, a 1-morphism from `A ⊠ D` to the unit object. -/
  ev : S.One prod ⟨BrTensCat.vect k, S.obj_vect⟩
  /-- The coevaluation, a 1-morphism from the unit object to `D ⊠ A`. -/
  coev : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ prod'
  /-- The zigzag `(ev ⊠ id_A) ∘ (id_A ⊠ coev) ≃ id_A`. -/
  zigzag : ∃ (W : S.Obj) (T : BrTensCat.Product A.1 prod'.1 W.1)
      (T' : BrTensCat.Product prod.1 A.1 W.1)
      (U : BrTensCat.Product A.1 (BrTensCat.vect k) A.1)
      (U' : BrTensCat.Product (BrTensCat.vect k) A.1 A.1)
      (I : S.One A W) (J : S.One W A) (Z : S.One A A),
    IsAssociatedProduct prodPresentation.functor prodPresentation'.functor T.functor
        T'.functor ∧
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (CentralAlg.Product (CentralAlg.regular A.1) coev.1 U T I.1) ∧
          Nonempty (CentralAlg.Product ev.1 (CentralAlg.regular A.1) T' U' J.1) ∧
            Nonempty (CentralAlg.Composite I.1 J.1 Z.1) ∧
              IsEquivalentOne S Z ⟨CentralAlg.regular A.1, S.one_regular A.2⟩
  /-- The zigzag `(id_D ⊠ ev) ∘ (coev ⊠ id_D) ≃ id_D`. -/
  zigzag' : ∃ (W : S.Obj) (T : BrTensCat.Product D.1 prod.1 W.1)
      (T' : BrTensCat.Product prod'.1 D.1 W.1)
      (U : BrTensCat.Product D.1 (BrTensCat.vect k) D.1)
      (U' : BrTensCat.Product (BrTensCat.vect k) D.1 D.1)
      (I : S.One D W) (J : S.One W D) (Z : S.One D D),
    IsAssociatedProduct prodPresentation'.functor prodPresentation.functor T.functor
        T'.functor ∧
      IsRightUnitProduct U.functor ∧ IsLeftUnitProduct U'.functor ∧
        Nonempty (CentralAlg.Product coev.1 (CentralAlg.regular D.1) U' T' I.1) ∧
          Nonempty (CentralAlg.Product (CentralAlg.regular D.1) ev.1 T U J.1) ∧
            Nonempty (CentralAlg.Composite I.1 J.1 Z.1) ∧
              IsEquivalentOne S Z ⟨CentralAlg.regular D.1, S.one_regular D.2⟩

end BraidedDualizability
