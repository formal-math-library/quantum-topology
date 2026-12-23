/-
Invertible objects of the Morita 4-category of braided tensor categories and of its
sub-4-categories.
-/
import Canon.BraidedDualizability.BrTensDuality

/-!
# Invertible braided tensor categories

An object of the symmetric monoidal Morita 4-category of braided tensor categories of Brochier,
Jordan, Safronov and Snyder is invertible when its product with a second object is equivalent to
the unit object. Both conditions are read off the cells.

* `BraidedDualizability.IsEquivalentObject S X Y`: the objects `X` and `Y` of the sub-4-category
  `S` are equivalent in `S`.
* `BraidedDualizability.IsInvertibleObject S X`: the object `X` of `S` has an inverse in `S` for
  the monoidal product.
-/

namespace BraidedDualizability

open PrTensor

universe u

variable {k : Type u} [Field k]

/-- Two objects `X` and `Y` of the sub-4-category `S` are equivalent in `S` when there are
1-morphisms `C` from `X` to `Y` and `D` from `Y` to `X` of `S`, with composites `E` and `F` in
`S`, such that `E` and `F` are equivalent in `S` to the identity 1-morphisms of `X` and of `Y`:
the regular central algebras. For `S = ⊤` this is Morita equivalence of braided tensor
categories. -/
def IsEquivalentObject (S : SubBrTens k) (X Y : S.Obj) : Prop :=
  ∃ (C : S.One X Y) (D : S.One Y X) (E : S.One X X) (F : S.One Y Y),
    Nonempty (CentralAlg.Composite C.1 D.1 E.1) ∧
      IsEquivalentOne S E ⟨CentralAlg.regular X.1, S.one_regular X.2⟩ ∧
        Nonempty (CentralAlg.Composite D.1 C.1 F.1) ∧
          IsEquivalentOne S F ⟨CentralAlg.regular Y.1, S.one_regular Y.2⟩

/-- An object `X` of the sub-4-category `S` of the symmetric monoidal Morita 4-category of
braided tensor categories is invertible in `S` when it has an inverse for the monoidal product:
an object `Y` of `S` such that a Deligne–Kelly product `P` of `X` and `Y` is equivalent in `S`
to the unit object, the category of vector spaces. So there are 1-morphisms from `P` to the unit
object and back whose two composites are equivalent to the identity 1-morphisms, through
2-morphisms that are invertible up to equivalence of centered bimodule categories, and all these
cells are cells of `S`. For `S = ⊤` these are the invertible objects of `BrTens`. No space
presented as a higher category enters: every condition is on the cells.

Convention: invertibility is that in the homotopy category, so the equivalences carry no coherence and are unspecified; the inverse is asked as a second factor only, the product being symmetric.

See more: freed-cobordism-hypothesis p.29
See more: schwede-symmetric-spectra p.295
See more: schwede-symmetric-spectra p.250
See more: bjss-invertible-braided-tensor-categories p.25 -/
def IsInvertibleObject (S : SubBrTens k) (X : S.Obj) : Prop :=
  ∃ (Y P : S.Obj), Nonempty (BrTensCat.Product X.1 Y.1 P.1) ∧
    IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩

end BraidedDualizability
