/-
Labels of tensor categories and bimodule categories in a monoidal category.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Reverse
import Canon.PrTensor.ExternalProduct
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Labels in a monoidal category

What the duality argument uses of a presented space: a monoidal category whose objects and
morphisms are labelled by tensor categories and by bimodule categories up to equivalence, with
composites of bimodule categories as composites, products as tensor products naturally in
external products, and vector spaces as the unit object.

* `BraidedDualizability.TensBridge.LabelData`: such labels.
* `BraidedDualizability.TensBridge.LabelData.hom_reverse_congr`: labels of bimodule categories
  determine the labels of the reversed ones.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge

variable (k : Type u) [Field k] (H : Type w) [Category.{v} H] [MonoidalCategory H]

/-- Labels of the objects and morphisms of `H` by tensor categories and bimodule categories. -/
structure LabelData where
  /-- The object labelled by a tensor category. -/
  obj : TensCat k → H
  /-- The morphism labelled by a bimodule category. -/
  hom {C D : TensCat k} : BimodCatB C D → (obj C ⟶ obj D)
  /-- The identification of a product with the tensor product. -/
  prodIso {C D E : TensCat k} : TensCat.Product C D E → (obj C ⊗ obj D ≅ obj E)
  /-- The identification of vector spaces with the unit object. -/
  unitIso : 𝟙_ H ≅ obj (BrTensCat.vect k).toTensCat
  obj_essSurj (x : H) : ∃ C, Nonempty (obj C ≅ x)
  hom_surjective {C D : TensCat k} (f : obj C ⟶ obj D) : ∃ M : BimodCatB C D, hom M = f
  hom_eq_iff {C D : TensCat k} (M N : BimodCatB C D) :
    hom M = hom N ↔ Nonempty (Bicategory.Equivalence M N)
  hom_regular (C : TensCat k) : hom (BimodCatB.regular C) = 𝟙 (obj C)
  hom_composite {C D E : TensCat k} {M : BimodCatB C D} {N : BimodCatB D E} {Q : BimodCatB C E}
    (c : BimodCatB.Composite M N Q) : hom Q = hom M ≫ hom N
  prodIso_natural {A₁ A₂ A B₁ B₂ B : TensCat k} {M : BimodCatB A₁ B₁} {N : BimodCatB A₂ B₂}
    {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B} {Q : BimodCatB A B}
    (e : BimodCatB.ExternalProduct M N TA TB Q) :
    (hom M ⊗ₘ hom N) ≫ (prodIso TB).hom = (prodIso TA).hom ≫ hom Q

variable {k H}

/-- Equal labels have equal labels after reversal. -/
theorem LabelData.hom_reverse_congr (L : LabelData k H) {C D : TensCat k} {M N : BimodCatB C D}
    (h : L.hom M = L.hom N) : L.hom (reverse M) = L.hom (reverse N) :=
  (L.hom_eq_iff _ _).2 (nonempty_equivalence_reverse ((L.hom_eq_iff M N).1 h))

end BraidedDualizability.TensBridge
