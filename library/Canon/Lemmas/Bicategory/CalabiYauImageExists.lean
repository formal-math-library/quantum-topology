/-
Existence of the image of a Calabi–Yau object under a symmetric monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.MapDualPair

/-!
# Existence of images of Calabi–Yau objects

The image of the duality data of a Calabi–Yau object under a symmetric monoidal homomorphism,
with the comparison of Serre automorphisms that it gives, is an image of the object.

## Main results

* `SymmetricMonoidalHomomorphism.exists_isCalabiYauImage`: under every symmetric monoidal
  homomorphism, every Calabi–Yau object has an image.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- Under every symmetric monoidal homomorphism, every Calabi–Yau object has an image. -/
theorem SymmetricMonoidalHomomorphism.exists_isCalabiYauImage {M : SymMonBicat.{w₁, v₁, u₁}}
    {M' : SymMonBicat.{w₂, v₂, u₂}} (Z : SymmetricMonoidalHomomorphism M M')
    (X : M.CalabiYauObject) : ∃ X', Z.IsCalabiYauImage X X' :=
  ⟨_, Z.mapEv X.dual.pair.ev, Z.mapCoev X.dual.pair.coev,
    (Z.mapDualPair X.dual.pair).cuspLeft, (Z.mapDualPair X.dual.pair).cuspRight, _,
    Z.mapEvAdjunction X.dual.adj, Z.isFullyDualizableObject_obj X.fullyDualizable,
    Z.mapEvSquare X.dual.pair.ev,
    α_ _ _ _ ≪≫ whiskerLeftIso _
      (Z.χ.appEquivalence (X.dual.pair.left, X.dual.pair.right)).counit ≪≫ ρ_ _,
    Z.mateEquiv_mapEvSquare X.dual.adj, rfl⟩

end CategoryTheory.Bicategory
