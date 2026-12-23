/-
The value of a symmetric monoidal homomorphism at a Calabi–Yau object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.MapDualPair

/-!
# The value of a symmetric monoidal homomorphism at a Calabi–Yau object

Let `Z : C ⟶ C′` be a symmetric monoidal homomorphism, with constraints
`χ : Z A ⊗′ Z B ⟶ Z (A ⊗ B)` and `ι : I′ ⟶ Z I`, which are adjoint equivalences.  For a
Calabi–Yau object `(X, λ)` of `C` the composites of the images of its duality data with these
equivalences and their inverses are duality data of `Z X`, and the constraints of `Z` compare
the image of the Serre automorphism of `X` with the one formed from them.  The image of `λ`,
read along this comparison, makes `Z X` a Calabi–Yau object of `C′`: the value `(Z X, λ_Z)`.

## Main definitions

* `SymmetricMonoidalHomomorphism.calabiYauValue Z X`: the Calabi–Yau object `(Z X, λ_Z)`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The *value* `(Z X, λ_Z)` of a symmetric monoidal homomorphism `Z` at a Calabi–Yau object
`(X, λ)`.  Its duality data are the images of those of `X`: the object `Z X`, its dual `Z X^∨`,
the evaluation, the coevaluation and the right adjoint of the evaluation

`χ ≫ Z ev ≫ ι⁻¹`, `ι ≫ Z coev ≫ χ⁻¹` and `(ι ≫ Z evR) ≫ χ⁻¹`,

and the images of the two cusp 2-cells under `Z`, read along its constraints (`MonoidalHomomorphism.mapDualPair`).  The trivialisation
`λ_Z : S_{Z X} ⇒ 1_{Z X}` is the composite of the inverse of the comparison `Z S_X ≅ S_{Z X}`
given by the constraints of `Z` (`TensorComparison.mapSerreAutomorphism`), the image
`Z λ : Z S_X ⇒ Z 1_X`, and the unit constraint `Z 1_X ≅ 1_{Z X}`.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.1
Convention: Calabi–Yau objects are fully dualizable objects with trivialised Serre automorphism (the oriented setting, not Lurie's noncompact ones); all duality data of the value are those of `X` composed with the constraints of `Z` and their adjoint inverses; nothing further is chosen. -/
noncomputable def calabiYauValue (Z : SymmetricMonoidalHomomorphism M M') (X : M.CalabiYauObject) :
    M'.CalabiYauObject where
  dual := ⟨Z.mapDualPair X.dual.pair, _, Z.mapEvAdjunction X.dual.adj⟩
  fullyDualizable := Z.isFullyDualizableObject_obj X.fullyDualizable
  triv := (TensorComparison.mapSerreAutomorphism Z X.dual).symm ≪≫ Z.map₂Iso X.triv ≪≫ Z.mapId _

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism
