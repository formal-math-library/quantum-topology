/-
The 2-cell along which a symmetric monoidal homomorphism carries trivialisations of Serre
automorphisms.
-/
import Canon.Lemmas.Bicategory.CalabiYauImageUnique

/-!
# The comparison of Serre automorphisms is determined

A symmetric monoidal homomorphism `Z` carries a Calabi–Yau object `(X, λ)` to `Z X` with the
trivialisation `Z λ`, read along an invertible 2-cell between `Z S_X` and `S_{Z X}`.  Only one
2-cell can be used here.

## Main results

* `SymmetricMonoidalHomomorphism.eq_mapSerreAutomorphism_iff`: an invertible 2-cell
  `Z S_X ≅ S_{Z X}` gives an image of `(X, λ)` exactly when it is the comparison.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

open scoped Pseudofunctor.StrongTrans

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- Let `(X, λ)` be a Calabi–Yau object and `c : Z S_X ≅ S_{Z X}` an invertible 2-cell, for the
Serre automorphism formed with the images of the duality data of `X`.  Then `Z X` with these data
and the trivialisation `c⁻¹ ≫ Z λ` is an image of `(X, λ)` exactly when `c` is
`TensorComparison.mapSerreAutomorphism Z`. -/
theorem eq_mapSerreAutomorphism_iff (Z : SymmetricMonoidalHomomorphism M M')
    (X : M.CalabiYauObject)
    (c : Z.map X.dual.serre ≅
      (⟨Z.mapDualPair X.dual.pair, _, Z.mapEvAdjunction X.dual.adj⟩ : M'.AdjointDualPair).serre) :
    c = TensorComparison.mapSerreAutomorphism Z X.dual ↔
      Z.IsCalabiYauImage X ⟨⟨Z.mapDualPair X.dual.pair, _, Z.mapEvAdjunction X.dual.adj⟩,
        Z.isFullyDualizableObject_obj X.fullyDualizable,
        c.symm ≪≫ Z.map₂Iso X.triv ≪≫ Z.mapId _⟩ := by
  let D' : M'.AdjointDualPair := ⟨Z.mapDualPair X.dual.pair, _, Z.mapEvAdjunction X.dual.adj⟩
  let read (c' : Z.map X.dual.serre ≅ D'.serre) : M'.CalabiYauObject :=
    ⟨D', Z.isFullyDualizableObject_obj X.fullyDualizable,
      c'.symm ≪≫ Z.map₂Iso X.triv ≪≫ Z.mapId _⟩
  have key : Z.IsCalabiYauImage X (read (TensorComparison.mapSerreAutomorphism Z X.dual)) :=
    ⟨_, _, D'.pair.cuspLeft, D'.pair.cuspRight, _, D'.adj, _, Z.mapEvSquare X.dual.pair.ev, _,
      Z.mateEquiv_mapEvSquare X.dual.adj, rfl⟩
  refine ⟨fun h => h ▸ key, fun h => ?_⟩
  injection h.eq_of_dual_eq key rfl with _ e
  exact Iso.ext_inv ((cancel_mono (Z.map₂Iso X.triv ≪≫ Z.mapId X.dual.pair.left).hom).1
    (congrArg Iso.hom e))

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism
