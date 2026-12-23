/-
Transformations of the identity centered bimodules of families of vector spaces, and products
of these bimodules.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Braided
import Canon.Lemmas.BraidedDualizability.VectIdentityProduct

/-!
# Scalars in every degree

Material for examples of products of 4-morphisms in the Morita 4-category of braided tensor
categories that are not scalars.

* `BraidedDualizability.famIdentity k S`: the identity centered bimodule of the families of
  vector spaces indexed by `S`.
* `BraidedDualizability.famIdentityProduct k S T`: that of `S × T` as the product of those of
  `S` and of `T`.
* `BraidedDualizability.famScalarDiagram f`: for `f` from a monoid to the functions on `S`,
  the transformations of the identity functor that are `f z s` in degree `s`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor FamilyDual

universe u

attribute [local instance] famPreadditive famLinear

variable (k : Type u) [Field k] (S T : Type u)

/-- The identity centered bimodule of the families indexed by `S`. -/
noncomputable abbrev famIdentity :=
  CenteredBimod.regular (PrTensorLemmas.regularCentralAlg (famBr k S))

/-- The identity centered bimodule of the families indexed by `S × T` as the product of those
of the families indexed by `S` and by `T`. -/
noncomputable abbrev famIdentityProduct :=
  regularIdentityProduct (famBrProduct (k := k) (Equiv.refl (S × T)))

variable {k S}

/-- A scalar for every degree, as a bimodule transformation of the identity functor. -/
noncomputable def famScalar (a : S → k) : (𝟙 (famIdentity k S) : _ ⟶ famIdentity k S) ⟶ 𝟙 _ :=
  ⟨{ app := fun (m : Fam k S) s => a s • 𝟙 (m s)
     naturality := fun m n g => funext fun s => PrTensorLemmas.comp_smul_id_eq (a s) (g s) }, by
    constructor
    · intro c m
      refine funext fun s => ?_
      change 𝟙 (c s ⊗ m s) ≫ (c s ◁ (a s • 𝟙 (m s))) = (a s • 𝟙 (c s ⊗ m s)) ≫ 𝟙 _
      rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Category.id_comp, Category.comp_id]
    · intro m d
      refine funext fun s => ?_
      change 𝟙 (m s ⊗ d s) ≫ ((a s • 𝟙 (m s)) ▷ d s) = (a s • 𝟙 (m s ⊗ d s)) ≫ 𝟙 _
      rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id]⟩

/-- Scalars in every degree as a diagram on a category with one object. -/
noncomputable def famScalarDiagram {G : Type*} [Monoid G] (f : G →* (S → k)) :
    SingleObj G ⥤ (famIdentity k S ⟶ famIdentity k S) where
  obj _ := 𝟙 _
  map z := famScalar (f z)
  map_id _ := by
    refine Subtype.ext (NatTrans.ext (funext fun (m : Fam k S) => funext fun s => ?_))
    change f 1 s • 𝟙 (m s) = 𝟙 (m s)
    rw [map_one, Pi.one_apply, one_smul]
  map_comp z z' := by
    refine Subtype.ext (NatTrans.ext (funext fun (m : Fam k S) => funext fun s => ?_))
    change f (z' * z) s • 𝟙 (m s) = (f z s • 𝟙 (m s)) ≫ (f z' s • 𝟙 (m s))
    rw [map_mul, Pi.mul_apply, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
      mul_comm]

end BraidedDualizability
