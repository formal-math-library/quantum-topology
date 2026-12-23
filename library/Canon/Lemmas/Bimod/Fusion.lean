/-
The bimodules over a special Frobenius algebra of a fusion category form a fusion category.
-/
import Canon.Lemmas.Bimod.Biproducts
import Canon.Lemmas.Bimod.Free
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.Idempotents
import Canon.Lemmas.Bimod.MonoidalLinear
import Canon.Lemmas.Bimod.Regular
import Canon.Lemmas.Bimod.Rigid
import Canon.Lemmas.Bimod.UnitEnd
import Canon.Lemmas.SemisimpleAbelian.Indecomposable

/-!
# The fusion category of bimodules over a special Frobenius algebra

Let `A` be a special Frobenius algebra of a fusion category `C` over a field `k`. If the
endomorphisms of the unit bimodule `A` are the scalars, the monoidal category `BimodCatB A` of
`A`-`A`-bimodules is a fusion category:

* it has finite biproducts and split idempotents, computed on the underlying objects
  (`TensorCat.Bimod.hasFiniteBiproducts`, `TensorCat.Bimod.isIdempotentComplete`);
* its spaces of morphisms are finite dimensional (`TensorCat.Bimod.finite_hom`);
* `A` is separable (`TensorCat.IsSpecialFrobenius.isSeparableAlgebra`), so every morphism of
  bimodules is von Neumann regular, by averaging (`TensorCat.Bimod.exists_comp_comp_eq`);
* the free bimodules on the simple objects of `C` map non-trivially to every non-zero bimodule
  (`TensorCat.Bimod.exists_generators`);
* it is rigid (`TensorCat.BimodCatB.nonempty_rigidCategory`) and its tensor product is bilinear.

These are the hypotheses of `SemisimpleAbelian.isFusion_of_regular`.

## Main result

* `TensorCat.BimodCatB.isFusion`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
variable [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The bimodules over a special Frobenius algebra of a fusion category form a fusion category
as soon as the endomorphisms of the unit bimodule are the scalars. -/
theorem BimodCatB.isFusion (A : Mon C) (hfrob : IsSpecialFrobenius A.X)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ (BimodCatB A))))) :
    IsFusion k (BimodCatB A) := by
  have hsep : IsSeparableAlgebra A.X := hfrob.isSeparableAlgebra
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hic : IsIdempotentComplete C := by
    let := IsLocallyFinite.toAbelian k C
    infer_instance
  have : HasFiniteBiproducts (BimodCatB A) := Bimod.hasFiniteBiproducts (A := A) (B := A)
  have : IsIdempotentComplete (BimodCatB A) := Bimod.isIdempotentComplete (A := A) (B := A)
  have hfin : ∀ M N : BimodCatB A, Module.Finite k (M ⟶ N) := fun M N =>
    haveI : Module.Finite k (M.X ⟶ N.X) := IsLocallyFinite.finite_hom _ _
    Bimod.finite_hom k (A := A) (B := A) M N
  obtain ⟨n, G, hG⟩ := Bimod.exists_generators k A A
  let := BimodCatB.monoidalPreadditiveB A
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => Bimod.exists_comp_comp_eq hsep hsep
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    hfin G hG (BimodCatB.nonempty_rigidCategory k A hfrob)
    (BimodCatB.monoidalPreadditiveB A) (BimodCatB.monoidalLinear k A) hunit

end TensorCat
