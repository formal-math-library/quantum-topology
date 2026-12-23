/-
Every object of the Karoubi envelope of the additive envelope is a retract of a finite direct sum
of objects of the original category.
-/
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Retracts of direct sums in the Karoubi envelope of the additive envelope

Both main statements are about Mathlib's `Mat_ C` and `Karoubi (Mat_ C)` with their preadditive
structures and finite biproducts.

* `CategoryTheory.Mat_.exists_iso_biproduct_of_additive`: an additive functor `F` from `Mat_ C`
  to a category with finite biproducts sends every object to a direct sum, indexed by some
  `Fin r`, of members of any family `T` that contains an isomorphic copy of the image under `F`
  of each one-member family.  This is `Mat_.isoBiproductEmbedding` pushed along `F` (an additive
  functor preserves biproducts) and reindexed.
* `CategoryTheory.Mat_.exists_retract_biproduct`: the case of the identity functor.
* `CategoryTheory.Idempotents.Karoubi.exists_retract_biproduct`: the case of `toKaroubi (Mat_ C)`,
  composed with the retraction `Karoubi.decompId` of an object of the Karoubi envelope onto the
  object that carries its idempotent.

The images of the objects of `C` are allowed to be replaced by isomorphic objects: that is the use
of the family `T` with its isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An additive functor `F` from the additive envelope to a category with finite biproducts sends
every object to a direct sum, indexed by some `Fin r`, of objects `T (l j)`, for any family `T`
that contains an isomorphic copy of the image under `F` of each one-member family. -/
theorem Mat_.exists_iso_biproduct_of_additive {D : Type*} [Category D] [Preadditive D]
    [HasFiniteBiproducts D] (F : Mat_ C ⥤ D) [F.Additive] {S : Type*} (T : S → D)
    (hT : ∀ X : C, ∃ s, Nonempty (F.obj ((Mat_.embedding C).obj X) ≅ T s)) (M : Mat_ C) :
    ∃ (r : ℕ) (l : Fin r → S), Nonempty (F.obj M ≅ ⨁ fun j => T (l j)) := by
  classical
  let e : Fin (Fintype.card M.ι) ≃ M.ι := (Fintype.equivFin M.ι).symm
  refine ⟨Fintype.card M.ι, fun j => (hT (M.X (e j))).choose, ⟨?_⟩⟩
  exact F.mapIso (Mat_.isoBiproductEmbedding M) ≪≫ F.mapBiproduct _ ≪≫
    (biproduct.whiskerEquiv e fun j => (hT (M.X (e j))).choose_spec.some).symm

/-- Every object of the additive envelope is a retract (indeed an isomorphic copy) of a direct
sum, indexed by some `Fin r`, of objects `T (l j)`, for any family `T` of objects of the envelope
that contains an isomorphic copy of each one-member family. -/
theorem Mat_.exists_retract_biproduct {S : Type*} (T : S → Mat_ C)
    (hT : ∀ X : C, ∃ s, Nonempty ((Mat_.embedding C).obj X ≅ T s)) (M : Mat_ C) :
    ∃ (r : ℕ) (l : Fin r → S) (i : M ⟶ ⨁ fun j => T (l j)) (π : (⨁ fun j => T (l j)) ⟶ M),
      i ≫ π = 𝟙 M := by
  obtain ⟨r, l, ⟨φ⟩⟩ := Mat_.exists_iso_biproduct_of_additive (𝟭 (Mat_ C)) T hT M
  exact ⟨r, l, φ.hom, φ.inv, φ.hom_inv_id⟩

/-- Every object of the Karoubi envelope of the additive envelope is a retract of a direct sum,
indexed by some `Fin r`, of objects `T (l j)`, for any family `T` of objects that contains an
isomorphic copy of the image of each object of the category. -/
theorem Idempotents.Karoubi.exists_retract_biproduct {S : Type*} (T : S → Karoubi (Mat_ C))
    (hT : ∀ X : C, ∃ s, Nonempty ((Mat_.embedding C ⋙ toKaroubi (Mat_ C)).obj X ≅ T s))
    (Y : Karoubi (Mat_ C)) :
    ∃ (r : ℕ) (l : Fin r → S) (i : Y ⟶ ⨁ fun j => T (l j)) (π : (⨁ fun j => T (l j)) ⟶ Y),
      i ≫ π = 𝟙 Y := by
  obtain ⟨r, l, ⟨φ⟩⟩ := Mat_.exists_iso_biproduct_of_additive (toKaroubi (Mat_ C)) T hT Y.X
  refine ⟨r, l, Karoubi.decompId_i Y ≫ φ.hom, φ.inv ≫ Karoubi.decompId_p Y, ?_⟩
  rw [Category.assoc, φ.hom_inv_id_assoc, ← Karoubi.decompId]

end CategoryTheory
