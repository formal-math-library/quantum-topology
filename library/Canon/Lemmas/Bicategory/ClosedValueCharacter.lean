/-
The numbers that an extended field theory assigns to closed manifolds form a homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Linear.ClosedValue
import Canon.Lemmas.Bicategory.ScalarTwoCell

/-!
# The numbers of closed 2-cells

A symmetric monoidal homomorphism into finite semisimple linear categories gives each closed 2-cell
of the unit object one number. The number of a composite is the product of the numbers.

* `CategoryTheory.FinSemisimpleLinCat.exists_monoidHom_isClosedValue_iff`: these numbers as a
  homomorphism.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory

namespace CategoryTheory.FinSemisimpleLinCat

section

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {Z : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)} {e : B}

theorem isClosedValue_one : IsClosedValue Z (𝟙 (𝟙 e)) 1 := fun x => by
  rw [Z.map₂_id, one_smul]
  rfl

theorem IsClosedValue.mul {η η' : 𝟙 e ⟶ 𝟙 e} {z z' : k} (h : IsClosedValue Z η z)
    (h' : IsClosedValue Z η' z') : IsClosedValue Z (η ≫ η') (z' * z) := fun x => by
  rw [Z.map₂_comp, mul_smul]
  refine (congrArg₂ (· ≫ ·) (h x) (h' x)).trans ?_
  rw [Linear.comp_smul, Category.comp_id]

end

/-- **The value on a closed 2-cell is the number that a field theory assigns to it.** A symmetric
monoidal homomorphism `Z` into finite semisimple `k`-linear categories gives a homomorphism from the
monoid of the closed 2-cells of the unit object to `k`, and the only value of `Z` on a closed 2-cell
is its image. -/
theorem exists_monoidHom_isClosedValue_iff {k : Type w} [Field k]
    (V : DeligneSymMonBicat.{w, v, u} k) {M : SymMonBicat.{w₁, v₁, u₁}}
    (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat) :
    ∃ φ : End (𝟙 M.monoidal.tensorUnit.unit) →* k,
      ∀ (η : 𝟙 M.monoidal.tensorUnit.unit ⟶ 𝟙 M.monoidal.tensorUnit.unit) (z : k),
        IsClosedValue Z.toPseudofunctor η z ↔ z = φ η := by
  have key := fun η => existsUnique_map₂_app_eq_smul_id (Z := Z.toPseudofunctor) Z.ι V.unitObj
    V.unitObj_scalar V.unitObj_generates η
  choose φ hφ hu using key
  exact ⟨⟨⟨φ, (hu _ 1 isClosedValue_one).symm⟩, fun η η' =>
    (hu _ _ (IsClosedValue.mul (hφ η') (hφ η))).symm⟩, fun η z => ⟨hu η z, fun h => h ▸ hφ η⟩⟩

end CategoryTheory.FinSemisimpleLinCat
