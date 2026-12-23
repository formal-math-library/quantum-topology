/-
The braid group action on tensor powers in a symmetric monoidal category.
-/
import Canon.Lemmas.BraidRep.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The braid group action on tensor powers in a symmetric monoidal category

* `BraidRep.ker_toPerm_le_ker_rep`: in a symmetric monoidal category a braid with trivial
  permutation acts trivially on a tensor power.
* `BraidRep.tensorPowUnitIso`: the tensor powers of the unit object are isomorphic to it.
* `BraidRep.gen_unit`, `BraidRep.rep_unit`: in a braided monoidal category the braid group acts
  trivially on the tensor powers of the unit object.
* `BraidRep.rep_hom_comp_eq_of_gen`: a morphism out of a tensor power that is not changed by the
  generators of the braid group action is not changed by any braid.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor powers of the unit object are isomorphic to the unit object. -/
def tensorPowUnitIso : (n : ℕ) → (tensorPow (𝟙_ C) n ≅ 𝟙_ C)
  | 0 => Iso.refl _
  | n + 1 => λ_ _ ≪≫ tensorPowUnitIso n

section Braided

variable [BraidedCategory C]

/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_unit_unit : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]

/-- The braiding of the first two tensor factors of `𝟙 ⊗ (𝟙 ⊗ Y)` is the identity. -/
theorem braidFirst_unit (Y : C) : braidFirst (𝟙_ C) Y = 1 := by
  apply Iso.ext
  rw [braidFirst_hom, braiding_unit_unit, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- The generators of the braid group action on a tensor power of the unit object are
identities. -/
theorem gen_unit : ∀ (n : ℕ) (i : Fin n), gen (𝟙_ C) n i = 1
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact braidFirst_unit _
    | succ j =>
      rw [gen_succ, gen_unit n j]
      apply Iso.ext
      exact MonoidalCategory.whiskerLeft_id _ _

/-- The braid group acts trivially on the tensor powers of the unit object. -/
theorem rep_unit : ∀ n : ℕ, rep (𝟙_ C) n = 1
  | 0 => rfl
  | n + 1 => Braid.BraidGroup.hom_ext (n := n + 1) fun i => by
    rw [rep_σ, gen_unit, MonoidHom.one_apply]

/-- A morphism out of a tensor power that is not changed by the generators of the braid group
action is not changed by the action of any braid. -/
theorem rep_hom_comp_eq_of_gen (X : C) (n : ℕ) {W : C} (k : tensorPow X (n + 1) ⟶ W)
    (hk : ∀ i : Fin n, (gen X n i).hom ≫ k = k) (b : Braid.BraidGroup (n + 1)) :
    (rep X (n + 1) b).hom ≫ k = k := by
  have hmem : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n + 1))) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top b
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [rep_σ X n i]
    exact hk i
  | one => rw [map_one]; exact Category.id_comp k
  | mul x y _ _ hx hy =>
    rw [map_mul]
    change ((rep X (n + 1) y).hom ≫ (rep X (n + 1) x).hom) ≫ k = k
    rw [Category.assoc, hx, hy]
  | inv x _ hx =>
    rw [map_inv]
    change (rep X (n + 1) x).inv ≫ k = k
    calc (rep X (n + 1) x).inv ≫ k = (rep X (n + 1) x).inv ≫ (rep X (n + 1) x).hom ≫ k := by
          rw [hx]
      _ = k := Iso.inv_hom_id_assoc _ _

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- In a symmetric monoidal category a braid with trivial permutation acts trivially on a
tensor power. -/
theorem ker_toPerm_le_ker_rep (X : C) (n : ℕ) :
    (Braid.BraidGroup.toPerm n).ker ≤ (rep X n).ker := by
  obtain ⟨φ, hφ⟩ := exists_rep_eq_comp_toPerm X n
  intro b hb
  rw [MonoidHom.mem_ker] at hb ⊢
  rw [hφ, MonoidHom.comp_apply, hb, map_one]

end Symmetric

end BraidRep
