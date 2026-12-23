/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Counting dimensions in a semisimple spherical category

Barrett and Westbury (page 8 of their paper) call a non-degenerate additive spherical category
semisimple when some set `J` of non-zero, pairwise non-isomorphic objects splits all spaces of
morphisms, and prove their Lemma 2.11 by counting dimensions.

* `finrank_hom_eq_finsum`: in a semisimple spherical category the dimension of `Hom(X, Y)` is the
  sum over `a ∈ J` of the products of the dimensions of `Hom(X, a)` and `Hom(a, Y)`.
* `isFiniteSemisimpleSpherical_iff_finset`: the category is finite semisimple exactly when it is
  split by a finite set.
* `categoryDim_smul_id`: the dimension `K` of a finite semisimple category, as an element of the
  ring of endomorphisms of the unit object in which the source has it, is the sum over `J` of the
  squares of the dimensions.
-/

universe w v u

namespace Checks.SemisimpleSphericalCounting

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {k : Type w} [Field k]

/-- The dimension of a direct sum of finite-dimensional spaces, finitely many of which are
non-zero, is the sum of the dimensions. -/
theorem finrank_directSum_eq_finsum {J : Type*} (M : J → Type*) [∀ j, AddCommGroup (M j)]
    [∀ j, Module k (M j)] [∀ j, Module.Finite k (M j)]
    (h : (Function.support fun j => Module.finrank k (M j)).Finite) :
    Module.finrank k (DirectSum J M) = ∑ᶠ j, Module.finrank k (M j) := by
  classical
  have hb : Module.finrank k (DirectSum J M) = Nat.card (Σ j, Fin (Module.finrank k (M j))) :=
    Module.finrank_eq_nat_card_basis (DFinsupp.basis fun j => Module.finBasis k (M j))
  have hmem : ∀ x : Σ j, Fin (Module.finrank k (M j)),
      x ∈ h.toFinset.sigma fun j => (Finset.univ : Finset (Fin (Module.finrank k (M j)))) :=
    fun x => Finset.mem_sigma.2 ⟨h.mem_toFinset.2 fun h0 => (Fin.cast h0 x.2).elim0,
      Finset.mem_univ _⟩
  rw [hb, finsum_eq_sum_of_support_subset _ h.coe_toFinset.ge, Nat.card_congr
    (Equiv.subtypeUnivEquiv hmem).symm]
  simp

variable {C : Type u} [Category.{v} C]

section Linear

variable [Preadditive C] [Linear k C]

/-- **Counting dimensions.**  If the family `S` splits a linear category with finite-dimensional
spaces of morphisms, the dimension of `X ⟶ Y` is the sum over the members `S j` of the products of
the dimensions of `X ⟶ S j` and `S j ⟶ Y`. -/
theorem finrank_hom_eq_finsum {J : Type*} {S : J → C} (h : IsSplittingFamily k S)
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (X Y : C) :
    Module.finrank k (X ⟶ Y) =
      ∑ᶠ j, Module.finrank k (X ⟶ S j) * Module.finrank k (S j ⟶ Y) := by
  have hfin : (Function.support fun j =>
      Module.finrank k ((X ⟶ S j) ⊗[k] (S j ⟶ Y))).Finite := by
    obtain ⟨n, a, ha⟩ := h.exists_sum_comp_eq_id X
    refine (Set.finite_range fun m => (a m).1).subset fun j hj => ?_
    by_contra hcon
    refine hj ?_
    have h0 : ∀ f : X ⟶ S j, f = 0 := fun f => by
      rw [← Category.id_comp f, ← ha, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Category.assoc, h.eq_zero_of_ne (fun hm => hcon ⟨m, hm⟩) ((a m).2.2 ≫ f),
        Limits.comp_zero]
    have : Subsingleton (X ⟶ S j) := ⟨fun f g => (h0 f).trans (h0 g).symm⟩
    change Module.finrank k ((X ⟶ S j) ⊗[k] (S j ⟶ Y)) = 0
    rw [Module.finrank_tensorProduct, Module.finrank_zero_of_subsingleton, zero_mul]
  rw [← (LinearEquiv.ofBijective _ (h.2.2 X Y)).finrank_eq, finrank_directSum_eq_finsum _ hfin]
  exact finsum_congr fun j => Module.finrank_tensorProduct

end Linear

variable [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Finite semisimple categories.**  A category is finite semisimple exactly when it is a
non-degenerate additive spherical category that is split by a finite set of non-zero, pairwise
non-isomorphic objects. -/
theorem isFiniteSemisimpleSpherical_iff_finset :
    IsFiniteSemisimpleSpherical k C ↔ IsAdditiveSpherical k C ∧ IsNonDegenerate C ∧
      ∃ J : Finset C, IsSplittingFamily k fun a : J => (a : C) := by
  refine ⟨fun h => ?_, fun ⟨h1, h2, J, hJ⟩ => ⟨⟨h1, h2, J, hJ⟩, ?_⟩⟩
  · obtain ⟨J, hJ⟩ := h.1.2.2
    have : Finite J := h.finite hJ.isSimpleObject hJ.2.1
    lift J to Finset C using J.toFinite
    exact ⟨h.1.1, h.1.2.1, J, hJ⟩
  · exact (finite_image_quotient_iff hJ.isSimpleObject hJ.2.1 fun X hX => hJ.exists_iso hX).2
      inferInstance

/-- **The dimension of the category in the ring of the source.**  For a finite choice `S` of one
simple object from each isomorphism class, the dimension `K` of the category, as an endomorphism
of the unit object, is the sum of the squares of the dimensions of the members. -/
theorem categoryDim_smul_id [IsAdditiveSpherical k C] {J : Type*} [Fintype J] {S : J → C}
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j)) :
    IsAdditiveSpherical.categoryDim k C • 𝟙 (𝟙_ C) =
      ∑ j, PivotalCategoryB.dim (S j) ≫ PivotalCategoryB.dim (S j) := by
  rw [IsAdditiveSpherical.categoryDim_eq_finsum hS hSinj hSall, finsum_eq_sum_of_fintype,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : PivotalCategoryB.scalarDim k (S j) • 𝟙 (𝟙_ C) = PivotalCategoryB.dim (S j) :=
    TensorCat.endScalar_smul_id_eq IsAdditiveSpherical.algebraMap_bijective _
  rw [← hd, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, sq]

end Checks.SemisimpleSphericalCounting
