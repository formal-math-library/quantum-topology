import Canon.Lemmas.Morita.Alg2
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Bimodules of Morita equivalences between algebras of countable dimension

If `M ⊗ N` is the algebra `A` and `N ⊗ M` is `B`, then `M` is generated as a left `A`-module by
finitely many elements, those that occur in the element of `N ⊗ M` corresponding to `1`.  So
over a field the two bimodules of a Morita equivalence between algebras of at most countable
dimension have at most countable dimension.

## Main results

* `CobordismGeneral.Algebras.rank_le_aleph0_of_invertible`: the bound.
* `CobordismGeneral.Algebras.rank_hom_le_aleph0`, `rank_inv_le_aleph0`: the two bimodules of an
  equivalence.
-/

open CategoryTheory Bicategory MulOpposite
open scoped Cardinal

namespace CobordismGeneral.Algebras

open Morita Morita.Bimodule

variable {k : Type} [Field k] {A B : Alg2.{0} k}

/-- A bimodule with an inverse, whose left algebra has at most countable dimension, has at most
countable dimension. -/
theorem rank_le_aleph0_of_invertible (hA : Module.rank k A.carrier ≤ ℵ₀) {M : A ⟶ B} {N : B ⟶ A}
    (φ : M ≫ N ≅ 𝟙 A) (θ : 𝟙 B ≅ N ≫ M) : Module.rank k M.carrier ≤ ℵ₀ := by
  let tail : M ≫ N ≫ M ⟶ M := (α_ M N M).inv ≫ φ.hom ▷ M ≫ (λ_ M).hom
  have key : ∀ z : (N ≫ M).carrier, ∃ W : Submodule k M.carrier, Module.rank k W ≤ ℵ₀ ∧
      ∀ x, tail (tmul M.str (N ≫ M).str x z) ∈ W := by
    intro z
    induction z using Tensor.induction_on with
    | zero => exact ⟨⊥, by simp, fun x => by simp⟩
    | tmul n m =>
      let g : A.carrier →ₗ[k] M.carrier := M.str.lsmul.toLinearMap.flip m
      exact ⟨LinearMap.range g, (rank_range_le g).trans hA,
        fun x => ⟨φ.hom (tmul M.str N.str x n), rfl⟩⟩
    | add z w hz hw =>
      obtain ⟨V, hV, hzV⟩ := hz
      obtain ⟨W, hW, hwW⟩ := hw
      refine ⟨V ⊔ W, (Submodule.rank_add_le_rank_add_rank V W).trans
        ((add_le_add hV hW).trans (by simp)), fun x => ?_⟩
      rw [map_add, map_add]
      exact Submodule.add_mem_sup (hzV x) (hwW x)
  let one : (𝟙 B : B ⟶ B).carrier := (1 : B.carrier)
  obtain ⟨W, hW, hmem⟩ := key (θ.hom one)
  let Ψ : M ≅ M := (ρ_ M).symm ≪≫ whiskerLeftIso M θ ≪≫ (α_ M N M).symm ≪≫
    whiskerRightIso φ M ≪≫ λ_ M
  have htop : W = ⊤ := top_le_iff.1 fun y _ => by
    have hinv : (ρ_ M).inv (Ψ.inv y) = tmul M.str (𝟙 B : B ⟶ B).str (Ψ.inv y) one := by
      refine ((congrArg (ρ_ M).inv ?_).trans (Alg2.hom_inv_apply (ρ_ M) _))
      change Ψ.inv y = M.str.rsmul (op 1) (Ψ.inv y)
      rw [op_one, map_one]
      rfl
    have hy : Ψ.hom (Ψ.inv y) = y := Alg2.inv_hom_apply Ψ y
    rw [← hy]
    change tail ((whiskerLeftIso M θ).hom ((ρ_ M).inv (Ψ.inv y))) ∈ W
    rw [hinv]
    exact hmem (Ψ.inv y)
  rw [htop, rank_top] at hW
  exact hW

/-- The bimodule of an equivalence out of an algebra of at most countable dimension has at most
countable dimension. -/
theorem rank_hom_le_aleph0 (hA : Module.rank k A.carrier ≤ ℵ₀) (e : Bicategory.Equivalence A B) :
    Module.rank k e.hom.carrier ≤ ℵ₀ :=
  rank_le_aleph0_of_invertible hA e.unit.symm e.counit.symm

/-- The inverse bimodule of an equivalence into an algebra of at most countable dimension has at
most countable dimension. -/
theorem rank_inv_le_aleph0 (hB : Module.rank k B.carrier ≤ ℵ₀) (e : Bicategory.Equivalence A B) :
    Module.rank k e.inv.carrier ≤ ℵ₀ :=
  rank_le_aleph0_of_invertible hB e.counit e.unit

end CobordismGeneral.Algebras
