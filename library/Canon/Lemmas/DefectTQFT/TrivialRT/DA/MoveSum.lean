/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.StateSum.ComplementaryBalls.Main
import Canon.Lemmas.DefectTQFT.TuraevViro.SphericalFusion

/-!
# The two sides of a move have one relative state sum

For a spherical fusion category, in the form in which the trivial theory reads off the sums of
the two sides of a Pachner move of an orbifold datum.

## Main results

* `DefectTQFT.relativeStateSum_simplexBoundaryBall`: the two sums agree.
-/

open CategoryTheory MonoidalCategory Finset TensorCat PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [IsSphericalFusion k C] {n : ℕ} (S : Fin n → C)

/-- A side of a move lacks one of the five vertices exactly if it has one facet. -/
theorem five_sub_ncard_vertices {T : Finset (Fin 5)} (hT : T.Nonempty) :
    5 - (simplexBoundaryBall 3 T).vertices.ncard = if T.card = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ := card_eq_one.1 h
    have hv : (simplexBoundaryBall 3 {i}).vertices = {i}ᶜ := Set.ext fun x =>
      ⟨fun ⟨_, j, hj, hjx⟩ e => hjx (by rw [mem_singleton.1 hj, e]; exact mem_singleton_self i),
        fun e => ⟨singleton_nonempty x, i, mem_singleton_self i,
          fun h => e (mem_singleton.1 h).symm⟩⟩
    rw [hv, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  · have hv : (simplexBoundaryBall 3 T).vertices = Set.univ := Set.eq_univ_of_forall fun x => by
      obtain ⟨j, hj, hjx⟩ := exists_mem_ne (s := T) (by have := hT.card_pos; omega) x
      exact ⟨singleton_nonempty x, j, hj, fun h => hjx (mem_singleton.1 h)⟩
    rw [hv, Set.ncard_univ, Nat.card_fin]

/-- **The two sides of a move have one relative state sum** out of their common seam, up to the
weight of the vertex that a side with one facet lacks. -/
theorem relativeStateSum_simplexBoundaryBall (hS : ∀ i, IsSimpleObject k (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (T : Finset (Fin 5)) (hT : T.Nonempty) (hT' : T ≠ univ) (ε : ℤˣ)
    (c₁ : Colouring k (fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X}))
      (⊥ : PreAbstractSimplicialComplex (Fin 0)) fun _ => univ)
    (c₀ : Colouring k (fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X}))
      (simplexBoundarySeam 3 T) fun _ => univ) :
    PivotalCategoryB.categoryDim k S ^ (if T.card = 1 then 1 else 0) *
      relativeStateSum k (fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X})) univ (simplexBoundaryBall 3 T)
        (fun _ => univ)
        {p | Function.Injective p ∧ univ.image p ∈ (simplexBoundaryBall 3 T).faces ∧
          simplexBoundaryOrientation 3 ε (List.ofFn p) = -1}
        (simplexBoundarySeam 3 T) (fun _ => univ) id
        (⊥ : PreAbstractSimplicialComplex (Fin 0)) (fun _ => univ) Fin.elim0 c₁ c₀ =
    PivotalCategoryB.categoryDim k S ^ (if Tᶜ.card = 1 then 1 else 0) *
      relativeStateSum k (fun i => (⟨S i, hS i⟩ : {X : C // IsSimpleObject k X})) univ (simplexBoundaryBall 3 Tᶜ)
        (fun _ => univ)
        {p | Function.Injective p ∧ univ.image p ∈ (simplexBoundaryBall 3 Tᶜ).faces ∧
          simplexBoundaryOrientation 3 (-ε) (List.ofFn p) = -1}
        (simplexBoundarySeam 3 T) (fun _ => univ) id
        (⊥ : PreAbstractSimplicialComplex (Fin 0)) (fun _ => univ) Fin.elim0 c₁ c₀ := by
  have hTc : (Tᶜ : Finset (Fin 5)).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    exact hT'
  have key := ComplementaryBalls.relativeStateSum_eq
    (IsSphericalFusion.isFiniteSemisimpleSpherical k) hS hS_ne hS_all hdim hT hT' ε
    (L := simplexBoundarySeam 3 T) rfl
    (P := {p | Function.Injective p ∧ univ.image p ∈ (simplexBoundaryBall 3 T).faces ∧
      simplexBoundaryOrientation 3 ε (List.ofFn p) = -1})
    (P' := {p | Function.Injective p ∧ univ.image p ∈ (simplexBoundaryBall 3 Tᶜ).faces ∧
      simplexBoundaryOrientation 3 (-ε) (List.ofFn p) = -1})
    (fun σ => ⟨fun h => h.2.2, fun h => ⟨σ.toFun_injective, σ.image_toFun ▸ σ.verts_mem, h⟩⟩)
    (fun σ => ⟨fun h => h.2.2, fun h => ⟨σ.toFun_injective, σ.image_toFun ▸ σ.verts_mem, h⟩⟩)
    c₁ c₁ c₀
  rw [IsAdditiveSpherical.categoryDim_eq_of_complete hS hS_ne hS_all] at key
  rw [← five_sub_ncard_vertices hT, ← five_sub_ncard_vertices hTc]
  exact key

end DefectTQFT

end
