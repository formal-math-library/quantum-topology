/-
The basis of conformal blocks of a disc with several points of one label.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.TensorCat.MultiplicityDecomposition
import Canon.BraidRep.HomRep
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Conformal blocks

Anyons of type `X` in a disc with boundary label `p` have a Hilbert space with a basis of conformal
blocks: fusion trees whose inner edges carry admissible labels, with a basis vector at each vertex.
Braids act on a tree by stacking.  The library takes the space of morphisms from `p` to `X^{⊗n}`.
Here the trees are proved to be a basis of it, and a braid of the last strands is proved to act on
the upper part of a tree.

## Main definitions

* `Checks.ConformalBlocks.Tree`: the admissible labellings of the fusion tree.
* `Checks.ConformalBlocks.Tree.block`: the morphism of a labelled tree.

## Main results

* `Checks.ConformalBlocks.exists_basis`: the conformal blocks are a basis.
* `Checks.ConformalBlocks.homRep_σ_succ`: the later generators act on the upper part of a tree.
* `Checks.ConformalBlocks.homRep_σ_zero`: the first generator braids at the first two vertices.
-/

open CategoryTheory MonoidalCategory BraidRep TensorCat DirectSum TensorProduct

namespace Checks.ConformalBlocks

universe w v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The labelled fusion trees with the root `p` and `n` leaves.  At a vertex with the label `p`
below and the label `l` above stands an element of `ι p l`, and behind the last leaf one of `ι₀
p`. -/
inductive Tree (ι : SimpleClass C → SimpleClass C → Type t) (ι₀ : SimpleClass C → Type t) :
    ℕ → SimpleClass C → Type (max u t)
  | nil {p : SimpleClass C} (i : ι₀ p) : Tree ι ι₀ 0 p
  | cons {n : ℕ} {p : SimpleClass C} (l : SimpleClass C) (i : ι p l) (T : Tree ι ι₀ n l) :
    Tree ι ι₀ (n + 1) p

variable {ι : SimpleClass C → SimpleClass C → Type t} {ι₀ : SimpleClass C → Type t}

/-- The trees without a leaf. -/
def Tree.zeroEquiv (p : SimpleClass C) : Tree ι ι₀ 0 p ≃ ι₀ p where
  toFun | .nil i => i
  invFun := .nil
  left_inv | .nil _ => rfl
  right_inv _ := rfl

/-- A tree with one leaf more is its first vertex with the tree above. -/
def Tree.succEquiv (n : ℕ) (p : SimpleClass C) :
    Tree ι ι₀ (n + 1) p ≃ Σ l : SimpleClass C, ι p l × Tree ι ι₀ n l where
  toFun | .cons l i T => ⟨l, i, T⟩
  invFun x := .cons x.1 x.2.1 x.2.2
  left_inv | .cons _ _ _ => rfl
  right_inv _ := rfl

/-- The morphism from the root to the product of the leaves that a labelled tree stands for, with
vectors `β p l i` at the vertices. -/
noncomputable def Tree.block {X : C} (β : ∀ p l, ι p l → (p.out ⟶ X ⊗ l.out))
    (β₀ : ∀ p, ι₀ p → (p.out ⟶ 𝟙_ C)) :
    ∀ {n : ℕ} {p : SimpleClass C}, Tree ι ι₀ n p → (p.out ⟶ tensorPow X n)
  | _, _, .nil i => β₀ _ i
  | _, _, .cons l i T => β _ l i ≫ X ◁ T.block β β₀

/-- The basis of a direct sum that consists of the bases of the summands. -/
theorem dfinsuppBasis_apply {J : Type*} {M : J → Type*} [DecidableEq J] [∀ j, AddCommMonoid (M j)]
    [∀ j, Module k (M j)] {η : J → Type*} (b : ∀ j, Module.Basis (η j) k (M j)) (x : Σ j, η j) :
    DFinsupp.basis b x = DirectSum.lof k J M x.1 (b x.1 x.2) := by
  refine Module.Basis.apply_eq_iff.mpr (Finsupp.ext fun ⟨j, y⟩ => ?_)
  change (b j).repr (DFinsupp.single x.1 (b x.1 x.2) j) y = _
  obtain ⟨i, z⟩ := x
  by_cases h : i = j
  · subst h
    classical
    simp [Finsupp.single_apply]
  · rw [DFinsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (by grind)]
    simp

/-- **The conformal blocks are a basis** of the morphisms from a simple object to `X^{⊗n}`, for all
bases at the vertices. -/
theorem exists_basis [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {X : C}
    (β : ∀ p l, Module.Basis (ι p l) k (p.out ⟶ X ⊗ l.out))
    (β₀ : ∀ p, Module.Basis (ι₀ p) k (p.out ⟶ 𝟙_ C)) (n : ℕ) (p : SimpleClass C) :
    ∃ b : Module.Basis (Tree ι ι₀ n p) k (p.out ⟶ tensorPow X n),
      ∀ T, b T = T.block (fun p l => β p l) (fun p => β₀ p) := by
  classical
  induction n generalizing p with
  | zero =>
    refine ⟨(β₀ p).reindex (Tree.zeroEquiv p).symm, fun | .nil i => ?_⟩
    exact (β₀ p).reindex_apply _ _
  | succ n ih =>
    choose b hb using ih
    let R : (⨁ l : SimpleClass C, (p.out ⟶ X ⊗ l.out) ⊗[k] (l.out ⟶ tensorPow X n)) →ₗ[k]
        (p.out ⟶ X ⊗ tensorPow X n) :=
      DirectSum.toModule k (SimpleClass C) _ fun l => TensorProduct.lift <| LinearMap.mk₂ k
        (fun f g => f ≫ X ◁ g) (fun _ _ _ => Preadditive.add_comp _ _ _ _ _ _)
        (fun _ _ _ => Linear.smul_comp _ _ _ _ _ _)
        (fun _ _ _ => by rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add])
        (fun _ _ _ => by rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul])
    have hR : ∀ l f g, R (DirectSum.lof k (SimpleClass C)
        (fun l => (p.out ⟶ X ⊗ l.out) ⊗[k] (l.out ⟶ tensorPow X n)) l (f ⊗ₜ[k] g)) =
          f ≫ X ◁ g := fun l f g => by
      rw [DirectSum.toModule_lof]
      rfl
    let E := LinearEquiv.ofBijective R
      (bijective_of_apply_lof_tmul_comp_whiskerLeft p.out X (tensorPow X n) R hR)
    let B : Module.Basis (Tree ι ι₀ (n + 1) p) k (p.out ⟶ X ⊗ tensorPow X n) :=
      ((DFinsupp.basis fun l => (β p l).tensorProduct (b l)).map E).reindex
        (Tree.succEquiv n p).symm
    have hB (l : SimpleClass C) (i : ι p l) (T : Tree ι ι₀ n l) :
        B (.cons l i T) = β p l i ≫ X ◁ b l T := by
      refine (Module.Basis.reindex_apply _ _ _).trans ((congrArg E
        (dfinsuppBasis_apply (fun l => (β p l).tensorProduct (b l)) ⟨l, i, T⟩)).trans ?_)
      rw [Module.Basis.tensorProduct_apply]
      exact hR l _ _
    exact ⟨B, fun | .cons l i T => (hB l i T).trans (by rw [hb]; rfl)⟩

/-- **Braids act by stacking.**  The generator that exchanges later points acts on the part of the
tree above the first vertex. -/
theorem homRep_σ_succ [BraidedCategory C] {A P X : C} (n : ℕ) (i : Fin n)
    (f : A ⟶ X ⊗ P) (g : P ⟶ tensorPow X (n + 1)) :
    homRep k A X (n + 2) (Braid.BraidGroup.σ (n := n + 2) (i.succ : Fin (n + 1))) (f ≫ X ◁ g) =
      f ≫ X ◁ homRep k P X (n + 1) (Braid.BraidGroup.σ (n := n + 1) i) g := by
  refine (congrArg (CategoryStruct.comp (f ≫ X ◁ g)) (rep_σ_succ_hom X n i)).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (CategoryStruct.comp f) (MonoidalCategory.whiskerLeft_comp X _ _).symm)

/-- The first generator braids the leaves at the first two vertices and leaves the tree above them
as it is. -/
theorem homRep_σ_zero [BraidedCategory C] {A P Q X : C} (n : ℕ)
    (f : A ⟶ X ⊗ P) (g : P ⟶ X ⊗ Q) (h : Q ⟶ tensorPow X n) :
    homRep k A X (n + 2) (Braid.BraidGroup.σ (n := n + 2) (0 : Fin (n + 1)))
        (f ≫ X ◁ (g ≫ X ◁ h)) =
      (f ≫ X ◁ g ≫ (braidFirst X Q).hom) ≫ X ◁ X ◁ h := by
  have h₁ : (f ≫ X ◁ (g ≫ X ◁ h)) ≫ (braidFirst X (tensorPow X n)).hom =
      (f ≫ X ◁ g ≫ (braidFirst X Q).hom) ≫ X ◁ X ◁ h := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [braidFirst_naturality]
  exact (congrArg (CategoryStruct.comp (f ≫ X ◁ (g ≫ X ◁ h))) (rep_σ_zero_hom X n)).trans h₁

end Checks.ConformalBlocks
