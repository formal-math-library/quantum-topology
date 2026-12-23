/-
Tensors for all states.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Pairing

/-!
# Tensors for all states

A model of the states of a seed gives every state of a family of colours a tensor with a
coordinate for each tuple of indices of the colours.  Bijections permute the coordinates, products
of states have products of tensors, a pairing cuts by contracting and a scalar multiple of the
empty state has the value of the scalar.

## Main definitions

* `TensorReconstruction.Seed.StateModel`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {G : Type} {X : G → C}

/-- The indices of a disjoint union from those of the parts. -/
def joinIndex {n : G → ℕ} {L M : Type} {c : L → G} {d : M → G} (I : Index n c) (J : Index n d) :
    Index n (Sum.elim c d)
  | Sum.inl l => I l
  | Sum.inr m => J m

namespace Seed

variable (S : Seed X)

/-- Tensors for the states of all families which turn the calculus of states into that of
tensors. -/
structure StateModel where
  /-- The tensor of a state. -/
  tensor : ∀ {L : Type} [Fintype L] (c : L → G), State X c → Index S.dim c → ℂ
  tensor_relabel : ∀ {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G} (σ : L ≃ M)
    (h : ∀ l, d (σ l) = c l) (x : State X c) (I : Index S.dim d),
    tensor d (x ≫ (relabel σ h).hom) I =
      tensor c x fun l => Fin.cast (congrArg S.dim (h l)) (I (σ l))
  tensor_mul : ∀ {L M : Type} [Fintype L] [Fintype M] {c : L → G} {d : M → G} (x : State X c)
    (y : State X d) (I : Index S.dim c) (J : Index S.dim d),
    tensor (Sum.elim c d) (mulState x y) (joinIndex I J) = tensor c x I * tensor d y J
  tensor_cut : ∀ {P K : Type} [Fintype P] [DecidableEq P] [Fintype K] {p : P → G} {k : K → G}
    {π : P → P} {δ : State X p}, S.IsPairing p π δ → ∀ (z : State X (Sum.elim p k))
    (I : Index S.dim k), tensor k (z ≫ cutLeft (S.dag δ)) I =
      ∑ J : Index S.dim p, matchTensor S.dim p π J * tensor (Sum.elim p k) z (joinIndex J I)
  tensor_scalar : ∀ {L : Type} [Fintype L] [IsEmpty L] (c : L → G) (s : 𝟙_ C ⟶ 𝟙_ C)
    (I : Index S.dim c), tensor c (s ≫ emptyState c) I = S.value s

end Seed

end TensorReconstruction
