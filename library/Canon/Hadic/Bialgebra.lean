/-
Bialgebras over a power series ring with the completed tensor product.
-/
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.TensorCommute

/-!
# Topological bialgebras over `k⟦X⟧`

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`.  A coproduct on `A` with
values in the completed tensor square `A ⊗̂ A` and a counit with values in `k⟦X⟧`, both algebra
maps, make `A` a bialgebra in the `h`-adic sense when the coproduct is coassociative and the
counit laws hold.

## Main definitions

* `Hadic.completedTensorAssoc k A`: the associativity map `(A ⊗̂ A) ⊗̂ A → A ⊗̂ (A ⊗̂ A)`.
* `Hadic.IsCoassociative k A Δ`: the coproduct `Δ` is coassociative.
* `Hadic.IsBialgebra k Δ ε`: the coproduct `Δ` and the counit `ε` satisfy the bialgebra axioms.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k⟦X⟧ A]

/-- The associativity map `(A ⊗̂ A) ⊗̂ A → A ⊗̂ (A ⊗̂ A)` of the completed tensor product: the
algebra map with `(a ⊗̂ b) ⊗̂ c ↦ a ⊗̂ (b ⊗̂ c)`. -/
noncomputable def completedTensorAssoc :
    completedTensor k (completedTensor k A A) A →ₐ[k⟦X⟧]
      completedTensor k A (completedTensor k A A) :=
  completedTensorLift k
    (completedTensorLift k (inl k A (completedTensor k A A))
      ((inr k A (completedTensor k A A)).comp (inl k A A))
      fun a _ => commute_inl_inr k a _)
    ((inr k A (completedTensor k A A)).comp (inr k A A))
    fun x c => commute_completedTensorLift k _ _ _ _
      (fun a => commute_inl_inr k a _)
      (fun b => (commute_inl_inr k b c).map (inr k A (completedTensor k A A))) x

/-- A coproduct `Δ : A → A ⊗̂ A` is coassociative when the associativity map of the completed
tensor product carries `(Δ ⊗̂ id) ∘ Δ` to `(id ⊗̂ Δ) ∘ Δ`. -/
def IsCoassociative (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) : Prop :=
  (completedTensorAssoc k A).comp ((completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).comp Δ) =
    (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ).comp Δ

variable {A}

/-- A topological bialgebra over `k⟦X⟧`: the bialgebra axioms for an algebra `A` over `k⟦X⟧`
with a coproduct `Δ : A → A ⊗̂ A` and a counit `ε : A → k⟦X⟧`, both maps of `k⟦X⟧`-algebras, the
tensor products being completed in the `h`-adic topology: `Δ` is coassociative,
`(Δ ⊗̂ id) ∘ Δ = (id ⊗̂ Δ) ∘ Δ` up to the associativity map of the completed tensor product, and
`ε` is a counit for `Δ` on both sides, `(ε ⊗̂ id)(Δ x) = 1 ⊗̂ x` in `k⟦X⟧ ⊗̂ A` and
`(id ⊗̂ ε)(Δ x) = x ⊗̂ 1` in `A ⊗̂ k⟦X⟧`.

See more: habiro-le-unified-simple-lie p.14
See more: egno-tensor-categories p.109
Convention: the coproduct and counit, with their axioms, of the topological Hopf algebra of the first cited page: tensor products completed, ground ring `k⟦X⟧`; the antipode is `Hadic.IsAntipode`; `A` is any `k⟦X⟧`-algebra, not assumed topologically free; unital algebra homomorphisms by type. -/
structure IsBialgebra (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧) : Prop where
  /-- The coproduct is coassociative. -/
  coassoc : IsCoassociative k A Δ
  /-- The left counit law: `(ε ⊗̂ id)(Δ x) = 1 ⊗̂ x` in `k⟦X⟧ ⊗̂ A`. -/
  counit_comul : ∀ x : A, completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ x) = tmul k 1 x
  /-- The right counit law: `(id ⊗̂ ε)(Δ x) = x ⊗̂ 1` in `A ⊗̂ k⟦X⟧`. -/
  comul_counit : ∀ x : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) ε (Δ x) = tmul k x 1

end Hadic
