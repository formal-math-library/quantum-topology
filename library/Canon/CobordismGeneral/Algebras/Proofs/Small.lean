import Canon.CobordismGeneral.Algebras.Proofs.Balanced
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Small models of vector spaces of countable dimension

A vector space of dimension at most `ℵ₀` over a field `k` is isomorphic to a subspace of the
space `ℕ →₀ k`. The subspaces of `ℕ →₀ k` form a set, so they are the carriers of a small model
of algebras and bimodules of countable dimension. This file proves the isomorphism and the
closure of the class under the operations used on carriers: images, subspaces, binary products,
tensor products, relative tensor products and tensor products of finite families.

## Main definitions and results

* `CobordismGeneral.Algebras.carrierOf k X h`: a subspace of `ℕ →₀ k` that is isomorphic to the
  space `X` of countable dimension, and `CobordismGeneral.Algebras.carrierEquiv k X h`: the
  isomorphism.
* `CobordismGeneral.Algebras.rank_carrier_le`: conversely such subspaces have countable dimension.
-/

universe u w w'

namespace CobordismGeneral.Algebras

open Cardinal Module TensorProduct

variable {k : Type u} [Field k] {X : Type w} [AddCommGroup X] [Module k X]
  {Y : Type w'} [AddCommGroup Y] [Module k Y]

/-- A countable basis of a space gives that its dimension is at most `ℵ₀`. -/
theorem rank_le_aleph0_of_basis {ι : Type*} [Countable ι] (b : Basis ι k X) :
    Module.rank k X ≤ ℵ₀ := by
  rw [← lift_le.{_, w}, ← b.mk_eq_rank, lift_aleph0, lift_le_aleph0]
  exact mk_le_aleph0

/-- A space of dimension at most `ℵ₀` has a countable basis. -/
theorem countable_basisIndex (h : Module.rank k X ≤ ℵ₀) :
    Countable (Basis.ofVectorSpaceIndex k X) := by
  rw [← (Basis.ofVectorSpace k X).mk_eq_rank''] at h
  exact mk_le_aleph0_iff.1 h

/-- A space of dimension at most `ℵ₀` embeds in the space of finitely supported sequences. -/
theorem exists_injective_toFinsupp (h : Module.rank k X ≤ ℵ₀) :
    ∃ f : X →ₗ[k] ℕ →₀ k, Function.Injective f := by
  have := countable_basisIndex h
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Basis.ofVectorSpaceIndex k X)
  exact ⟨Finsupp.lmapDomain k k e ∘ₗ (Basis.ofVectorSpace k X).repr.toLinearMap,
    (Finsupp.mapDomain_injective he).comp (Basis.ofVectorSpace k X).repr.injective⟩

variable (k X) in
/-- A subspace of `ℕ →₀ k` isomorphic to a given space of dimension at most `ℵ₀`. -/
noncomputable def carrierOf (h : Module.rank k X ≤ ℵ₀) : Submodule k (ℕ →₀ k) :=
  LinearMap.range (exists_injective_toFinsupp h).choose

variable (k X) in
/-- The isomorphism of a space of dimension at most `ℵ₀` with its subspace of `ℕ →₀ k`. -/
noncomputable def carrierEquiv (h : Module.rank k X ≤ ℵ₀) : X ≃ₗ[k] carrierOf k X h :=
  LinearEquiv.ofInjective _ (exists_injective_toFinsupp h).choose_spec

/-- A subspace of `ℕ →₀ k` has dimension at most `ℵ₀`. -/
theorem rank_carrier_le (S : Submodule k (ℕ →₀ k)) : Module.rank k S ≤ ℵ₀ :=
  (Submodule.rank_le S).trans (rank_le_aleph0_of_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ)))

/-- The image of a space of countable dimension has countable dimension. -/
theorem rank_le_aleph0_of_surjective (h : Module.rank k X ≤ ℵ₀) (f : X →ₗ[k] Y)
    (hf : Function.Surjective f) : Module.rank k Y ≤ ℵ₀ := by
  rw [← lift_le.{w}, lift_aleph0]
  exact (LinearMap.lift_rank_le_of_surjective f hf).trans (lift_le_aleph0.2 h)

/-- A space that embeds in one of countable dimension has countable dimension. -/
theorem rank_le_aleph0_of_injective (h : Module.rank k Y ≤ ℵ₀) (f : X →ₗ[k] Y)
    (hf : Function.Injective f) : Module.rank k X ≤ ℵ₀ := by
  rw [← lift_le.{w'}, lift_aleph0]
  exact (LinearMap.lift_rank_le_of_injective f hf).trans (lift_le_aleph0.2 h)

/-- A space isomorphic to one of countable dimension has countable dimension. -/
theorem rank_le_aleph0_of_linearEquiv (h : Module.rank k X ≤ ℵ₀) (e : X ≃ₗ[k] Y) :
    Module.rank k Y ≤ ℵ₀ :=
  rank_le_aleph0_of_surjective h e.toLinearMap e.surjective

/-- The ground field has countable dimension over itself. -/
theorem rank_self_le_aleph0 : Module.rank k k ≤ ℵ₀ := by
  rw [rank_self]
  exact one_le_aleph0

/-- A finite-dimensional space has countable dimension. -/
theorem rank_le_aleph0_of_finite [Module.Finite k X] : Module.rank k X ≤ ℵ₀ :=
  (rank_lt_aleph0 k X).le

/-- The tensor product of two spaces of countable dimension has countable dimension. -/
theorem rank_tensorProduct_le_aleph0 (hX : Module.rank k X ≤ ℵ₀) (hY : Module.rank k Y ≤ ℵ₀) :
    Module.rank k (X ⊗[k] Y) ≤ ℵ₀ := by
  have := countable_basisIndex hX
  have := countable_basisIndex hY
  exact rank_le_aleph0_of_basis ((Basis.ofVectorSpace k X).tensorProduct (Basis.ofVectorSpace k Y))

/-- The product of two spaces of countable dimension has countable dimension. -/
theorem rank_prod_le_aleph0 (hX : Module.rank k X ≤ ℵ₀) (hY : Module.rank k Y ≤ ℵ₀) :
    Module.rank k (X × Y) ≤ ℵ₀ := by
  have := countable_basisIndex hX
  have := countable_basisIndex hY
  exact rank_le_aleph0_of_basis ((Basis.ofVectorSpace k X).prod (Basis.ofVectorSpace k Y))

variable {ι : Type*} [Finite ι] {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]

/-- The tensor product of a finite family of spaces of countable dimension has countable
dimension. -/
theorem rank_piTensorProduct_le_aleph0 (h : ∀ i, Module.rank k (M i) ≤ ℵ₀) :
    Module.rank k (PiTensorProduct k M) ≤ ℵ₀ := by
  have := fun i => countable_basisIndex (h i)
  exact rank_le_aleph0_of_basis (Basis.piTensorProduct fun i => Basis.ofVectorSpace k (M i))

section Balanced

variable {k M A N L : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup A] [Module k A]
  [AddCommGroup N] [Module k N] [AddCommGroup L] [Module k L]
  {r : M →ₗ[k] A →ₗ[k] M} {l : A →ₗ[k] N →ₗ[k] N} {c : M →ₗ[k] N →ₗ[k] L}

/-- A relative tensor product of two spaces of countable dimension has countable dimension. -/
theorem IsBalanced.rank_le_aleph0 (h : IsBalanced r l c) (hM : Module.rank k M ≤ ℵ₀)
    (hN : Module.rank k N ≤ ℵ₀) : Module.rank k L ≤ ℵ₀ :=
  rank_le_aleph0_of_surjective (rank_tensorProduct_le_aleph0 hM hN) (TensorProduct.lift c)
    fun z => by
    induction z using h.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul m n => exact ⟨m ⊗ₜ n, TensorProduct.lift.tmul m n⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩

/-- The tensor product of two bimodules of countable dimension over the algebra in the middle has
countable dimension. -/
theorem rank_bimoduleTensor_le_aleph0 {A B C : Type} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] {X Y : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (s : Morita.Bimodule k A B X) (t : Morita.Bimodule k B C Y)
    (hX : Module.rank k X ≤ ℵ₀) (hY : Module.rank k Y ≤ ℵ₀) :
    Module.rank k (Morita.Bimodule.Tensor s t) ≤ ℵ₀ :=
  (isBalanced_tmul s t).rank_le_aleph0 hX hY

end Balanced

end CobordismGeneral.Algebras
