/-
The algebra `T^λ` of all blocks of Webster's tensor product algebra, and its subalgebras by the
number of black strands and by weight, after Webster, Knot invariants and higher representation
theory, §4.
-/
import Canon.KLR.TensorProductAlgebra
import Canon.Crystal.WeightLattice
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# The subalgebras `T^λ`, `T^λ_n` and `T^λ_α` of Webster's tensor product algebra

The black strands of a Stendhal diagram carry the same labels at the bottom and at the top, a
multiset `ν`. So the diagrams with the red strands `λ = (λ₁, …, λ_ℓ)` fall into blocks, one for
each `ν`, and the product of two diagrams of different blocks is zero. The block of `ν` is the
algebra `KLR.TensorProductAlgebra Q lam ν`, and the algebra `T^λ` spanned by all diagrams with
the red strands `λ` is the direct sum of the blocks. It is formed here inside the product of the
blocks, as the families with finitely many nonzero components. The diagrams with `n` black
strands span the sum `T^λ_n` of the blocks of the multisets `ν` with `n` elements, and the
diagrams of weight `α` span the sum `T^λ_α` of the blocks with
`λ₁ + ⋯ + λ_ℓ - ∑_{i ∈ ν} α_i = α`.

## Main definitions

* `KLR.TensorProductAlgebra.total Q lam`: the algebra `T^λ`.
* `KLR.TensorProductAlgebra.strandPart Q lam n`: the subalgebra `T^λ_n` of the diagrams with `n`
  black strands.
* `KLR.TensorProductAlgebra.weightPart W Q lam α`: the subalgebra `T^λ_α` of the diagrams of
  weight `α`, for weights in a weight lattice `W`.
-/

universe u v w

namespace KLR

namespace TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

/-- The algebra **`T^λ`** of Webster for the list `lam = (λ₁, …, λ_ℓ)` of the weights of the red
strands: inside the algebra of all Stendhal diagrams modulo the local relations and the violated
diagrams, the subalgebra spanned by the diagrams whose red strands carry `λ₁, …, λ_ℓ` from the
left. The black strands of a diagram have the same multiset `ν` of labels at the bottom and at
the top, the diagrams with a given `ν` span the block `TensorProductAlgebra Q lam ν`, and
diagrams with different `ν` have product zero. So `T^λ` is the direct sum of these blocks over
all multisets `ν`: the families `x = (x_ν)` with only finitely many components `x_ν ≠ 0`, added
and multiplied componentwise, a subalgebra of the product of all blocks.

See more: webster-knot-invariants-higher-rep p.32
Convention: T^λ is formed as the direct sum of its blocks KLR.TensorProductAlgebra Q lam ν, one for each multiset ν of black labels, inside their product: the families with finitely many nonzero components; lam m i is the value of λ_m on the i-th simple coroot; the algebra T of all lists λ is not formed. -/
def total (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) :
    NonUnitalSubalgebra k (∀ ν : Multiset I, TensorProductAlgebra Q lam ν) where
  carrier := {x | {ν | x ν ≠ 0}.Finite}
  add_mem' := fun {x y} hx hy => (hx.union hy).subset fun ν hν => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    have h1 : x ν = 0 := not_not.1 h.1
    have h2 : y ν = 0 := not_not.1 h.2
    exact hν (by rw [Pi.add_apply, h1, h2, add_zero])
  mul_mem' := fun {x y} hx _ => hx.subset fun ν hν h => hν (by rw [Pi.mul_apply, h, zero_mul])
  zero_mem' := Set.finite_empty.subset fun ν hν => hν rfl
  smul_mem' := fun c {x} hx => hx.subset fun ν hν h => hν (by rw [Pi.smul_apply, h, smul_zero])

/-- The subalgebra **`T^λ_n`** of `T^λ`, for a natural number `n`: the span of the diagrams with
exactly `n` black strands. These are the diagrams of the blocks `TensorProductAlgebra Q lam ν`
of the multisets `ν` with `n` elements, so `T^λ_n` consists of the elements `x = (x_ν)` of
`T^λ` whose components `x_ν` vanish unless `ν` has exactly `n` elements.

See more: webster-knot-invariants-higher-rep p.32
Convention: T^λ_n is given inside the product of all blocks, like T^λ: the families with finitely many nonzero components, all of them in blocks of multisets ν of black labels with exactly n elements; lam m i is the value of λ_m on the i-th simple coroot. -/
def strandPart (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) (n : ℕ) :
    NonUnitalSubalgebra k (∀ ν : Multiset I, TensorProductAlgebra Q lam ν) where
  carrier := {x | x ∈ total Q lam ∧ ∀ ν : Multiset I, Multiset.card ν ≠ n → x ν = 0}
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun ν hν => by
    rw [Pi.add_apply, hx.2 ν hν, hy.2 ν hν, add_zero]⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun ν hν => by
    rw [Pi.mul_apply, hx.2 ν hν, zero_mul]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun c {x} hx => ⟨(total Q lam).smul_mem c hx.1, fun ν hν => by
    rw [Pi.smul_apply, hx.2 ν hν, smul_zero]⟩

/-- The subalgebra **`T^λ_α`** of `T^λ`, for a weight `α`. Here `lam = (λ₁, …, λ_ℓ)` is a list
of weights in a weight lattice `W` with simple roots `α_i` and simple coroots `h_i`, the red
strands carry the numbers `⟨h_i, λ_m⟩`, and `λ = λ₁ + ⋯ + λ_ℓ`. `T^λ_α` is the span of the
diagrams for which the sum of the simple roots `α_i` of the labels `i` of all black strands is
`λ - α`. These are the diagrams of the blocks of the multisets `ν` with `λ - ∑_{i ∈ ν} α_i = α`,
so `T^λ_α` consists of the elements `x = (x_ν)` of `T^λ` whose components `x_ν` vanish unless
`λ - ∑_{i ∈ ν} α_i = α`.

See more: webster-knot-invariants-higher-rep p.32
Convention: the red strand of λ_m carries the numbers ⟨h_i, λ_m⟩ as natural numbers, 0 where the pairing is negative, which does not occur for dominant weights; α is any element of the group X of the weight lattice W; T^λ_α is given inside the product of all blocks, like T^λ. -/
def weightPart {X : Type w} [AddCommGroup X] {C : QuantumGroup.CartanDatum I}
    (W : QuantumGroup.WeightLattice C X) (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
    (lam : Fin l → X) (α : X) :
    NonUnitalSubalgebra k
      (∀ ν : Multiset I, TensorProductAlgebra Q (fun m i => (W.coroot i (lam m)).toNat) ν) where
  carrier := {x | x ∈ total Q (fun m i => (W.coroot i (lam m)).toNat) ∧
    ∀ ν : Multiset I, ∑ m, lam m - (ν.map W.root).sum ≠ α → x ν = 0}
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun ν hν => by
    rw [Pi.add_apply, hx.2 ν hν, hy.2 ν hν, add_zero]⟩
  mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, fun ν hν => by
    rw [Pi.mul_apply, hx.2 ν hν, zero_mul]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun c {x} hx =>
    ⟨(total Q fun m i => (W.coroot i (lam m)).toNat).smul_mem c hx.1, fun ν hν => by
      rw [Pi.smul_apply, hx.2 ν hν, smul_zero]⟩

end TensorProductAlgebra

end KLR
