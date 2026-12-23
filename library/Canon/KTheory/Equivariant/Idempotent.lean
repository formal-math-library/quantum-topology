/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.Instances.Matrix

/-!
# Equivariant `K_0` of an algebra with a group action

Let `G` be a topological group and `R` a complex algebra on which `G` acts by algebra
automorphisms, `α : G →* (R →ₐ[ℂ] R)`.  A finitely generated projective `R`-module with a
compatible action of `G` is a direct summand of a module `R ⊗ V`, for a finite-dimensional
continuous representation `V` of `G`; it is then the image of an idempotent matrix `e` over `R`
which the action of `G` on the matrices, `e ↦ ρ(g) α_g(e) ρ(g)⁻¹`, leaves fixed.  The group
`K_0^G(R)` is the group completion of the monoid of the isomorphism classes of these modules
under the direct sum.  For the trivial action on `ℂ` it is the representation ring of `G`, the
equivariant `K`-theory of a point.

## Main definitions

* `KTheory.EquivariantIdempotent α`: an idempotent matrix over `R`, with a continuous
  representation of `G` on its index space, fixed by the action of `G`.
* `KTheory.EquivariantIdempotent.Equivalent`: the images are isomorphic equivariant modules.
* `KTheory.EquivariantIdempotent.sum`: the direct sum, a block diagonal matrix.
* `KTheory.equivariantK0 α`: the group `K_0^G(R)`.
* `KTheory.equivariantK0.map`: the map of `K_0^G` induced by an equivariant map of algebras.
-/

open Matrix

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Semiring R] [Algebra ℂ R]
  {S : Type*} [Semiring S] [Algebra ℂ S]

/-- An **equivariant idempotent** over a complex algebra `R` on which the group `G` acts by the
algebra maps `α g`: a natural number `n`, a continuous representation `ρ` of `G` by complex
`n × n` matrices, and an idempotent `n × n` matrix `e` over `R` with `ρ(g) α_g(e) = e ρ(g)` for
all `g`, where `α_g` is applied to each entry.  (The algebra `R` is a ring: it contains the
scalar `-1`.)

The group acts on the columns `R^n` by `g · v = ρ(g) α_g(v)`, and the condition says that the
image `e R^n` is stable: it is a finitely generated projective module with a compatible action
of `G`, a direct summand of `R ⊗ ℂ^n`.  Over a unital `C^*`-algebra with a continuous action of
a compact group every such module arises in this way.

See more: standard textbooks
Convention: a finitely generated projective module with a compatible action of the group is given as the image of an idempotent matrix over `R`, with `G` acting on the free module `R ⊗ ℂ^n` through a continuous matrix representation on `ℂ^n` and through `α` on `R`; the maps `α g` are any algebra maps, with no condition of continuity. -/
structure EquivariantIdempotent (α : G →* (R →ₐ[ℂ] R)) where
  /-- The size `n` of the matrix. -/
  rank : ℕ
  /-- The representation `ρ` of `G` on `ℂ^n`. -/
  rep : G →* Matrix (Fin rank) (Fin rank) ℂ
  /-- The representation is continuous. -/
  continuous_rep : Continuous rep
  /-- The matrix `e`. -/
  matrix : Matrix (Fin rank) (Fin rank) R
  /-- The matrix is idempotent. -/
  isIdempotentElem : IsIdempotentElem matrix
  /-- The matrix is fixed by the group: `ρ(g) α_g(e) = e ρ(g)`. -/
  equivariant : ∀ g, (rep g).map (algebraMap ℂ R) * matrix.map (α g) =
    matrix * (rep g).map (algebraMap ℂ R)

namespace EquivariantIdempotent

variable {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}

/-- Two equivariant idempotents `e` and `f` are **equivalent** when their images are isomorphic
as modules with an action of the group: there are matrices `u` and `v` over `R` with `v u = e`
and `u v = f` which intertwine the actions, `ρ_f(g) α_g(u) = u ρ_e(g)` and
`ρ_e(g) α_g(v) = v ρ_f(g)`. -/
def Equivalent (P Q : EquivariantIdempotent α) : Prop :=
  ∃ (u : Matrix (Fin Q.rank) (Fin P.rank) R) (v : Matrix (Fin P.rank) (Fin Q.rank) R),
    v * u = P.matrix ∧ u * v = Q.matrix ∧
    (∀ g, (Q.rep g).map (algebraMap ℂ R) * u.map (α g) = u * (P.rep g).map (algebraMap ℂ R)) ∧
    ∀ g, (P.rep g).map (algebraMap ℂ R) * v.map (α g) = v * (Q.rep g).map (algebraMap ℂ R)

/-- The block diagonal representation `ρ ⊕ σ` on `ℂ^(m + n)` of two representations by
matrices. -/
def sumRep {m n : ℕ} (ρ : G →* Matrix (Fin m) (Fin m) ℂ) (σ : G →* Matrix (Fin n) (Fin n) ℂ) :
    G →* Matrix (Fin (m + n)) (Fin (m + n)) ℂ where
  toFun g := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ g) 0 0 (σ g))
  map_one' := by
    simp only [map_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]
  map_mul' g h := by
    simp only [map_mul, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]

/-- The **direct sum** of two equivariant idempotents: the block diagonal matrix with the
blocks `e` and `f`, with the block diagonal representation. -/
def sum (P Q : EquivariantIdempotent α) : EquivariantIdempotent α where
  rank := P.rank + Q.rank
  rep := sumRep P.rep Q.rep
  continuous_rep := by
    refine continuous_matrix fun i j => ?_
    simp only [sumRep, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, submatrix_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · exact (continuous_apply_apply _ _).comp P.continuous_rep
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply_apply _ _).comp Q.continuous_rep
  matrix := reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.matrix 0 0 Q.matrix)
  isIdempotentElem := by
    simp only [IsIdempotentElem, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, P.isIdempotentElem.eq,
      Q.isIdempotentElem.eq]
  equivariant g := by
    simp only [sumRep, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, ← submatrix_map,
      submatrix_mul_equiv, fromBlocks_map, fromBlocks_multiply, Matrix.map_zero _ (map_zero _),
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, P.equivariant g, Q.equivariant g]

/-- The image of an equivariant idempotent under an equivariant map `f` of algebras: the map is
applied to each entry of the matrix. -/
def map (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r)) (P : EquivariantIdempotent α) :
    EquivariantIdempotent β where
  rank := P.rank
  rep := P.rep
  continuous_rep := P.continuous_rep
  matrix := P.matrix.map f
  isIdempotentElem := by
    have h := congrArg (fun M : Matrix (Fin P.rank) (Fin P.rank) R => M.map f)
      P.isIdempotentElem.eq
    simpa only [IsIdempotentElem, Matrix.map_mul] using h
  equivariant g := by
    have h := congrArg (fun M : Matrix (Fin P.rank) (Fin P.rank) R => M.map f) (P.equivariant g)
    have hα : (P.matrix.map (α g)).map f = (P.matrix.map f).map (β g) := by
      ext i j
      simp only [map_apply, hf]
    have hc : ((P.rep g).map (algebraMap ℂ R)).map f = (P.rep g).map (algebraMap ℂ S) := by
      ext i j
      simp only [map_apply, AlgHom.commutes]
    simpa only [Matrix.map_mul, hα, hc] using h

/-- The equivariant idempotent of the free module `R ⊗ ℂ^n`, for a continuous representation
`ρ` of `G` by complex `n × n` matrices: the identity matrix with the representation `ρ`.  Over
`ℂ` with the trivial action of `G` its image is the representation `ℂ^n` itself. -/
def ofRep (α : G →* (R →ₐ[ℂ] R)) {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hρ : Continuous ρ) : EquivariantIdempotent α where
  rank := n
  rep := ρ
  continuous_rep := hρ
  matrix := 1
  isIdempotentElem := IsIdempotentElem.one
  equivariant g := by
    simp only [Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]

end EquivariantIdempotent

/-- The relations of `K_0^G(R)` in the free abelian group on the equivariant idempotents:
equivalent idempotents have the same class, and the class of a direct sum is the sum of the
classes. -/
def equivariantK0Relations (α : G →* (R →ₐ[ℂ] R)) :
    AddSubgroup (FreeAbelianGroup (EquivariantIdempotent α)) :=
  AddSubgroup.closure
    ({x | ∃ P Q : EquivariantIdempotent α, P.Equivalent Q ∧
        x = FreeAbelianGroup.of P - FreeAbelianGroup.of Q} ∪
      {x | ∃ P Q : EquivariantIdempotent α,
        x = FreeAbelianGroup.of (P.sum Q) - FreeAbelianGroup.of P - FreeAbelianGroup.of Q})

/-- The **equivariant `K_0` group** `K_0^G(R)` of a complex algebra `R` on which the group `G`
acts by the algebra maps `α g`: the abelian group generated by the equivariant idempotents over
`R`, with the relations `[e] = [f]` for equivalent `e` and `f` and `[e ⊕ f] = [e] + [f]`.

It is the group completion of the monoid of the isomorphism classes, under the direct sum, of
the finitely generated projective `R`-modules with a compatible action of `G` that are direct
summands of a module `R ⊗ V` for a finite-dimensional continuous representation `V` of `G`.
For a unital `C^*`-algebra with a continuous action of a compact group these are all such
modules, and by the theorem of Green and Julg the group is `K_0` of the crossed product.  For
the trivial action on `ℂ` it is the representation ring `R(G)`, the equivariant `K`-theory of a
point, and for the trivial group it is `K_0(R)`.

See more: standard textbooks
Convention: modules are given by equivariant idempotent matrices over `R`, with a continuous representation of `G` on the index space; the group is generated by their classes, with the relations of isomorphism and direct sum; for a compact group acting on a unital `C^*`-algebra this is the group of Green and Julg, `K_0` of the crossed product. -/
def equivariantK0 (α : G →* (R →ₐ[ℂ] R)) : Type _ :=
  FreeAbelianGroup (EquivariantIdempotent α) ⧸ equivariantK0Relations α

namespace equivariantK0

variable {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}

instance : AddCommGroup (equivariantK0 α) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (EquivariantIdempotent α) ⧸ _))

/-- The class `[e]` in `K_0^G(R)` of an equivariant idempotent. -/
def of (P : EquivariantIdempotent α) : equivariantK0 α :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

theorem of_eq_of_equivalent {P Q : EquivariantIdempotent α} (h : P.Equivalent Q) : of P = of Q :=
  (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.subset_closure (Or.inl ⟨P, Q, h, rfl⟩))

theorem of_sum (P Q : EquivariantIdempotent α) : of (P.sum Q) = of P + of Q := by
  have h : of (P.sum Q) - of P - of Q = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, Q, rfl⟩))
  rwa [sub_sub, sub_eq_zero] at h

/-- The homomorphism from `K_0^G(R)` to an abelian group `A` given by a function `φ` on the
equivariant idempotents that takes equal values on equivalent ones and takes direct sums to
sums: it sends the class `[e]` to `φ e`. -/
def lift {A : Type*} [AddCommGroup A] (φ : EquivariantIdempotent α → A)
    (hφ : ∀ P Q : EquivariantIdempotent α, P.Equivalent Q → φ P = φ Q)
    (hsum : ∀ P Q : EquivariantIdempotent α, φ (P.sum Q) = φ P + φ Q) : equivariantK0 α →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift φ) (by
    rw [equivariantK0Relations, AddSubgroup.closure_le]
    rintro x (⟨P, Q, h, rfl⟩ | ⟨P, Q, rfl⟩)
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
        hφ P Q h, sub_self]
    · simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
        hsum, add_sub_cancel_left, sub_self])

@[simp]
theorem lift_of {A : Type*} [AddCommGroup A] (φ : EquivariantIdempotent α → A)
    (hφ : ∀ P Q : EquivariantIdempotent α, P.Equivalent Q → φ P = φ Q)
    (hsum : ∀ P Q : EquivariantIdempotent α, φ (P.sum Q) = φ P + φ Q)
    (P : EquivariantIdempotent α) : lift φ hφ hsum (of P) = φ P :=
  FreeAbelianGroup.lift_apply_of φ P

/-- The homomorphism `K_0^G(R) → K_0^G(S)` induced by an equivariant map `f : R → S` of
algebras, taking the class of a matrix `e` to the class of the matrix `f(e)`. -/
def map (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (α g r) = β g (f r)) :
    equivariantK0 α →+ equivariantK0 β :=
  lift (fun P => of (P.map f hf))
    (by
      rintro P Q ⟨u, v, hvu, huv, hu, hv⟩
      have hc : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ),
          (M.map (algebraMap ℂ R)).map f = M.map (algebraMap ℂ S) := by
        intro n M
        ext i j
        simp only [map_apply, AlgHom.commutes]
      refine of_eq_of_equivalent ⟨u.map f, v.map f, ?_, ?_, ?_, ?_⟩
      · change v.map f * u.map f = P.matrix.map f
        rw [← Matrix.map_mul, hvu]
      · change u.map f * v.map f = Q.matrix.map f
        rw [← Matrix.map_mul, huv]
      · intro g
        have h := congrArg (fun M : Matrix (Fin Q.rank) (Fin P.rank) R => M.map f) (hu g)
        have hα : (u.map (α g)).map f = (u.map f).map (β g) := by
          ext i j
          simp only [map_apply, hf]
        simp only [Matrix.map_mul, hα, hc] at h
        exact h
      · intro g
        have h := congrArg (fun M : Matrix (Fin P.rank) (Fin Q.rank) R => M.map f) (hv g)
        have hα : (v.map (α g)).map f = (v.map f).map (β g) := by
          ext i j
          simp only [map_apply, hf]
        simp only [Matrix.map_mul, hα, hc] at h
        exact h)
    (by
      intro P Q
      rw [← of_sum]
      congr 1
      simp only [EquivariantIdempotent.map, EquivariantIdempotent.sum, reindex_apply,
        ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero f)]
      rfl)

end equivariantK0

end KTheory
