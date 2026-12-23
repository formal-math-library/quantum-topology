import Canon.Lemmas.Cluster.ToricFrameCriterion
import Canon.Lemmas.Cluster.Mutation

/-!
# Toric frames from quantum seeds

Everything here is a helper for proofs; no notion of the library is defined in this file.

The monomials of a quantum seed in the skew field of fractions of a quantum torus form a toric
frame as soon as the lattice of the quantum torus with its form is isomorphic to the lattice of
exponents with the form of the compatibility matrix. The exponent map of a mutation is an
involution of the lattice of exponents, so the monomials of a mutated seed form a toric frame
again.

## Main definitions and results

* `Cluster.QuantumSeed.isToricFrame`: the monomials of a quantum seed form a toric frame.
* `Cluster.QuantumSeed.mutEEquiv`: the exponent map of a mutation as an isomorphism of
  lattices.
* `Cluster.QuantumSeed.isToricFrame_mutM`: the frame of the mutated seed is a toric frame.
-/

namespace Cluster

namespace QuantumSeed

open Skein Matrix

variable {R : Type*} [CommRing R] {v : Rˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ex : Finset ι}

section Exponent

variable {F : Type*} [DivisionRing F] [Algebra R F]

/-- The exponent map of a mutation is additive. -/
theorem mutE_add (S : QuantumSeed v F ex) (i : ex) (α β : ι → ℤ) :
    S.mutE i (α + β) = S.mutE i α + S.mutE i β := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, S.mutE_apply_self]
    ring
  · simp only [Pi.add_apply, S.mutE_apply_of_ne i _ hj]
    ring

/-- The exponent map of a mutation is an involution. -/
theorem mutE_mutE (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) :
    S.mutE i (S.mutE i α) = α := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [S.mutE_apply_self, S.mutE_apply_self, neg_neg]
  · rw [S.mutE_apply_of_ne i _ hj, S.mutE_apply_of_ne i _ hj, S.mutE_apply_self]
    ring

/-- The exponent map of a mutation, as an isomorphism of the lattice of exponents. -/
def mutEEquiv (S : QuantumSeed v F ex) (i : ex) : (ι → ℤ) ≃+ (ι → ℤ) where
  toFun := S.mutE i
  invFun := S.mutE i
  left_inv := S.mutE_mutE i
  right_inv := S.mutE_mutE i
  map_add' := S.mutE_add i

/-- The isomorphism of lattices given by the exponent map of a mutation is that map. -/
@[simp]
theorem mutEEquiv_apply (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) :
    S.mutEEquiv i α = S.mutE i α :=
  rfl

end Exponent

variable [IsDomain R] {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ}

/-- The monomials of a quantum seed in the skew field of fractions of a quantum torus form a
toric frame, when an isomorphism of lattices carries the form of the compatibility matrix to
the form of the quantum torus. -/
theorem isToricFrame (S : QuantumSeed v (QuantumTorus.FractionField R v ω) ex)
    (η : (ι → ℤ) ≃+ L) (hη : ∀ c d, ω (η c) (η d) = S.form c d) : IsToricFrame v ω S.M :=
  isToricFrame_of_mul η (fun c d => by rw [hη]; exact S.M_mul c d) S.M_linearIndependent
    S.M_fractions

/-- The frame of the mutation of a quantum seed in the skew field of fractions of a quantum
torus is a toric frame, when an isomorphism of lattices carries the form of the compatibility
matrix to the form of the quantum torus. -/
theorem isToricFrame_mutM (S : QuantumSeed v (QuantumTorus.FractionField R v ω) ex) (i : ex)
    (η : (ι → ℤ) ≃+ L) (hη : ∀ c d, ω (η c) (η d) = S.form c d) :
    IsToricFrame v ω (S.mutM i) :=
  isToricFrame_of_mul ((S.mutEEquiv i).trans η)
    (fun c d => by
      rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hη]
      exact S.mutM_mul i c d)
    (S.mutM_linearIndependent i) (S.mutM_fractions i)

end QuantumSeed

end Cluster
