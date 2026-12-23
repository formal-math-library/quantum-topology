/-
Lagrangian lattices of a Tate space as Lagrangian subspaces of a quadratic space.
-/
import Canon.Lemmas.ComplementaryLemmas.Clifford.Parity
import Canon.LinearAlgebra.TateVectorSpace.TateLagrangian

/-!
# Tate spaces as quadratic spaces

In a Tate space with a non-degenerate symmetric form the Lagrangian lattices are Lagrangian
subspaces of the quadratic space, any two of them are commensurable, and the elements of the
orthogonal group are isometries.

## Main results

* `ComplementaryLemmas.finiteDimensional_quotient`: commensurability of a bounded and an open subspace.
* `ComplementaryLemmas.isLagrangian_toQuadraticMap`: Lagrangian subspaces.
* `ComplementaryLemmas.orthogonalIsometry`: the isometry of an element of the orthogonal group.
-/

open Module CliffordAlgebra QuadraticMap

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]

namespace ComplementaryLemmas

/-- **Commensurability.**  A bounded subspace is, up to finite dimension, contained in every open
subspace. -/
theorem finiteDimensional_quotient {L N : Submodule k V} (hL : L.IsBounded)
    (hN : IsOpen (N : Set V)) : FiniteDimensional k (L ⧸ N.comap L.subtype) := by
  obtain ⟨S, hS⟩ := hL N hN
  let f : L →ₗ[k] V ⧸ N := N.mkQ ∘ₗ L.subtype
  have hf : LinearMap.range f ≤ Submodule.span k (N.mkQ '' S) := by
    rintro _ ⟨x, rfl⟩
    have h := Submodule.mem_map_of_mem (f := N.mkQ) (hS x.2)
    rwa [Submodule.map_sup, N.mkQ_map_self, bot_sup_eq, Submodule.map_span] at h
  have : FiniteDimensional k (Submodule.span k (N.mkQ '' S)) :=
    FiniteDimensional.span_of_finite k (S.finite_toSet.image _)
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hf
  have hk : LinearMap.ker f = N.comap L.subtype := by rw [LinearMap.ker_comp, N.ker_mkQ]
  rw [← hk]
  exact f.quotKerEquivRange.symm.finiteDimensional

variable [IsTopologicalAddGroup V] [Invertible (2 : k)] (Q : TateOrthogonalForm k V)

/-- The polar form of `v ↦ (v, v)` is twice the symmetric form. -/
theorem polar_toQuadraticMap (v w : V) :
    polar (LinearMap.BilinMap.toQuadraticMap Q.form) v w = 2 * Q.form v w := by
  rw [LinearMap.BilinMap.polar_toQuadraticMap, ← Q.isSymm.eq w v, two_mul]

variable {Q}

/-- A Lagrangian subspace of a Tate space is a Lagrangian subspace of the quadratic space. -/
theorem isLagrangian_toQuadraticMap {L : Submodule k V} (hL : Q.IsLagrangian L) :
    QuadraticForm.IsLagrangian (LinearMap.BilinMap.toQuadraticMap Q.form) L := by
  have h2 : (2 : k) ≠ 0 := (isUnit_of_invertible 2).ne_zero
  constructor
  · intro x hx
    exact LinearMap.BilinForm.mem_orthogonal_iff.1 (hL.ge hx) x hx
  · refine Eq.trans ?_ hL
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, polarBilin_apply_apply, polar_toQuadraticMap,
      mul_eq_zero, h2, false_or]

/-- An element of the orthogonal group of a Tate space, as an isometry of the quadratic space. -/
def orthogonalIsometry (g : Q.orthogonalGroup) :
    (LinearMap.BilinMap.toQuadraticMap Q.form).IsometryEquiv
      (LinearMap.BilinMap.toQuadraticMap Q.form) :=
  { g.1.toLinearEquiv with map_app' := fun v => g.2 v v }

end ComplementaryLemmas
