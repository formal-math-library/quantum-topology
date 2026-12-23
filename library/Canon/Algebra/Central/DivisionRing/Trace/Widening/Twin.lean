import Canon.Algebra.Central.DivisionRing.Trace
import Canon.CategoryTheory.Monoidal.Frobenius.Canonical

namespace LinearMap

/-- `(A, τ)` is symmetric Frobenius exactly when `A` is finite-dimensional and `τ` is a
nondegenerate trace (`IsAlgebraTrace τ` and every nonzero `a` has some `b` with `τ (a b) ≠ 0`).
Catalogue: qt-def-symmetric-frobenius-algebra. -/
theorem isSymmetricFrobenius_iff_isNondegenerateTrace {k A : Type*} [Field k] [Ring A]
    [Algebra k A] (τ : A →ₗ[k] k) :
    τ.IsSymmetricFrobenius ↔ FiniteDimensional k A ∧ τ.IsNondegenerateTrace := by
  constructor
  · intro h
    refine ⟨h.finiteDimensional, h.map_mul_comm, fun a ha => ?_⟩
    by_contra hb
    exact ha (h.nondegenerate a fun b => by_contra fun hab => hb ⟨b, hab⟩)
  · rintro ⟨hfd, hsymm, hnd⟩
    refine ⟨hfd, hsymm, fun a ha => ?_⟩
    by_contra ha0
    obtain ⟨b, hb⟩ := hnd a ha0
    exact hb (ha b)

end LinearMap
