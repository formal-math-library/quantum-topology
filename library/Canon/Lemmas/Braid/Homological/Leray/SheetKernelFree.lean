import Canon.Lemmas.Braid.Homological.Leray.SheetKernelStrip
import Canon.Lemmas.Braid.Homological.Leray.StripLatticeFree

/-!
# The combinations of sheets form a free module

Let the plane carry `n` real punctures.  The group `Braid.Leray.sheetKernel n` of the
combinations of sheets of the Lawrence–Krammer cover over the pairs of chambers that die over
the larger pieces is isomorphic to the free module of rank `n (n - 1) / 2` over the ring `Λ` of
Laurent polynomials in `q` and `t`, where `q` acts by the covering transformation `q` and `t` by
the opposite of the covering transformation `t`.  This is the algebra behind the freeness of the
second homology of the Lawrence–Krammer cover (Bigelow, Theorem 4.1).

## Main results

* `Braid.Leray.exists_equiv_sheetKernel`: the isomorphism, composed of the identification of
  `sheetKernel n` with the lattice of the pairs of strips
  (`Braid.Leray.exists_addEquiv_stripLattice_sheetKernel`) and of the freeness of that lattice
  (`Braid.Leray.nonempty_linearEquiv_stripLattice`).
-/

namespace Braid

namespace Leray

/-- The group `sheetKernel n` is isomorphic to the free module of rank `n.choose 2` over the ring
of Laurent polynomials in `q` and `t`, by an additive isomorphism that carries the multiplication
by `q` to the covering transformation `q` and the multiplication by `t` to the opposite of the
covering transformation `t`. -/
theorem exists_equiv_sheetKernel (n : ℕ) :
    ∃ Φ : (Fin (n.choose 2) → MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) ≃+ sheetKernel n,
      (∀ x, (Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
          (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) • x) : Sheet n →₀ ℤ) =
        (Φ x : Sheet n →₀ ℤ).mapDomain Sheet.shift) ∧
      ∀ x, (Φ (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
          (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) • x) : Sheet n →₀ ℤ) =
        -(Φ x : Sheet n →₀ ℤ).mapDomain Sheet.swap := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stripLattice n
  exact exists_addEquiv_sheetKernel_of_linearEquiv n e

end Leray

end Braid
