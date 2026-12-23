/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Basis.Defs
import Canon.Lemmas.Cluster.Scattering.PrincipalData

/-!
# Integral points in the dual basis

Let a lattice `N` have the basis `e`, and let the sublattice `N°` have the basis `d i • e i`.  The
points of `M° = Hom(N°, ℤ)` have coordinates in the basis `f` dual to that of `N°`.  All multiples
`D • e i` by `D = multiplierLcm d` lie in `N°`, so a point is also given by its values there.

See more: Gross, Hacking, Keel and Kontsevich, *Canonical bases for cluster algebras*, Appendix A.

## Main result

* `Cluster.exists_sum_coord_apply_eq_dualBasisPoint`: these values are `dualBasisPoint`.
-/

namespace Cluster

/-- **The point with the coordinates `g` in the dual basis.**  The linear form `∑ g i • f i` on `N°`
has the value `dualBasisPoint d g i` at `D • e i`. -/
theorem exists_sum_coord_apply_eq_dualBasisPoint {ι N : Type*} [Fintype ι] [AddCommGroup N]
    (e : Module.Basis ι ℤ N) {d : ι → ℕ+} {N₀ : Submodule ℤ N} (b : Module.Basis ι ℤ N₀)
    (hb : ∀ i, (b i : N) = (d i : ℕ) • e i) (g : ι → ℤ) (i : ι) :
    ∃ h : multiplierLcm d • e i ∈ N₀,
      (∑ j, g j • b.coord j) ⟨multiplierLcm d • e i, h⟩ = dualBasisPoint d g i := by
  have h : multiplierLcm d • e i = ((multiplierLcm d / d i) • b i : N₀) := by
    rw [Submodule.coe_smul_of_tower, hb, smul_smul,
      Nat.div_mul_cancel (coe_dvd_multiplierLcm d i)]
  have h' : (⟨multiplierLcm d • e i, h ▸ Subtype.property _⟩ : N₀) =
      (multiplierLcm d / d i) • b i := Subtype.ext h
  classical
  refine ⟨h ▸ Subtype.property _, ?_⟩
  rw [h', map_nsmul, dualBasisPoint, nsmul_eq_mul]
  simp [Finsupp.single_apply]

end Cluster
