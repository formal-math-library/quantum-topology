/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Monomial

/-!
# The shears of a mutation in the coordinates of `M°`

In the coordinates of `M°` the mutation at `k` of exponents is on each side `e` of the hyperplane
of `e k` the shear by the positive parts of `e` times the column `k` of the exchange matrix. It is
linear.

## Main definitions

* `Cluster.shearHom`: the shear as a homomorphism.

## Main statements

* `Cluster.shearPoint_sum`;
* `Cluster.shearPoint_single`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

variable {ι : Type*} [DecidableEq ι] {ex : Finset ι}

/-- The shear of the coordinates as a homomorphism. -/
def shearHom {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) : (ι → R) →+ ι → R :=
  AddMonoidHom.mk' (shearPoint k c) (shearPoint_add k c)

/-- The shear of a combination is the combination of the shears. -/
theorem shearPoint_sum [Fintype ι] {R : Type*} [CommRing R] (k : ι) (c : ι → ℕ) (a : ι → R)
    (v : ι → ι → R) :
    shearPoint k c (∑ i, a i • v i) = ∑ i, a i • shearPoint k c (v i) := by
  rw [show shearPoint k c (∑ i, a i • v i) = shearHom k c (∑ i, a i • v i) from rfl, map_sum]
  exact Finset.sum_congr rfl fun i _ => shearPoint_smul k c (a i) (v i)

/-- A unit vector at another index is fixed by a shear. -/
theorem shearPoint_single {R : Type*} [CommRing R] {k i : ι} (hik : i ≠ k) (c : ι → ℕ) (r : R) :
    shearPoint k c (Pi.single i r) = Pi.single i r := by
  funext j
  rcases eq_or_ne j k with rfl | h
  · simp [Pi.single_eq_of_ne hik.symm]
  · simp [shearPoint_of_ne h, Pi.single_eq_of_ne hik.symm]

end Cluster
