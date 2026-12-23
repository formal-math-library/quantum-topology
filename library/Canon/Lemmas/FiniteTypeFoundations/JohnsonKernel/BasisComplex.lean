/-
Partial bases of a lattice.
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Primitive vectors and partial bases

Primitive vectors, pairs and triples of a `ℤ`-module that are part of a basis, described by dual
functionals, with the changes of them by signs and multiples.

## Main results

* `FiniteTypeFoundations.BasisComplex.IsBasisPair.smul_add`: changing a pair.
* `FiniteTypeFoundations.BasisComplex.IsBasisTriple.smul_add`: changing a triple.
-/

namespace FiniteTypeFoundations.BasisComplex

variable {M : Type*} [AddCommGroup M]

/-- A vector is primitive: some functional takes the value `1` on it. -/
def IsPrimitive (v : M) : Prop :=
  ∃ f : M →ₗ[ℤ] ℤ, f v = 1

/-- Two vectors are part of a basis: some two functionals are dual to them. -/
def IsBasisPair (u v : M) : Prop :=
  ∃ f g : M →ₗ[ℤ] ℤ, (f u = 1 ∧ f v = 0) ∧ g u = 0 ∧ g v = 1

/-- Three vectors are part of a basis: some three functionals are dual to them. -/
def IsBasisTriple (u v w : M) : Prop :=
  ∃ f g h : M →ₗ[ℤ] ℤ, (f u = 1 ∧ f v = 0 ∧ f w = 0) ∧ (g u = 0 ∧ g v = 1 ∧ g w = 0) ∧
    h u = 0 ∧ h v = 0 ∧ h w = 1

theorem IsPrimitive.neg {v : M} (h : IsPrimitive v) : IsPrimitive (-v) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨-f, by simp [hf]⟩

theorem IsBasisPair.symm {u v : M} (h : IsBasisPair u v) : IsBasisPair v u := by
  obtain ⟨f, g, hf, hg, hg'⟩ := h
  exact ⟨g, f, ⟨hg', hg⟩, hf.2, hf.1⟩

theorem IsBasisPair.primitive_left {u v : M} (h : IsBasisPair u v) : IsPrimitive u :=
  let ⟨f, _, hf, _⟩ := h
  ⟨f, hf.1⟩

theorem IsBasisPair.primitive_right {u v : M} (h : IsBasisPair u v) : IsPrimitive v :=
  h.symm.primitive_left

/-- The second vector of a pair may be changed by a multiple of the first and a sign. -/
theorem IsBasisPair.smul_add {u v : M} (h : IsBasisPair u v) {b : ℤ} (hb : IsUnit b) (a : ℤ) :
    IsBasisPair u (a • u + b • v) := by
  obtain ⟨f, g, ⟨hfu, hfv⟩, hgu, hgv⟩ := h
  have hbb := Int.isUnit_mul_self hb
  refine ⟨f - (a * b) • g, b • g, ⟨by simp [hfu, hgu], ?_⟩, by simp [hgu], ?_⟩
  · simp [hfu, hfv, hgu, hgv]
    linear_combination -a * hbb
  · simp [hgu, hgv, hbb]

theorem IsBasisPair.neg_right {u v : M} (h : IsBasisPair u v) : IsBasisPair u (-v) := by
  simpa using h.smul_add (isUnit_one.neg : IsUnit (-1 : ℤ)) 0

theorem IsBasisTriple.pair_left {u v w : M} (h : IsBasisTriple u v w) : IsBasisPair u v :=
  let ⟨f, g, _, hf, hg, _⟩ := h
  ⟨f, g, ⟨hf.1, hf.2.1⟩, hg.1, hg.2.1⟩

theorem IsBasisTriple.rotate {u v w : M} (h : IsBasisTriple u v w) : IsBasisTriple v w u := by
  obtain ⟨f, g, k, ⟨f1, f2, f3⟩, ⟨g1, g2, g3⟩, k1, k2, k3⟩ := h
  exact ⟨g, k, f, ⟨g2, g3, g1⟩, ⟨k2, k3, k1⟩, f2, f3, f1⟩

theorem IsBasisTriple.swap_right {u v w : M} (h : IsBasisTriple u v w) :
    IsBasisTriple u w v := by
  obtain ⟨f, g, k, ⟨f1, f2, f3⟩, ⟨g1, g2, g3⟩, k1, k2, k3⟩ := h
  exact ⟨f, k, g, ⟨f1, f3, f2⟩, ⟨k1, k3, k2⟩, g1, g3, g2⟩

/-- The second vector of a triple may be changed by a multiple of the first and a sign. -/
theorem IsBasisTriple.smul_add {u v w : M} (h : IsBasisTriple u v w) {b : ℤ} (hb : IsUnit b)
    (a : ℤ) : IsBasisTriple u (a • u + b • v) w := by
  obtain ⟨f, g, k, ⟨f1, f2, f3⟩, ⟨g1, g2, g3⟩, k1, k2, k3⟩ := h
  have hbb := Int.isUnit_mul_self hb
  refine ⟨f - (a * b) • g, b • g, k, ⟨by simp [f1, g1], ?_, by simp [f3, g3]⟩,
    ⟨by simp [g1], ?_, by simp [g3]⟩, k1, by simp [k1, k2], k3⟩
  · simp [f1, f2, g1, g2]
    linear_combination -a * hbb
  · simp [g1, g2, hbb]

/-- A primitive vector on which `l` vanishes forms a pair with a vector on which it is `1`. -/
theorem IsPrimitive.pair {v e : M} {l : M →ₗ[ℤ] ℤ} (hv : IsPrimitive v) (hlv : l v = 0)
    (hle : l e = 1) : IsBasisPair e v := by
  obtain ⟨f, hf⟩ := hv
  exact ⟨l, f - f e • l, ⟨hle, hlv⟩, by simp [hle], by simp [hf, hlv]⟩

/-- A pair on which `l` vanishes forms a triple with a vector on which it is `1`. -/
theorem IsBasisPair.triple {u v e : M} {l : M →ₗ[ℤ] ℤ} (h : IsBasisPair u v) (hu : l u = 0)
    (hv : l v = 0) (hle : l e = 1) : IsBasisTriple u v e := by
  obtain ⟨f, g, ⟨f1, f2⟩, g1, g2⟩ := h
  exact ⟨f - f e • l, g - g e • l, l, ⟨by simp [f1, hu], by simp [f2, hv], by simp [hle]⟩,
    ⟨by simp [g1, hu], by simp [g2, hv], by simp [hle]⟩, hu, hv, hle⟩

end FiniteTypeFoundations.BasisComplex
