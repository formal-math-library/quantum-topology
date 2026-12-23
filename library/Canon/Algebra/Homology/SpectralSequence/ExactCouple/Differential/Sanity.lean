/-
Tests for the differential of an exact couple.
-/
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Differential
import Canon.Algebra.Homology.SpectralSequence.ExactCouple.Defs.Sanity

/-!
# Tests for `ExactCouple.differential`

* on elements `d e = j (k e)`; `d ∘ d = 0`, `d ∘ j = 0` and `k ∘ d = 0`;
* `d = 0` exactly when `k` takes its values in `i(D) = Ker j`; so `d = 0` when `k = 0` or
  `j = 0`, and when `i = 0` it is zero only if `E = 0`;
* values: in the couple `split ℤ ℤ` (`D = ℤ`, `E = ℤ × ℤ`, `i = 0`, `j x = (x, 0)`,
  `k (x, y) = y`) the differential is `(x, y) ↦ (y, 0)`, which is not zero; in the Bockstein
  couple it is zero.
-/

namespace ExactCoupleDifferentialSanity

open CategoryTheory ExactCoupleSanity

universe u v

section General

variable {R : Type u} [Ring R] (C : ExactCouple.{u, v} R)

/-- On elements: `d e = j (k e)`. -/
theorem differential_apply (e : C.E) : C.differential.hom e = C.j.hom (C.k.hom e) :=
  rfl

/-- `d ∘ d = 0`, on elements. -/
theorem differential_differential (e : C.E) :
    C.differential.hom (C.differential.hom e) = 0 :=
  (congrArg (fun f : C.E ⟶ C.E => f.hom e) C.differential_comp_differential).trans rfl

/-- `d ∘ j = 0`: every element `j x` is a cycle. -/
theorem differential_j (x : C.D) : C.differential.hom (C.j.hom x) = 0 :=
  (congrArg C.j.hom (C.exact_jk.apply_apply_eq_zero x)).trans (map_zero _)

/-- `k ∘ d = 0`. -/
theorem k_differential (e : C.E) : C.k.hom (C.differential.hom e) = 0 :=
  C.exact_jk.apply_apply_eq_zero (C.k.hom e)

/-- The differential vanishes exactly when `k` takes its values in `i(D) = Ker j`. -/
theorem differential_eq_zero_iff :
    C.differential = 0 ↔ ∀ e, C.k.hom e ∈ LinearMap.range C.i.hom := by
  constructor
  · intro h e
    have he : C.j.hom (C.k.hom e) = 0 :=
      (differential_apply C e).symm.trans (by rw [h]; rfl)
    exact (C.exact_ij _).1 he
  · intro h
    ext e
    obtain ⟨x, hx⟩ := h e
    show C.j.hom (C.k.hom e) = 0
    rw [← hx]
    exact C.exact_ij.apply_apply_eq_zero x

/-- If `k = 0` or `j = 0` then `d = 0`. -/
theorem differential_eq_zero (h : C.k = 0 ∨ C.j = 0) : C.differential = 0 := by
  rcases h with h | h
  · exact (congrArg (· ≫ C.j) h).trans Limits.zero_comp
  · exact (congrArg (C.k ≫ ·) h).trans Limits.comp_zero

/-- If `i = 0` then `d = 0` only when `E = 0`: then `j` is injective and `k` is onto `D`, which
is `0` as soon as `k` takes its values in `i(D) = 0`. -/
theorem subsingleton_of_differential_eq_zero (hi : C.i = 0) (hd : C.differential = 0) :
    Subsingleton C.E := by
  have hk : ∀ e, C.k.hom e = 0 := fun e => by
    obtain ⟨x, hx⟩ := (differential_eq_zero_iff C).1 hd e
    rw [← hx, hi]
    rfl
  have h0 : ∀ e : C.E, e = 0 := fun e => by
    obtain ⟨x, rfl⟩ := (C.exact_jk e).1 (hk e)
    obtain ⟨e', rfl⟩ := (C.exact_ki x).1 (by rw [hi]; rfl)
    rw [hk e', map_zero]
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

end General

section Examples

/-- In the couple `split ℤ ℤ` the differential is `(x, y) ↦ (y, 0)`. -/
theorem split_differential_apply (x y : ℤ) :
    (split ℤ ℤ).differential.hom ((x, y) : ℤ × ℤ) = ((y, 0) : ℤ × ℤ) :=
  rfl

/-- The differential of the couple `split ℤ ℤ` is not zero. -/
theorem split_differential_ne_zero : (split ℤ ℤ).differential ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : (split ℤ ℤ).E ⟶ (split ℤ ℤ).E => f.hom ((0, 1) : ℤ × ℤ)) h
  have h2 : ((1 : ℤ), (0 : ℤ)) = 0 := h1
  exact one_ne_zero (congrArg Prod.fst h2)

/-- Over the noncommutative ring of `2 × 2` integer matrices: the differential of the couple
`split` on the ring itself sends `(x, y)` to `(y, 0)`. -/
theorem split_matrix_differential_apply (x y : Matrix (Fin 2) (Fin 2) ℤ) :
    (split (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)).differential.hom (x, y) =
      (y, 0) :=
  rfl

/-- In the Bockstein couple `k = 0`, so the differential is zero. -/
theorem bockstein_differential : bockstein.differential = 0 :=
  differential_eq_zero _ (Or.inl rfl)

end Examples

end ExactCoupleDifferentialSanity
