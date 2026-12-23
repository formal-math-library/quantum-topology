import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
# An algebra that is not isomorphic to its opposite

The matrices with three rows and columns over the field with two elements that vanish outside the
diagonal and the first column form an algebra without antiautomorphisms. The matrix unit `e` of the
first corner has `r e = r` for every `r` of square zero, and `e y e` is `0` or `e` for every `y`.
No element has these two properties with the multiplication reversed.
-/

namespace Matrix

/-- The matrices over `𝔽₂` that vanish outside the diagonal and the first column. -/
def columnAlgebra : Subalgebra (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) where
  carrier := {M | ∀ i j, i ≠ j → j ≠ 0 → M i j = 0}
  mul_mem' {M N} hM hN i j hij hj := by
    rw [mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      rw [hM i k hij hj, zero_mul]
    · rw [hN k j hk hj, mul_zero]
  add_mem' {M N} hM hN i j hij hj := by rw [add_apply, hM i j hij hj, hN i j hij hj, add_zero]
  algebraMap_mem' r i j hij _ := by rw [algebraMap_eq_diagonal, diagonal_apply_ne _ hij]

/-- The matrix units that lie in the algebra. -/
def columnAlgebraUnit (i j : Fin 3) (h : i = j ∨ j = 0) : columnAlgebra :=
  ⟨single i j 1, fun a b hab hb => by
    rw [single_apply]
    rcases h with rfl | rfl
    · exact if_neg fun h => hab (h.1.symm.trans h.2)
    · exact if_neg fun h => hb h.2.symm⟩

/-- The algebra has no antiautomorphism. -/
theorem not_exists_antiautomorphism :
    ¬ ∃ e : columnAlgebra ≃ columnAlgebra, ∀ s t, e (s * t) = e t * e s := by
  rintro ⟨e, he⟩
  have h0 : e 0 = 0 := by
    have := he 0 (e.symm 0)
    rwa [zero_mul, e.apply_symm_apply, zero_mul] at this
  let u : columnAlgebra := columnAlgebraUnit 0 0 (.inl rfl)
  have hu : ∀ r : columnAlgebra, r * r = 0 → r * u = r := fun r hr => by
    ext i j
    change (r.1 * single 0 0 1 : Matrix _ _ _) i j = r.1 i j
    by_cases hj : j = 0
    · rw [hj, mul_single_apply_same, mul_one]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hj]
      by_cases hij : i = j
      · have h : (r.1 * r.1) j j = 0 := congrFun (congrFun (congrArg Subtype.val hr) j) j
        rw [mul_apply, Finset.sum_eq_single j (fun k _ hk => by rw [r.2 k j hk hj, mul_zero])
          fun h => (h (Finset.mem_univ j)).elim] at h
        rw [hij, (by decide : ∀ a : ZMod 2, a * a = 0 → a = 0) _ h]
      · exact (r.2 i j hij hj).symm
  have hv : ∀ y : columnAlgebra, u * y * u = 0 ∨ u * y * u = u := fun y => by
    have h : (u * y * u).1 = single 0 0 (y.1 0 0) := by
      change single 0 0 1 * y.1 * single 0 0 1 = _
      rw [single_mul_mul_single, one_mul, mul_one]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y.1 0 0) with h' | h'
    · exact .inl (Subtype.ext (by rw [h, h', single_zero]; rfl))
    · exact .inr (Subtype.ext (by rw [h, h']; rfl))
  have hx : ∀ r : columnAlgebra, r * r = 0 → e u * r = r := fun r hr => by
    have : e.symm r * e.symm r = 0 := e.injective (by
      rw [he, e.apply_symm_apply, hr, h0])
    have h := congrArg e (hu _ this)
    rwa [he, e.apply_symm_apply] at h
  have hy : ∀ y : columnAlgebra, e u * (y * e u) = 0 ∨ e u * (y * e u) = e u := fun y => by
    have h : e (u * e.symm y * u) = e u * (y * e u) := by rw [he, he, e.apply_symm_apply]
    rw [← h]
    exact (hv (e.symm y)).imp (fun h => by rw [h, h0]) fun h => by rw [h]
  have hd : ∀ i, i ≠ 0 → (e u).1 i i = 1 := fun i hi => by
    have h := hx (columnAlgebraUnit i 0 (.inr rfl)) (Subtype.ext (by
      change single i 0 1 * single i 0 1 = _
      rw [single_mul_single_of_ne _ _ _ _ hi.symm]
      rfl))
    have h' := congrFun (congrFun (congrArg Subtype.val h) i) 0
    change ((e u).1 * single i 0 1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i 0 = single i 0 1 i 0 at h'
    rwa [mul_single_apply_same, mul_one, single_apply_same] at h'
  have hm : ∀ i j, (e u * (columnAlgebraUnit 1 1 (.inl rfl) * e u)).1 i j =
      (e u).1 i 1 * (e u).1 1 j := fun i j => by
    change ((e u).1 * (single 1 1 1 * (e u).1) : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j = _
    rw [← Matrix.mul_assoc, mul_apply, Finset.sum_eq_single 1 (fun k _ hk => by
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]) fun h => (h (Finset.mem_univ 1)).elim,
      mul_single_apply_same, mul_one]
  rcases hy (columnAlgebraUnit 1 1 (.inl rfl)) with h | h
  · have h' := hm 1 1
    rw [h, hd 1 (by decide)] at h'
    exact absurd h' (by decide)
  · have h' := hm 2 2
    rw [h, hd 2 (by decide), (e u).2 2 1 (by decide) (by decide), zero_mul] at h'
    exact absurd h' (by decide)

end Matrix
