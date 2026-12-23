import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Homogeneous parts of the differential and of multiples

Taking homogeneous parts commutes with the differential, up to the shift of the degree by one, and
with scalars of degree zero; an element has only finitely many nonzero parts.

## Main results

* `DerivedGeometry.DGModule.component_d`;
* `DerivedGeometry.DGModule.component_smul_zero`;
* `DerivedGeometry.DGModule.exists_component_eq_zero`.
-/

universe u v

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A)

/-- The part of degree `n` of a differential is the differential of that of degree `n + 1`. -/
theorem component_d (n : ℤ) (x : M.carrier) :
    M.component n (M.d x) = M.d (M.component (n + 1) x) := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hmem m y hy =>
    rcases eq_or_ne m (n + 1) with rfl | h
    · have hd := M.d_mem hy
      rw [add_sub_cancel_right] at hd
      rw [M.component_of_mem hy, M.component_of_mem hd]
    · rw [M.component_of_mem_ne hy h, M.component_of_mem_ne (M.d_mem hy) (by omega), map_zero]
  | hadd y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

/-- Scalars of degree zero commute with taking parts. -/
theorem component_smul_zero {a : A.carrier} (ha : a ∈ A.deg 0) (n : ℤ) (x : M.carrier) :
    M.component n (a • x) = a • M.component n x := by
  induction x using DGModule.induction_on with
  | h₀ => simp
  | hmem m y hy =>
    have hay : a • y ∈ M.deg m := by simpa using M.smul_mem ha hy
    rcases eq_or_ne m n with rfl | h
    · rw [M.component_of_mem hy, M.component_of_mem hay]
    · rw [M.component_of_mem_ne hy h, M.component_of_mem_ne hay h, smul_zero]
  | hadd y z hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

/-- Outside a bounded range of degrees the parts of an element vanish. -/
theorem exists_component_eq_zero (x : M.carrier) :
    ∃ a b : ℤ, ∀ n, n < a ∨ b < n → M.component n x = 0 := by
  induction x using DGModule.induction_on with
  | h₀ => exact ⟨0, 0, fun _ _ => map_zero _⟩
  | hmem m y hy => exact ⟨m, m, fun n hn => M.component_of_mem_ne hy (by omega)⟩
  | hadd y z hy hz =>
    obtain ⟨a, b, hy⟩ := hy
    obtain ⟨a', b', hz⟩ := hz
    exact ⟨min a a', max b b', fun n hn => by
      rw [map_add, hy n (by omega), hz n (by omega), add_zero]⟩

end DerivedGeometry.DGModule
