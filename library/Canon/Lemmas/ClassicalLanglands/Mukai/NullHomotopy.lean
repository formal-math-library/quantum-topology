import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Lifting and null-homotopies up to a scalar for complexes of projective modules

For a complex `C` of projective modules which vanishes above degree `t`, a map out of the top
degree lifts downwards to a chain map into a complex that is exact below `t`, and a chain map is
null-homotopic, up to a power of `a`, as soon as `a` kills the cohomology of the target below `t`
and the image of the top component in the cohomology in degree `t`.

## Main results

* `CochainFamily.exists_lift`: downward lifting.
* `CochainFamily.exists_homotopy`: null-homotopies up to a power of a scalar.
-/

universe u v w

namespace CochainFamily

variable {R : Type u} [CommRing R] {C : ℤ → Type v} [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] {E : ℤ → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
  (dC : ∀ i j, C i →ₗ[R] C j) (dE : ∀ i j, E i →ₗ[R] E j)

/-- A linear map out of a projective module with image in the range of `f` factors through `f`. -/
private theorem exists_factor {P M N : Type*} [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (g : P →ₗ[R] N)
    (h : ∀ x, g x ∈ LinearMap.range f) : ∃ l : P →ₗ[R] M, ∀ x, f (l x) = g x := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f.rangeRestrict (g.codRestrict _ h)
    f.surjective_rangeRestrict
  exact ⟨l, fun x => congrArg Subtype.val (LinearMap.congr_fun hl x)⟩

/-- Downward lifting of a map of top degree terms to a chain map, in the degrees from `t - n` on. -/
theorem exists_lift [∀ i, Module.Projective R (C i)] {t : ℤ}
    (hCt : ∀ i, t < i → Subsingleton (C i))
    (hdC : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, dC j k (dC i j x) = 0)
    (hexact : ∀ i j k, i + 1 = j → j + 1 = k → j < t → ∀ z, dE j k z = 0 →
      z ∈ LinearMap.range (dE i j))
    (ft : C t →ₗ[R] E t) (htop : ∀ x, dE t (t + 1) (ft x) = 0)
    (himage : ∀ i, i + 1 = t → ∀ x, ft (dC i t x) ∈ LinearMap.range (dE i t)) (n : ℕ) :
    ∃ f : ∀ i, C i →ₗ[R] E i, f t = ft ∧
      ∀ i j, i + 1 = j → t - n ≤ i → ∀ x, dE i j (f i x) = f j (dC i j x) := by
  induction n with
  | zero =>
    refine ⟨Function.update 0 t ft, Function.update_self .., fun i j hij hi x => ?_⟩
    have := hCt j (by omega)
    rw [Subsingleton.elim (dC i j x) 0, map_zero]
    obtain rfl | hlt := eq_or_lt_of_le (show t ≤ i by omega)
    · obtain rfl : j = t + 1 := hij.symm
      rw [Function.update_self, htop]
    · have := hCt i hlt
      rw [Subsingleton.elim x 0, map_zero, map_zero]
  | succ n ih =>
    obtain ⟨f, hft, hf⟩ := ih
    obtain ⟨j, hj⟩ : ∃ j, t - (n + 1) + 1 = j := ⟨_, rfl⟩
    have himg : ∀ x, f j (dC (t - (n + 1)) j x) ∈ LinearMap.range (dE (t - (n + 1)) j) := by
      intro x
      rcases eq_or_lt_of_le (show j ≤ t by omega) with rfl | hlt
      · rw [hft]
        exact himage _ hj x
      · exact hexact _ j (j + 1) hj rfl hlt _ (by
          rw [hf j (j + 1) rfl (by omega), hdC _ j (j + 1) hj rfl, map_zero])
    obtain ⟨l, hl⟩ := exists_factor (dE (t - (n + 1)) j) (f j ∘ₗ dC (t - (n + 1)) j) himg
    refine ⟨Function.update f (t - (n + 1)) l, ?_, fun i k hik hi x => ?_⟩
    · rwa [Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (show k ≠ t - (n + 1) by omega)]
      rcases eq_or_ne i (t - (n + 1)) with rfl | hne
      · obtain rfl : k = j := by omega
        rw [Function.update_self]
        exact hl x
      · rw [Function.update_of_ne hne]
        exact hf i k hik (by omega) x

/-- A chain map out of a complex of projective modules is null-homotopic up to a power of `a` if
`a` kills the cohomology of the target below the top degree and the image of the top component. -/
theorem exists_homotopy [∀ i, Module.Projective R (C i)] {t : ℤ}
    (hCt : ∀ i, t < i → Subsingleton (C i))
    (hdC : ∀ i j k, i + 1 = j → j + 1 = k → ∀ x, dC j k (dC i j x) = 0)
    (a : R) (φ : ∀ i, C i →ₗ[R] E i)
    (hφ : ∀ i j, i + 1 = j → ∀ x, dE i j (φ i x) = φ j (dC i j x))
    (hkill : ∀ i j k, i + 1 = j → j + 1 = k → j < t → ∀ z, dE j k z = 0 →
      a • z ∈ LinearMap.range (dE i j))
    (htop : ∀ i, i + 1 = t → ∀ x, a • φ t x ∈ LinearMap.range (dE i t)) (n : ℕ) :
    ∃ h : ∀ i j, C i →ₗ[R] E j, ∀ i j k, i + 1 = j → j + 1 = k → t - n < j →
      ∀ x, a ^ n • φ j x = dE i j (h j i x) + h k j (dC j k x) := by
  induction n with
  | zero =>
    refine ⟨0, fun i j k _ _ hj x => ?_⟩
    have := hCt j (by omega)
    simp [Subsingleton.elim x 0]
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih
    let ψ : C (t - n) →ₗ[R] E (t - n) :=
      a ^ n • φ (t - n) - h (t - n + 1) (t - n) ∘ₗ dC (t - n) (t - n + 1)
    have himg : ∀ x, (a • ψ) x ∈ LinearMap.range (dE (t - (n + 1)) (t - n)) := by
      suffices ∀ i j k, i + 1 = j → j + 1 = k → j = t - n → ∀ x,
          a • (a ^ n • φ j x - h k j (dC j k x)) ∈ LinearMap.range (dE i j) from
        fun x => this _ _ (t - n + 1) (by omega) rfl rfl x
      intro i j k hij hjk hjt x
      rcases eq_or_lt_of_le (show j ≤ t by omega) with rfl | hlt
      · have := hCt k (by omega)
        obtain rfl : n = 0 := by omega
        rw [Subsingleton.elim (dC j k x) 0, map_zero, sub_zero, pow_zero, one_smul]
        exact htop i hij x
      · refine hkill i j k hij hjk hlt _ ?_
        have := hh j k (k + 1) hjk rfl (by omega) (dC j k x)
        rw [hdC j k (k + 1) hjk rfl, map_zero, add_zero] at this
        rw [map_sub, map_smul, hφ j k hjk, this, sub_self]
    obtain ⟨l, hl⟩ := exists_factor _ (a • ψ) himg
    refine ⟨Function.update (fun i j => a • h i j) (t - n)
      (Function.update (fun j => a • h (t - n) j) (t - (n + 1)) l), fun i j k hij hjk hj x => ?_⟩
    rw [Function.update_of_ne (show k ≠ t - n by omega)]
    rcases eq_or_ne j (t - (n : ℤ)) with rfl | hne
    · obtain rfl : i = t - (n + 1) := by omega
      obtain rfl : k = t - n + 1 := hjk.symm
      rw [Function.update_self, Function.update_self, hl]
      simp [ψ, smul_sub, pow_succ', mul_smul]
    · rw [Function.update_of_ne hne]
      simp only [LinearMap.smul_apply, map_smul, ← smul_add, ← hh i j k hij hjk (by omega) x,
        pow_succ', mul_smul]

end CochainFamily
