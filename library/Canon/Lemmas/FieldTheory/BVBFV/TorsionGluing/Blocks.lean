/-
Determinants of maps in block form.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis

/-!
# Determinants of maps in block form

A map of a product which is triangular has the product of the determinants of its diagonal as
determinant (`BVBFV.det_triangular`), and a map which is unit triangular up to signs in a basis
in two parts has determinant `±1` (`BVBFV.abs_det_eq_one_of_blocks`).  The coordinates in a dual
basis are pairings (`BVBFV.repr_eq_mul_of_dual`).
-/

open Module

noncomputable section

namespace BVBFV

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- The determinant of a triangular map of a product. -/
theorem det_triangular [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] (f : X →ₗ[ℝ] X)
    (T : X →ₗ[ℝ] Y) (g : Y →ₗ[ℝ] Y) (L : X × Y →ₗ[ℝ] X × Y)
    (hL : ∀ v, L v = (f v.1, T v.1 + g v.2)) :
    LinearMap.det L = LinearMap.det f * LinearMap.det g := by
  classical
  set bX := finBasis ℝ X
  set bY := finBasis ℝ Y
  rw [← LinearMap.det_toMatrix (bX.prod bY), ← LinearMap.det_toMatrix bX,
    ← LinearMap.det_toMatrix bY,
    show LinearMap.toMatrix (bX.prod bY) (bX.prod bY) L = Matrix.fromBlocks
      (LinearMap.toMatrix bX bX f) 0 (LinearMap.toMatrix bX bY T) (LinearMap.toMatrix bY bY g) by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [LinearMap.toMatrix_apply, hL],
    Matrix.det_fromBlocks_zero₁₂]

/-- A map which is unit triangular up to signs in a basis in two parts. -/
theorem abs_det_eq_one_of_blocks {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : Basis (ι ⊕ κ) ℝ X)
    (f : X →ₗ[ℝ] X) (c : ι → ℝ) (d : κ → ℝ) (hc : ∀ i, |c i| = 1) (hd : ∀ l, |d l| = 1)
    (hfι : ∀ i, f (e (.inl i)) = c i • e (.inl i))
    (hfκ : ∀ l l', e.repr (f (e (.inr l))) (.inr l') = if l = l' then d l else (0 : ℝ)) :
    |LinearMap.det f| = 1 := by
  classical
  rw [← LinearMap.det_toMatrix e,
    show LinearMap.toMatrix e e f = Matrix.fromBlocks (Matrix.diagonal c)
      (Matrix.of fun i l => e.repr (f (e (.inr l))) (.inl i)) 0 (Matrix.diagonal d) by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
          Matrix.zero_apply]
      · rcases eq_or_ne i j with rfl | hij
        · simp [hfι]
        · simp [hfι, hij]
      · simp [hfι]
      · rw [hfκ, Matrix.diagonal_apply]
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, Ne.symm hij],
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Matrix.det_diagonal, abs_mul,
    Finset.abs_prod, Finset.abs_prod, Finset.prod_eq_one fun i _ => hc i,
    Finset.prod_eq_one fun l _ => hd l, mul_one]

/-- The coordinates in a dual basis. -/
theorem repr_eq_mul_of_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : Y →ₗ[ℝ] X →ₗ[ℝ] ℝ)
    (a : ι → X) (β : Basis ι ℝ Y) {s : ℝ} (hs : s * s = 1)
    (h : ∀ i j, φ (β i) (a j) = if i = j then s else 0) (y : Y) (i : ι) :
    β.repr y i = s * φ y (a i) := by
  refine LinearMap.congr_fun (β.ext (f₁ := β.coord i) (f₂ := s • φ.flip (a i)) fun j => ?_) y
  rcases eq_or_ne j i with rfl | hji <;> simp [*]

/-- A family on the naturals from one on complementary degrees. -/
theorem exists_extend_compl {n : ℕ} {C : ℕ → Type*} (f : ∀ p ≤ n + 1, C (n + 1 - p))
    (d : ∀ q, n + 1 < q → C q) :
    ∃ F : ∀ q, C q, (∀ p (hp : p ≤ n + 1), F (n + 1 - p) = f p hp) ∧
      ∀ q (hq : n + 1 < q), F q = d q hq := by
  have : ∀ q, ∃ c : C q, (∀ p (hp : p ≤ n + 1) (h : n + 1 - p = q), c = h ▸ f p hp) ∧
      ∀ hq : n + 1 < q, c = d q hq := fun q => by
    by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      exact ⟨f p hp, fun p' hp' h => by obtain rfl : p' = p := by omega
                                        rfl, fun h => absurd hq (by omega)⟩
    · exact ⟨d q (not_le.1 hq), fun p hp h => absurd h (by omega), fun _ => rfl⟩
  choose F hF hd using this
  exact ⟨F, fun p hp => hF _ p hp rfl, hd⟩

end BVBFV
