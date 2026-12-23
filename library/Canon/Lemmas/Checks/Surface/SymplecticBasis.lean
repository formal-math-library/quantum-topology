import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Surface.SymplecticBasis

/-!
# Symplectic bases of the first homology of a surface

Putman asks of a symplectic basis `a₁, b₁, …, a_g, b_g` that `a_i · b_i = 1`, and that `a_i · a_j`,
`a_i · b_j` and `b_i · b_j` vanish for `i ≠ j`.  Since the intersection form is skew, these values
determine all others, and the bases are those of `Surface.IsSymplecticBasis`.
-/

open AlgebraicTopology CategoryTheory Surface

open scoped Manifold

namespace Checks

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S] {o : Manifold.Orientation I S}

/-- A basis is symplectic if and only if it has the intersection numbers that Putman lists. -/
theorem isSymplecticBasis_iff {g : ℕ} {b : Module.Basis (Fin g ⊕ Fin g) ℤ
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of S))} :
    IsSymplecticBasis o b ↔ ∃ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
      (∀ i, Q (b (.inl i)) (b (.inr i)) = 1) ∧ ∀ i j, i ≠ j →
        Q (b (.inl i)) (b (.inl j)) = 0 ∧ Q (b (.inl i)) (b (.inr j)) = 0 ∧
          Q (b (.inr i)) (b (.inr j)) = 0 := by
  refine exists_congr fun Q => and_congr_right fun hQ => ⟨fun h => ⟨fun i => ?_, fun i j hij => ?_⟩,
    fun ⟨h₁, h₀⟩ => ?_⟩
  · simp [h, Matrix.J]
  · simp [h, Matrix.J, hij]
  · have hs (x y) : Q x y = -Q y x := by simpa using hQ.apply_comm x y
    have hx (x) : Q x x = 0 := by have := hs x x; omega
    rintro (i | i) (j | j) <;> rcases eq_or_ne i j with rfl | hij
    · simp [Matrix.J, hx]
    · simp [Matrix.J, (h₀ i j hij).1]
    · simp [Matrix.J, h₁]
    · simp [Matrix.J, (h₀ i j hij).2.1, hij]
    · simp [Matrix.J, hs (b (.inr i)), h₁]
    · simp [Matrix.J, hs (b (.inr i)), (h₀ j i hij.symm).2.1, hij]
    · simp [Matrix.J, hx]
    · simp [Matrix.J, (h₀ i j hij).2.2]

end Checks
