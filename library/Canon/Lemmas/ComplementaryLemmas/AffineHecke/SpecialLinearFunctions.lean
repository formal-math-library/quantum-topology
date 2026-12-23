import Canon.Lemmas.AlgebraicGroup.SL2
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Functions on the special linear group that are invariant under a unipotent subgroup

Let `f` be a regular function on `SL₂` over an infinite field such that `f(g u) = f(g)` for all
unipotent upper triangular matrices `u`. Then `f(g)` is a polynomial in the first column of `g`
(`exists_value_eq_firstColumn`). For the first columns are the points of the punctured plane, and
each of its two charts writes `f` as a polynomial divided by a power of one coordinate.
-/

universe u

open CategoryTheory MvPolynomial

noncomputable section

namespace ComplementaryLemmas.SpecialLinearPlane

/-- Denominators of the values of a polynomial can be cleared by a power of the denominator of the
variables. -/
theorem exists_pow_mul_eval_eq {K ι σ : Type*} [CommRing K] (t : MvPolynomial σ K)
    (Q : ι → MvPolynomial σ K) (P : MvPolynomial ι K) :
    ∃ (n : ℕ) (A : MvPolynomial σ K), ∀ (z : σ → K) (v : ι → K),
      (∀ i, eval z t * v i = eval z (Q i)) → eval z t ^ n * eval v P = eval z A := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun z v _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨n, A, hA⟩ := hp
    obtain ⟨m, B, hB⟩ := hq
    refine ⟨n + m, t ^ m * A + t ^ n * B, fun z v h ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, ← hA z v h, ← hB z v h]
    ring
  | mul_X p i hp =>
    obtain ⟨n, A, hA⟩ := hp
    refine ⟨n + 1, A * Q i, fun z v h ↦ ?_⟩
    simp only [map_mul, eval_X, ← hA z v h, ← h i]
    ring

variable {K : Type u} [Field K]

/-- The value at a matrix over `K` of a regular function on `SL₂`. -/
def value (f : (AlgebraicGroup.SL2.functor K ⋙ forget GrpCat).coreprX)
    (g : (AlgebraicGroup.SL2.functor K).obj (.of K K)) : K :=
  ((AlgebraicGroup.SL2.functor K ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom f

/-- A regular function on `SL₂` is a polynomial in the entries. -/
theorem exists_value_eq (f : (AlgebraicGroup.SL2.functor K ⋙ forget GrpCat).coreprX) :
    ∃ P : MvPolynomial (Fin 2 × Fin 2) K, ∀ g : (AlgebraicGroup.SL2.functor K).obj (.of K K),
      value f g = eval (fun i ↦ g.1 i.1 i.2) P := by
  let c := (AlgebraicGroup.SL2.functor K ⋙ forget GrpCat).corepresentableBy
  let ψ := c.homEquiv.symm ((AlgebraicGroup.SL2.corep K).homEquiv (𝟙 _))
  obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (ψ.hom f)
  refine ⟨P, fun g ↦ ?_⟩
  have h : c.homEquiv.symm g = ψ ≫ (AlgebraicGroup.SL2.corep K).homEquiv.symm g :=
    ((c.homEquiv_symm_comp _ _).trans (congrArg c.homEquiv.symm
      (((AlgebraicGroup.SL2.corep K).homEquiv_eq _).symm.trans (Equiv.apply_symm_apply _ _)))).symm
  refine (congrArg (fun q ↦ q.hom f) h).trans ?_
  change AlgebraicGroup.SL2.evalHom K g (ψ.hom f) = _
  rw [← hP]
  rfl

variable [Infinite K]

/-- A polynomial in the entries of a matrix of determinant one that is invariant under the matrices
with first column `(1, 0)` is a polynomial in the first column. -/
theorem exists_eval_firstColumn_eq (P : MvPolynomial (Fin 2 × Fin 2) K)
    (hP : ∀ g u : Matrix.SpecialLinearGroup (Fin 2) K, u.1 0 0 = 1 → u.1 1 0 = 0 →
      eval (fun i ↦ (g * u).1 i.1 i.2) P = eval (fun i ↦ g.1 i.1 i.2) P) :
    ∃ p : MvPolynomial (Fin 2) K, ∀ g : Matrix.SpecialLinearGroup (Fin 2) K,
      eval (fun i ↦ g.1 i.1 i.2) P = eval (fun i ↦ g.1 i 0) p := by
  obtain ⟨n, A, hA⟩ := exists_pow_mul_eval_eq (X 0 : MvPolynomial (Fin 2) K)
    (fun i ↦ !![X 0 * X 0, 0; X 0 * X 1, 1] i.1 i.2) P
  obtain ⟨m, B, hB⟩ := exists_pow_mul_eval_eq (X 1 : MvPolynomial (Fin 2) K)
    (fun i ↦ !![X 1 * X 0, -1; X 1 * X 1, 0] i.1 i.2) P
  have hu (g : Matrix.SpecialLinearGroup (Fin 2) K) (x : K) :
      eval (fun i ↦ (g * ⟨!![1, x; 0, 1], by simp⟩ : Matrix.SpecialLinearGroup (Fin 2) K).1 i.1 i.2)
        P = eval (fun i ↦ g.1 i.1 i.2) P := hP g _ rfl rfl
  have h1 (g : Matrix.SpecialLinearGroup (Fin 2) K) (hg : g.1 0 0 ≠ 0) :
      g.1 0 0 ^ n * eval (fun i ↦ g.1 i.1 i.2) P = eval (fun i ↦ g.1 i 0) A := by
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [← hA (fun i ↦ g.1 i 0) (fun i ↦ _) ?_, hu g (-(g.1 0 1 / g.1 0 0)), eval_X]
    rintro ⟨i, j⟩
    change _ * (g.1 * !![1, -(g.1 0 1 / g.1 0 0); 0, 1]) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
    · exact .inr (by field_simp; simp)
    · field_simp
      linear_combination hdet
  have h2 (g : Matrix.SpecialLinearGroup (Fin 2) K) (hg : g.1 1 0 ≠ 0) :
      g.1 1 0 ^ m * eval (fun i ↦ g.1 i.1 i.2) P = eval (fun i ↦ g.1 i 0) B := by
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [← hB (fun i ↦ g.1 i 0) (fun i ↦ _) ?_, hu g (-(g.1 1 1 / g.1 1 0)), eval_X]
    rintro ⟨i, j⟩
    change _ * (g.1 * !![1, -(g.1 1 1 / g.1 1 0); 0, 1]) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
      linear_combination -hdet
    · exact .inr (by field_simp; simp)
  have h3 : X 1 ^ m * A = X 0 ^ n * B := by
    refine funext_set (fun _ ↦ {0}ᶜ) (fun _ ↦ (Set.finite_singleton 0).infinite_compl)
      fun z hz ↦ ?_
    have hz0 : z 0 ≠ 0 := hz 0 trivial
    have hz1 : z 1 ≠ 0 := hz 1 trivial
    let g : Matrix.SpecialLinearGroup (Fin 2) K := ⟨!![z 0, 0; z 1, (z 0)⁻¹], by simp [hz0]⟩
    have hgz : (fun i ↦ g.1 i 0) = z := by
      funext i
      fin_cases i <;> rfl
    have h1' := h1 g hz0
    have h2' := h2 g hz1
    rw [hgz] at h1' h2'
    rw [map_mul, map_mul, map_pow, map_pow, eval_X, eval_X, ← h1', ← h2']
    exact mul_left_comm _ _ _
  have hdvd : X 0 ^ n ∣ A := by
    refine (X_prime (i := (0 : Fin 2)) (R := K)).pow_dvd_of_dvd_mul_left n (fun h ↦ ?_) ⟨B, h3⟩
    have := X_prime.dvd_of_dvd_pow h
    rw [X_dvd_X] at this
    exact zero_ne_one this
  obtain ⟨p, rfl⟩ := hdvd
  have hB' : B = X 1 ^ m * p :=
    mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (0 : Fin 2))) (by rw [← h3]; ring)
  refine ⟨p, fun g ↦ ?_⟩
  by_cases hg : g.1 0 0 = 0
  · have hc : g.1 1 0 ≠ 0 := by
      intro hc
      have hdet := g.det_coe
      rw [Matrix.det_fin_two, hg, hc] at hdet
      simp at hdet
    have h := h2 g hc
    rw [hB', map_mul, map_pow, eval_X] at h
    exact mul_left_cancel₀ (pow_ne_zero m hc) h
  · have h := h1 g hg
    rw [map_mul, map_pow, eval_X] at h
    exact mul_left_cancel₀ (pow_ne_zero n hg) h

/-- A regular function on `SL₂` that is invariant under the matrices with first column `(1, 0)` is a
polynomial in the first column. -/
theorem exists_value_eq_firstColumn (f : (AlgebraicGroup.SL2.functor K ⋙ forget GrpCat).coreprX)
    (hf : ∀ g u : (AlgebraicGroup.SL2.functor K).obj (.of K K), u.1 0 0 = 1 → u.1 1 0 = 0 →
      value f (g * u) = value f g) :
    ∃ p : MvPolynomial (Fin 2) K, ∀ g : (AlgebraicGroup.SL2.functor K).obj (.of K K),
      value f g = eval (fun i ↦ g.1 i 0) p := by
  obtain ⟨P, hP⟩ := exists_value_eq f
  obtain ⟨p, hp⟩ := exists_eval_firstColumn_eq P fun g u h0 h1 ↦
    (hP (g * u)).symm.trans ((hf g u h0 h1).trans (hP g))
  exact ⟨p, fun g ↦ (hP g).trans (hp g)⟩

end ComplementaryLemmas.SpecialLinearPlane
