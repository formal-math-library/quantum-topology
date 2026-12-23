import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Transpose
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.Tactic.LinearCombination

/-!
# Pairings of two-term complexes and their determinant lines

A pairing of `d : M₀ → M₁` with `d' : N₀ → N₁` of total degree one turns an approximation of `d'`
into a map to the transpose of an approximation of `d`. Its homotopy class respects lifts, so if
it is a quasi-isomorphism for one pair of resolutions it is for all, and then it identifies the
two determinant lines.

## Main statements

* `DetCohomology.Pairing.IsPerfect.of_exists`.
* `DetCohomology.Pairing.existsUnique_dualEquiv`, `DetCohomology.Pairing.dualEquiv_natural`.
-/

open Matrix

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R]
  {M₀ M₁ N₀ N₁ M₀' M₁' N₀' N₁' : Type v} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup M₀'] [AddCommGroup M₁'] [AddCommGroup N₀'] [AddCommGroup N₁']
  [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁] [Module R M₀'] [Module R M₁']
  [Module R N₀'] [Module R N₁']
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {e : M₀' →ₗ[R] M₁'} {e' : N₀' →ₗ[R] N₁'}

/-- A pairing of two complexes of total degree one, vanishing on boundaries. -/
structure Pairing (d : M₀ →ₗ[R] M₁) (d' : N₀ →ₗ[R] N₁) where
  /-- Degree `0` against degree `1`. -/
  β : M₀ →ₗ[R] N₁ →ₗ[R] R
  /-- Degree `1` against degree `0`. -/
  γ : M₁ →ₗ[R] N₀ →ₗ[R] R
  compat : ∀ m n, β m (d' n) + γ (d m) n = 0

/-- The matrix of a bilinear form on `R^m × R^n`, with the first argument giving the rows. -/
noncomputable def formMatrix {m n : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (B : M →ₗ[R] N →ₗ[R] R) (f : (Fin m → R) →ₗ[R] M)
    (g : (Fin n → R) →ₗ[R] N) : Matrix (Fin m) (Fin n) R :=
  of fun i j => B (f (Pi.single i 1)) (g (Pi.single j 1))

/-- A form matrix times a matrix is the form matrix of the composite on the right. -/
theorem formMatrix_mul {m n l : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (B : M →ₗ[R] N →ₗ[R] R) (f : (Fin m → R) →ₗ[R] M)
    (g : (Fin n → R) →ₗ[R] N) (A : Matrix (Fin n) (Fin l) R) :
    formMatrix B f g * A = formMatrix B f (g.comp (toLin' A)) := by
  ext i j
  simp only [formMatrix, Matrix.mul_apply, of_apply, LinearMap.comp_apply, toLin'_apply]
  conv_rhs => rw [pi_eq_sum_univ' (A *ᵥ Pi.single j 1)]
  simp [mul_comm]

/-- A transposed matrix times a form matrix is the form matrix of the composite on the left. -/
theorem transpose_mul_formMatrix {m n l : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (B : M →ₗ[R] N →ₗ[R] R) (f : (Fin m → R) →ₗ[R] M)
    (g : (Fin n → R) →ₗ[R] N) (A : Matrix (Fin m) (Fin l) R) :
    Aᵀ * formMatrix B f g = formMatrix B (f.comp (toLin' A)) g := by
  ext i j
  simp only [formMatrix, Matrix.mul_apply, of_apply, LinearMap.comp_apply, toLin'_apply]
  conv_rhs => rw [pi_eq_sum_univ' (A *ᵥ Pi.single i 1)]
  simp

namespace Pairing

/-- The map of free complexes induced by a pairing. -/
noncomputable def toHom (P : Pairing d d') (a : Approx d) (b : Approx d') :
    TwoTerm.Hom b.cx a.cx.transpose where
  f₀ := formMatrix P.γ a.ψ₁ b.ψ₀
  f₁ := -formMatrix P.β a.ψ₀ b.ψ₁
  comm := by
    rw [Matrix.neg_mul, eq_neg_iff_add_eq_zero]
    simp only [TwoTerm.transpose]
    rw [transpose_mul_formMatrix, formMatrix_mul]
    ext i j
    simp only [formMatrix, Matrix.add_apply, of_apply, LinearMap.comp_apply, toLin'_apply,
      ← a.comm, ← b.comm, Matrix.zero_apply]
    rw [add_comm]
    exact P.compat _ _

/-- A lift on the left changes the induced map by the transposed lift, up to homotopy. -/
theorem exists_homotopy_left (P : Pairing d d') {a a₂ : Approx d} (b : Approx d')
    {f : TwoTerm.Hom a.cx a₂.cx} {h : (Fin a.cx.rk₁ → R) →ₗ[R] M₀}
    (hf : Approx.IsLift a a₂ f h) :
    ∃ K, TwoTerm.Hom.IsHomotopy ((P.toHom a₂ b).comp f.transpose) (P.toHom a b) K := by
  refine ⟨formMatrix P.β h b.ψ₁, ?_, ?_⟩
  · simp only [TwoTerm.Hom.comp, toHom]
    rw [transpose_mul_formMatrix, formMatrix_mul]
    ext i j
    simp only [formMatrix, Matrix.add_apply, of_apply, LinearMap.comp_apply, toLin'_apply,
      ← b.comm, hf.2, map_add, LinearMap.add_apply, add_assoc]
    rw [add_comm (P.γ (d _) _), P.compat, add_zero]
  · simp only [TwoTerm.Hom.comp, toHom, Matrix.mul_neg]
    rw [transpose_mul_formMatrix]
    rw [transpose_mul_formMatrix]
    ext i j
    simp only [formMatrix, Matrix.add_apply, Matrix.neg_apply, of_apply, LinearMap.comp_apply,
      toLin'_apply, hf.1, map_add, LinearMap.add_apply]
    abel

/-- A lift on the right changes the induced map by the lift, up to homotopy. -/
theorem exists_homotopy_right (P : Pairing d d') (a : Approx d) {b b₂ : Approx d'}
    {f : TwoTerm.Hom b.cx b₂.cx} {h : (Fin b.cx.rk₁ → R) →ₗ[R] N₀}
    (hf : Approx.IsLift b b₂ f h) :
    ∃ K, TwoTerm.Hom.IsHomotopy (f.comp (P.toHom a b₂)) (P.toHom a b) K := by
  refine ⟨-formMatrix P.γ a.ψ₁ h, ?_, ?_⟩
  · simp only [TwoTerm.Hom.comp, toHom]
    rw [formMatrix_mul, Matrix.neg_mul, formMatrix_mul]
    ext i j
    simp only [formMatrix, Matrix.add_apply, Matrix.neg_apply, of_apply, LinearMap.comp_apply,
      toLin'_apply, hf.1, map_add]
    abel
  · simp only [TwoTerm.Hom.comp, toHom, Matrix.neg_mul]
    rw [formMatrix_mul]
    rw [Matrix.mul_neg, transpose_mul_formMatrix]
    ext i j
    simp only [formMatrix, Matrix.add_apply, Matrix.neg_apply, of_apply, LinearMap.comp_apply,
      toLin'_apply, ← a.comm, hf.2, map_add, neg_add_rev]
    rw [add_right_comm, ← neg_add, P.compat, neg_zero, zero_add]

/-- The induced map is a quasi-isomorphism for every pair of resolutions. -/
def IsPerfect (P : Pairing d d') : Prop :=
  ∀ (a : Res d) (b : Res d'), (P.toHom a.1 b.1).IsQuis

/-- The induced map for one pair of resolutions is, up to homotopy, that for another composed
with the lifts. -/
theorem isQuis_of_homotopy {C D : TwoTerm R} {f g : TwoTerm.Hom C D} (hf : f.IsQuis)
    {K : Matrix (Fin D.rk₀) (Fin C.rk₁) R} (h : TwoTerm.Hom.IsHomotopy f g K) : g.IsQuis := by
  obtain ⟨s⟩ := hf
  exact ⟨s.ofHomotopy h⟩

/-- One pair of resolutions suffices for perfectness. -/
theorem IsPerfect.of_exists {P : Pairing d d'} (a₀ : Res d) (b₀ : Res d')
    (h : (P.toHom a₀.1 b₀.1).IsQuis) : P.IsPerfect := by
  intro a b
  obtain ⟨f, k, hf⟩ := Approx.exists_lift a.1 a₀.1 a₀.2
  obtain ⟨g, l, hg⟩ := Approx.exists_lift b.1 b₀.1 b₀.2
  obtain ⟨K, hK⟩ := P.exists_homotopy_right a₀.1 hg
  obtain ⟨L, hL⟩ := P.exists_homotopy_left b.1 hf
  exact isQuis_of_homotopy ((isQuis_of_homotopy
    ((Approx.isQuis_of_isLift b.2 b₀.2 hg).comp h) hK).comp
      (Approx.isQuis_of_isLift a.2 a₀.2 hf).transpose) hL

/-- The determinant of the induced map transforms by the transition scalars. -/
theorem det_toHom {P : Pairing d d'} (hP : P.IsPerfect) (a a₂ : Res d) (b b₂ : Res d') :
    transition a a₂ * (P.toHom a.1 b.1).det = transition b b₂ * (P.toHom a₂.1 b₂.1).det := by
  obtain ⟨f, k, hf⟩ := Approx.exists_lift a.1 a₂.1 a₂.2
  obtain ⟨g, l, hg⟩ := Approx.exists_lift b.1 b₂.1 b₂.2
  obtain ⟨K, hK⟩ := P.exists_homotopy_right a₂.1 hg
  obtain ⟨L, hL⟩ := P.exists_homotopy_left b.1 hf
  have hf' := Approx.isQuis_of_isLift a.2 a₂.2 hf
  have hg' := Approx.isQuis_of_isLift b.2 b₂.2 hg
  rw [← det_eq_transition hf, ← det_eq_transition hg,
    TwoTerm.Hom.det_eq_of_homotopy ((hP a₂ b).comp hf'.transpose) hL,
    TwoTerm.Hom.det_comp (hP a₂ b) hf'.transpose,
    TwoTerm.Hom.det_eq_of_homotopy (hg'.comp (hP a₂ b₂)) hK,
    TwoTerm.Hom.det_comp hg' (hP a₂ b₂)]
  linear_combination (g.det * (P.toHom a₂.1 b₂.1).det) * TwoTerm.Hom.det_transpose_mul hf'

/-- A perfect pairing identifies the determinant line of the second complex with that of the
first, by a unique map with prescribed values. -/
theorem existsUnique_dualEquiv {P : Pairing d d'} (hP : P.IsPerfect) (a₀ : Res d) (b₀ : Res d') :
    ∃! φ : detLine d' ≃ₗ[R] detLine d, ∀ (a : Res d) (b : Res d') (ω : detLine d'),
      (φ ω).1 a = (P.toHom a.1 b.1).det * ω.1 b := by
  obtain ⟨u, hu⟩ := TwoTerm.Hom.isUnit_det (hP a₀ b₀)
  refine ⟨(detLineEquiv b₀).trans ((LinearEquiv.smulOfUnit u).trans (detLineEquiv a₀).symm),
    fun a b ω => ?_, fun φ hφ => ?_⟩
  · show transition a₀ a * ((u : R) * ω.1 b₀) = _
    rw [detLine_apply ω b₀ b, hu, ← mul_assoc, det_toHom hP a₀ a b₀ b]
    ring
  · refine LinearEquiv.ext fun ω => (detLineEquiv a₀).injective ?_
    show (φ ω).1 a₀ = transition a₀ a₀ * ((u : R) * ω.1 b₀)
    rw [hφ a₀ b₀ ω, hu, transition_self, one_mul]

/-- Maps of complexes compatible with two perfect pairings commute with the identifications of
lines. -/
theorem dualEquiv_natural {P : Pairing d d'} {Q : Pairing e e'} (hP : P.IsPerfect)
    {φ : Square d e} (hφ : φ.IsQuis) {χ : Square d' e'} (hχ : χ.IsQuis)
    (hβ : ∀ m n, Q.β (φ.φ₀ m) (χ.φ₁ n) = P.β m n) (hγ : ∀ m n, Q.γ (φ.φ₁ m) (χ.φ₀ n) = P.γ m n)
    {Φ : detLine d' ≃ₗ[R] detLine d}
    (hΦ : ∀ (a : Res d) (b : Res d') (ω : detLine d'),
      (Φ ω).1 a = (P.toHom a.1 b.1).det * ω.1 b)
    {Ψ : detLine e' ≃ₗ[R] detLine e}
    (hΨ : ∀ (a : Res e) (b : Res e') (ω : detLine e'),
      (Ψ ω).1 a = (Q.toHom a.1 b.1).det * ω.1 b)
    (a : Res d) (b : Res d') (ω : detLine e') :
    Φ (detLineMap χ hχ ω) = detLineMap φ hφ (Ψ ω) := by
  refine (detLineEquiv a).injective ?_
  have h : Q.toHom (a.push hφ).1 (b.push hχ).1 = P.toHom a.1 b.1 := by
    ext i j <;> simp [toHom, formMatrix, hβ, hγ]
  show (Φ _).1 a = (Ψ ω).1 (a.push hφ)
  rw [hΦ a b, hΨ _ (b.push hχ), h]
  rfl

end Pairing

end DetCohomology
