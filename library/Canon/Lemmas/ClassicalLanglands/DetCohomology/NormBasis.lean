import Mathlib.RingTheory.Norm.Transitivity

/-!
# Determinants over the base in bases of a tower

For an algebra `B` free of finite rank over `A` and a `B`-module with a finite basis, these compute
how the determinant over `A` changes with the two bases: by the norm of the change of basis over
`B`, and by a power of the change of basis of `B`. They are the scalar form of the isomorphism
`det_A M ⊗ (det_A B)^⊗(1 - r) ≅ det_A (⋀^r_B M)`.
-/

open Module

namespace Module.Basis

variable {A B M N ι κ : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
  [Module A M] [Module B M] [IsScalarTower A B M] [AddCommGroup N] [Module A N] [Module B N]
  [IsScalarTower A B N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Changing the basis over `B` multiplies the determinant over `A` by the norm of the determinant
over `B`. -/
theorem det_smulTower_right (b : Basis κ A B) (e : Basis ι B M) (v : ι → M) :
    (b.smulTower e).det (fun x => b x.1 • v x.2) = Algebra.norm A (e.det v) := by
  have : Module.Free A B := .of_basis b
  have : Module.Free B M := .of_basis e
  set f : M →ₗ[B] M := e.constr B v
  have h : (fun x : κ × ι => b x.1 • v x.2) = (f.restrictScalars A) ∘ b.smulTower e := by
    funext x
    simp [f]
  rw [h, det_comp, det_self, mul_one, LinearMap.det_restrictScalars]
  congr 1
  have h' : v = f ∘ e := by funext i; simp [f]
  conv_rhs => rw [h', det_comp, det_self, mul_one]

/-- For a change of basis over `B` the factor is the norm of its determinant. -/
theorem det_smulTower_smulTower_right (b : Basis κ A B) (e e' : Basis ι B M) :
    (b.smulTower e).det (b.smulTower e') = Algebra.norm A (e.det e') := by
  rw [← det_smulTower_right b e e']
  congr 1
  funext x
  simp

/-- A linear map over `B` has, in bases of the tower, the norm of its determinant as determinant
over `A`. -/
theorem det_smulTower_map (b : Basis κ A B) (e : Basis ι B M) (e' : Basis ι B N) (f : M →ₗ[B] N) :
    (b.smulTower e').det (f.restrictScalars A ∘ b.smulTower e) =
      Algebra.norm A (e'.det (f ∘ e)) := by
  rw [← det_smulTower_right b e' (f ∘ e)]
  congr 1
  funext x
  simp

/-- Changing the basis of `B` multiplies the determinant over `A` of a `B`-module of rank `r` by
the `r`-th power of its determinant. -/
theorem det_smulTower_smulTower_left (b b' : Basis κ A B) (e : Basis ι B M) :
    (b.smulTower e).det (b'.smulTower e) = b.det b' ^ Fintype.card ι := by
  have h : (b.smulTower e).toMatrix (b'.smulTower e) =
      Matrix.blockDiagonal fun _ : ι => b.toMatrix b' := by
    ext ⟨i, j⟩ ⟨i', j'⟩
    rw [toMatrix_apply, smulTower_repr, smulTower_apply, Matrix.blockDiagonal_apply]
    by_cases hj : j = j' <;> simp [hj, toMatrix_apply]
  rw [det_apply, det_apply, h, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ]

/-- The determinant over `A` of a `B`-module of rank `r` changes, under changes of both bases, as
that of its top exterior power over `B` times `r - 1` copies of that of `B`. -/
theorem det_smulTower_smulTower (b b' : Basis κ A B) (e e' : Basis ι B M) :
    (b.smulTower e).det (b'.smulTower e') =
      Algebra.norm A (e.det e') * b.det b' ^ Fintype.card ι := by
  rw [← det_smulTower_smulTower_right b e e', ← det_smulTower_smulTower_left b b' e',
    det_mul_det]

end Module.Basis
