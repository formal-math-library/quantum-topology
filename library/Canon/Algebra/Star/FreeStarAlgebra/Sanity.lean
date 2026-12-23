import Canon.Algebra.Star.FreeStarAlgebra
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of the free complex `*`-algebra
-/

namespace FreeStarAlgebraSanity

open FreeStarAlgebra Matrix

/-- The universal property: exactly one `*`-homomorphism has given values on the generators. -/
theorem existsUnique_eval {X : Type} {B : Type} [Ring B] [Algebra ℂ B] [StarRing B]
    [StarModule ℂ B] (b : X → B) :
    ∃! φ : FreeStarAlgebra X →⋆ₐ[ℂ] B, ∀ x, φ (gen x) = b x :=
  ⟨eval b, eval_gen b, fun φ h => hom_ext fun x => (h x).trans (eval_gen b x).symm⟩

/-- A generator differs from its adjoint. -/
theorem star_gen_ne (x : Fin 2) : star (gen x) ≠ gen x := by
  intro h
  have h' := congrArg (eval (B := ℂ) fun _ => Complex.I) h
  rw [map_star, eval_gen] at h'
  norm_num [Complex.ext_iff] at h'

/-- The generators are distinct. -/
theorem gen_injective : Function.Injective (gen : Fin 2 → FreeStarAlgebra (Fin 2)) := by
  intro x y h
  have h' := congrArg (eval (B := ℂ) fun z : Fin 2 => ((z : ℕ) : ℂ)) h
  rw [eval_gen, eval_gen] at h'
  exact Fin.ext (Nat.cast_injective h')

/-- The adjoint is conjugate linear. -/
theorem star_I_smul (x : Fin 2) : star (Complex.I • gen x) = -(Complex.I • star (gen x)) := by
  rw [star_smul, ← neg_smul, ← Complex.conj_I]
  rfl

/-- The adjoint reverses products, so `star (x y) = star y * star x`. -/
theorem star_mul_gen (x y : Fin 2) : star (gen x * gen y) = star (gen y) * star (gen x) :=
  star_mul _ _

/-- The free `*`-algebra on two letters is not commutative, even on a letter and its adjoint. -/
theorem gen_mul_star_gen_ne : gen (0 : Fin 2) * star (gen 0) ≠ star (gen 0) * gen 0 := by
  intro h
  have h' := congrArg (eval (B := Matrix (Fin 2) (Fin 2) ℂ) fun _ => !![0, 1; 0, 0]) h
  rw [map_mul, map_mul, map_star, eval_gen] at h'
  have h00 := congrFun (congrFun h' 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at h00

/-- As an algebra it is Mathlib's free algebra on two copies of the letters, the copy `1`
standing for the adjoints. -/
theorem exists_algEquiv_freeAlgebra (X : Type) :
    ∃ e : FreeAlgebra ℂ (X × Fin 2) ≃ₐ[ℂ] FreeStarAlgebra X, ∀ x,
      e (FreeAlgebra.ι ℂ (x, 0)) = gen x ∧ e (FreeAlgebra.ι ℂ (x, 1)) = star (gen x) := by
  let e₁ : FreeAlgebra ℂ (X × Fin 2) ≃ₐ[ℂ] Words X := FreeAlgebra.equivMonoidAlgebraFreeMonoid
  let e₂ : FreeStarAlgebra X ≃ₐ[ℂ] Words X :=
    AlgEquiv.ofBijective val.toAlgHom ⟨val_injective, val_surjective⟩
  refine ⟨e₁.trans e₂.symm, fun x => ⟨?_, ?_⟩⟩
  · refine e₂.injective ((e₂.apply_symm_apply _).trans ?_)
    exact FreeAlgebra.lift_ι_apply (R := ℂ)
      (fun z : X × Fin 2 => MonoidAlgebra.of ℂ (FreeMonoid (X × Fin 2)) (.of z)) (x, 0)
  · refine e₂.injective ((e₂.apply_symm_apply _).trans ?_)
    rw [star_gen]
    exact FreeAlgebra.lift_ι_apply (R := ℂ)
      (fun z : X × Fin 2 => MonoidAlgebra.of ℂ (FreeMonoid (X × Fin 2)) (.of z)) (x, 1)

end FreeStarAlgebraSanity
