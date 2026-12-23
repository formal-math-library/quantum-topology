import Canon.AlgebraicGeometry.Group.Representation
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Defs


universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.RepresentationWidening

variable (K : Type u) [Field K]

def gm : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

def gmScalar (V : Type u) [AddCommGroup V] [Module K V] :
    AlgebraicGeometry.AffineGroupScheme.Representation (gm K) V where
  app R := GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[K] V))).toMonoidHom)
  naturality {R S} f := by
    refine GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      change f.hom (Units.val (α := R) g) • (s ⊗ₜ[K] v) =
        Module.End.baseChangeAlgHom f.hom (algebraMap R (Module.End R (R ⊗[K] V))
          (Units.val (α := R) g)) (s ⊗ₜ v)
      simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem gmScalar_app_self_ne_one {V : Type u} [AddCommGroup V] [Module K V] (v : V)
    (hv : v ≠ 0) (t : Kˣ) (ht : (t : K) ≠ 1) :
    ((gmScalar K V).app (CommAlgCat.of K K)).hom t ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : LinearMap.GeneralLinearGroup K (K ⊗[K] V) =>
    g.1 ((1 : K) ⊗ₜ[K] v)) h
  change ((t : K) • ((1 : K) ⊗ₜ[K] v) : K ⊗[K] V) = (1 : K) ⊗ₜ[K] v at h1
  have h2 := congrArg (TensorProduct.lid K V) h1
  rw [map_smul, TensorProduct.lid_tmul, one_smul] at h2
  have h3 : ((t : K) - 1) • v = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  exact hv ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr ht))

def two : ℚˣ := Units.mk0 2 two_ne_zero

theorem gmScalar_polynomial_two_ne_one :
    ((gmScalar ℚ (Polynomial ℚ)).app (CommAlgCat.of ℚ ℚ)).hom two ≠ 1 :=
  gmScalar_app_self_ne_one ℚ Polynomial.X Polynomial.X_ne_zero two (by norm_num [two])

theorem not_finiteDimensional_polynomial : ¬ FiniteDimensional ℚ (Polynomial ℚ) := by
  intro h
  have : Finite ℕ := Module.Finite.finite_basis (Polynomial.basisMonomials ℚ)
  exact not_finite ℕ

theorem gmScalar_line_two_ne_one :
    FiniteDimensional ℚ ℚ ∧ ((gmScalar ℚ ℚ).app (CommAlgCat.of ℚ ℚ)).hom two ≠ 1 :=
  ⟨inferInstance, gmScalar_app_self_ne_one ℚ (1 : ℚ) one_ne_zero two (by norm_num [two])⟩

end AlgebraicGeometry.AffineGroupScheme.RepresentationWidening
