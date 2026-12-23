import Canon.AlgebraicTopology.Spectrum.Symmetric.Kronecker
import Canon.Lemmas.ComplementaryLemmas.GradedModules.Coefficients

/-!
# Ordinary homology of graded modules

Graded modules over a commutative ring `R`, with the Koszul sign, carry an ordinary homology theory
with coefficients in any `R`-algebra `A`.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.GradedModules.GradedMod

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- The homology theory of graded modules over `R` with coefficients in the `R`-algebra `A`. Its
spheres are the graded modules with the ring `R` in one degree. -/
@[simps]
def theory : MultiplicativeTheory (GradedMod R) A where
  sphere := sphere R
  sphereZero := Iso.refl _
  sphereAdd := sphereAdd
  sphereAdd_zero_left k := by
    rw [sphereAdd_zero_left, Iso.refl_hom]
    exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm
  sphereAdd_zero_right k := by
    rw [sphereAdd_zero_right, Iso.refl_hom]
    exact ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.id_comp _)).symm
  sphereAdd_assoc := sphereAdd_assoc
  sphereAdd_comm := sphereAdd_comm
  coeffSpectrum := coefficients R A
  μ := coeffMul R A
  ι := coeffUnit R A
  μ_assoc := coeffMul_assoc R A
  ι_μ := coeffUnit_coeffMul R A
  μ_ι := coeffMul_coeffUnit R A
  coeff := coeffEquiv R A
  coeff_one := coeffEquiv_coeffUnit
  coeff_mul := coeffEquiv_mul

/-- This theory satisfies the dimension axiom. -/
theorem theory_isOrdinary : (theory R A).IsOrdinary := fun _ => eq_zero_of_ne_zero

end ComplementaryLemmas.GradedModules.GradedMod

end
