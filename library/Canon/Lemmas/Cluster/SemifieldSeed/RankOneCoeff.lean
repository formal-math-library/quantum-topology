/-
The seeds of rank one with a coefficient.
-/
import Canon.Cluster.SemifieldSeed
import Canon.Lemmas.Cluster.SemifieldGroupRing
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# Rank one with coefficients in the tropical semifield of one generator

For every element `y` of the semifield the variable of the field of rational functions is a seed
with coefficient `y`. With a generator `g` the auxiliary sum `g ⊕ 1` is one, with its inverse it
is not, and different coefficients stay different in the field.
-/

noncomputable section

namespace Cluster.SemifieldSeed.RankOneCoeff

open ClusterAlgebra MvPolynomial

attribute [local instance] CoefficientSemifield.isDomain_groupRing

/-- The semifield of one generator. -/
abbrev P := TropicalSemifield (Fin 1)

/-- The field of rational functions in one variable over its group ring. -/
abbrev F := AmbientField P (Fin 1)

/-- The seed of rank one with the coefficient `y`. -/
def seed (y : P) : SemifieldSeed P F (Fin 1) where
  x := AmbientField.var
  y _ := y
  B := 0
  algebraicIndependent := (algebraicIndependent_X (Fin 1) (MonoidAlgebra ℤ P)).map'
    (f := IsScalarTower.toAlgHom (MonoidAlgebra ℤ P) _ F) (IsFractionRing.injective _ F)
  generates := by
    refine eq_top_iff.2 fun z _ => ?_
    have hX : ∀ a : MvPolynomial (Fin 1) (MonoidAlgebra ℤ P), algebraMap _ F a ∈
        Subfield.closure (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪
          Set.range AmbientField.var) := by
      intro a
      induction a using MvPolynomial.induction_on with
      | C r => exact Subfield.subset_closure (Or.inl ⟨r, rfl⟩)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha =>
        rw [map_mul]
        exact mul_mem ha (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) (MonoidAlgebra ℤ P)) z
    exact div_mem (hX a) (hX b)
  skewSymmetrizable := ⟨1, fun _ => one_pos, fun i j => by simp⟩

/-- The variable is not zero. -/
theorem x_ne_zero (y : P) (i : Fin 1) : (seed y).x i ≠ 0 :=
  (seed y).algebraicIndependent.ne_zero i

/-- Different coefficients are different in the field. -/
theorem coeff_injective : Function.Injective (SemifieldSeed.coeff : P →* F) := fun _ _ e =>
  MonoidAlgebra.of_injective ((seed 1).algebraicIndependent.algebraMap_injective e)

/-- One plus a coefficient is not zero in the field. -/
theorem one_add_coeff_ne_zero (y : P) : (1 : F) + SemifieldSeed.coeff y ≠ 0 := fun e => by
  have h : (1 : MonoidAlgebra ℤ P) + MonoidAlgebra.of ℤ P y = 0 :=
    (seed 1).algebraicIndependent.algebraMap_injective (by simpa [SemifieldSeed.coeff] using e)
  have h' := congrArg ((MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ))) h
  simp at h'

/-- The generator. -/
def gen : P := TropicalSemifield.gen 0

/-- The generator is not one. -/
theorem gen_ne_one : gen ≠ 1 := fun e => by
  have := congrArg Tropical.untrop (congrFun e 0)
  simp [gen, TropicalSemifield.gen, Pi.mulSingle, Function.update] at this

/-- The auxiliary sum of the inverse of the generator is not one. -/
theorem one_add_inv_gen_ne_one : 1 + gen⁻¹ ≠ 1 := fun e => by
  have := congrArg Tropical.untrop (congrFun e 0)
  simp [gen, TropicalSemifield.gen, Pi.mulSingle, Function.update] at this

end Cluster.SemifieldSeed.RankOneCoeff

end
