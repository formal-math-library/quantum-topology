/-
The density of the Goldman pairing is the volume of the symplectic form.
-/
import Canon.Goldman.LiouvilleMeasure
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# The density of the Liouville measure in a symplectic basis

The Liouville measure of a symplectic form `ω` in dimension `2 m` is the measure of the volume form
`ω ^ m / m!`, which is `± 1` on every symplectic basis.  `Goldman.pairingDensity` is this volume:
when the velocities of a family of representations are written in a symplectic basis of the first
cohomology, it is the absolute value of the determinant of the coefficients.

## Main results

* `Checks.LiouvilleVolume.pairingDensity_eq_abs_det`
-/

open Goldman Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Checks.LiouvilleVolume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π]

/-- The pairing as a bilinear form on cochains. -/
def cupForm (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (φ : π →* G) (c : π × π →₀ ℤ) :
    LinearMap.BilinForm ℝ (π → GroupLieAlgebra I G) :=
  LinearMap.mk₂ ℝ (cupPairing I B φ c)
    (fun u u' v => by simp [cupPairing, Finsupp.sum_add])
    (fun r u v => by
      simp only [cupPairing, Pi.smul_apply, map_smul, LinearMap.smul_apply, Finsupp.smul_sum,
        smul_comm r])
    (fun u v v' => by simp [cupPairing, Finsupp.sum_add])
    (fun r u v => by
      simp only [cupPairing, Pi.smul_apply, map_smul, Finsupp.smul_sum, smul_comm r])

/-- The pairings of combinations of vectors, up to vectors of the kernel. -/
theorem of_apply_sum_smul_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : LinearMap.BilinForm ℝ V) {n : ℕ} {σ D : Fin n → V} (hD : ∀ i v, Ω (D i) v = 0)
    (hD' : ∀ i v, Ω v (D i) = 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun i j : Fin n => Ω (∑ k, A i k • σ k + D i) (∑ k, A j k • σ k + D j)) =
      A * (Matrix.of fun i j : Fin n => Ω (σ i) (σ j)) * Aᵀ := by
  ext i j
  simp only [Matrix.of_apply, map_add, LinearMap.add_apply, hD, hD', add_zero, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, smul_eq_mul, Finset.mul_sum, mul_zero, Finset.sum_const_zero]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable {I} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {c : π × π →₀ ℤ} {n m : ℕ}
  {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)} {x : EuclideanSpace ℝ (Fin n)}

/-- **The density is the volume of the symplectic form**: if the velocities of a family are, up to
coboundaries, the combinations with coefficients `A` of cocycles `σ` whose pairings are those of a
symplectic basis, then the density is `|det A|`. -/
theorem pairingDensity_eq_abs_det (hsymp : IsSymplecticPairingAt I B c (ρ x))
    (e : Fin n ≃ Fin m ⊕ Fin m)
    (σ : Fin n → groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (ρ x))))
    (hσ : ∀ i j, cupPairing I B (ρ x) c (σ i) (σ j) = Matrix.J (Fin m) ℝ (e i) (e j))
    (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → GroupLieAlgebra I G)
    (hA : ∀ i γ, velocity I (fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1)) γ =
      ∑ j, A i j • σ j γ + (LieGroup.adRepresentation I G (ρ x γ) (X i) - X i)) :
    pairingDensity I B c ρ x = |A.det| := by
  let Ω : LinearMap.BilinForm ℝ
      (groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (ρ x)))) :=
    (cupForm I B (ρ x) c).compl₁₂ (Submodule.subtype _) (Submodule.subtype _)
  let D : Fin n → groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (ρ x))) :=
    fun i => ⟨fun γ => LieGroup.adRepresentation I G (ρ x γ) (X i) - X i,
      (groupCohomology.mem_cocycles₁_iff _).2 fun a b => by
        show LieGroup.adRepresentation I G (ρ x (a * b)) (X i) - X i =
          LieGroup.adRepresentation I G (ρ x a)
            (LieGroup.adRepresentation I G (ρ x b) (X i) - X i) +
              (LieGroup.adRepresentation I G (ρ x a) (X i) - X i)
        rw [map_mul, map_mul, Module.End.mul_apply, map_sub]
        abel⟩
  have hvel : ∀ i, velocity I (fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1)) =
      (∑ j, A i j • σ j + D i : groupCohomology.cocycles₁ _).1 := fun i => funext fun γ => by
    rw [hA]
    simp [D]
  have hD : ∀ i v, Ω (D i) v = 0 := fun i v => (hsymp (D i)).2.2 ⟨X i, fun γ => rfl⟩ v
  have hself : ∀ v, Ω v v = 0 := fun v => (hsymp v).1
  have hD' : ∀ i v, Ω v (D i) = 0 := fun i v => by
    have h := hself (v + D i)
    simpa only [map_add, LinearMap.add_apply, hself, hD, zero_add, add_zero] using h
  have hM : (Matrix.of fun i j : Fin n => cupPairing I B (ρ x) c
      (velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single i 1))
      (velocity I fun t : ℝ => ρ (x + t • EuclideanSpace.single j 1))) =
      A * (Matrix.J (Fin m) ℝ).submatrix e e * Aᵀ := by
    refine Eq.trans ?_ ((of_apply_sum_smul_add Ω (σ := σ) hD hD' A).trans ?_)
    · ext i j
      rw [Matrix.of_apply, hvel, hvel]
      rfl
    · congr 2
      exact Matrix.ext hσ
  rw [pairingDensity, hM, det_mul, det_mul, det_transpose, det_submatrix_equiv_self]
  rcases mul_self_eq_one_iff.1 (Matrix.J_det_mul_J_det (l := Fin m) (R := ℝ)) with h | h <;>
    simp [h, Real.sqrt_mul_self_eq_abs]

end Checks.LiouvilleVolume

end
