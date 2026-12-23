/-
Systems of meridians of a splitting at the roots of unity of the theory.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.MeridianLine
import Canon.Bridge.Proofs.WRT.SO3Form.MeridianSide
import Canon.Bridge.Proofs.WRT.SO3Form.MeridianSystem
import Canon.Bridge.Proofs.WRT.SO3Form.VacuumColour

/-!
# Systems of meridians at the roots of the theory

At a primitive `2p`-th root of unity every system of meridians of a splitting multiplies the
vector of the handlebody by the value of a circle and, coloured by the Kirby colour, carries every
vector into its line; so the Hermitian form of the theory has adjoint mirror images and is the only
one.

## Main results

* `WRT.HeegaardSplitting.meridian_line`: what a system of meridians does.
* `WRT.HeegaardSplitting.form_adjoint`, `WRT.HeegaardSplitting.form_norm_empty`,
  `WRT.HeegaardSplitting.form_unique`: the laws of the form, and
  `WRT.HeegaardSplitting.isBHMVHermitianForm_of_adjoint`: the form from them.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace WRT.HeegaardSplitting

open Skein Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F]
  {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- **What a system of meridians does**: it multiplies the vector of the handlebody by the value
of a circle and, coloured, carries every vector into its line. -/
theorem meridian_line {m : ℕ} (hm : 1 ≤ m) {A : ℂˣ}
    (hA : IsPrimitiveRoot A (2 * (2 * m + 1))) {γ : Fin g → Set F} (hγ : s.IsMeridianSystem γ) :
    (∀ i, skeinOperator s ℂ A (Skein.curveClass oF ℂ A (γ i)) (BHMVSpace.ofLink s ℂ A ∅) =
      (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • BHMVSpace.ofLink s ℂ A ∅) ∧
    ∀ w, ∃ a : ℂ, skeinOperator s ℂ A (kirbyColouredSystem oF (2 * m + 1) A γ) w =
      a • BHMVSpace.ofLink s ℂ A ∅ := by
  obtain ⟨e, φ, a₀, he, hφ, hval, hσ⟩ :=
    s.exists_sideDiffeomorph_meridians γ hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2
  obtain ⟨Θ, hΘe, hΘ⟩ := s.exists_standardIntertwiner_of_collar (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hA) he hφ hval
  exact s.meridian_line_of_standard hΘe hΘ (σ := 1) hσ (standard_meridian_line hm hA (g := g)).1
    (standard_meridian_line hm hA (g := g)).2

/-- Every vector is the value of an operator on the vector of the handlebody. -/
theorem cyclic {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * p))
    (w : BHMVSpace s ℂ A) : ∃ x, skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅) = w := by
  obtain ⟨ρ, hρ, hsurj⟩ :=
    s.exists_surjective_algHom_skeinOperator hp (IsPrimitiveRoot.coe_units_iff.2 hA)
  exact s.exists_skeinOperator_eq (fun X => (hsurj X).imp fun x hx => (hρ x).symm.trans hx) w

variable {p : ℕ} {A : ℂˣ} {B B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- **Mirror images are adjoint for the form of the theory.** -/
theorem form_adjoint (hB : IsBHMVHermitianForm s p A B)
    (L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)))
    (v w : BHMVSpace s ℂ A) :
    B (skeinOperator s ℂ A (Skein.SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
      B v (skeinOperator s ℂ A (Skein.SkeinModule.mk (thickenedOrientation oF) ℂ A L') w) :=
  hB.adjoint s.exists_isMeridianSystem (s.cyclic hB.1.2.1 hB.1.2.2) L L' hL v w

/-- **At most one Hermitian form of the theory.** -/
theorem form_unique (hB : IsBHMVHermitianForm s p A B) (hB' : IsBHMVHermitianForm s p A B') :
    B = B' :=
  hB.eq_of_cyclic hB' s.exists_isMeridianSystem (s.cyclic hB.1.2.1 hB.1.2.2)

/-- **The norm of the handlebody.** -/
theorem form_norm_empty (hB : IsBHMVHermitianForm s p A B) :
    B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) =
      (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ ((g : ℤ) - 1) : ℝ) : ℂ) := by
  obtain ⟨γ, hγ⟩ := s.exists_isMeridianSystem
  obtain ⟨m, rfl⟩ := hB.1.1
  have hm : 1 ≤ m := by have := hB.1.2.1; omega
  exact hB.norm_empty hγ (s.meridian_line hm hB.1.2.2 hγ).1
    (colouredStabilizer_levelColours hm hB.1.2.2)

/-- **The form from its laws.** -/
theorem isBHMVHermitianForm_of_adjoint (hp : Odd p) (h3 : 3 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p)) (hherm : ∀ v w, B w v = starRingEnd ℂ (B v w))
    (hadj : ∀ L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) →
        ∀ v w, B (skeinOperator s ℂ A (Skein.SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
          B v (skeinOperator s ℂ A (Skein.SkeinModule.mk (thickenedOrientation oF) ℂ A L') w))
    (hnorm : B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) =
      (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ ((g : ℤ) - 1) : ℝ) : ℂ)) :
    IsBHMVHermitianForm s p A B := by
  obtain ⟨m, rfl⟩ := hp
  have hm : 1 ≤ m := by omega
  exact .of_adjoint (odd_two_mul_add_one m) h3 hA hherm hadj hnorm
    (colouredStabilizer_levelColours hm hA) fun γ hγ => s.meridian_line hm hA hγ

end WRT.HeegaardSplitting

end
