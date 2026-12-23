/-
The Thurston norm on the second homology of a closed 3-manifold is finite and a seminorm.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.ThurstonNorm
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.Multiples

/-!
# The values of the Thurston norm in second homology

On a closed connected oriented 3-manifold every class in second homology is carried by an embedded
surface, so its Thurston norm is a number.  The norm satisfies the triangle inequality, and it is
linear on the multiples of a class.

## Main results

* `Checks.SurfaceDuality.exists_surface_thurstonNorm_eq`: the norm is attained by a surface.
* `Checks.SurfaceDuality.thurstonNorm_add_le`: the triangle inequality.
* `Checks.SurfaceDuality.thurstonNorm_zsmul`: the norm of a multiple.
-/

open AlgebraicTopology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceDuality

/-- The norm on the classes of degree one of a closed connected oriented 3-manifold is finite and
satisfies the triangle inequality. -/
theorem thurstonNormOfHom_carrier (M : BordismB.ClosedOrientedManifold (2 + 1))
    [ConnectedSpace M.carrier] {x₀ : M.carrier}
    (φ ψ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ) :
    thurstonNormOfHom φ ≠ ⊤ ∧
      thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ := by
  have : IsManifold (𝓡 3) ∞ M.carrier := inferInstance
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  obtain ⟨o⟩ := (Manifold.OverHalfSpace.isOrientable_iff 3 M.carrier).2 ⟨M.orientation⟩
  exact ⟨thurstonNormOfHom_ne_top_of_compact (N := Manifold.OverHalfSpace 3 M.carrier) o φ,
    thurstonNormOfHom_mul_le (N := Manifold.OverHalfSpace 3 M.carrier) o φ ψ⟩

variable {M : BordismB.ClosedOrientedManifold (2 + 1)} [PathConnectedSpace M.carrier]

/-- Every class of second homology is the Poincaré dual of a class of degree one. -/
theorem exists_isPoincareDual_of_class (M : BordismB.ClosedOrientedManifold (2 + 1))
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :
    ∃ γ, M.IsPoincareDual (q := 2) (p := 1) γ α := by
  obtain ⟨γ, h⟩ := (M.bijective_poincareDualMap (q := 1) (p := 0)).2 α
  exact ⟨γ, M.isPoincareDual_iff_poincareDualMap_eq.2 h⟩

/-- The Thurston norm of a class of second homology of a closed connected oriented 3-manifold is a
number. -/
theorem thurstonNorm_ne_top (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) : thurstonNorm α ≠ ⊤ := by
  obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨γ, hγ⟩ := exists_isPoincareDual_of_class M α
  rw [thurstonNorm_eq_thurstonNormOfHom hγ x₀]
  exact (thurstonNormOfHom_carrier M _ 1).1

/-- **Every class is carried by an embedded surface.**  In a closed connected oriented 3-manifold
each class of second homology is carried by a locally flat closed oriented surface whose complexity
is the norm of the class. -/
theorem exists_surface_thurstonNorm_eq (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :
    ∃ (S : Set M.carrier) (c : ℕ), TopManifold.IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α ∧
      Surface.HasChiMinus S c ∧ thurstonNorm α = c := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (thurstonNorm_ne_top α)
  by_contra! hno
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ thurstonNorm α := by
    refine le_iInf₂ fun S c => le_iInf fun hS => le_iInf₂ fun hα hc => ?_
    have h1 : (m : ℕ∞) ≤ c := hm.le.trans (iInf_le_of_le S (iInf_le_of_le c (iInf_le_of_le hS
      (iInf_le_of_le hα (iInf_le _ hc)))))
    have h2 := hno S c hS hα hc
    rw [← hm] at h2
    exact_mod_cast lt_of_le_of_ne h1 h2
  rw [← hm] at hle
  have : m + 1 ≤ m := by exact_mod_cast hle
  omega

/-- **The triangle inequality** for the Thurston norm in second homology. -/
theorem thurstonNorm_add_le (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :
    thurstonNorm (α + β) ≤ thurstonNorm α + thurstonNorm β := by
  obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨γ, hγ⟩ := exists_isPoincareDual_of_class M α
  obtain ⟨δ, hδ⟩ := exists_isPoincareDual_of_class M β
  have h := thurstonNorm_eq_thurstonNormOfHom (hγ.add hδ) x₀
  rw [map_add, show AddMonoidHom.toMultiplicativeRight
    (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ +
      singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ δ) = AddMonoidHom.toMultiplicativeRight
    (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ) * AddMonoidHom.toMultiplicativeRight
      (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ δ) from rfl] at h
  refine h.le.trans ((thurstonNormOfHom_carrier M _ _).2.trans ?_)
  rw [thurstonNorm_eq_thurstonNormOfHom hγ x₀, thurstonNorm_eq_thurstonNormOfHom hδ x₀]

/-- **The Thurston norm of a multiple** of a class in second homology. -/
theorem thurstonNorm_zsmul (n : ℤ) (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)) :
    thurstonNorm (n • α) = n.natAbs * thurstonNorm α := by
  obtain ⟨x₀⟩ : Nonempty M.carrier := inferInstance
  obtain ⟨γ, hγ⟩ := exists_isPoincareDual_of_class M α
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have h := thurstonNorm_eq_thurstonNormOfHom (hγ.zsmul n) x₀
  rw [map_zsmul, show AddMonoidHom.toMultiplicativeRight
    (n • singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ) = AddMonoidHom.toMultiplicativeRight
      (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ) ^ n from rfl,
    norm_zpow_of_subadditive fun φ ψ => (thurstonNormOfHom_carrier M φ ψ).2] at h
  rw [h, thurstonNorm_eq_thurstonNormOfHom hγ x₀]

end Checks.SurfaceDuality
