/-
Holomorphic maps to the product of the line and a contact three-manifold.
-/
import Canon.Lemmas.GaugeAnalysis.NormalValues

/-!
# Holomorphic maps to `ℝ × M`

A map `u` of a Riemann surface to the symplectisation `ℝ × M` of a contact three-manifold is
holomorphic for an almost complex structure `J` if `J ∘ du = du ∘ i`.

## Main results

* `EmbeddedContact.Parametrisation.isHolomorphicAt_iff_mfderiv`
-/

open FarFloer.Taubes GaugeAnalysis Manifold3
open scoped ContDiff Manifold

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **Holomorphic maps.** The differential of the map `u` at `z` satisfies `du ∘ i = J ∘ du` for the
almost complex structure `(a, v) ↦ (-α(v), a R + J v)` of `ℝ × M`, where `R` is the Reeb vector. -/
theorem isHolomorphicAt_iff_mfderiv (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {u : Parametrisation M} {z : u.Domain}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map z) :
    u.IsHolomorphicAt α J z ↔ ∀ h : ℂ,
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map z (Complex.I * h) =
        complexStructure α J (u.map z).2 (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map z h) := by
  have hd : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map z = curveDeriv u z :=
    mfderiv_prodMk hu.fst hu.snd
  rw [hd]
  obtain ⟨_, rfl, -, hη, -⟩ := exists_reeb_compatible hα hJ (u.map z).2
  refine ⟨fun h => curveDeriv_mul_I hα hJ h, fun h k => ⟨?_, fun w => ?_⟩⟩
  · exact (congrArg Prod.fst (h k)).trans (congrArg Neg.neg (covector_apply _ _))
  · have h1 : u.projDeriv z (Complex.I * k) = u.heightDeriv z k • reebVector α (u.map z).2 +
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J (u.map z).2)
          (u.projDeriv z k) := congrArg Prod.snd (h k)
    have h2 := (curvatureAt α (u.map z).2).map_smul (u.heightDeriv z k) (reebVector α (u.map z).2)
    rw [eq_sub_of_add_eq h1.symm] at h2
    exact ((bilinear_apply _ _ _).symm.trans (DFunLike.congr_fun h2 w)).trans
      ((congrArg (u.heightDeriv z k * ·) (hη w)).trans (mul_zero _))

end EmbeddedContact.Parametrisation
