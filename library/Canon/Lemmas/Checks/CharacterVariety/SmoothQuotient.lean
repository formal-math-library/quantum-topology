/-
The smooth quotient of a set of representations is unique.
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientTangent
import Canon.Lemmas.Manifold.SubmersionSection
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Uniqueness of the smooth quotient

Goldman gives `Hom(π, G)⁻⁻/G` *the* structure of a manifold (page 205).  The conditions of
`Goldman.IsSmoothQuotient` determine this structure: two manifolds that are smooth quotients of the
same set of representations are diffeomorphic over the set, in exactly one way.

## Main results

* `Checks.existsUnique_diffeomorph_of_isSmoothQuotient`
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Checks

open Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {U : Set (π →* G)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] {p : U → M}
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace K' M'] [IsManifold J' ∞ M'] [T2Space M']
  {p' : U → M'}

omit [FiniteDimensional ℝ F'] in
/-- A map between two smooth quotients that is compatible with the projections is smooth. -/
theorem contMDiff_of_isSmoothQuotient (hp : IsSmoothQuotient 𝓘(ℝ, E) J U p)
    (hp' : IsSmoothQuotient 𝓘(ℝ, E) J' U p') {f : M → M'} (hf : ∀ φ, f (p φ) = p' φ) :
    ContMDiff J J' ∞ f := fun m => by
  obtain ⟨φ, rfl⟩ := hp.surjective m
  obtain ⟨n, V, ρ, hρ, x, hx, -⟩ := hp.isSmoothPoint φ.1 φ.2
  obtain ⟨V', ψ, y, hψ, hy⟩ := hρ.exists_restrict hp.isOpen x (hx.symm ▸ φ.2)
  obtain rfl : ψ y = φ := Subtype.ext (hy.trans hx)
  obtain ⟨hs, hsurj⟩ := hp.submersion n V' ψ hψ
  obtain ⟨s, hs0, hsm, hsp⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hs (hsurj y)
  refine (((hp'.submersion n V' ψ hψ).1 _).comp _ hsm.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [hsp] with m hm
  exact (congrArg f hm).symm.trans (hf _)

/-- **The smooth quotient is unique**: two smooth quotients of the same set of representations are
diffeomorphic by exactly one map compatible with the projections. -/
theorem existsUnique_diffeomorph_of_isSmoothQuotient (hp : IsSmoothQuotient 𝓘(ℝ, E) J U p)
    (hp' : IsSmoothQuotient 𝓘(ℝ, E) J' U p') :
    ∃! Φ : M ≃ₘ^∞⟮J, J'⟯ M', ∀ φ, Φ (p φ) = p' φ := by
  have hf : ∀ φ, p' (Function.surjInv hp.surjective (p φ)) = p' φ := fun φ =>
    (hp'.eq_iff _ _).2 ((hp.eq_iff _ _).1 (Function.surjInv_eq hp.surjective _))
  have hf' : ∀ φ, p (Function.surjInv hp'.surjective (p' φ)) = p φ := fun φ =>
    (hp.eq_iff _ _).2 ((hp'.eq_iff _ _).1 (Function.surjInv_eq hp'.surjective _))
  refine ⟨{ toFun := fun m => p' (Function.surjInv hp.surjective m)
            invFun := fun m => p (Function.surjInv hp'.surjective m)
            left_inv := fun m => (hf' _).trans (Function.surjInv_eq hp.surjective m)
            right_inv := fun m => (hf _).trans (Function.surjInv_eq hp'.surjective m)
            contMDiff_toFun := contMDiff_of_isSmoothQuotient hp hp' hf
            contMDiff_invFun := contMDiff_of_isSmoothQuotient hp' hp hf' }, hf, fun Φ hΦ => ?_⟩
  refine Diffeomorph.ext fun m => ?_
  obtain ⟨φ, rfl⟩ := hp.surjective m
  exact (hΦ φ).trans (hf φ).symm

end Checks

end
