/-
Duals on the closure of a trivial cylinder.
-/
import Canon.Lemmas.Checks.CGPState.IrrationalSurface
import Canon.Lemmas.HomologyCylinder.ClosureHomology
import Canon.Lemmas.HomologyCylinder.HoledTorusExample
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.MappingCylinder
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Canon.Lemmas.SingularCohomology.KroneckerOne

/-!
# Duals on the closure of a trivial cylinder

The intersection number with a class of the surface, in either order, is the restriction of a class
of the closure.

## Main results

* `HomologyCylinder.exists_kronecker_eq_intersectionForm`: the isomorphism that takes a class `a` to
  the class with the values `ω(a, h)`, on the trivial cylinder over the holed torus.
-/

open CategoryTheory AlgebraicTopology

/-- The intersection form of a surface is antisymmetric. -/
theorem Surface.OneBoundary.IsIntersectionForm.apply_swap {g : ℕ} {S : Surface.OneBoundary g}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) (a b) : ω b a = -ω a b := by
  obtain ⟨μ, hμ, h⟩ := id hω
  obtain ⟨hμS, -⟩ := IsFundamentalChain.spec S hμ
  obtain ⟨α, β, hα, hβ, rfl, rfl, -⟩ := h a b
  rw [hω.apply_cup hμ hβ hα, hω.apply_cup hμ hα hβ, linearCombination_cochainCup_swap hα hβ hμS]

namespace HomologyCylinder

/-- On the trivial cylinder over the holed torus some isomorphism takes each class `a` of the
surface to the class of the closure with the values `ω(a, h)`. -/
theorem exists_kronecker_eq_intersectionForm : ∃ (S : Surface.OneBoundary 1)
    (N : HomologyCylinder S)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
      singularCohomologyB ℤ N.Closure ℤ 1), S.IsIntersectionForm ω ∧ (∃ a h, ω a h ≠ 0) ∧
      ∀ a h, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a) (N.closurePlus h) = ω a h := by
  obtain ⟨S, f, hf⟩ := HoledTorus.exists_oneBoundary
  obtain ⟨N, hN⟩ := exists_isMappingCylinder (1 : S.homeoGroup)
  have h1 : N.InJohnsonTerm 2 := by
    have h : N.piPlus = N.piMinus := by
      rw [piPlus_eq_piMinus_comp_piMap hN]
      exact MonoidHom.ext fun γ => congrArg N.piMinus (DFunLike.congr_fun S.loopMap_one γ)
    simp only [InJohnsonTerm, h]
  obtain ⟨ω, hω, hb⟩ := S.exists_isIntersectionForm_bijective
  let e := LinearEquiv.ofBijective N.closurePlus (N.closurePlus_bijective h1)
  let K := LinearEquiv.ofBijective (singularCohomologyB.kronecker ℤ N.Closure ℤ 1)
    ⟨singularCohomologyB.kronecker_one_injective ℤ N.Closure ℤ,
      fun ψ => Checks.CGPState.exists_kronecker_eq ψ⟩
  refine ⟨S, N, ω, (LinearEquiv.ofBijective ω.flip hb).trans
    ((e.congrLeft ℤ ℤ).trans (K.symm.trans (LinearEquiv.neg ℤ))), hω, ?_, fun a h => ?_⟩
  · by_contra! hzero
    obtain ⟨γ, hγ⟩ := hf (Multiplicative.ofAdd 1)
    have hS : S.homologyClass γ = 0 := hb.1 (LinearMap.ext fun a => by
      rw [map_zero]
      exact hzero a _)
    have := Surface.IsOfType.pathConnectedSpace S.isOfType
    have h2 : f γ = 1 :=
      Abelianization.commutator_subset_ker f ((Hurewicz.loopClass_eq_zero_iff _ _ _).1 hS)
    exact absurd (congrArg Multiplicative.toAdd (hγ.symm.trans h2)) one_ne_zero
  · refine (LinearMap.congr_fun (map_neg _ _) _).trans ?_
    rw [hω.apply_swap h a]
    exact congrArg Neg.neg ((LinearMap.congr_fun (K.apply_symm_apply _) (N.closurePlus h)).trans
      (congrArg (ω.flip a) (e.symm_apply_apply h)))

end HomologyCylinder
