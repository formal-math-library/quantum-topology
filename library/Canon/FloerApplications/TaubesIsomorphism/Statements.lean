/-
Taubes's isomorphism between embedded contact homology and monopole Floer cohomology: statement.
-/
import Canon.EulerStructure.Translate
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Manifold3.ContactSpinClass

/-!
# Embedded contact homology and monopole Floer cohomology

For a nondegenerate contact form on a closed connected oriented three-manifold with contact
structure `ξ`, embedded contact homology in the class `Γ` is the “from” monopole Floer cohomology
of the same oriented manifold in the spin-c structure `s_ξ + PD(Γ)`, over the integers.

## Main statement

* `FarFloer.Taubes.exists_linearEquiv_isHatCohomology`: the two groups exist and are isomorphic.
-/

open scoped Manifold ContDiff

namespace FarFloer.Taubes

/-- **Taubes's isomorphism.**  Let `(Y, o)` be a closed connected oriented three-manifold and `α`
a nondegenerate positive contact form on it, with contact spin-c structure `s₀`, of which there is
one.  For every `Γ` in `H₁(Y; ℤ)` there is the structure `t = s₀ + PD(Γ)`; the embedded contact
homology of class `Γ` and the “from” monopole Floer cohomology in `t`, both with integer
coefficients, exist, and any two such groups are isomorphic.

Catalogue: qt-thm-w-taubes-isomorphism-between-embedded-contact-homo
Convention: both groups are relations between the manifold and a group, so their existence is part of the statement, and independence of `J` is in the relation; a spin-c structure is a class of nowhere vanishing vector fields, with determinant the planes orthogonal to the field; isomorphisms of abelian groups are `ℤ`-linear.
First proved or stated (we believe): Taubes (2010), Embedded contact homology and Seiberg–Witten Floer cohomology I–V. -/
theorem exists_linearEquiv_isHatCohomology
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α) :
    (∃! s₀, Manifold3.IsContactSpinClass o α s₀) ∧
    ∀ s₀, Manifold3.IsContactSpinClass o α s₀ →
      ∀ Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y),
      (∃ t, SmoothEulerStructure.IsTranslate Γ s₀ t) ∧
      (∃ V : ModuleCat.{0} ℤ, IsEmbeddedContactHomology α Γ o V) ∧
      ∀ t, SmoothEulerStructure.IsTranslate Γ s₀ t →
        (∃ W : ModuleCat.{0} ℤ, MonopoleFloer.IsHatCohomology o t W) ∧
        ∀ V W : ModuleCat.{0} ℤ, IsEmbeddedContactHomology α Γ o V →
          MonopoleFloer.IsHatCohomology o t W → Nonempty (V ≃ₗ[ℤ] W) :=
  sorry

end FarFloer.Taubes
