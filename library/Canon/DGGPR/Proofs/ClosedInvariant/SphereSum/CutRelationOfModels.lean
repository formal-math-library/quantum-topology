/-
The cut relation along a sphere from the two kinds of models.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureModel

/-!
# The cut relation from models over space

A relation between the values of cuts along a sphere holds for all closed cobordisms when it
holds for the connected ones of the two kinds: those with the two balls in one component, read in
one pair of models over space, and those with the balls in two components.

## Main results

* `DGGPR.SphereSum.isCutRelation_of_models`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

universe w v u

namespace DGGPR.SphereSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k]
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **The cut relation from models.** An invariant of diffeomorphic cobordisms that is multiplied
on gluings along the empty surface satisfies a relation between cuts along a sphere when it does
so for connected cobordisms cut along a non-separating sphere, in models over space, and for
connected cobordisms cut along a separating one. -/
theorem isCutRelation_of_models
    (hcongr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X')
    (hmul : ∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X →
        Z X = Z M * Z N)
    {K : Type*} [Nonempty K] {F₁ F₂ : K → Figure C} {n : ℕ} {sel : Fin n → K} {c : Fin n → k}
    (hself : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (X' : K → DecoratedCobordism
          (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty),
      X.IsAdmissible → (∀ a, (X' a).IsAdmissible) → (∀ a, (X' a).weight = X.weight) →
      ConnectedSpace X.toBordismB.carrier →
      ∀ (M N : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
        (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
        (hf : X.toBordismB.orientation.Preserves M.orientation f)
        (g : ∀ a, (X' a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ N.carrier)
        (hg : ∀ a, (X' a).toBordismB.orientation.Preserves N.orientation (g a))
        (TX : InManifold C X.toBordismB.orientation)
        (T : ∀ a, InManifold C (X' a).toBordismB.orientation)
        (φ₁ φ₂ : E3 → N.carrier) (e₀ : N.carrier → M.carrier),
        X.HasClosedGraph TX → (∀ a, (X' a).HasClosedGraph (T a)) →
        (∀ a, IsSelfFigureCut M N φ₁ φ₂ e₀ (TX.mapDiffeomorph f hf)
          ((T a).mapDiffeomorph (g a) (hg a)) (F₁ a) (F₂ a)) →
        Z X = ∑ j, c j * Z (X' (sel j)))
    (hsep : ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (X' : K → DecoratedCobordism
          (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty),
      X.IsAdmissible → (∀ a, (X' a).IsAdmissible) → ConnectedSpace X.toBordismB.carrier →
      ∀ (ι : ℝ × ℝ × ℝ → X.toBordismB.carrier)
        (e : ∀ a, (X' a).toBordismB.carrier → X.toBordismB.carrier)
        (φ φ' : ∀ a, ℝ × ℝ × ℝ → (X' a).toBordismB.carrier),
        (∀ a, X.IsSphereCut (X' a) (e a) (φ a) (φ' a) (F₁ a) (F₂ a)) →
        (∀ a, ∀ z ∈ cutShell, e a (φ a z) = ι z) →
        (∀ a, φ' a 0 ∉ connectedComponent (φ a 0)) →
        Z X = ∑ j, c j * Z (X' (sel j))) :
    Spanning.IsCutRelation Z F₁ F₂ sel c := by
  refine Spanning.isCutRelation_of_connected hcongr hmul fun X hX hXc ι X' hX' hcut => ?_
  choose e φ φ' hcut hι using hcut
  obtain ⟨a₀⟩ := ‹Nonempty K›
  by_cases hcomp : φ' a₀ 0 ∈ connectedComponent (φ a₀ 0)
  · obtain ⟨M, N, hM, hN, f, hf, g, hg, TX, T, φ₁, φ₂, e₀, hTX, hT, hfig⟩ :=
      exists_selfFigureModel hcut hι a₀ hcomp
    exact hself X X' hX hX' (fun a => (hcut a).exterior.weight) hXc M N f hf g hg TX T φ₁ φ₂ e₀
      hTX hT hfig
  · exact hsep X X' hX hX' hXc ι e φ φ' hcut hι fun a ha => hcomp
      (((hcut a₀).connectedComponent_iff (hcut a) fun z hz =>
        (hι a₀ z hz).trans (hι a z hz).symm).2 ha)

end DGGPR.SphereSum

end
