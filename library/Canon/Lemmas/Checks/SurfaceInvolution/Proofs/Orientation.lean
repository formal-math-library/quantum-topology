/-
Homeomorphisms that negate first homology preserve the orientation of a closed surface.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Lemmas.Checks.SurfaceInvolution.Proofs.Hyperelliptic
import Canon.Lemmas.FurtherTheory.JohnsonPushSign
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.MeyerCocycle.Proofs.IntersectionForm

/-!
# Negated homology and orientation

A homeomorphism that reverses the orientation of a closed surface changes the sign of the
intersection form on first homology; minus the identity keeps the form. So a homeomorphism that acts
as minus the identity preserves the orientation, if the genus is positive, and need not be asked to.

## Main results

* `Checks.SurfaceInvolution.homeomorphPreserves_of_neg`
* `Checks.SurfaceInvolution.exists_isHyperellipticHomeomorph_iff`: the hyperelliptic involutions
  among all homeomorphisms.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceInvolution

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- **Orientation.** A homeomorphism of a closed surface of positive genus that acts on first
homology as minus the identity preserves the orientation. -/
theorem homeomorphPreserves_of_neg (hg : 1 ≤ g) (Sg : Surface.ClosedOriented S g) (f : S ≃ₜ S)
    (hf : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f : C(S, S)))).hom = -LinearMap.id) :
    Sg.orientation.HomeomorphPreserves Sg.orientation f := by
  have := Sg.isOfType.connectedSpace
  refine (Sg.orientation.homeomorphPreserves_or_neg Sg.orientation f).resolve_right fun h => ?_
  obtain ⟨b, Q, hQ, hb⟩ :=
    FurtherProofs.DInvariant.Surface.ClosedOriented.exists_isSymplecticBasis Sg
  obtain ⟨Q', hQ', -⟩ :=
    FurtherProofs.DInvariant.Surface.ClosedOriented.exists_isHomologyIntersectionForm
      (⟨-Sg.orientation, Sg.isOfType⟩ : Surface.ClosedOriented S g)
  have key := hQ.apply_map hQ' (f : C(S, S)) (f.symm : C(S, S))
    (ContinuousMap.ext f.symm_apply_apply)
    (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact fun _ h => h.elim)
    (fun μ hμ => hμ.push_homeomorphPreserves f h (by simp) fun x =>
      iff_of_true BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint)
    (b (.inl ⟨0, hg⟩)) (b (.inr ⟨0, hg⟩))
  rw [hf, FurtherTheory.JohnsonPush.form_neg_orientation hQ hQ'] at key
  simp [hb, Matrix.J] at key

/-- **Hyperelliptic involutions as in the source.** A homeomorphism of a closed surface of positive
genus is a hyperelliptic involution exactly when it has order two and acts on first homology as
minus the identity. -/
theorem exists_isHyperellipticHomeomorph_iff (hg : 1 ≤ g) (Sg : Surface.ClosedOriented S g)
    (f : S ≃ₜ S) :
    (∃ τ : Surface.homeoGroup Sg.orientation (∅ : Set S), (τ : S ≃ₜ S) = f ∧
      Surface.IsHyperellipticHomeomorph Sg.orientation g τ) ↔ orderOf f = 2 ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (f : C(S, S)))).hom = -LinearMap.id := by
  constructor
  · rintro ⟨τ, rfl, hτ⟩
    rw [Subgroup.orderOf_coe]
    exact (isHyperellipticHomeomorph_iff Sg τ).1 hτ
  · rintro ⟨h2, hf⟩
    let τ : Surface.homeoGroup Sg.orientation (∅ : Set S) :=
      ⟨f, homeomorphPreserves_of_neg hg Sg f hf,
        by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact fun _ h => h.elim,
        image_empty _⟩
    refine ⟨τ, rfl, (isHyperellipticHomeomorph_iff Sg τ).2 ⟨?_, hf⟩⟩
    rw [← Subgroup.orderOf_coe]
    exact h2

end Checks.SurfaceInvolution
