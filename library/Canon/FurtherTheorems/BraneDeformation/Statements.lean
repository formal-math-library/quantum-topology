/-
Invariance of the skein-valued count when the pair of a symplectic manifold and a brane is deformed.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Deformations of the pair and the skein-valued count

The skein-valued count of curves in one relative class does not change when the symplectic form is
deformed together with the Lagrangian and the data of the brane on it.
-/

open SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BraneDeformation

/-- **The skein-valued count is invariant under deformations of the pair** `(X, L_K)`.

The deformation `(X_s, L_s)` begins at `s = 0` with the resolved conifold and the Lagrangian of a
knot `K`.  The symplectic form `σ s` varies, for instance the area of `ℂP¹`, and with it the
Lagrangian and the data of the brane on it, which make up the family `B`.  The set `T` of the
classes in `H₂(X_s, L_s)` of positive symplectic area does not change.

For a class `A` there is an adequate perturbation scheme `S` along the deformation: each parameter
has a time `s` and an almost complex structure `J`, which is compatible with the form and the brane
of that time and cylindrical near infinity.  Its maps are bare, with components of area at least
some `ħ > 0`, the same for all parameters nearby, and `J`-holomorphic along the boundary.

The four-chain may come back to the Lagrangian and pass through it during the deformation; the
linking form `κ` gives the linking numbers in the Lagrangian which this takes.

Then the count of the curves of class `A` is one element of the completed skein of the solid torus
at all regular parameters, in particular at those of time `0` and of time `1`.

Catalogue: qt-thm-w-part-ooguri-vafa-holomorphic-curves-1

See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.41
Convention: p.40 takes it for granted that χ is bounded above in a class, which adequacy alone does not give; so near each parameter the components of the maps have area at least some ħ > 0, as for holomorphic maps, and along L_s, where the brane frames them, the maps are J-holomorphic. -/
theorem isSkeinCount_iff_of_deformation
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
    [IsManifold (𝓡 6) ∞ X] (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (σ : ℝ → SymplecticForm (𝓡 6) X) (he : SkeinCount.IsResolvedConifold η e (σ 0))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (κ : B.LinkingForm)
    (hB : ∃ w i, SkeinCount.IsKnotLagrangian η (fun θ => K 0 θ) w i ∧
      Set.range i = Set.range fun x => e (B.map 0 x))
    (T : Set B.RelativeClass)
    (hT : ∀ s, T = {A : B.RelativeClass | ∃ u : Curve (σ s) (Set.range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area (σ s)})
    (A : B.RelativeClass) (S : PerturbationScheme B A) (P : Set S.Param)
    (w : S.Param → S.Point → ℤ) (hS : S.IsAdequate P w)
    (J : S.Param → ∀ x : X, TangentSpace (𝓡 6) x →L[ℝ] TangentSpace (𝓡 6) x)
    (hJ : ∀ l₀, SkeinCount.IsConifoldStructure e (σ (S.time l₀)) (J l₀) ∧
      B.IsCompatible (S.time l₀) (J l₀) ∧
      (∃ ħ > 0, ∀ᶠ l in nhds l₀, ∀ u ∈ S.moduli l, ∀ p,
        ħ ≤ (S.curve u).componentArea (σ (S.time l)) p) ∧
      ∀ u ∈ S.moduli l₀, (S.curve u).IsHolomorphicOn (J l₀) ((𝓡∂ 2).boundary _)) :
    ∃ x : CompletedSkein B.orientation, ∀ l ∈ P, ∀ y, S.IsLinkedCount κ P w l y ↔ y = x :=
  sorry

end FurtherTheorems.BraneDeformation
