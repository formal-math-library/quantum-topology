/-
Deformations of the data of a skein-valued count.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Homfly.FramedAnnulus.SkeinCount.CurveClass
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Manifold.Integral

/-!
# Deformations

## Main definitions

* `SkeinCount.positiveClasses σ L`: the relative classes of positive area.
* `SkeinCount.IsKnotDeformation η e L`: smooth families of Lagrangians of knots.
* `SkeinCount.IsDeformation B`: smooth families of brane data.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The classes in `H₂(X, L)` **of positive symplectic area**: those of the smooth bare maps `u` for
which the integral of `u^*σ` is positive.

See more: ekholm-shende-skeins-branes p.14
Convention: meant for a Lagrangian `L`, where the area depends on the class alone; for other `L` one map of positive area suffices. -/
def positiveClasses (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) :
    Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2) :=
  {A | ∃ u : BareMap L, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧ HasClass L u.toFun A ∧
    0 < Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun)}

/-- The subset `L` of `X` becomes, for the embeddings `e s` of `X` onto the resolved conifold with
the form `η`, **a deformation of Lagrangians of knots**: each `e s` carries it to the Lagrangian of
a knot, and the solid tori that deform the shifted conormals to these Lagrangians depend smoothly on
`s` and are close to the conormals at infinity with the same constants.  The embeddings depend
smoothly on `s`, so that they differ by an isotopy of the resolved conifold.

See more: ekholm-shende-skeins-branes p.14
Convention: the isotopy of the Lagrangians is followed by an isotopy of the conifold, so that `L` is fixed in `X` and the identification `e s` moves. -/
def IsKnotDeformation (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (L : Set X) : Prop :=
  (∀ s, ∃ σ : SymplecticForm 𝓘(ℝ, E) X, IsResolvedConifold η (e s) σ) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞
    (fun q : ℝ × X => e q.1 q.2) ∧
  ∃ (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ) (C : ℕ → ℝ)
    (F : ℝ → ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
    (j : thickening Homfly.Annulus.region → X),
    ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2) ∧
    (∀ s, IsConormalDeformation η (γ s) δ C (F s)) ∧
    (∀ s x, ConifoldTransition.conifoldMap (F s 1 x) = e s (j (torusPoint x))) ∧ range j = L

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
  {𝔰 : Manifold.SpinStructureB o p₀}

/-- The brane data `B s` on the Lagrangian threefold `i`, for the almost complex structures `J s`,
are **a deformation**: the structures and the vector fields depend smoothly on `s`, and so do the
four-chains, as maps of one four-manifold.

See more: ekholm-shende-skeins-branes p.14
Convention: the symplectic forms are no part of the data: one that tames `J s` and vanishes on the threefold exists at each time, as for all brane data, but these forms need not depend smoothly on `s`. -/
def IsDeformation (B : ∀ s, Brane (J s) i 𝔰) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun q : ℝ × X => Bundle.TotalSpace.mk'
      (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
      (J q.1 q.2)) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
    (fun q : ℝ × M => (⟨q.2, (B q.1).field q.2⟩ : TangentBundle (𝓡 3) M)) ∧
  ∃ φ : ∀ s, (B 0).chain.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ (B s).chain.carrier,
    (∀ s, (B 0).chain.orientation.Preserves (B s).chain.orientation (φ s)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × (B 0).chain.carrier => (B q.1).chain.toFun (φ q.1 q.2)) ∧
    IsProperMap fun q : ℝ × (B 0).chain.carrier => (q.1, (B q.1).chain.toFun (φ q.1 q.2))

end SkeinCount
