/-
Systems of orientations that a surface diagram induces on its decomposed diagram.
-/
import Canon.Sutured.Floer
import Canon.Sutured.Floer.DecomposedDiagram

/-!
# Induced systems of orientations

The projection of a decomposed diagram onto its surface diagram is a local biholomorphism of the
surfaces, and it carries the rigid holomorphic disks that the differential of the decomposed diagram
counts to rigid holomorphic disks of the surface diagram.  So a coherent system of orientations of
the surface diagram induces systems of the decomposed diagram, those for which every such disk has
the sign of its image.  For them the projection is a map of the complexes with integral
coefficients.

## Main definition

* `FurtherNotions.DecomposedDiagram.IsInducedSystem Q or or'`: the system `or'` of the decomposed
  diagram is induced by the system `or` of the surface diagram.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SymmetricProductSpace Sutured

namespace FurtherNotions.DecomposedDiagram

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {α β : Fin d → Set S} {α' β' : Fin d' → Set S'} {T : SurfaceFloerData α β}
  {T' : SurfaceFloerData α' β'}

/-- The coherent system of orientations `or'` of the decomposed diagram `(Σ', α', β')` is *induced*
by the system `or` of the surface diagram `(Σ, α, β, P)`: whenever the projection `p` carries a
holomorphic disk `u'` of Maslov index one in the symmetric product of `Σ'` to a holomorphic disk `u`
in that of `Σ`, the disk `u'` has under `or'` the sign that `u` has under `or`.  Every nice surface
has a surface diagram whose systems all induce some, and their homology is the one of the source,
the sum of the groups of the outer structures
(`FurtherNotions.InducedSystem.exists_forall_isInducedSystem`). Two systems that `or` induces agree on
all these disks.

See more: juhasz-floer-homology-surface p.28 ; juhasz-floer-homology-surface p.27 ; ozsvath-szabo-holomorphic-disks p.29
Convention: the source identifies the complexes by matching their rigid disks (p.28) and does not mention signs; a system is induced when matched disks have equal signs, as the isomorphism needs over the integers; the disks are those holomorphic for the complex structures themselves. -/
def IsInducedSystem (Q : DecomposedDiagram α β α' β')
    (or : CoherentOrientation T.paths (torus α) (torus β))
    (or' : CoherentOrientation T'.paths (torus α') (torus β')) : Prop :=
  ∀ (x y : ↥(torus α ∩ torus β)) (x' y' : ↥(torus α' ∩ torus β'))
    (φ : WhitneyClass (torus α) (torus β) (x : SymmetricProductSpace S d) y)
    (φ' : WhitneyClass (torus α') (torus β') (x' : SymmetricProductSpace S' d') y'),
    IsMaslovIndex α' β' φ' 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) _ _ _ _ φ,
    ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) (complexStructurePath _) _ _ _ _ φ',
      (∀ z, points (u z) = (points (u' z)).map Q.proj) →
        ∀ ε, or'.HasDiskSign (complexStructurePath _) φ' {v | IsTranslate u' v} ε ↔
          or.HasDiskSign (complexStructurePath _) φ {v | IsTranslate u v} ε

end FurtherNotions.DecomposedDiagram
