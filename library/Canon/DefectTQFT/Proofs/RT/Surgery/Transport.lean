/-
The surgery invariant under diffeomorphisms.
-/
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# The surgery invariant under diffeomorphisms

A surgery presentation followed by an orientation-preserving diffeomorphism presents the image of
the graph, so a graph and its image have the same surgery invariants.

## Main results

* `DefectTQFT.RT.isGraphInvariant_mapDiffeomorph_iff`: the image has the same invariants.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- The invariants of a graph are invariants of its image under a diffeomorphism. -/
theorem isGraphInvariant_mapDiffeomorph {T : InManifold C o} {z : k}
    (h : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) :
    ReshetikhinTuraev.IsGraphInvariant k θ D (T.mapDiffeomorph ψ hψ) 0 z := by
  obtain ⟨h₀, hD, hfin, m, L, Tb, φ, Λ, κ, F, hpres, hF, hz⟩ := h
  exact ⟨h₀, hD, hfin, m, L, Tb, _, Λ, κ, F, hpres.comp_diffeomorph ψ hψ, hF, hz⟩

/-- A graph and its image under a diffeomorphism have the same invariants. -/
theorem isGraphInvariant_mapDiffeomorph_iff (T : InManifold C o) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hψ : o.Preserves o' ψ) (z : k) :
    ReshetikhinTuraev.IsGraphInvariant k θ D (T.mapDiffeomorph ψ hψ) 0 z ↔
      ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z := by
  refine ⟨fun h => ?_, fun h => isGraphInvariant_mapDiffeomorph h ψ hψ⟩
  have e : (T.mapDiffeomorph ψ hψ).mapDiffeomorph ψ.symm hψ.diffeomorph_symm = T := by
    have c₁ := (InManifold.carries_mapDiffeomorph T ψ hψ).symm
    have c₂ := InManifold.carries_mapDiffeomorph (T.mapDiffeomorph ψ hψ) ψ.symm hψ.diffeomorph_symm
    exact InManifold.ext_figure (Prod.ext (c₂.1.trans c₁.1.symm)
      ((InManifold.carries_iff.1 c₂).2.trans (InManifold.carries_iff.1 c₁).2.symm))
  exact e ▸ isGraphInvariant_mapDiffeomorph h ψ.symm hψ.diffeomorph_symm

end DefectTQFT.RT

end
