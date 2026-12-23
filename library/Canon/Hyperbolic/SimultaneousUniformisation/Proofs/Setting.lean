/-
Fuchsian models of closed oriented surfaces with charts in the complex line.
-/
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Model
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Genus

/-!
# Surfaces with charts in the complex line

A compact connected oriented smooth surface with charts in `ℂ`, real smooth, of genus `g` in the
sense of `Surface.HasGenus` is a closed surface of type `(g, 0, 0)`, and for `g ≥ 2` it has a
covering by the upper half-plane as in `Kleinian.Uniformisation.SurfaceModel`.

## Main results

* `Kleinian.Uniformisation.isOfType_of_hasGenus`: the type from the genus.
* `Kleinian.Uniformisation.exists_planeModel`: the Fuchsian model.
-/

open Set Function Topology UpperHalfPlane
open StableMappingClass.Moduli (planeCoords contMDiffOn_planeCoords)
open scoped MatrixGroups Manifold ContDiff

noncomputable section

universe u

namespace Kleinian.Uniformisation

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- **The type from the genus.**  A compact connected oriented smooth surface of genus `g` with
charts in `ℂ` is the closed surface of type `(g, 0, 0)`. -/
theorem isOfType_of_hasGenus (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {g : ℕ}
    (hg : Surface.HasGenus S g) : Surface.IsOfType S g 0 0 := by
  have hmem : ∀ x : S, chartAt ℂ x x ∈ planeCoords.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 S hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 S hmem
  let Q := Manifold.ModelChange planeCoords S hmem
  obtain ⟨oQ, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 Q ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oQ Ψ).exists
  have e : S ≃ₜ Manifold.OverHalfSpace 2 Q := Φ.toHomeomorph.trans Ψ.toHomeomorph
  have := e.t2Space
  have := e.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 Q) :=
    e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨g', hg'⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (e x)
  have h : Surface.IsOfType S g' 0 0 := by
    refine hg'.of_homeomorph (Homeomorph.trans ?_ e.symm)
    exact (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ (e x))).trans
      (Homeomorph.Set.univ _)
  obtain rfl := (StableMappingClass.Moduli.PolygonModel.hasGenus_iff_of_isOfType h).1 hg
  exact h

/-- **The Fuchsian model.**  A closed oriented smooth surface of genus at least two with charts in
`ℂ` is covered by the upper half-plane, smoothly and preserving the orientation, with a discrete
cocompact group of real Möbius transformations acting freely as its deck group. -/
theorem exists_planeModel (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) {g : ℕ}
    (hS : Surface.HasGenus S g) (hg : 2 ≤ g) :
    ∃ (Γ : Subgroup PSL(2, ℝ)) (q : ℍ → S), DiscreteTopology Γ ∧ IsCoveringMap q ∧
      Surjective q ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q ∧
      (∀ oH : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ, (∀ z, oH.toFun z = planeOrientation) →
        oH.Preserves o q) ∧
      (∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w) ∧
      (∀ (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) ∈ Γ → M • z = z → (M : PSL(2, ℝ)) = 1) ∧
      ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K := by
  have hmem : ∀ x : S, chartAt ℂ x x ∈ planeCoords.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 S hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 S hmem
  let Q := Manifold.ModelChange planeCoords S hmem
  have hQ : Surface.IsOfType Q g 0 0 := (isOfType_of_hasGenus o hS).of_homeomorph Φ.toHomeomorph
  obtain ⟨oQ, hoQ, -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ
  obtain ⟨P⟩ := exists_surfaceModel hQ hg oQ
  have hsymm : oQ.Preserves o Φ.symm := fun y => by
    have hid := o.preservesAt_id (Φ.symm y)
    rw [show (id : S → S) = Φ.symm ∘ Φ from funext fun x => (Φ.symm_apply_apply x).symm] at hid
    simpa using Manifold.Orientation.PreservesAt.of_comp_right (hoQ (Φ.symm y)) hid
      (Φ.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  refine ⟨P.group, Φ.symm ∘ P.proj, P.discrete, P.isCoveringMap.homeomorph_comp
    Φ.symm.toHomeomorph, Φ.symm.toHomeomorph.surjective.comp P.surjective,
    fun z => (P.isLocalDiffeomorph z).comp (K := 𝓘(ℝ, ℂ)) (P := S) (Φ.symm.isLocalDiffeomorph _), fun oH hoH z => ?_,
    fun z w => (Φ.symm.toHomeomorph.injective.eq_iff (a := P.proj z) (b := P.proj w)).trans
      (P.proj_eq_iff z w), P.free, P.cocompact⟩
  exact (hsymm (P.proj z)).comp (P.preserves oH hoH z) (Φ.symm.mdifferentiable (by simp) _)
    ((P.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)) z)

end Kleinian.Uniformisation

end
