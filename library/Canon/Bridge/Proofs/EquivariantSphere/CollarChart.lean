/-
A collar of a sphere in a smooth three-manifold is a smooth copy of punctured space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Lemmas.Manifold.SphereRadialMap
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Collars as smooth copies of punctured space

An open copy of the sphere times the line in a smooth three-manifold with boundary lies in the
interior, and by uniqueness of smooth structures it is diffeomorphic to punctured space.

## Main results

* `EquivariantSphere.exists_collarChart`
-/

noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped Manifold ContDiff

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An open copy of the sphere times the line in a smooth three-manifold is punctured space by a
map smooth with smooth inverse. -/
theorem exists_collarChart {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {c : Metric.sphere (0 : E3) 1 × ℝ → X} (hc : IsOpenEmbedding c) :
    ∃ (Φ : range c ≃ₜ {x : E3 // x ≠ 0}) (F : X → E3) (G : E3 → X),
      (∀ w : range c, F w = Φ w) ∧
      ∀ x ∈ range c, x ∈ Canon.manifoldInterior 3 X ∧ ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ F x ∧
        ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ G (F x) ∧ ∀ᶠ z in 𝓝 x, G (F z) = z := by
  classical
  let P : Opens E3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let W : Opens X := ⟨range c, hc.isOpen_range⟩
  let e₀ : W ≃ₜ P := hc.isEmbedding.toHomeomorph.symm.trans
    (Manifold.SphereRadial.polarHomeomorph (E := E3))
  have hne : Nonempty P := ⟨⟨EuclideanSpace.single 0 1, fun h => by
    simpa using congrFun (congrArg WithLp.ofLp h) 0⟩⟩
  have hneW : Nonempty W := ⟨e₀.symm hne.some⟩
  let eP : OpenPartialHomeomorph W E3 :=
    e₀.toOpenPartialHomeomorph.trans (P.openPartialHomeomorphSubtypeCoe hne)
  have heP : ∀ w : W, w ∈ eP.source := fun w => ⟨mem_univ _, mem_univ _⟩
  have hWi : ∀ w : W, (𝓡∂ 3).IsInteriorPoint w := fun w =>
    Canon.isInteriorPoint_of_mem_manifoldInterior (n := 3) ⟨eP, heP w⟩
  have hXi : ∀ x ∈ range c, x ∈ Canon.manifoldInterior 3 X := fun x hx =>
    ⟨(W.openPartialHomeomorphSubtypeCoe hneW).symm.trans eP, by
      show x ∈ (W.openPartialHomeomorphSubtypeCoe hneW).target
      rwa [Opens.openPartialHomeomorphSubtypeCoe_target], heP _⟩
  -- the collar is diffeomorphic to punctured space
  let := Canon.rechartedSpace (Homeomorph.refl W) hWi (ContinuousLinearEquiv.refl ℝ E3)
  have := Canon.isManifold_rechartedSpace (Homeomorph.refl W) hWi
    (ContinuousLinearEquiv.refl ℝ E3)
  obtain ⟨hto, hfrom⟩ := Canon.contMDiff_rechartedSpace (Homeomorph.refl W) hWi
    (ContinuousLinearEquiv.refl ℝ E3)
  have : T2Space W := e₀.symm.t2Space
  have : SecondCountableTopology W := e₀.secondCountableTopology
  obtain ⟨Φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved (M := W) (N := P) e₀
  let F : X → E3 := Function.extend Subtype.val (fun w : W => (Φ w : E3)) 0
  let G : E3 → X := Function.extend Subtype.val (fun y : P => (Φ.symm y : X)) fun _ => hneW.some
  have hF : ∀ w : W, F w = Φ w := fun w => Subtype.val_injective.extend_apply _ _ w
  have hG : ∀ y : P, G y = Φ.symm y := fun y => Subtype.val_injective.extend_apply _ _ y
  refine ⟨Φ.toHomeomorph, F, G, hF, fun x hx => ⟨hXi x hx, ?_, ?_, ?_⟩⟩
  · refine (contMDiffAt_subtype_iff (U := W) (x := ⟨x, hx⟩)).1 ?_
    simp only [hF]
    exact ((contMDiff_subtype_val.comp Φ.contMDiff).comp hfrom).contMDiffAt
  · rw [hF ⟨x, hx⟩]
    refine (contMDiffAt_subtype_iff (U := P) (x := Φ ⟨x, hx⟩)).1 ?_
    simp only [hG]
    exact (contMDiff_subtype_val.comp (hto.comp Φ.symm.contMDiff)).contMDiffAt
  · filter_upwards [W.isOpen.mem_nhds (show x ∈ W from hx)] with z hz
    rw [hF ⟨z, hz⟩, hG, Φ.symm_apply_apply]

end EquivariantSphere
