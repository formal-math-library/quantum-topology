/-
A manifold whose interior is covered by space is irreducible.
-/
import Canon.Bridge.Proofs.Covering.IrreducibleBallExhausted
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.ColourCover.Cover
import Canon.Lemmas.TopManifold.Double
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The colour cover is irreducible

A bicollared sphere of a 3-manifold misses the boundary.  So a manifold is irreducible when space
covers its interior, as it does for the colour cover.

## Main results

* `Manifold3.isIrreducible_of_homeomorph_preimage_compl_boundary`;
* `Manifold3.ColourPattern.isIrreducible_cover`, `Manifold3.ColourPattern.isIrreducible_cover_other`.
-/

noncomputable section

open Set Metric Topology TopManifold

namespace Manifold3

/-- A 3-manifold with a covering space in which the points over the interior form a copy of space
is irreducible. -/
theorem isIrreducible_of_homeomorph_preimage_compl_boundary {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifold 3 M) {V : Type*} [TopologicalSpace V] {q : V → M}
    (hq : IsCoveringMap q) (hqs : Function.Surjective q)
    (e : EuclideanSpace ℝ (Fin 3) ≃ₜ ↥(q ⁻¹' (boundary 3 M)ᶜ)) : IsIrreducible M := by
  classical
  let O : TopologicalSpace.Opens M := ⟨(boundary 3 M)ᶜ,
    (isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x).isOpen_compl⟩
  intro c hc
  -- the collar misses the boundary
  have hcO : ∀ a, c a ∈ O := fun a => by
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨a⟩
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    obtain ⟨Φ, hΦ⟩ := exists_chart_prod (k := 2) (m := 1) (y := a.1) (x := a.2)
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) a.1, mem_chart_source _ _⟩
      ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩
    exact fun h => notMem_boundary_of_mem_source Φ hΦ
      ((mem_boundary_iff_of_isOpenEmbedding hc a).1 h)
  -- the covering of the interior
  have hq' : IsCoveringMap ((O : Set M).restrictPreimage q) := hq.restrictPreimage _
  have hq's : Function.Surjective ((O : Set M).restrictPreimage q) :=
    Set.restrictPreimage_surjective _ hqs
  have := hM.t2Space
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ ↥(q ⁻¹' (O : Set M)) := e
  have : SimplyConnectedSpace ↥(q ⁻¹' (O : Set M)) := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have : LocallyPathConnectedSpace ↥(q ⁻¹' (O : Set M)) :=
    e.symm.isOpenEmbedding.locallyPathConnectedSpace
  have : T2Space ↥(q ⁻¹' (O : Set M)) := e.symm.isEmbedding.t2Space
  have : PathConnectedSpace O := hq's.pathConnectedSpace hq'.continuous
  choose Φ hΦ using fun x => hM.exists_halfSpace_chart x
  let : ChartedSpace (EuclideanHalfSpace 3) M :=
    { atlas := range Φ, chartAt := Φ, mem_chart_source := hΦ,
      chart_mem_atlas := mem_range_self }
  have hexh : Canon.IsBallExhausted 3 (univ : Set ↥(q ⁻¹' (O : Set M))) := fun C _ hC => by
    obtain ⟨R, hR, hRC⟩ := (hC.image e.symm.continuous).isBounded.subset_closedBall_lt 0 0
    refine ⟨fun u => e (R • (u : EuclideanSpace ℝ (Fin 3))), e.isEmbedding.comp
      ((Homeomorph.smulOfNeZero R hR.ne').isEmbedding.comp .subtypeVal), subset_univ _,
      fun x hx => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hRC (mem_image_of_mem e.symm hx))
    refine ⟨⟨R⁻¹ • e.symm x, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      exact inv_mul_le_one_of_le₀ h1 hR.le
    · simp [smul_inv_smul₀ hR.ne']
  have hirr : IsIrreducible O :=
    isIrreducible_of_isBallExhausted (p := id) (Homeomorph.refl O).isCoveringMap hq' hq's hexh
  have hc' : IsOpenEmbedding fun a => (⟨c a, hcO a⟩ : O) :=
    IsOpenEmbedding.of_comp _ O.isOpen.isOpenEmbedding_subtypeVal hc
  obtain ⟨f, hf, hfo, hfS⟩ := hirr _ hc'
  refine ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact O.isOpen.isOpenMap_subtype_val _ hfo
  · rw [image_comp, hfS, ← range_comp]
    rfl

namespace ColourPattern

variable {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N] (P : ColourPattern N)
  {U : Type} [TopologicalSpace U] {q : U → P.Cover} (hq : IsCoveringMap q)
  (hqs : Function.Surjective q)
  (e : EuclideanSpace ℝ (Fin 3) ≃ₜ ↥(q ⁻¹' (boundary 3 P.Cover)ᶜ))

include hq hqs e

/-- **The colour cover is irreducible** when space covers its interior. -/
theorem isIrreducible_cover : IsIrreducible P.Cover :=
  isIrreducible_of_homeomorph_preimage_compl_boundary P.isTopologicalManifold_cover hq hqs e

/-- The colour cover is irreducible in the form with two-sided spheres. -/
theorem isIrreducible_cover_other : Canon.IsIrreducible P.Cover :=
  (P.isIrreducible_cover hq hqs e).toOther P.isTopologicalManifold_cover

end ColourPattern

end Manifold3

end
