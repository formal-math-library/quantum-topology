import Canon.Bridge.Proofs.CGP.State.Pants.Differ
import Canon.Bridge.Proofs.CGP.State.Reflect.Composite
import Canon.Bridge.Proofs.CGP.State.Reflect.Drawing

/-!
# The cube of a reflected cobordism

The reflection of a cobordism shows, in a chart precomposed with the reflection in the origin, the
diagram turned over: the chart is positive again, as both it and the orientation are reversed. So
two cobordisms that differ in one cube as two diagrams have reflections that differ as the two
diagrams turned over.

## Main results

* `Canon.Skein.ShowsInCube.reflect`;
* `Canon.DecoratedCobordism.DifferInCube.reflect`.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

namespace Skein

open RibbonExamples (Space)

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- A positive chart precomposed with the reflection in the origin is positive for the opposite
orientation. -/
lemma IsPositiveEmbedding.comp_neg [IsManifold I ∞ M] {o : ManifoldOrientation I M}
    {φ : Space → M} (h : IsPositiveEmbedding o φ) :
    IsPositiveEmbedding (-o) (φ ∘ fun z : Space ↦ -z) := by
  obtain ⟨ho, hs, hE, hf⟩ := h
  refine ⟨ho.comp (Homeomorph.neg Space).isOpenEmbedding, hs.comp contDiff_neg.contMDiff, hE,
    fun p ↦ ?_⟩
  obtain ⟨f, hf0, hfo, hpos⟩ := hf (-p)
  refine ⟨-f, neg_ne_zero.2 hf0, ?_, ?_⟩
  · rw [ManifoldOrientation.neg_orient, comp_apply, ← hfo, neg_rayOfNeZero]
  · have hd : ∀ v : Space, differential (𝓡 3) I (φ ∘ fun z : Space ↦ -z) p v =
        (-1 : ℝ) • differential (𝓡 3) I φ (-p) v := fun v ↦ by
      have hneg : HasMFDerivAt (𝓡 3) (𝓡 3) (fun z : Space ↦ -z) p
          (-ContinuousLinearMap.id ℝ Space) :=
        (hasFDerivAt_id p).neg.hasMFDerivAt
      have hφ := ((hs.mdifferentiableAt (x := -p) (by simp)).hasMFDerivAt).comp p hneg
      show mfderiv (𝓡 3) I (φ ∘ fun z : Space ↦ -z) p v = _
      rw [hφ.mfderiv]
      exact (map_neg (mfderiv (𝓡 3) I φ (-p)) v).trans (neg_one_smul ℝ _).symm
    simp only [AlternatingMap.neg_apply, hd, AlternatingMap.map_smul_univ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hE]
    norm_num
    simpa using hpos

end Chart

variable {r : ℕ} [r.AtLeastTwo] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The reflection in the origin keeps a column. -/
lemma preimage_neg_columnBox (b : ℝ) :
    (fun z : Space ↦ -z) ⁻¹' columnBox (-b) b = columnBox (-b) b := by
  ext z
  simp [columnBox, and_comm, le_neg, neg_le]

/-- The reflection in the origin keeps the cube. -/
lemma preimage_neg_closedBox : (fun z : Space ↦ -z) ⁻¹' closedBox = closedBox := by
  ext z
  simp [closedBox]

variable {φ : Space → M}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M}
  {s t : List (TangleEnd (UnrolledWeightModule r))}
  {d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
  {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

omit [FiniteDimensional ℝ E] in
/-- In the reflected chart the graph turned around shows the diagram turned over. -/
theorem ShowsInCube.reflect (h : ShowsInCube φ G d δ x x' P) (hφ : MDifferentiable (𝓡 3) I φ)
    (hP : IsTurnable (P.restrict closedBox)) :
    ShowsInCube (φ ∘ fun z : Space ↦ -z) G.turnAround d.turned δ
      (fun j ↦ -x' (Fin.cast List.length_reverse j).rev)
      (fun j ↦ -x (Fin.cast List.length_reverse j).rev) P.turned where
  restrict_eq := by
    have hn : MDifferentiable (𝓡 3) (𝓡 3) fun z : Space ↦ -z :=
      contDiff_neg.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [RibbonPicture.ofGraph_turnAround, RibbonPicture.restrict_turnAround, image_comp,
      image_neg_eq_neg, ← Set.neg_preimage, preimage_neg_columnBox, h.restrict_eq,
      ← RibbonPicture.map_turnAround, RibbonPicture.turned,
      RibbonPicture.map_map _ hn (hφ.comp hn)]
    congr 1
    funext z
    simp
  isDrawing := by
    have := h.isDrawing.turned hP
    rwa [P.restrict_turned, preimage_neg_closedBox]
  below := by simpa using h.above.turned
  above := by simpa using h.below.turned

end Skein

open Skein (closedBox IsTurnable)

/-- Cobordisms that differ in one cube as two diagrams have reflections that differ as the
diagrams turned over. -/
theorem DecoratedCobordism.DifferInCube.reflect {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}
    {K₀ K₁ : DecoratedCobordism S T} {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d₀ d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    (h : K₀.DifferInCube K₁ d₀ d₁) : K₀.reflect.DifferInCube K₁.reflect d₀.turned d₁.turned := by
  obtain ⟨M₀, M₁, ψ, φ, δ, x, x', P₀, P₁, ⟨hφ, hvar, h₀, h₁⟩, ⟨ht₀, ht₁⟩, hδ, ⟨e, he, hproj⟩,
    hM₀, hM₁, hK₀, hK₁⟩ := h
  have hd : MDifferentiable (𝓡 3) (collarModel 2) φ := hφ.2.1.mdifferentiable (by simp)
  have hd' : MDifferentiable (𝓡 3) (collarModel 2) (ψ.symm ∘ φ) :=
    (ψ.symm.contMDiff.mdifferentiable (by simp)).comp hd
  refine ⟨M₀.reflect, M₁.reflect, ψ, φ ∘ fun z ↦ -z, δ, _, _, P₀.turned, P₁.turned,
    ⟨hφ.comp_neg, ?_, h₀.reflect hd ht₀, h₁.reflect hd' ht₁⟩, ⟨?_, ?_⟩, hδ, ⟨e, ?_, hproj⟩,
    ⟨hM₀.1.reflect, hM₀.2.reflect⟩, ⟨hM₁.1.reflect, hM₁.2.reflect⟩, hK₀.reflect, hK₁.reflect⟩
  · have e : (φ ∘ fun z ↦ -z) '' closedBox = φ '' closedBox := by
      rw [image_comp, image_neg_eq_neg, ← Set.neg_preimage, Skein.preimage_neg_closedBox]
    exact (congrArg (M₀.reflect.IsVariation M₁.reflect ψ) e).mpr hvar.reflect
  · rw [P₀.restrict_turned, Skein.preimage_neg_closedBox]
    exact ht₀.turned
  · rw [P₁.restrict_turned, Skein.preimage_neg_closedBox]
    exact ht₁.turned
  · simpa [or_comm] using he

end Canon

end
