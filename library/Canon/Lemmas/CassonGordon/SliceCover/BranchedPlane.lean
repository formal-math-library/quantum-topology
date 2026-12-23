/-
The branch plane in the completed double covering.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedChart

/-!
# The branch plane upstairs

The completion of the double covering along a flat plane is a four-manifold in which the branch
set is again a closed flat plane.

## Main results

* `CassonGordon.Completion.isClosedEmbedding_branchPlane`.
* `CassonGordon.hasFlatChartAt_branchPlane`, `CassonGordon.exists_chart_completion`.
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology

namespace CassonGordon

namespace Completion

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X} {E : Type} [TopologicalSpace E]
  {p : E → ↥(range f)ᶜ}

/-- The branch plane in the completion. -/
def branchPlane (p : E → ↥(range f)ᶜ) (q : ℝ × ℝ) : Completion p :=
  ofBranch ⟨f q, mem_range_self q⟩

omit [TopologicalSpace X] [TopologicalSpace E] in
@[simp] theorem proj_branchPlane (q : ℝ × ℝ) : proj (branchPlane p q) = f q := rfl

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem range_branchPlane : range (branchPlane p) = proj ⁻¹' range f := by
  ext u
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨q, rfl⟩
    exact mem_range_self q
  · obtain ⟨q, hq⟩ := h
    refine ⟨q, ?_⟩
    rw [eq_ofBranch_of_proj_mem (u := u) (hq ▸ mem_range_self q)]
    exact congrArg ofBranch (Subtype.ext hq)

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem compl_range_branchPlane : (range (branchPlane p))ᶜ = range ofCover := by
  rw [range_branchPlane, ← preimage_compl, preimage_proj_compl]

theorem isClosedEmbedding_branchPlane (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (branchPlane p) := by
  have hc : Continuous (branchPlane p) := continuous_iff.2 ⟨hf.continuous, fun W _ => by
    convert isOpen_empty
    exact eq_empty_of_forall_notMem fun q ⟨_, _, h⟩ => Sum.inl_ne_inr h⟩
  refine ⟨IsEmbedding.of_comp hc continuous_proj hf.isEmbedding, ?_⟩
  rw [range_branchPlane]
  exact hf.isClosed_range.preimage continuous_proj

end Completion

/-- The coordinates of a chart at the branch plane, as coordinates of Euclidean four-space. -/
noncomputable def branchCoordinates : (ℝ × ℝ) × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) :=
  ((Complex.equivRealProdCLM.toHomeomorph.symm.trans complexPlane.toHomeomorph).prodCongr
    complexPlane.toHomeomorph).trans (euclideanAppend 2 2)

theorem branchCoordinates_mem_coordPlane (y : (ℝ × ℝ) × ℂ) :
    branchCoordinates y ∈ coordPlane 4 2 ↔ y.2 = 0 :=
  (euclideanAppend_mem_coordPlane _ _).trans
    (map_eq_zero_iff complexPlane complexPlane.injective)

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {f : ℝ × ℝ → X}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hX : IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

include hf hflat hX hp h2 in
/-- The branch plane is flat in the completion. -/
theorem hasFlatChartAt_branchPlane (q : ℝ × ℝ) :
    HasFlatChartAt 4 2 (range (Completion.branchPlane p)) (Completion.branchPlane p q) := by
  obtain ⟨e, r, g, hr, hsub, he, hg, hproj, -⟩ := exists_branchChart hf hflat hX hp h2 q
  let Y := ball q r ×ˢ (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)
  have hq0 : (q, (0 : ℂ)) ∈ Y := ⟨mem_ball_self hr, by
    rw [mem_preimage, (planeSq_eq_zero_iff 0).2 rfl]
    exact mem_ball_self hr⟩
  have : Nonempty ↥Y := ⟨⟨_, hq0⟩⟩
  have hYo : IsOpen Y := isOpen_ball.prod (isOpen_ball.preimage continuous_planeSq)
  have hpre : ∀ y : ↥Y, g y ∈ range (Completion.branchPlane p) ↔ y.1.2 = 0 := fun y => by
    rw [Completion.range_branchPlane, mem_preimage, hproj,
      (he (y.1.1, planeSq y.1.2) (hsub ⟨y.2.1, y.2.2⟩)).1]
    exact planeSq_eq_zero_iff _
  let Φ : OpenPartialHomeomorph ↥Y (EuclideanSpace ℝ (Fin 4)) :=
    (hYo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
      branchCoordinates.toOpenPartialHomeomorph
  have hsrc : Φ.source = univ := by simp [Φ]
  have happ : ∀ y : ↥Y, Φ y = branchCoordinates y.1 := fun y => rfl
  have hflat' : HasFlatChartAt 4 2 (g ⁻¹' range (Completion.branchPlane p)) ⟨_, hq0⟩ := by
    refine ⟨Φ, hsrc ▸ mem_univ _, ?_⟩
    rw [← Φ.image_source_eq_target, hsrc, univ_inter]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, trivial, rfl⟩, by
        rw [happ, branchCoordinates_mem_coordPlane]
        exact (hpre y).1 hy⟩
    · rintro ⟨⟨y, -, rfl⟩, hy⟩
      exact ⟨y, (hpre y).2 ((branchCoordinates_mem_coordPlane y.1).1 hy), rfl⟩
  convert hflat'.of_isOpenEmbedding hg using 1
  obtain ⟨q', hq'⟩ := (hpre ⟨_, hq0⟩).2 rfl
  have : f q' = f q := by
    rw [← Completion.proj_branchPlane (p := p) q', hq', hproj]
    show e (q, planeSq 0) = f q
    rw [(planeSq_eq_zero_iff 0).2 rfl]
    exact (he (q, 0) (hsub ⟨mem_ball_self hr, mem_ball_self hr⟩)).2 rfl
  rw [← hq', hf.injective this]

include hf hflat hX hp h2 in
/-- Every point of the completion has a chart with values in Euclidean four-space. -/
theorem exists_chart_completion [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] (u : Completion p) :
    ∃ Φ : OpenPartialHomeomorph (Completion p) (EuclideanSpace ℝ (Fin 4)), u ∈ Φ.source := by
  rcases Completion.exists_eq u with ⟨a, rfl⟩ | ⟨⟨x, q, rfl⟩, rfl⟩
  · have hloc : IsLocalHomeomorph fun b : E => (p b : X) :=
      hf.isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
        hp.isLocalHomeomorph
    obtain ⟨e, ha, he⟩ := hloc a
    have : Nonempty E := ⟨a⟩
    have hι := Completion.isOpenEmbedding_ofCover (p := p) hp.continuous
    refine ⟨(hι.toOpenPartialHomeomorph _).symm.trans (e.trans (chartAt _ (p a : X))), ?_⟩
    have hinv : (hι.toOpenPartialHomeomorph _).symm (Completion.ofCover a) = a :=
      (hι.toOpenPartialHomeomorph _).left_inv (by simp)
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, hinv]
    refine ⟨mem_range_self a, ha, ?_⟩
    rw [← he]
    exact mem_chart_source _ _
  · obtain ⟨Φ, hΦ, -⟩ := hasFlatChartAt_branchPlane hf hflat hX hp h2 q
    exact ⟨Φ, hΦ⟩

end CassonGordon
