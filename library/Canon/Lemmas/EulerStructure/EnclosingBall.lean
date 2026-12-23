/-
Open balls as interiors of embedded closed balls.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Connected.Clopen

/-!
# Open balls as interiors of embedded closed balls

* `Topology.IsOpenEmbedding.interior_image`: an open embedding commutes with the interior.
* `Topology.IsOpenEmbedding.exists_closedBall`: the image of the open unit ball under an open
  embedding of a normed space is the interior of an embedded closed ball.
* `Manifold.exists_isOpenEmbedding_range_eq_image_ball`: the open ball in an embedded closed ball.
* `Manifold.interior_range_closedBall`: the interior of an embedded closed ball of full dimension
  in a manifold without boundary is the open ball.
* `Manifold.exists_notMem_interior_range_closedBall`: so this interior is not the whole manifold.
-/

open Metric Set Topology
open scoped Manifold

/-- An open embedding commutes with the interior. -/
theorem Topology.IsOpenEmbedding.interior_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (s : Set X) :
    interior (f '' s) = f '' interior s := by
  refine Subset.antisymm (fun y hy => ?_) (hf.isOpenMap.image_interior_subset s)
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine ⟨x, ?_, rfl⟩
  rw [← hf.injective.preimage_image s,
    ← hf.isOpenMap.preimage_interior_eq_interior_preimage hf.continuous]
  exact hy

/-- In a connected space the image of the open unit ball under an open embedding of a normed space
is the interior of an embedded closed ball. -/
theorem Topology.IsOpenEmbedding.exists_closedBall {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [PreconnectedSpace M] {φ : E → M}
    (hφ : IsOpenEmbedding φ) (x : M) :
    ∃ ψ : closedBall (0 : E) 1 → M, IsEmbedding ψ ∧
      φ '' ball 0 1 ∩ connectedComponent x = interior (range ψ) := by
  refine ⟨φ ∘ Subtype.val, hφ.isEmbedding.comp .subtypeVal, ?_⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ, range_comp, Subtype.range_coe,
    hφ.interior_image, interior_closedBall (0 : E) one_ne_zero]

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- A closed ball of full dimension embedded in a manifold sends the open ball onto an open
set. -/
theorem isOpen_image_ball {φ : closedBall (0 : E) 1 → M} (hφ : IsEmbedding φ) :
    IsOpen (φ '' {z | ‖(z : E)‖ < 1}) :=
  Brouwer.isOpen_image_ball_of_continuous_of_injective rfl I.continuous I.injective
    (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hφ.continuous hφ.injective

include I in
/-- The image of the open ball under an embedding of the closed ball of full dimension is the range
of an open embedding of the model vector space. -/
theorem exists_isOpenEmbedding_range_eq_image_ball {φ : closedBall (0 : E) 1 → M}
    (hφ : IsEmbedding φ) :
    ∃ ψ : E → M, IsOpenEmbedding ψ ∧ range ψ = φ '' {z | ‖(z : E)‖ < 1} := by
  let ψ : E → M := fun x => φ ⟨Homeomorph.unitBall x, ball_subset_closedBall
    (Homeomorph.unitBall x).2⟩
  have hψ : range ψ = φ '' {z | ‖(z : E)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_ball_zero_iff.1 (Homeomorph.unitBall z).2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Homeomorph.unitBall.symm ⟨z, by simpa using hz⟩, ?_⟩
      simp [ψ]
  exact ⟨ψ, ⟨hφ.comp ((IsEmbedding.inclusion ball_subset_closedBall).comp
    Homeomorph.unitBall.isEmbedding), hψ ▸ isOpen_image_ball I hφ⟩, hψ⟩

/-- In a manifold without boundary the interior of an embedded closed ball of full dimension is
the open ball. -/
theorem interior_range_closedBall [BoundarylessManifold I M] {φ : closedBall (0 : E) 1 → M}
    (hφ : IsEmbedding φ) : interior (range φ) = φ '' {z | ‖(z : E)‖ < 1} := by
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (image_subset_range _ _) (isOpen_image_ball I hφ))
  obtain ⟨z, rfl⟩ := interior_subset hx
  refine ⟨z, ?_, rfl⟩
  have hne : Nonempty (closedBall (0 : E) 1) := ⟨z⟩
  -- the inverse of `φ` read in a chart at `φ z`
  let k : M → closedBall (0 : E) 1 := Function.invFun φ
  have hk : ∀ x ∈ range φ, φ (k x) = x := fun x hx => Function.invFun_eq hx
  have hkc : ContinuousOn k (range φ) :=
    hφ.isInducing.continuousOn_iff.2 (continuousOn_id.congr hk)
  let e := extChartAt I (φ z)
  let O : Set E := interior e.target ∩ e.symm ⁻¹' interior (range φ)
  have hO : IsOpen O :=
    ((continuousOn_extChartAt_symm (φ z)).mono interior_subset).isOpen_inter_preimage
      isOpen_interior isOpen_interior
  have hez : e.symm (e (φ z)) = φ z := extChartAt_to_inv (φ z)
  have hOr : ∀ w ∈ O, e.symm w ∈ range φ := fun w hw => interior_subset hw.2
  have hopen : IsOpen ((fun w => (k (e.symm w) : E)) '' O) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hO
      (continuous_subtype_val.comp_continuousOn (hkc.comp
        ((continuousOn_extChartAt_symm (φ z)).mono fun w hw => interior_subset hw.1) hOr))
      fun w hw w' hw' h => ?_
    refine e.symm.injOn (interior_subset hw.1) (interior_subset hw'.1) ?_
    rw [← hk _ (hOr w hw), ← hk _ (hOr w' hw'), Subtype.ext h]
  have hmem : (z : E) ∈ (fun w => (k (e.symm w) : E)) '' O := by
    refine ⟨e (φ z), ⟨I.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint, ?_⟩, ?_⟩
    · rw [mem_preimage, hez]
      exact hx
    · show (k (e.symm (e (φ z))) : E) = z
      rw [hez, show k (φ z) = z from Function.leftInverse_invFun hφ.injective z]
  have hsub : (fun w => (k (e.symm w) : E)) '' O ⊆ closedBall 0 1 := by
    rintro _ ⟨w, -, rfl⟩
    exact (k (e.symm w)).2
  have h := interior_maximal hsub hopen hmem
  rw [interior_closedBall (0 : E) one_ne_zero] at h
  simpa using h

/-- The interior of an embedded closed ball of full positive dimension is not the whole of a
manifold without boundary. -/
theorem exists_notMem_interior_range_closedBall [Nontrivial E] [BoundarylessManifold I M]
    {φ : closedBall (0 : E) 1 → M} (hφ : IsEmbedding φ) : ∃ x, x ∉ interior (range φ) := by
  obtain ⟨z, hz⟩ := exists_norm_eq E zero_le_one
  refine ⟨φ ⟨z, by simp [hz]⟩, ?_⟩
  rw [interior_range_closedBall I hφ]
  rintro ⟨w, hw, hwz⟩
  rw [hφ.injective hwz] at hw
  exact hw.ne hz

end Manifold
