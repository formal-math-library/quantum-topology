/-
The depth of a collar is regular at the line of the module ribbons.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# The differential of the depth

## Main results

* `DefectTQFT.FRS.IsCollar.mfderiv_ne_zero`: the differential of the depth does not vanish in the
  collar.
* `DefectTQFT.FRS.Model.exists_mfderiv_depth_neg`: some vector decreases the depth.
-/

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An inner point is sent to the boundary by a differential of rank one at most. -/
theorem mfderiv_apply_zero_of_boundary [IsManifold (𝓡∂ 2) ∞ X] {f : X → X} {x : X}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x) (hx : x ∈ (𝓡∂ 2).interior X)
    (hfx : f x ∈ (𝓡∂ 2).boundary X) (v : TangentSpace (𝓡∂ 2) x) :
    (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) 0 = 0 := by
  set e := extChartAt (𝓡∂ 2) x with he
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) x f with hg
  have hnhd : range (𝓡∂ 2) ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.1 hx
  have hD : DifferentiableAt ℝ g (e x) :=
    hf.differentiableWithinAt_writtenInExtChartAt.differentiableAt hnhd
  have hd : mfderiv (𝓡∂ 2) (𝓡∂ 2) f x = fderiv ℝ g (e x) := by
    rw [hf.mfderiv, fderivWithin_of_mem_nhds hnhd]
  have hmin : IsLocalMin (fun z => g z 0) (e x) := by
    have hb : g (e x) 0 = 0 := by
      show extChartAt (𝓡∂ 2) (f x) (f (e.symm (e x))) 0 = 0
      rw [e.left_inv (mem_extChartAt_source x)]
      have : (𝓡∂ 2).IsBoundaryPoint (f x) := hfx
      rw [ModelWithCorners.isBoundaryPoint_iff,
        frontier_range_modelWithCornersEuclideanHalfSpace] at this
      exact this.symm
    filter_upwards with z
    rw [hb]
    exact ((chartAt (EuclideanHalfSpace 2) (f x)) (f (e.symm z))).2
  have h0 := hmin.fderiv_eq_zero
  have hcomp : fderiv ℝ (fun z => g z 0) (e x) =
      (EuclideanSpace.proj (0 : Fin 2)).comp (fderiv ℝ g (e x)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (e x) hD.hasFDerivAt).fderiv
  rw [hd]
  rw [hcomp] at h0
  exact DFunLike.congr_fun h0 v

/-- **The differential of the depth does not vanish in the collar.** -/
theorem IsCollar.mfderiv_ne_zero [IsManifold (𝓡∂ 2) ∞ X] {d : X → ℝ} {π : X → X}
    (h : IsCollar d π) {x : X} (hx : d x ≤ 1) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x ≠ 0 := by
  by_cases hb : x ∈ (𝓡∂ 2).boundary X
  · exact h.1.mfderiv_ne_zero x hb
  intro h0
  have hint : x ∈ (𝓡∂ 2).interior X := by
    rw [← ModelWithCorners.compl_boundary]
    exact hb
  have hπ := (h.2.1 x hx).mdifferentiableAt (by simp)
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) π x with hL
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => h.2.2.2.1 x hx v (by rw [h0]; rfl) hv
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj
    (EuclideanSpace.single 0 1)
  have := mfderiv_apply_zero_of_boundary hπ hint (h.2.2.2.2.mapsTo hx).1 v
  rw [show (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) π x v) =
    EuclideanSpace.single 0 1 from hv] at this
  simp at this

end DefectTQFT.FRS

namespace DefectTQFT.FRS.Model

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  (P : Model D)

/-- In the collar some vector decreases the depth. -/
theorem exists_mfderiv_depth_neg {x : X.carrier} (hx : P.depth x ≤ 1) :
    ∃ n : TangentSpace (𝓡∂ 2) x, (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth x n) < 0 := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (P.isCollar.mfderiv_ne_zero hx)
  rcases lt_or_gt_of_ne (show (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth x v) ≠ 0 from hv) with
    h | h
  · exact ⟨v, h⟩
  · refine ⟨-v, ?_⟩
    rw [map_neg]
    exact (neg_lt_zero (α := ℝ)).2 h

end DefectTQFT.FRS.Model

end
