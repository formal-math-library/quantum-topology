/-
The model double covering of the ball branched along bridges.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Body
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.BranchedCover.TubeLift

/-!
# The model covering of the ball

Squaring the normal coordinate of the axis is a double covering of space branched along the
axis.  Followed by a homeomorphism of space that carries the body onto the closed ball it is the
model of a covering of the ball branched along bridges: the part of the branch set in the open
ball has flat charts, one for each interval, and a path-connected complement.

## Main results

* `BranchedCover.BridgeModel.isDoubleBranchedCover_restrictPreimage_of_isOpen`.
* `BranchedCover.BridgeModel.isDoubleBranchedCover_sq`.
* `BranchedCover.BridgeModel.exists_flatCharts_ball`.
-/

open Set Metric Topology Manifold3

noncomputable section

namespace BranchedCover.BridgeModel

/-- A double branched covering restricts to one over an open part of the base. -/
theorem isDoubleBranchedCover_restrictPreimage_of_isOpen {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] {p : M → X} {B S : Set X} (h : IsDoubleBranchedCover p B)
    (hS : IsOpen S) : IsDoubleBranchedCover (S.restrictPreimage p) (Subtype.val ⁻¹' B) := by
  have hP := isDoubleBranchedCover_pullback_fst h (g := (Subtype.val : S → X))
    continuous_subtype_val hS.isOpenMap_subtype_val
    fun _ => ⟨univ, Filter.univ_mem, Subtype.val_injective.injOn⟩
  let G : p ⁻¹' S ≃ₜ {x : S × M // (x.1 : X) = p x.2} :=
    { toFun := fun y => ⟨(⟨p y, y.2⟩, y), rfl⟩
      invFun := fun x => ⟨x.1.2, by
        show p x.1.2 ∈ S
        rw [← x.2]
        exact x.1.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Prod.ext (Subtype.ext x.2.symm) rfl)
      continuous_toFun := (Continuous.prodMk
        (((continuous_of_isDoubleBranchedCover h).comp continuous_subtype_val).subtype_mk _)
        continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_snd.comp continuous_subtype_val).subtype_mk fun x => by
        show p x.1.2 ∈ S
        rw [← x.2]
        exact x.1.1.2 }
  exact isDoubleBranchedCover_comp_homeomorph hP G

/-- Squaring the normal coordinate of the axis is a double covering branched along it. -/
theorem isDoubleBranchedCover_sq :
    IsDoubleBranchedCover (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) {q | q.1 = 0} := by
  have h := isDoubleBranchedCover_homeomorph_comp (isDoubleBranchedCover_comp_homeomorph
    isDoubleBranchedCover_real_prod_sq (Homeomorph.prodComm ℂ ℝ)) (Homeomorph.prodComm ℝ ℂ)
  have hset : Homeomorph.prodComm ℝ ℂ '' {q : ℝ × ℂ | q.2 = 0} = {q : ℂ × ℝ | q.1 = 0} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [hset] at h
  exact h

/-- When a homeomorphism of space carries the open body onto the open ball, the image of the axis
has a path-connected complement in the ball and is there covered by flat charts, one for each
interval. -/
theorem exists_flatCharts_ball {g : ℕ} (F : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hU : F ⁻¹' ball 0 1 = openBody g) :
    IsPathConnected (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ F '' {q | q.1 = 0}) ∧
      ∃ c : Fin (g + 1) → FlatChart (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (Subtype.val ⁻¹' (F '' {q | q.1 = 0})),
        Subtype.val ⁻¹' (F '' {q | q.1 = 0}) ⊆ ⋃ i, (c i).source := by
  set S : Set (EuclideanSpace ℝ (Fin 3)) := F '' {q | q.1 = 0} with hS
  have haxis' : ∀ x : ℝ, F (0, x) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      ∃ i, x ∈ Ioo (leftEnd g i) (rightEnd g i) := fun x => by
    rw [← (axis_mem_body_iff g x).2, ← hU]
    rfl
  refine ⟨?_, ?_⟩
  · have h1 : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ S = F '' (openBody g \ {q | q.1 = 0}) := by
      rw [image_sdiff F.injective, ← hU, F.image_preimage]
    rw [h1]
    exact (isPathConnected_interior_diff_axis g).image F.continuous
  · choose c hc using exists_flatChart_interval g
    let FU : openBody g ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (Homeomorph.setCongr hU.symm).trans
        { toFun := fun q => ⟨F q.1, q.2⟩
          invFun := fun y => ⟨F.symm y, by
            rw [mem_preimage, F.apply_symm_apply]
            exact y.2⟩
          left_inv := fun q => Subtype.ext (F.symm_apply_apply q.1)
          right_inv := fun y => Subtype.ext (F.apply_symm_apply y)
          continuous_toFun := (F.continuous.comp continuous_subtype_val).subtype_mk fun q => q.2
          continuous_invFun := (F.symm.continuous.comp continuous_subtype_val).subtype_mk fun y =>
            by
              rw [mem_preimage, Function.comp_apply, F.apply_symm_apply]
              exact y.2 }
    have hFU : ∀ q : openBody g, (q : ℂ × ℝ).1 = 0 ↔
        FU q ∈ (Subtype.val ⁻¹' S : Set (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := fun q =>
      ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨q', hq', e⟩ => F.injective e ▸ hq'⟩
    refine ⟨fun i => ⟨FU '' (c i).source, FU.isOpenMap _ (c i).isOpen_source,
      (FU.image (c i).source).symm.trans (c i).toHomeomorph, fun y => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨_, q, hq, rfl⟩ := y
      rw [← hFU]
      have e : (FU.image (c i).source).symm ⟨FU q, mem_image_of_mem FU hq⟩ = ⟨q, hq⟩ := by
        rw [Homeomorph.symm_apply_eq]
        rfl
      show _ ↔ ((c i).toHomeomorph ((FU.image (c i).source).symm ⟨FU q, _⟩)).1 = 0
      rw [e, ← (c i).mem_iff]
      rfl
    · obtain ⟨⟨w, x⟩, hw, e⟩ := hy
      obtain rfl : w = 0 := hw
      obtain ⟨i, hi⟩ := (haxis' x).1 (e ▸ y.2)
      refine mem_iUnion.2 ⟨i, ⟨⟨(0, x), (axis_mem_body_iff g x).2.2 ⟨i, hi⟩⟩, hc i _ rfl hi, ?_⟩⟩
      exact Subtype.ext e

end BranchedCover.BridgeModel
