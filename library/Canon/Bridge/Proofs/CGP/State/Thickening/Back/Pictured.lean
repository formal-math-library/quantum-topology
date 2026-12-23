/-
A picture in the cube as a reading with ends on two faces.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.FaceReading
import Canon.Bridge.Proofs.CGP.State.Thickening.Picture

/-!
# A picture in the cube as a reading

The picture of a cobordism with adapted collars, read in coordinates of space, is a reading with
the ends on the two faces.

## Main results

* `CGP.exists_faceReading`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open Canon (collarModel differential)

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}

/-- **Every cobordism with adapted collars has a reading** with its ends on the two faces. -/
theorem exists_faceReading (W : Canon.DecoratedCobordism S.toOther S'.toOther)
    (hI : W.HasAdaptedInCollar) (hO : W.HasAdaptedCollar) : Nonempty (FaceReading W) := by
  obtain ⟨P⟩ := Bridge.exists_facePicture (B := W.bordism) (G := W.graph)
    (P := S.toOther.startPoints) (Q := S'.toOther.endPoints) hI.toHasStraightEnds
    hO.toHasStraightEnds
  choose gI UI dI hUI hmI hdI hdI1 hptI hgdI hbI hgI _hinjI hprI using P.bottom_product
  choose gO UO dO hUO hmO hdO hdO1 hptO hgdO hbO hgO _hinjO hprO using P.top_product
  obtain ⟨w, hw, hwI, hwO, hw1⟩ : ∃ w : ℝ, 0 < w ∧ (∀ j, w ≤ dI j) ∧ (∀ j, w ≤ dO j) ∧
      P.scale * w < 1 := by
    have h := ((Filter.eventually_all.2 fun j => Ioc_mem_nhdsGT (hdI j)).and
      (Filter.eventually_all.2 fun j => Ioc_mem_nhdsGT (hdO j))).and
        (Ioo_mem_nhdsGT (inv_pos.2 P.scale_pos))
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := Filter.Eventually.exists h
    refine ⟨w, h3.1, fun j => (h1 j).2, fun j => (h2 j).2, ?_⟩
    have := mul_lt_mul_of_pos_left h3.2 P.scale_pos
    rwa [mul_inv_cancel₀ P.scale_pos.ne'] at this
  have hbij : ∀ v : EuclideanSpace ℝ (Fin 3), Knot.coords3 v = 0 → v = 0 := fun v h =>
    Knot.coords3_injective (h.trans (map_zero _).symm)
  have hC : ∀ x ∈ P.dom, mfderiv (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (Knot.coords3 ∘ P.map) x =
      (Knot.coords3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ).comp
        (mfderiv (collarModel 2) (𝓡 3) P.map x) := fun x hx => by
    rw [mfderiv_comp x Knot.coords3.differentiableAt.mdifferentiableAt
      ((P.contMDiffOn.contMDiffAt (P.isOpen_dom.mem_nhds hx)).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  refine ⟨{
    map := Knot.coords3 ∘ P.map
    dom := P.dom
    isReading :=
      { isOpen := P.isOpen_dom
        image_subset := P.image_subset
        contMDiffOn := Knot.coords3.contMDiff.comp_contMDiffOn P.contMDiffOn
        injOn := Knot.coords3_injective.comp_injOn P.injOn
        injective_mfderiv := fun x hx => by
          rw [hC x hx]
          exact Knot.coords3_injective.comp (P.bijective x hx).1 }
    preserves := fun x hx hint => by
      have h := P.preserves x hx hint
      simpa only [Function.comp_apply, _root_.Skein.ofCoords3_coords3] using h
    upward := fun c q hq => ?_
    mem_openCube := P.mem_openCube
    bottom := P.bottom
    top := P.top
    bottom_injective := P.bottom_injective
    top_injective := P.top_injective
    bottom_mem := P.bottom_mem
    top_mem := P.top_mem
    scale := P.scale
    scale_pos := P.scale_pos
    bottomMap := gI
    bottomSet := UI
    topMap := gO
    topSet := UO
    width := w
    width_pos := hw
    scale_width := hw1
    bottomMap_spec := fun j => ⟨hUI j, hmI j, hgI j, hptI j, hbI j⟩
    bottom_product := fun j q hq u hu => hprI j q hq u ⟨hu.1, hu.2.trans_le (hwI j)⟩
    topMap_spec := fun j => ⟨hUO j, hmO j, hgO j, hptO j, hbO j⟩
    top_product := fun j q hq u hu => hprO j q hq u ⟨hu.1, hu.2.trans_le (hwO j)⟩ }⟩
  have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 := RibbonSkein.OtherBridge.unitSquare_eq ▸ hq
  have hx : W.graph.coupon c q ∈ P.dom := P.image_subset (W.graph.coupon_mem c hq)
  show 0 < (mfderiv (collarModel 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (Knot.coords3 ∘ P.map) (W.graph.coupon c q)
    (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) (W.graph.coupon c) q (0, 1))).2.2
  rw [hC _ hx]
  have h := P.upward c q hq'
  have hd := mfderiv_comp q
    ((P.contMDiffOn.contMDiffAt (P.isOpen_dom.mem_nhds hx)).mdifferentiableAt (by simp))
    ((W.graph.smooth_coupon c q).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  rw [hd] at h
  exact h

end CGP

end
