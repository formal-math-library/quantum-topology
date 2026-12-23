/-
Drawings of pictures of the tube in the column.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnPull
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.BentColours
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily

/-!
# Drawings of pictures in the column

A picture in the coordinates of the new tube is drawn by a diagram after a pull `G` to the column
when, where the picture meets the slab of the column, `G` takes it to the ribbons and coupons of
the diagram.  A diffeomorphism which is `G` there and the identity elsewhere then carries the
image of the picture to its part off the slab with the drawing in the column.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.pullDomain ε`: where the pulls are given by their formulas.
* `DefectTQFT.FRS.IsColumnDrawing ε G P d`: the diagram draws the picture.

## Main results

* `DefectTQFT.FRS.IsColumnDrawing.map_image`: the image of the picture.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Real Filter
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The points of the tube at which the pulls to the column are given by their formulas. -/
def Horseshoe.pullDomain (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | Horseshoe.loopUndo ε q ∈ Horseshoe.loopDomain ε ∧
    |(Horseshoe.spiralsUndo (Horseshoe.tubeUndo q)).1| < 4 / 5}

theorem Horseshoe.isOpen_pullDomain {ε : ℝ} (hε : 0 < ε) : IsOpen (Horseshoe.pullDomain ε) := by
  have hs : Continuous Horseshoe.spiralsUndo :=
    ((Horseshoe.contDiff_spiral 0 1).comp (Horseshoe.contDiff_spiral π (-1))).continuous
  exact (Horseshoe.isOpen_loopDomain.preimage (Horseshoe.contDiff_loopUndo hε).continuous).inter
    (isOpen_lt (continuous_fst.comp (hs.comp Horseshoe.contDiff_tubeUndo.continuous)).abs
      continuous_const)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram `d` draws the picture `P` after the pull `G`. -/
structure IsColumnDrawing (ε : ℝ) (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (P : Figure C)
    {A A' : Boundary C} (d : Diagram A A') : Prop where
  /-- The picture is given over less than a turn of the core. -/
  angle : ∀ z ∈ P.1, z.1.1 ∈ Icc (-(π / 2)) (3 * π / 2)
  /-- It meets the slab where the pull is given. -/
  mem_domain : ∀ z ∈ P.1, Horseshoe.loopUndo ε z.1 ∈ Horseshoe.columnCoord ε '' columnSlab →
    z.1 ∈ Horseshoe.pullDomain ε
  /-- So do its coupons. -/
  coupon_domain : ∀ w ∈ P.2, ∀ q, w.1 q ∈ Horseshoe.pullDomain ε
  /-- The ribbons in the slab. -/
  strands : (drawingColumn A A' d.figure).1 =
    {z ∈ (Figure.map G ({z ∈ P.1 | z.1 ∈ Horseshoe.pullDomain ε}, P.2)).1 | z.1 ∈ columnSlab}
  /-- Each coupon of the diagram is that of one of the picture. -/
  coupon_mem : ∀ w ∈ d.figure.2, ∃ w' ∈ P.2, w'.2 = w.2 ∧ IsSameCoupon (G ∘ w'.1) w.1
  /-- And conversely. -/
  coupon_cover : ∀ w' ∈ P.2, ∃ w ∈ d.figure.2, w'.2 = w.2 ∧ IsSameCoupon (G ∘ w'.1) w.1

variable {S T : DecoratedSurface C} {W : BordismB S.surface T.surface}
  {τ : Circle × ℂ → W.carrier} {Sg : RT.TubeSurgery W τ} {ε : ℝ}
  {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P : Figure C} {A A' : Boundary C} {d : Diagram A A'}

/-- **The image of a picture under the map of its drawing.** -/
theorem IsColumnDrawing.map_image (h : IsColumnDrawing ε G P d) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) (hG : ∀ q ∈ Horseshoe.pullDomain ε, DifferentiableAt ℝ G q)
    (hGdom : ∀ q ∈ Horseshoe.pullDomain ε,
      Horseshoe.columnCoord ε (G q) ∈ Horseshoe.loopDomain ε)
    {H : Sg.manifold.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Sg.manifold.carrier}
    (hfix : ∀ y ∉ tubeColumn Sg ε '' columnSlab, ∀ᶠ y' in 𝓝 y, H y' = y')
    (hHG : ∀ q ∈ Horseshoe.pullDomain ε, H (tubePlace Sg q) = tubeColumn Sg ε (G q)) :
    BordismFigure.map H (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) P) =
      (({z ∈ (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg) P).1 |
          z.1 ∉ tubeColumn Sg ε '' columnSlab}, ∅) : BordismFigure C Sg.manifold.carrier) ⊔
        Figure.image (𝓡∂ (2 + 1)) (tubeColumn Sg ε) (drawingColumn A A' d.figure) := by
  have htube : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) :=
    mdifferentiable_tubePlace Sg
  obtain ⟨-, hcolU, -, hinj, -⟩ := isChart_tubeColumn Sg hε hε1
  have hH : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H := H.contMDiff.mdifferentiable (by simp)
  have hχ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeColumn Sg ε) :=
    htube.comp (((Horseshoe.contDiff_loopChart hε).comp
      (Horseshoe.contDiff_columnCoord (ε := ε))).contMDiff.mdifferentiable (by simp))
  have hback : ∀ y, H y ∈ tubeColumn Sg ε '' columnSlab ↔ y ∈ tubeColumn Sg ε '' columnSlab :=
    fun y => by
      refine ⟨fun hy => by_contra fun hn => hn ((hfix y hn).self_of_nhds ▸ hy),
        fun hy => by_contra fun hn => ?_⟩
      have e : H y = y := H.injective (hfix _ hn).self_of_nhds
      exact hn (e.symm ▸ hy)
  have hmeet : ∀ z ∈ P.1, tubePlace Sg z.1 ∈ tubeColumn Sg ε '' columnSlab →
      z.1 ∈ Horseshoe.pullDomain ε := by
    rintro z hz ⟨p, hp, e⟩
    refine h.mem_domain z hz ⟨p, hp, ?_⟩
    have hp' := Horseshoe.columnCoord_mem hε (DGGPR.Spanning.columnSlab_subset_column hp)
    obtain ⟨l1, l2⟩ := Horseshoe.loopChart_fst_mem hε hε1
      (p := Horseshoe.columnCoord ε p) ⟨by linarith [hp'.2.1.1], by linarith [hp'.2.1.2]⟩
    obtain ⟨z1, z2⟩ := h.angle z hz
    obtain ⟨e1, e2⟩ := (tubePlace_eq_iff Sg).1 e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1
    have hπ := pi_gt_three
    simp only [Function.comp_apply] at hm e2
    have hm0 : m = 0 := by
      have h1 : -1 < (m : ℝ) := by
        by_contra hn
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) (show 0 ≤ 2 * π by positivity)]
      have h2 : (m : ℝ) < 1 := by
        by_contra hn
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) (show 0 ≤ 2 * π by positivity)]
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    have e3 : Horseshoe.loopChart ε (Horseshoe.columnCoord ε p) = z.1 :=
      Prod.ext (by simpa [hm0] using hm) e2
    rw [← e3, Horseshoe.loopUndo_loopChart]
  have key : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      z.1 ∈ Horseshoe.pullDomain ε →
      (⟨H (tubePlace Sg z.1), mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg z.1)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) z.1 z.2.1),
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg z.1)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) z.1 z.2.2.1), z.2.2.2⟩ :
        Σ x : Sg.manifold.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
      pushPoint (tubeColumn Sg ε) (G z.1, fderiv ℝ G z.1 z.2.1, fderiv ℝ G z.1 z.2.2.1,
        z.2.2.2) := by
    intro z hz
    have hev : H ∘ tubePlace Sg =ᶠ[𝓝 z.1] tubeColumn Sg ε ∘ G :=
      ((Horseshoe.isOpen_pullDomain hε).eventually_mem hz).mono hHG
    have hd : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg z.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubePlace Sg) z.1 v) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeColumn Sg ε) (G z.1) (fderiv ℝ G z.1 v) := by
      intro v
      have e : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (H ∘ tubePlace Sg) z.1 v :
          EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tubeColumn Sg ε ∘ G) z.1 v := by
        rw [hev.mfderiv_eq]
        rfl
      have e1 := mfderiv_comp_apply z.1 (hH _) (htube z.1) v
      have e2 := mfderiv_comp_apply z.1 (hχ _) (hG _ hz).mdifferentiableAt v
      rw [mfderiv_eq_fderiv] at e2
      exact (e1.symm.trans e).trans e2
    exact figurePoint_ext (hHG _ hz) (hd _) (hd _) _
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' P.1) = _ ∪ _ '' _
    rw [h.strands]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      by_cases hy : tubePlace Sg z.1 ∈ tubeColumn Sg ε '' columnSlab
      · have hd := hmeet z hz hy
        refine Or.inr ⟨_, ⟨⟨z, ⟨hz, hd⟩, rfl⟩, ?_⟩, (key z hd).symm⟩
        obtain ⟨p, hp, e⟩ := (hback _).2 hy
        have e' : tubeColumn Sg ε p = tubeColumn Sg ε (G z.1) := e.trans (hHG _ hd)
        have hpe : p = G z.1 :=
          hinj (hcolU (DGGPR.Spanning.columnSlab_subset_column hp)) (hGdom _ hd) e'
        exact (show G z.1 ∈ columnSlab from hpe ▸ hp)
      · refine Or.inl ⟨?_, ?_⟩
        · refine ⟨z, hz, ?_⟩
          have h0 := hfix _ hy
          have hd : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg z.1) v = v := by
            intro v
            rw [Filter.EventuallyEq.mfderiv_eq (f₁ := ⇑H) (f := id) h0, mfderiv_id]
            rfl
          exact (figurePoint_ext h0.self_of_nhds (hd _) (hd _) _).symm
        · show H (tubePlace Sg z.1) ∉ _
          rwa [(hfix _ hy).self_of_nhds]
    · rintro x (⟨⟨z, hz, rfl⟩, hy⟩ | ⟨_, ⟨⟨z, ⟨hz, hd⟩, rfl⟩, -⟩, rfl⟩)
      · refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
        have h0 := hfix _ hy
        have hd : ∀ v, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) H (tubePlace Sg z.1) v = v := by
          intro v
          rw [Filter.EventuallyEq.mfderiv_eq (f₁ := ⇑H) (f := id) h0, mfderiv_id]
          rfl
        exact figurePoint_ext h0.self_of_nhds (hd _) (hd _) _
      · exact ⟨_, ⟨z, hz, rfl⟩, key z hd⟩
  · show _ '' {w | _} = ∅ ∪ {w | _}
    rw [empty_union]
    apply Subset.antisymm
    · rintro _ ⟨w, ⟨w₀, hw₀, hc, hs⟩, rfl⟩
      obtain ⟨w₁, hw₁, hc₁, hs₁⟩ := h.coupon_cover w₀ hw₀
      refine ⟨w₁, hw₁, hc.trans hc₁, ?_⟩
      have e : H ∘ tubePlace Sg ∘ w₀.1 = tubeColumn Sg ε ∘ G ∘ w₀.1 :=
        funext fun q => hHG _ (h.coupon_domain w₀ hw₀ q)
      exact (hs₁.symm.comp_left _).trans (e ▸ hs.comp_left H)
    · rintro w ⟨w₁, hw₁, hc, hs⟩
      obtain ⟨w₀, hw₀, hc₀, hs₀⟩ := h.coupon_mem w₁ hw₁
      refine ⟨(H.symm ∘ w.1, w.2), ⟨w₀, hw₀, hc.trans hc₀.symm, ?_⟩,
        Prod.ext (funext fun q => H.apply_symm_apply (w.1 q)) rfl⟩
      have e : H ∘ tubePlace Sg ∘ w₀.1 = tubeColumn Sg ε ∘ G ∘ w₀.1 :=
        funext fun q => hHG _ (h.coupon_domain w₀ hw₀ q)
      have hw : IsSameCoupon (H ∘ tubePlace Sg ∘ w₀.1) w.1 :=
        e ▸ (hs₀.comp_left (tubeColumn Sg ε)).trans hs
      have h' := hw.comp_left H.symm
      rwa [show H.symm ∘ H ∘ tubePlace Sg ∘ w₀.1 = tubePlace Sg ∘ w₀.1 from
        funext fun q => H.symm_apply_apply _] at h'

end DefectTQFT.FRS

end
