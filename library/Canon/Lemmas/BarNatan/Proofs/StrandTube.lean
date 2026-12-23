/-
A saddle and the same saddle back.
-/
import Canon.Lemmas.BarNatan.Proofs.SaddleTube
import Canon.Lemmas.BarNatan.Proofs.StrandMerge
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.SpanningArc

/-!
# A saddle and the same saddle back

A saddle between two strands, followed by the same saddle back, is a tube between the two strands.
In `Cob³/l(B)` it is a circle that splits off one of the two strands and merges with the other one.

## Main results

* `BarNatan.DiskCob3l.exists_split_comp_merge`
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan

variable {B : Set ℂ}

namespace DiskCob3

variable {S T : DiskCob3 B} {D : Set ℂ} {φ : ℂ → ℂ}

/-- The left line of a window is seen through a window with one strand, which contains the left part
and has its centre at a given height. -/
theorem IsWindow.exists_isStrand (hφ : IsWindow S.curve D φ) :
    ∃ g, IsStrand S g ∧ g 0 = φ ⟨-2, 7 / 4⟩ ∧ φ '' leftPart ⊆ g '' ball 0 1 := by
  have hc : Continuous fun z : ℂ => (⟨-2 + 39 / 10 * z.im, 7 / 4 + 10 * z.re⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun z : ℂ => (-2 + 39 / 10 * z.im, 7 / 4 + 10 * z.re)) (by fun_prop)
  have hi : (fun z : ℂ => (⟨-2 + 39 / 10 * z.im, 7 / 4 + 10 * z.re⟩ : ℂ)).Injective := by
    intro z w h
    have h1 : -2 + 39 / 10 * z.im = -2 + 39 / 10 * w.im := congrArg Complex.re h
    have h2 : 7 / 4 + 10 * z.re = 7 / 4 + 10 * w.re := congrArg Complex.im h
    exact Complex.ext (by linarith) (by linarith)
  obtain ⟨g, hg⟩ := Jordan.exists_homeomorph_extend_cell (Jordan.isJordanCurve_sphere one_pos)
    (hφ.isOpenEmbedding.continuous.comp hc).continuousOn (hφ.injective.comp hi).injOn
  rw [Jordan.cell_sphere one_pos] at hg
  refine ⟨g, ⟨?_, fun z hz => ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hg hz ▸ hφ.range_subset ⟨_, rfl⟩
  · have h1 := abs_le.1 ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    rw [hg hz, Function.comp_apply, hφ.mem_iff, abs_eq two_pos.le]
    dsimp only
    constructor
    · rintro (h | h) <;> linarith
    · exact fun h => Or.inr (by linarith)
  · rw [hg (mem_closedBall_self zero_le_one), Function.comp_apply]
    simp
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hz : (⟨(2 * w.re - 7 / 4) / 10, 35 / 39 * w.im⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply] at hw
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
        Complex.normSq_apply]
      dsimp only
      nlinarith [sq_nonneg (w.re + 1), sq_nonneg (w.im)]
    refine ⟨_, hz, (hg (ball_subset_closedBall hz)).trans (congrArg φ ?_)⟩
    apply Complex.ext <;> simp only [leftMap] <;> ring

/-- The tube is the same for the reflected window. -/
theorem AddsDisc.tube_mirror (h : AddsDisc S T D) (hφ : IsWindow S.curve D φ) :
    h.tube hφ.mirror = h.tube hφ := by
  refine homMk_eq_homMk.2 ?_
  rw [windowSurface_comp mirror fun w t => ?_]
  simp only [windowSolid, sides, mem_union, mem_prod, Complex.mem_reProdIm, re_mirror, im_mirror,
    mem_Icc, mem_Iic, mem_Ici, mem_univ, and_true, mem_empty_iff_false, and_false, or_false]
  grind

end DiskCob3

namespace DiskCob3l

open DiskCob3

/-- **A saddle and the same saddle back** are a circle that splits off one of the two strands and
merges with the other one. -/
theorem exists_split_comp_merge {S S' : DiskCob3 B} {C : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ}
    (h : SaddleAt S S' C k a) :
    ∃ (T : DiskCob3 B) (D : Set ℂ) (hD : AddsDisc S T D) (g g' : ℂ ≃ₜ ℂ) (w : ℂ), ‖w‖ < 1 ∧
      IsStrand S g ∧ IsStrand S g' ∧ D ⊆ g '' ball 0 1 ∧ D ⊆ g' '' ball 0 1 ∧
      g 0 = k w ∧ g' 0 = k (-w) ∧
      (proj B).map (DiskCob3.homMk C h.isCobordism) ≫
        (proj B).map (reverse (DiskCob3.homMk C h.isCobordism)) = split g hD ≫ merge g' hD ∧
      split g hD ≫ merge g' hD = split g' hD ≫ merge g hD := by
  obtain ⟨T, D, hD, φ, hφ, w, -, hw, h2, h2', hC⟩ := h.exists_tube
  obtain ⟨g, hg, hg0, hφg⟩ := hφ.mirror.exists_isStrand
  obtain ⟨g', hg', hg0', hφg'⟩ := hφ.exists_isStrand
  have hsub : ∀ {φ : ℂ → ℂ} {g : ℂ ≃ₜ ℂ}, IsWindow S.curve D φ →
      φ '' leftPart ⊆ g '' ball 0 1 → D ⊆ g '' ball 0 1 := fun hφ h => by
    rw [← hφ.image_square]
    exact (image_mono square_subset_leftPart).trans h
  have e : split g hD ≫ merge g' hD = (proj B).map (hD.tube hφ) := by
    rw [split_eq_map hD hg hφ fun z hz => ?_, (merge_eq_map hD hg' hφ hφg').1, hD.map_tube]
    exact mirror_mirror z ▸ hφg (mem_image_of_mem _ hz)
  have e' : split g' hD ≫ merge g hD = (proj B).map (hD.tube hφ.mirror) := by
    rw [split_eq_map hD hg' hφ.mirror fun z hz => hφg' (mem_image_of_mem φ hz),
      (merge_eq_map hD hg hφ.mirror hφg).1, hD.map_tube]
  refine ⟨T, D, hD, g, g', w, hw, hg, hg', hsub hφ.mirror hφg, hsub hφ hφg', ?_, ?_, ?_, ?_⟩
  · rw [hg0, ← h2]
    exact congrArg φ (Complex.ext (neg_neg 2) (im_mirror _))
  · rw [hg0', h2']
  · rw [← Functor.map_comp, hC, e]
  · rw [e, e', hD.tube_mirror]

end DiskCob3l

end BarNatan
