/-
Framings turned to the viewer by a weight of the place seen by the viewer.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CutLevels

/-!
# Framings blended by a weight of the place in front

A weight of the place across and the height turns the framings to the viewer only in part of a
level, as is needed where lines at the sides of a slab are framed to the viewer and nothing is
known of what runs between them.

## Main results

* `FurtherProofs.Orbifold.exists_placeBlendedFramings`: the turned framings, with the same
  value.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.FRS FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C}

/-- **Framings turned to the viewer by a weight of the place in front.**  Where the weight is not
zero the framings are on the side of the viewer, and it vanishes near the faces and at the
coupons. -/
theorem exists_placeBlendedFramings (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (D : Diagram A B) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hface : ∀ y top, ∀ᶠ z in 𝓝 ((y, level top) : ℝ × ℝ), χ z = 0)
    (hplaque : ∀ c, ∀ q ∈ unitSquare, χ (D.plaque c q).2 = 0)
    (hview : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, χ (D.strand r s).2 ≠ 0 →
      (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
          0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) :
    ∃ E : Diagram A B, E.shape = Shape.mk D.graph D.colouring D.strand
        (fun r s => viewerBlend (χ (D.strand r s).2) (D.framing r s)) D.plaque ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  have hsm : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      viewerBlend (z.1 * χ (D.strand r z.2).2) (D.framing r z.2) := fun r => by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 * χ (D.strand r z.2).2 :=
      contDiff_fst.mul (hχ.comp ((D.strand_contDiff r).comp contDiff_snd).snd)
    exact ((contDiff_const.sub h).smul ((D.framing_contDiff r).comp contDiff_snd)).add
      (h.smul contDiff_const)
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ S : Diagram A B, S.shape = Shape.mk D.graph D.colouring
      D.strand (fun r s => viewerBlend (t * χ (D.strand r s).2) (D.framing r s)) D.plaque := by
    intro t ht
    refine ⟨{ D with
      framing := fun r s => viewerBlend (t * χ (D.strand r s).2) (D.framing r s)
      framing_contDiff := fun r => (hsm r).comp (contDiff_const.prodMk contDiff_id)
      framing_independent := fun r s hs => ?_
      annular_periodic := fun r hr => ⟨(D.annular_periodic r hr).1, fun s => by
        simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
      legs_attached := fun c top => ?_
      free_end := fun b hb => ?_ }, rfl⟩
    · by_cases h : χ (D.strand r s).2 = 0
      · simpa [h, viewerBlend_zero] using D.framing_independent r s hs
      · exact (viewer_viewerBlend ⟨mul_nonneg ht.1 (hχ01 _).1,
          mul_le_one₀ ht.2 (hχ01 _).1 (hχ01 _).2⟩ (hview r s hs h)).2
    · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [List.forall₂_iff_zip] at h3 ⊢
      refine ⟨h3.1, fun {b x} hbx => ?_⟩
      obtain ⟨e₁, e₂, e₃⟩ := h3.2 hbx
      refine ⟨e₁, e₂, ?_⟩
      have hx := h2 x (List.of_mem_zip hbx).2
      have h0 : χ (D.strand b.1 (level b.2)).2 = 0 := by
        rw [e₁]
        exact hplaque c (x, level top) ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩
      simp only [h0, mul_zero, viewerBlend_zero]
      exact e₃
    · obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := D.free_end b hb
      have hev : ∀ᶠ z in 𝓝 (D.strand b.1 (level b.2)).2, χ z = 0 := by
        rw [h3]
        exact hface _ top
      refine ⟨top, a, ha, h1, h2, h3,
        by simp [hev.self_of_nhds, viewerBlend_zero, h4], ?_⟩
      filter_upwards [h5, ((D.strand_contDiff b.1).continuous.snd.continuousAt.eventually
        hev).filter_mono nhdsWithin_le_nhds] with s hs hs'
      exact ⟨hs.1, hs.2.1, by simp [hs', hev.self_of_nhds, viewerBlend_zero, hs.2.2]⟩
  obtain ⟨E, hE⟩ := hex 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at hE
  refine ⟨E, hE, (IsDeformableTo.presentedVal_eq (hθ := hθ) (hA := hA) (hB := hB)
    (Relation.EqvGen.rel D E (Or.inr
    ⟨fun r z => D.strand r z.2, fun r z => viewerBlend (z.1 * χ (D.strand r z.2).2)
      (D.framing r z.2), fun c z => D.plaque c z.2,
      fun r => ((D.strand_contDiff r).comp contDiff_snd).contDiffOn,
      fun r => (hsm r).contDiffOn,
      fun c => ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn,
      fun t ht => hex t ht, ?_, ?_⟩))).symm⟩
  · simp only [data, zero_mul, viewerBlend_zero]
  · simp only [one_mul]
    exact hE

end FurtherProofs.Orbifold

end
