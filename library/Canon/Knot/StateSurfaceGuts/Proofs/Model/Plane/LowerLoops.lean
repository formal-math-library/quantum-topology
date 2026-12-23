/-
The loops in the body under a level of the white discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Body
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.SkeinStructure.StateSurface.LowerRegions
import Canon.Lemmas.Topology.SimplyConnectedCover

/-!
# Loops in the body

Off the surface of cans and bands the body under a level of the white discs is strictly below the
projection plane. So a connected part of it lies in one lower region of the surface, which is
simply connected, and its loops die off the surface.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.underBody_neg`
* `SkeinStructure.StateSurface.BoxSystem.homotopic_refl_underBody`
-/

open Real Set Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

variable {h : ℝ → ℝ} {r c p t l : ℝ}

/-- Where the band has no height the outer parts of the leaves are strictly below the plane and
their inner ends are on the seam of the band. -/
theorem point_of_height_eq_zero (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : |p| = 1)
    (hp0 : h p = 0) (ht : t ∈ Icc (-width) width) (hl : l ∈ Icc (0 : ℝ) 2) :
    (point h r c p t l).2.2 < 0 ∨
      |(point h r c p t l).2.1| ≤ 1 ∧ (point h r c p t l).2.2 = 0 := by
  have hp' : p ∈ Icc (-1 : ℝ) 1 := abs_le.1 hp.le
  have hc1 : c ≤ |p| := not_lt.1 fun hlt => by
    have := hh.le_self p hlt.le
    linarith [hh.pos]
  rcases lt_or_ge 1 l with h1 | h1
  · left
    linarith [height_lt_knee (r := r) hh hp' ht h1, (knee_height_mem hh hp' ht).2, hh.nonneg p]
  obtain ⟨hρ1, hρ2⟩ := innerRadius_mem hr.2 (innerParam c p t)
  obtain ⟨ht1, ht2⟩ := tilt_mem hp' ht
  rw [point_of_le_one h1, bend]
  simp only [outer] at hρ2 ⊢
  rcases hl.1.eq_or_lt with rfl | h0
  · right
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl
    · rw [innerAngle_of_ge (le_innerParam hh.pos (by simpa using hc1) ht)]
      simp only [sectionPoint, hp0, sub_zero, one_mul, zero_mul, add_zero, sin_two_pi,
        cos_two_pi, mul_zero, neg_zero, mul_one]
      exact ⟨abs_le.2 ⟨by linarith [hr.1], by linarith⟩, trivial⟩
    · rw [innerAngle_of_nonpos
        (innerParam_nonpos hh.pos (neg_le_neg (by simpa using hc1)) ht)]
      simp only [sectionPoint, hp0, sub_zero, one_mul, zero_mul, add_zero, sin_zero,
        cos_zero, mul_zero, neg_zero, mul_one, neg_neg]
      exact ⟨abs_le.2 ⟨by linarith, by linarith [hr.1]⟩, trivial⟩
  · left
    have hρ : 0 < (1 - l) * innerRadius r (innerParam c p t) + l * (1 / 4) := by
      nlinarith [hr.1]
    simp only [sectionPoint, hp0, neg_zero, zero_mul, add_zero, zero_add]
    refine mul_neg_of_pos_of_neg hρ ?_
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl
    · rw [innerAngle_of_ge (le_innerParam hh.pos (by simpa using hc1) ht), one_mul,
        show outerAngle 0 1 t = 3 * π / 2 + tilt 1 t by
          simp [outerAngle, downAngle, halfLength]; ring, ← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    · rw [innerAngle_of_nonpos (innerParam_nonpos hh.pos (neg_le_neg (by simpa using hc1)) ht),
        show outerAngle 0 (-1) t = π / 2 + tilt (-1) t by
          simp [outerAngle, downAngle, halfLength]; ring, mul_zero, zero_add]
      have := sin_pos_of_pos_of_lt_pi (x := l * (π / 2 + tilt (-1) t)) (by nlinarith)
        (by nlinarith [pi_pos])
      linarith

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

variable (S : X.StateDiscs)

/-- Off the surface of cans and bands the body is strictly below the plane. -/
theorem underBody_neg {r R s : ℝ} (hr : r ∈ Ioo 0 outer) (hs : s ∈ Icc (-1 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin 3)} (hP : P ∈ X.underBody r R s)
    (hPF : P ∉ S.canSurface (1 / 4) one_pos) : P 2 < 0 := by
  rcases hP with ⟨q, z, rfl, -, -, hz⟩ | hP
  · have : lift q z 2 = z := by simp [lift]
    rw [this]
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
      abs_of_pos (show 0 < 2 + s by linarith [hs.1])] at hz
    linarith [hs.2]
  obtain ⟨x, Q, ⟨p, hp, t, ht, l, hl, rfl⟩, rfl⟩ := mem_iUnion.1 hP
  have ht' : t ∈ Icc (-width) width := ⟨by simp only [width]; linarith [hs.2, ht.1],
    by simp only [width]; linarith [hs.2, ht.2]⟩
  have h2 : X.boxSpace x (point bandProfile r crossingWidth p t l) 2 =
      (point bandProfile r crossingWidth p t l).2.2 := by simp [boxSpace, lift]
  rw [h2]
  rcases (isHeight_bandProfile.nonneg p).lt_or_eq with hpos | h0
  · linarith [point_height_le isHeight_bandProfile hr hp ht' hl]
  have hp1 : |p| = 1 := le_antisymm (abs_le.2 hp) (not_lt.1 fun hlt => by
    have : 0 < bandProfile p := mul_pos (by norm_num) (profile_pos hlt)
    linarith)
  rcases point_of_height_eq_zero isHeight_bandProfile hr hp1 h0.symm ht' hl with h | ⟨hq, hz⟩
  · exact h
  refine absurd ?_ hPF
  have hfst : (point bandProfile r crossingWidth p t l).1 = p := rfl
  rw [boxSpace, hz, hfst, StateDiscs.mem_canSurface_iff]
  exact Or.inl ⟨X.boxPlane_mem_stateCurves x hp1 hq, by norm_num⟩

/-- A loop of the body off the surface of cans and bands dies off that surface in the sphere. -/
theorem homotopic_refl_underBody
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos)) {r R s : ℝ}
    (hr : r ∈ Ioo 0 outer) (hs : s ∈ Icc (-1 : ℝ) 1)
    {y : ↥(Knot.stereoInv '' S.canSurface (1 / 4) one_pos)ᶜ} (q : Path y y)
    (hq : ∀ t, (q t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      Knot.stereoInv '' X.underBody r R s) :
    q.Homotopic (Path.refl y) := by
  set F := S.canSurface (1 / 4) one_pos with hFdef
  obtain ⟨m, T, hFT, -, -⟩ := exists_lowerSystem hF
  set B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Knot.stereoInv '' ({P | P 2 < 0} \ F) with hB
  have hsub : B ⊆ (Knot.stereoInv '' F)ᶜ := by
    rintro _ ⟨P, hP, rfl⟩ ⟨Q, hQ, hQP⟩
    exact hP.2 (Knot.stereoInv_injective hQP ▸ hQ)
  have hqB : ∀ t, (q t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ B := by
    intro t
    obtain ⟨P, hP, hPt⟩ := hq t
    have hPF : P ∉ F := fun h => (q t).2 ⟨P, h, hPt⟩
    exact ⟨P, ⟨X.underBody_neg S hr hs hP hPF, hPF⟩, hPt⟩
  obtain ⟨P₀, hP₀, hP₀y⟩ := hqB 0
  set C := connectedComponentIn ({P : EuclideanSpace ℝ (Fin 3) | P 2 < 0} \ F) P₀
  have hC : IsSimplyConnected (Subtype.val ⁻¹' (Knot.stereoInv '' C) :
      Set ↥(Knot.stereoInv '' F)ᶜ) := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 ((image_mono (connectedComponentIn_subset _ _)).trans hsub),
      Knot.isOpenEmbedding_stereoInv.isEmbedding.isSimplyConnected_image]
    simp only [hFT] at hP₀ ⊢
    exact T.isSimplyConnected_connectedComponentIn hP₀
  -- the loop, read in space, stays in one lower region
  have hmem : ∀ t, q t ∈ Subtype.val ⁻¹' (Knot.stereoInv '' C) := by
    intro t
    set A := Knot.stereoInv ⁻¹' range fun t => (q t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    have hrange : range (fun t => (q t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆
        range Knot.stereoInv := by
      rintro _ ⟨t, rfl⟩
      exact image_subset_range _ _ (hqB t)
    have hA : IsPreconnected A :=
      (isPreconnected_range (by fun_prop)).preimage_of_isOpenMap Knot.stereoInv_injective
        Knot.isOpenEmbedding_stereoInv.isOpenMap hrange
    have hAsub : A ⊆ {P | P 2 < 0} \ F := by
      rintro P ⟨t, ht⟩
      obtain ⟨Q, hQ, hQt⟩ := hqB t
      rwa [Knot.stereoInv_injective (hQt.trans ht)] at hQ
    obtain ⟨P, hP, hPt⟩ := hqB t
    exact ⟨P, hA.subset_connectedComponentIn ⟨0, hP₀y.symm⟩ hAsub ⟨t, hPt.symm⟩, hPt⟩
  exact hC.homotopic_of_mem q _ hmem fun t => by simpa using hmem 0

end SkeinStructure.StateSurface.BoxSystem

end
