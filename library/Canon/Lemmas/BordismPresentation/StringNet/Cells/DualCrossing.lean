import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualPaths
import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeCone
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# The disc in which a dual path crosses its edge

A small disc at the crossing point of a dual path, in which the edge of the decomposition is the
horizontal middle line and the path is the vertical one.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The rhombus of an edge avoids the vertices of the decomposition. -/
theorem edgeMap_notMem_point (Δ : CellDecomposition σ M base) {f g : F} {d : D}
    {j : Fin (_root_.StringNet.walk M (base.1 f)).length}
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d)
    {j' : Fin (_root_.StringNet.walk M (base.1 g)).length} {q q' : ℂ} (hq : q ∈ openUnitSquare)
    (hq' : q' ∈ openUnitSquare) {z : ℂ} (hz : z ∈ edgeRhombus) :
    edgeMap Δ j j' q q' z ∉ range Δ.point := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · obtain ⟨w, hw, he⟩ := edgeMap_mem_right (j := j) (q := q) (j' := j') Δ hq' hz h
    rw [← he]
    exact fun h' => Δ.cell_notMem g w hw (.inl h')
  · obtain ⟨h1, h2⟩ := hz
    simp only [h, abs_zero] at h1 h2
    rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [h]),
      edgeMap_real Δ hj ⟨h1.le, by linarith⟩]
    exact Δ.arc_notMem d _ ⟨h1, by linarith⟩
  · obtain ⟨w, hw, he⟩ := edgeMap_mem_left (j := j) (q := q) (j' := j') (q' := q') Δ hq hz h
    rw [← he]
    exact fun h' => Δ.cell_notMem f w hw (.inl h')

/-- The plane with the upper and the lower half of the vertical line tilted by the slope `K` to
the right. -/
theorem isPositiveConeMap_tilt (K : ℝ) :
    IsPositiveConeMap fun w : ℂ => (⟨w.re + K * |w.im|, w.im⟩ : ℂ) := by
  convert ((IsPositiveConeMap.mul_left (neg_ne_zero.2 Complex.I_ne_zero)).comp
    (isPositiveConeMap_bendDown (-K))).comp (IsPositiveConeMap.mul_left Complex.I_ne_zero) using 1
  funext w
  simp [bendDown, Complex.ext_iff]

variable (P : DualPlaces M) (Δ : CellDecomposition σ M base)

/-- **The disc of a crossing.** -/
theorem DualPlaces.exists_crossingDisc (d : D) :
    ∃ (h : ℂ → S) (a : ℝ), 0 < a ∧ a ≤ 1 / 4 ∧ a ≤ P.time d ∧ a ≤ 1 - P.time d ∧
      IsEmbeddedDisc σ (range Δ.point)ᶜ h ∧ ∀ v ∈ Icc (0 : ℝ) 1,
        h ⟨v, 1 / 2⟩ = Δ.arc d (P.time d + a * (v - 1 / 2)) ∧
        h ⟨1 / 2, 1 - v⟩ = P.crossPath Δ d (1 / 2 + a * (v - 1 / 2)) := by
  obtain ⟨u0, u1⟩ := P.time_mem d
  set u := P.time d with hu
  set q := P.apex (M.face d)
  set q' := P.apex (M.face (M.flip d))
  have hchart : IsPlaneChart σ (edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) q q')
      edgeRhombus :=
    isPlaneChart_edgeMap Δ (get_sideIndex d) (get_sideIndex (M.flip d)) (P.apex_mem _)
      (P.apex_mem _) fun h => congrArg P.apex h
  set Θ := edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) q q'
  -- a small square round the crossing
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ u ∧ r ≤ 1 - u :=
    ⟨min 1 (min u (1 - u)) / 1, by rw [div_one]; exact lt_min one_pos (lt_min u0 (by linarith)),
      by simp, by simp, by simp⟩
  set A : ℂ →ᵃ[ℝ] ℂ := similarity (((r / 2 : ℝ)) : ℂ)
    ((u : ℂ) - ((r / 2 : ℝ) : ℂ) * squareCentre) with hA
  have hAdet : 0 < LinearMap.det A.linear :=
    det_similarity_linear_pos (Complex.ofReal_ne_zero.2 (by linarith)) _
  have hAre : ∀ z : ℂ, (A z).re = u + r / 2 * (z.re - 1 / 2) := fun z => by simp [hA]; ring
  have hAim : ∀ z : ℂ, (A z).im = r / 2 * (z.im - 1 / 2) := fun z => by simp [hA]; ring
  have hAO : A '' unitSquare ⊆ edgeRhombus := by
    rintro _ ⟨z, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    have hi : |(A z).im| ≤ r / 4 := by
      rw [hAim, abs_le]; constructor <;> nlinarith
    constructor <;> (rw [hAre]; nlinarith)
  have hd : IsEmbeddedDisc σ (range Δ.point)ᶜ (Θ ∘ A) :=
    (hchart.disc A hAdet hAO).mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact edgeMap_notMem_point Δ (get_sideIndex d) (P.apex_mem _) (P.apex_mem _) hz)
  -- straighten the path
  set K := 1 - 2 * u with hK
  have hK1 : |K| ≤ 1 := abs_le.2 ⟨by rw [hK]; linarith, by rw [hK]; linarith⟩
  set T : ℂ → ℂ := fun w => (⟨w.re + K * |w.im|, w.im⟩ : ℂ)
  have hT := isPositiveConeMap_tilt K
  set R : ℂ → ℂ := fun w => squareCentre + (1 / 2 : ℝ) • T (w - squareCentre) with hR
  have hRre : ∀ w : ℂ, (R w).re = 1 / 2 + 1 / 2 * (w.re - 1 / 2 + K * |w.im - 1 / 2|) := fun w => by
    simp [hR, T]
  have hRim : ∀ w : ℂ, (R w).im = 1 / 2 + 1 / 2 * (w.im - 1 / 2) := fun w => by simp [hR, T]
  have hmul : ∀ x : ℝ, |K * abs x| ≤ |x| := fun x => by
    rw [abs_mul, abs_abs]; nlinarith [abs_nonneg x]
  have hRc : Continuous R :=
    continuous_const.add ((hT.continuous.comp (continuous_id.sub continuous_const)).const_smul
      (1 / 2 : ℝ))
  have hRi : Function.Injective R := fun w w' e => sub_left_injective (hT.injective
    (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_right_injective squareCentre e)))
  have hRsq : MapsTo R unitSquare unitSquare := by
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 := abs_le.1 (hmul (w.im - 1 / 2))
    have h6 : |w.im - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hRre, hRim] <;> linarith [h5.1, h5.2]
  have hRopen : MapsTo R openUnitSquare openUnitSquare := by
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    have h5 := abs_le.1 (hmul (w.im - 1 / 2))
    have h6 : |w.im - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hRre, hRim] <;> linarith [h5.1, h5.2]
  refine ⟨(Θ ∘ A) ∘ R, r / 4, by linarith, by linarith, by linarith, by linarith,
    isEmbeddedDisc_comp hd hRc hRi hRsq hRopen
      (isSignedAffineSelectionAt_coneMap hT (by norm_num) squareCentre squareCentre),
    fun v hv => ⟨?_, ?_⟩⟩
  · have he : A (R ⟨v, 1 / 2⟩) = ((u + r / 4 * (v - 1 / 2) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [hAre, hRre]; ring
      · simp [hAim, hRim]
    simp only [Function.comp_apply, he]
    exact edgeMap_real Δ (get_sideIndex d) ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
  · set y : ℝ := r / 4 * (1 / 2 - v) with hy
    have hzre : (A (R ⟨1 / 2, 1 - v⟩)).re = u + K * |y| := by
      rw [hAre, hRre, hy, abs_mul, abs_of_pos (by linarith : 0 < r / 4)]
      simp only
      rw [show 1 - v - 1 / 2 = 1 / 2 - v by ring]
      ring
    have hzim : (A (R ⟨1 / 2, 1 - v⟩)).im = y := by
      rw [hAim, hRim, hy]; simp only; ring
    have hmem : A (R ⟨1 / 2, 1 - v⟩) ∈ edgeRhombus :=
      hAO (mem_image_of_mem A (hRsq ⟨⟨by norm_num, by norm_num⟩, by simp; linarith [hv.2],
        by simp; linarith [hv.1]⟩))
    have hy1 : |y| < 1 / 2 := by
      rw [abs_lt]; constructor <;> (rw [hy]; nlinarith [hv.1, hv.2])
    show Θ (A (R ⟨1 / 2, 1 - v⟩)) = _
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hzre hy1
      have he : A (R ⟨1 / 2, 1 - v⟩) =
          (1 - 2 * y) • (u : ℂ) + (2 * y) • (⟨1 / 2, 1 / 2⟩ : ℂ) := by
        apply Complex.ext
        · rw [hzre, hK]; simp; ring
        · rw [hzim]; simp; ring
      rw [show Θ = edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) q q' from rfl, edgeMap,
        if_pos (by rw [hzim]; exact h0), he, rimCone_ray _ _ _ _ (by linarith),
        DualPlaces.crossPath, if_pos (by rw [hy] at h0; linarith), DualPlaces.halfPath,
        DualPlaces.sidePoint, ← hu]
      have h2 : 2 * (1 / 2 + r / 4 * (v - 1 / 2)) = 1 - 2 * y := by rw [hy]; ring
      rw [h2, sub_sub_cancel, add_comm]
      congr 3
      congr 1
      field_simp
      ring
    · rw [abs_of_neg h0] at hzre hy1
      have he : similarity (-1) 1 (A (R ⟨1 / 2, 1 - v⟩)) =
          (1 - 2 * -y) • ((1 - u : ℝ) : ℂ) + (2 * -y) • (⟨1 / 2, 1 / 2⟩ : ℂ) := by
        generalize A (R ⟨1 / 2, 1 - v⟩) = Z at hzre hzim
        apply Complex.ext
        · simp [hzre, hK]; ring
        · simp [hzim]; ring
      rw [show Θ = edgeMap Δ (sideIndex base d) (sideIndex base (M.flip d)) q q' from rfl,
        edgeMap_of_im_nonpos Δ (get_sideIndex d) (get_sideIndex (M.flip d)) hmem
          (by rw [hzim]; exact h0.le), he, rimCone_ray _ _ _ _ (by linarith),
        DualPlaces.crossPath, if_neg (by rw [hy] at h0; linarith), DualPlaces.halfPath,
        DualPlaces.sidePoint, P.time_flip, ← hu]
      have h2 : 2 - 2 * (1 / 2 + r / 4 * (v - 1 / 2)) = 1 - 2 * -y := by rw [hy]; ring
      rw [h2, sub_sub_cancel, add_comm]
      congr 3
      congr 1
      field_simp
      ring

end BordismPresentation.StringNets
