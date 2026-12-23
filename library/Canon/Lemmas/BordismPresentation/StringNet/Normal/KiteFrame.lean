import Canon.Lemmas.BordismPresentation.StringNet.Normal.FrameRim

/-!
# The kite of a side in the abscissae of its band

The band of height `η` along a dart has the abscissae from `2η` to `1 - 2η`.  The kite read in
these abscissae, rescaled to the interval from `0` to `1`, is the band between the heights `-η`
and `η` and the frame of the polygon on the left above it.

## Main definitions and results

* `BordismPresentation.StringNets.kiteFrame`: the kite in these coordinates.
* `BordismPresentation.StringNets.bandDisc_eq`, `faceDisc_frame`: band and frame.
* `BordismPresentation.StringNets.isEmbeddedDisc_kiteFrame`: rectangles in it are discs.
* `BordismPresentation.StringNets.face_of_mem_faceDisc`: which polygons meet a point of the kite.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base) {η : ℝ}

/-- The abscissa in the kite of an abscissa in the band. -/
def kiteAbscissa (η x : ℝ) : ℝ :=
  2 * η + (1 - 4 * η) * x

/-- The kite in the abscissae of the band. -/
noncomputable def kiteFrame (η : ℝ) (d : D) (z : ℂ) : S :=
  edgeKite Δ d ⟨kiteAbscissa η z.re, z.im⟩

/-- The band is the strip between the heights `-η` and `η`. -/
theorem bandDisc_eq (η : ℝ) (d : D) :
    bandDisc Δ η d = kiteFrame Δ η d ∘ rectMap 0 1 (-η) η := by
  funext z
  simp only [bandDisc, kiteFrame, Function.comp_apply, bandAffine_apply, rectMap_apply,
    kiteAbscissa]
  congr 1
  apply Complex.ext <;> simp
  all_goals ring

/-- The reversed dart runs backwards under the line. -/
theorem kiteFrame_flip (d : D) {x w : ℝ} (hw : 0 < w) :
    kiteFrame Δ η (M.flip d) ⟨x, w⟩ = kiteFrame Δ η d ⟨1 - x, -w⟩ := by
  rw [kiteFrame, edgeKite_flip_of_pos Δ d hw, kiteFrame, kiteAbscissa, kiteAbscissa]
  congr 2
  ring

/-- **The frame of the polygon on the left is the kite above the band.** -/
theorem faceDisc_frame {κ : ℂ → ℂ} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D)
    (hκ : ∀ z ∈ coneTriangle,
      κ z = rimCone squareCentre (frameStart base η d) (frameEnd base η d) z)
    {x w : ℝ} (hw : η ≤ w) (h1 : w + η < kiteAbscissa η x)
    (h2 : w + η < 1 - kiteAbscissa η x) :
    faceDisc Δ η (M.face d) (κ ⟨x, (w - η) / (1 - 2 * η)⟩) = kiteFrame Δ η d ⟨x, w⟩ := by
  obtain ⟨h0, h4⟩ := hη
  have d2 : 1 - 4 * η ≠ 0 := by linarith
  have hw' : w < 1 / 2 := by linarith
  have hx : x = (kiteAbscissa η x - 2 * η) / (1 - 4 * η) := by
    rw [kiteAbscissa, add_sub_cancel_left, mul_div_cancel_left₀ _ d2]
  have hy : 0 ≤ (w - η) / (1 - 2 * η) := div_nonneg (by linarith) (by linarith)
  have hlt : ∀ {a : ℝ}, w + η < 2 * η + (1 - 4 * η) * a → (w - η) / (1 - 2 * η) < a :=
    fun {a} ha => by
      rw [div_lt_iff₀ (by linarith)]
      have : 0 < a := by
        by_contra hc
        nlinarith [not_lt.1 hc]
      nlinarith
  rw [hκ _ ⟨hy, hlt h1, hlt (by rw [kiteAbscissa] at h2; linarith)⟩, kiteFrame]
  conv_lhs => rw [hx]
  exact faceDisc_cone Δ ⟨h0, h4⟩ d hw hw'

/-- A rectangle in the kite is a disc. -/
theorem isEmbeddedDisc_kiteFrame {x₀ x₁ y₀ y₁ : ℝ} (d : D)
    (hdet : 0 < (1 - 4 * η) * (x₁ - x₀) * (y₁ - y₀))
    (hmem : ∀ z ∈ unitSquare, (⟨kiteAbscissa η (rectMap x₀ x₁ y₀ y₁ z).re,
      (rectMap x₀ x₁ y₀ y₁ z).im⟩ : ℂ) ∈ edgeRhombus) :
    IsEmbeddedDisc σ (range Δ.point)ᶜ (kiteFrame Δ η d ∘ rectMap x₀ x₁ y₀ y₁) := by
  set A := (stretchRe (1 - 4 * η) (2 * η)).comp (rectMap x₀ x₁ y₀ y₁) with hA
  have e : kiteFrame Δ η d ∘ rectMap x₀ x₁ y₀ y₁ = edgeKite Δ d ∘ A := by
    funext z
    simp [hA, kiteFrame, stretchRe_apply, kiteAbscissa]
  have hsub : A '' unitSquare ⊆ edgeRhombus := image_subset_iff.2 fun z hz => by
    simpa [hA, stretchRe_apply, kiteAbscissa] using hmem z hz
  have hdet' : 0 < LinearMap.det A.linear := by
    rw [det_eq_cross]
    simp [hA, rectMap, stretchRe, stretchIm, cross]
    nlinarith
  rw [e]
  exact ((isPlaneChart_edgeKite Δ d).disc A hdet' hsub).mono
    (image_subset_iff.2 fun z hz => edgeKite_notMem_point Δ d hz)

/-- Only the polygons at the sides of an edge meet its kite, off its band. -/
theorem face_of_mem_faceDisc (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) (d : D) {z : ℂ}
    (hz : z ∈ edgeRhombus) {f : F} (h : edgeKite Δ d z ∈ faceDisc Δ η f '' unitSquare) :
    (f = M.face d ∧ η ≤ z.im) ∨ (f = M.face (M.flip d) ∧ z.im ≤ -η) := by
  obtain ⟨w, hw, he⟩ := h
  have hw' := homothety_mem_openUnitSquare (r := 1 - 2 * η)
    ⟨by linarith [hη.2], by linarith [hη.1]⟩ hw
  have key : ∀ (d : D) (z : ℂ), z ∈ edgeRhombus → 0 < z.im →
      edgeKite Δ d z = faceDisc Δ η f w → f = M.face d ∧ η ≤ z.im := fun d z hz h0 he => by
    obtain ⟨w₁, hw₁, hwe⟩ := edgeMap_mem_left (j' := sideIndex base (M.flip d)) (q' := squareCentre)
      (j := sideIndex base d) Δ squareCentre_mem hz h0
    have hfd : f = M.face d := by_contra fun hne =>
      Δ.cell_disjoint f (M.face d) hne _ hw' w₁ hw₁ (he.symm.trans hwe.symm)
    exact ⟨hfd, le_of_not_gt fun hlt =>
      edgeKite_notMem_faceDisc Δ (by linarith [hη.2]) d hz h0 hlt f ⟨w, hw, he.symm⟩⟩
  rcases lt_trichotomy z.im 0 with h0 | h0 | h0
  · right
    have hz' : (⟨1 - z.re, -z.im⟩ : ℂ) ∈ edgeRhombus := by
      obtain ⟨a, b⟩ := hz
      exact ⟨by simpa [abs_neg] using b, by simpa [abs_neg] using a⟩
    obtain ⟨a, b⟩ := key (M.flip d) _ hz' (show 0 < -z.im by linarith) (by
      rw [edgeKite_flip_of_pos Δ d (show 0 < -z.im by linarith), he]
      congr 1
      apply Complex.ext <;> simp)
    exact ⟨a, by linarith [show η ≤ -z.im from b]⟩
  · exfalso
    have hx : z.re ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨a, b⟩ := hz
      rw [h0, abs_zero] at a b
      exact ⟨a.le, by linarith⟩
    rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [h0]), edgeKite,
      edgeMap_real Δ (get_sideIndex d) hx] at he
    exact Δ.cell_notMem f _ hw' (.inr (mem_iUnion.2 ⟨d, z.re, hx, he.symm⟩))
  · exact .inl (key d z hz h0 he.symm)

end BordismPresentation.StringNets
