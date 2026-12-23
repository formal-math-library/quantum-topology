import Canon.Lemmas.CobordismLow.PlaneWinding
import Canon.Other.Proofs.Lemmas.Analysis.PlaneSmale

/-!
# Compactly supported diffeomorphisms of the plane are ends of isotopies

Smale's theorem gives the isotopies to which the planar formula applies.

## Main results

* `CobordismLow.exists_planeIsotopy`: the isotopy.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A diffeomorphism of the plane which fixes every point outside a compact set is the end of a
compactly supported isotopy. -/
theorem exists_planeIsotopy {f fi : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ fi)
    (hl : LeftInverse fi f) {K : Set ℂ} (hK : IsCompact K) (hfK : ∀ z ∉ K, f z = z) :
    ∃ G : PlaneIsotopy, G.toFun 1 = f := by
  obtain ⟨G, Gi, hG, hGi, hGiG, -, h0, h1, L, hL, hGL⟩ :=
    Canon.exists_isotopy_to_compactlySupported hf hfi hl hK hfK
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  refine ⟨{
    toFun := G
    radius := R
    contDiff := hG
    zero_apply := h0
    injective := fun t ↦ LeftInverse.injective (hGiG t)
    injective_fderiv := fun t z ↦ ?_
    eq_of_radius_lt := fun t z hz ↦ hGL t z fun h ↦ hz.not_ge (by simpa using hR h) }, h1⟩
  have d₁ : Differentiable ℝ (G t) :=
    (hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have d₂ : Differentiable ℝ (Gi t) :=
    (hGi.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have e := fderiv_comp z (d₂ (G t z)) (d₁ z)
  rw [show Gi t ∘ G t = id from funext (hGiG t), fderiv_id] at e
  exact LeftInverse.injective (g := fderiv ℝ (Gi t) (G t z)) fun v ↦ (DFunLike.congr_fun e v).symm

end CobordismLow
