/-
Cuts carried to functions with the same sides.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.CutExists

/-!
# Cuts of functions with the same sides

A cut of a height at a value is a cut of every height with the same two sides there and the same
regular level, the parts carrying the two functions rescaled affinely.  In particular the parts of
any cut can be given affine functions.

## Main results

* `FloerAnalysis.Piece.IsCutVia.exists_sameSides`: the cut of the other height;
* `FloerAnalysis.Piece.IsHeight.exists_cut_affine`: cuts with affine parts.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' Y : BasedThreeManifold}

/-- The function of the lower part of a cut at `u`, rescaled. -/
abbrev lowerFn {W : BasedCobordism X X'} (f : W.bordism.carrier → ℝ) (u : ℝ) {A : Type}
    (j : A → W.bordism.carrier) : A → ℝ :=
  fun x => u⁻¹ * f (j x)

/-- The function of the upper part of a cut at `u`, rescaled. -/
abbrev upperFn {W : BasedCobordism X X'} (f : W.bordism.carrier → ℝ) (u : ℝ) {B : Type}
    (j : B → W.bordism.carrier) : B → ℝ :=
  fun x => (1 - u)⁻¹ * (f (j x) + -u)

/-- **A cut is one of every height with the same sides**, the parts carrying its function
rescaled. -/
theorem IsCutVia.exists_sameSides {P : Piece X X'} {L : Piece X Y} {B : Piece Y X'} {u : ℝ}
    {j₁ : L.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier} (h : P.IsCutVia L B u j₁ j₂)
    (hP : P.IsHeight) (hL : L.IsHeight) (hB : B.IsHeight)
    {g : P.cob.bordism.carrier → ℝ} (hg : IsHeight ⟨P.cob, g⟩)
    (hle : ∀ x, g x ≤ u ↔ P.fn x ≤ u) (hge : ∀ x, u ≤ g x ↔ u ≤ P.fn x)
    (hreg : ∀ x, g x = u → ¬ IsCriticalPoint (𝓡∂ 4) g x) :
    IsHeight ⟨L.cob, lowerFn g u j₁⟩ ∧ IsHeight ⟨B.cob, upperFn g u j₂⟩ ∧
      IsCutVia ⟨P.cob, g⟩ ⟨L.cob, lowerFn g u j₁⟩ ⟨B.cob, upperFn g u j₂⟩ u j₁ j₂ := by
  obtain ⟨hu0, hu1⟩ := h.mem_Ioo hP hL hB
  have hu' : 0 < 1 - u := sub_pos.2 hu1
  have heq : ∀ x, g x = u ↔ P.fn x = u := fun x => by
    simp only [le_antisymm_iff, hle x, hge x]
  have hcut : IsCutVia ⟨P.cob, g⟩ ⟨L.cob, lowerFn g u j₁⟩ ⟨B.cob, upperFn g u j₂⟩ u j₁ j₂ :=
    { left := ⟨h.left.contMDiff, h.left.injective, h.left.injective_mfderiv, h.left.preserves,
        h.left.range_eq.trans (Set.ext fun x => (hle x).symm), fun t => u * t,
        contDiff_const.mul contDiff_id, fun t => by rw [deriv_const_mul_field]; simpa using hu0,
        fun x => by show g (j₁ x) = u * (u⁻¹ * g (j₁ x)); field_simp⟩
      right := ⟨h.right.contMDiff, h.right.injective, h.right.injective_mfderiv,
        h.right.preserves, h.right.range_eq.trans (Set.ext fun x => (hge x).symm),
        fun t => u + (1 - u) * t, contDiff_const.add (contDiff_const.mul contDiff_id),
        fun t => by rw [deriv_const_add, deriv_const_mul_field]; simpa using hu',
        fun x => by
          show g (j₂ x) = u + (1 - u) * ((1 - u)⁻¹ * (g (j₂ x) + -u))
          field_simp
          ring⟩
      apply_inEnd := h.apply_inEnd
      apply_outEnd := h.apply_outEnd
      seam := h.seam
      homotopic := h.homotopic }
  have hs₁ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (lowerFn g u j₁) :=
    contMDiff_const.mul (hg.contMDiff.comp h.left.contMDiff)
  have hs₂ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (upperFn g u j₂) :=
    contMDiff_const.mul ((hg.contMDiff.comp h.right.contMDiff).add contMDiff_const)
  refine ⟨⟨hs₁, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    ⟨hs₂, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩, hcut⟩
  · have h2 : g (j₁ x) ≤ u := hcut.left.range_eq.subset ⟨x, rfl⟩
    exact ⟨mul_nonneg (inv_nonneg.2 hu0.le) (hg.mem_Icc _).1,
      by rw [inv_mul_le_one₀ hu0]; exact h2⟩
  · show u⁻¹ * g (j₁ x) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (inv_ne_zero hu0.ne'), hg.eq_zero_iff]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, h.left.injective ((h.apply_inEnd z).trans hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, hz ▸ (h.apply_inEnd z).symm⟩⟩
  · show u⁻¹ * g (j₁ x) = 1 ↔ _
    rw [inv_mul_eq_one₀ hu0.ne', eq_comm, heq]
    refine ⟨fun hx => ?_, fun ⟨z, hz⟩ => hz ▸ h.fn_seam z⟩
    obtain ⟨z, hz⟩ := (h.range_seam hL).ge hx
    exact ⟨z, h.left.injective hz⟩
  · exact ((hcut.left.isCriticalPoint hg hs₁ hreg hcut.boundary_left x).2 hx).1
  · exact ((hcut.left.isCriticalPoint hg hs₁ hreg hcut.boundary_left x).2 hx).2.2.1
  · have h2 : u ≤ g (j₂ x) := hcut.right.range_eq.subset ⟨x, rfl⟩
    refine ⟨mul_nonneg (inv_nonneg.2 hu'.le) (by linarith), ?_⟩
    rw [inv_mul_le_one₀ hu']
    linarith [(hg.mem_Icc (j₂ x)).2]
  · show (1 - u)⁻¹ * (g (j₂ x) + -u) = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (inv_ne_zero hu'.ne'), ← sub_eq_add_neg, sub_eq_zero, heq]
    refine ⟨fun hx => ?_, fun ⟨z, hz⟩ => hz ▸ (h.seam z ▸ h.fn_seam z :)⟩
    obtain ⟨z, hz⟩ := (h.range_seam hL).ge hx
    exact ⟨z, h.right.injective ((h.seam z).symm.trans hz)⟩
  · show (1 - u)⁻¹ * (g (j₂ x) + -u) = 1 ↔ _
    rw [inv_mul_eq_one₀ hu'.ne', show (1 - u = g (j₂ x) + -u ↔ g (j₂ x) = 1) by
      constructor <;> intro e <;> linarith, hg.eq_one_iff]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, h.right.injective ((h.apply_outEnd z).trans hz)⟩,
      fun ⟨z, hz⟩ => ⟨z, hz ▸ (h.apply_outEnd z).symm⟩⟩
  · exact ((hcut.right.isCriticalPoint hg hs₂ hreg hcut.boundary_right x).2 hx).1
  · exact ((hcut.right.isCriticalPoint hg hs₂ hreg hcut.boundary_right x).2 hx).2.2.1

/-- **A cut with affine parts**, at a regular value which separates the indices. -/
theorem IsHeight.exists_cut_affine {P : Piece X X'} (hP : P.IsHeight) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hreg : ∀ x, P.fn x = u → ¬ IsCriticalPoint (𝓡∂ 4) P.fn x)
    {s t : Set ℕ} (hs : ∀ i ∈ s, i ≤ 2) (ht : ∀ i ∈ t, 2 ≤ i)
    (hlow : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < u → morseIndexB (𝓡∂ 4) P.fn x ∈ s)
    (hhigh : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → u < P.fn x →
      morseIndexB (𝓡∂ 4) P.fn x ∈ t) :
    ∃ (Y : BasedThreeManifold) (L : BasedCobordism X Y) (B : BasedCobordism Y X')
      (j₁ : L.bordism.carrier → P.cob.bordism.carrier)
      (j₂ : B.bordism.carrier → P.cob.bordism.carrier),
      P.IsCutVia ⟨L, lowerFn P.fn u j₁⟩ ⟨B, upperFn P.fn u j₂⟩ u j₁ j₂ ∧
        HasIndices ⟨L, lowerFn P.fn u j₁⟩ s ∧ HasIndices ⟨B, upperFn P.fn u j₂⟩ t := by
  obtain ⟨y, hy⟩ := hP.exists_eq (Ioo_subset_Icc_self hu)
  obtain ⟨Y, L, B, j₁, j₂, hc, hL, hB, -⟩ := hP.exists_isCutVia_of_indices hu hreg
    (fun x hx hxu => hs _ (hlow x hx hxu)) (fun x hx hxu => ht _ (hhigh x hx hxu)) hy
  obtain ⟨hL', hB', hc'⟩ := hc.exists_sameSides hP hL hB (g := P.fn) hP (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) hreg
  exact ⟨Y, L.cob, B.cob, j₁, j₂, hc', hc'.hasIndices_left hP hreg hL' hlow,
    hc'.hasIndices_right hP hreg hB' hhigh⟩

end FloerAnalysis.Piece
