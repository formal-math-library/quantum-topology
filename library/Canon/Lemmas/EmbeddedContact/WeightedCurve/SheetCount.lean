/-
Intersections of discs in fibres with sets near several sheets.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Discs in fibres

Several functions on a part of the plane are given, the sheets of a curve. Two of them are equal or
have a positive distance. If a set lies near these sheets, and its number of intersections with one
small disc across each sheet is the multiplicity of the sheet, then each disc in a fibre with
boundary away from the sheets has as many intersections with the set as there are sheets in it.

## Main result

* `EmbeddedContact.IsDiscCount.eq_card`: the number of intersections.
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {G : ℂ × ℂ → ℝ × M} {Ω : Set ℂ} {N : ℕ}
  {B : Fin N → ℂ → ℂ} {R ε : ℝ}

/-- The numbers of intersections with small discs across a sheet are constant. -/
private theorem eq_of_mem (hc : IsDiscCount Z c)
    (hG : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G) (hΩ : Convex ℝ Ω)
    (hB : ∀ i, ∀ b ∈ Ω, ContDiffAt ℝ ∞ (B i) b) (hε : 0 < ε) (hBR : ∀ i, ∀ b ∈ Ω, ‖B i b‖ + ε ≤ R)
    (hsep : ∀ i j, (∀ b ∈ Ω, B i b = B j b) ∨ ∀ b ∈ Ω, 4 * ε ≤ ‖B i b - B j b‖)
    (hZ : ∀ b ∈ Ω, ∀ x, ‖x‖ ≤ R → G (b, x) ∈ Z → ∃ i, ‖x - B i b‖ < ε) {b b' : ℂ} (hb : b ∈ Ω)
    (hb' : b' ∈ Ω) (i : Fin N) :
    c (fun ζ => G (b, B i b + ε * ζ)) = c fun ζ => G (b', B i b' + ε * ζ) := by
  let β (t : ℝ) : ℂ := b + Real.smoothTransition t • (b' - b)
  have hβ : ContDiff ℝ ∞ β :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hβΩ (t : ℝ) : β t ∈ Ω :=
    hΩ.add_smul_sub_mem hb hb' ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (β p.1, B i (β p.1) + ε * p.2) :=
    (hβ.comp contDiff_fst).prodMk (((contDiff_iff_contDiffAt.2 fun t =>
      (hB i _ (hβΩ t)).comp t hβ.contDiffAt).comp contDiff_fst).add
        (contDiff_const.mul contDiff_snd))
  have h2 := hc.eq_of_homotopy _ (hG.comp h1.contMDiff) fun t _ ζ hζ h => by
    have h3 : ‖(ε : ℂ) * ζ‖ = ε := by
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
    obtain ⟨j, hj⟩ := hZ _ (hβΩ t) _
      ((norm_add_le _ _).trans (h3.symm ▸ hBR i _ (hβΩ t))) h
    rcases hsep i j with h4 | h4
    · rw [h4 _ (hβΩ t), add_sub_cancel_left, h3] at hj
      exact hj.false
    · have h5 := norm_sub_le (B i (β t) + ε * ζ - B j (β t)) (ε * ζ)
      have h6 : B i (β t) + ε * ζ - B j (β t) - ε * ζ = B i (β t) - B j (β t) := by ring
      rw [h6, h3] at h5
      linarith [h4 _ (hβΩ t)]
  simpa [β, Function.comp_def, Real.smoothTransition.zero_of_nonpos le_rfl,
    Real.smoothTransition.one_of_one_le le_rfl] using h2

open Classical in
/-- **Discs in fibres** have as many intersections with a set near several sheets as there are
sheets in the disc. -/
theorem IsDiscCount.eq_card (hc : IsDiscCount Z c)
    (hG : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G) (hΩ : Convex ℝ Ω)
    (hB : ∀ i, ∀ b ∈ Ω, ContDiffAt ℝ ∞ (B i) b) (hε : 0 < ε) (hBR : ∀ i, ∀ b ∈ Ω, ‖B i b‖ + ε ≤ R)
    (hsep : ∀ i j, (∀ b ∈ Ω, B i b = B j b) ∨ ∀ b ∈ Ω, 4 * ε ≤ ‖B i b - B j b‖)
    (hZ : ∀ b ∈ Ω, ∀ x, ‖x‖ ≤ R → G (b, x) ∈ Z → ∃ i, ‖x - B i b‖ < ε)
    (h₀ : ∀ i, ∃ b₀ ∈ Ω, c (fun ζ => G (b₀, B i b₀ + ε * ζ)) =
      (({j | B j b₀ = B i b₀} : Finset (Fin N)).card : ℤ)) {b z : ℂ} {s : ℝ} (hb : b ∈ Ω)
    (hs : 0 < s) (hzs : closedBall z s ⊆ closedBall 0 R) (h : ∀ i, ε < |‖B i b - z‖ - s|) :
    c (fun ζ => G (b, z + s * ζ)) = (({i | B i b ∈ ball z s} : Finset (Fin N)).card : ℤ) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  let I : Finset (Fin N) := {i | B i b ∈ ball z s}
  let S : Finset ℂ := I.image fun i => B i b
  have hS (y : ℂ) (hy : y ∈ S) : ‖y - z‖ + ε < s ∧ c (fun ζ => G (b, y + ε * ζ)) =
      (({j | B j b = y} : Finset (Fin N)).card : ℤ) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    have h1 : ‖B i b - z‖ < s := by simpa [I, dist_eq_norm] using hi
    have h2 := h i
    rw [abs_of_neg (by linarith)] at h2
    refine ⟨by linarith, ?_⟩
    obtain ⟨b₀, hb₀, h₀⟩ := h₀ i
    rw [← eq_of_mem hc hG hΩ hB hε hBR hsep hZ hb₀ hb i, h₀]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hsep j i with h3 | h3
    · simp [h3 b₀ hb₀, h3 b hb]
    · have h4 (b) (hb : b ∈ Ω) : B j b ≠ B i b := fun h => by
        have h5 := h3 b hb
        rw [h, sub_self, norm_zero] at h5
        linarith
      simp [h4 b₀ hb₀, h4 b hb]
  let f (y : ℂ) : ℂ × ℝ := ((y - z) / s, ε / s)
  have hf : Function.Injective f := fun y y' hy =>
    sub_left_injective ((div_left_inj' hs').1 (congrArg Prod.fst hy))
  have hd (y x : ℂ) : ‖x - (y - z) / s‖ = ‖z + s * x - y‖ / s := by
    rw [← Real.norm_of_nonneg hs.le, ← Complex.norm_real, ← norm_div, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    congr 1
    field_simp
    ring
  have h1 := hc.eq_sum _ (S.image f) (hG.comp (contDiff_const.prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff (f := fun ζ => (b, z + s * ζ)))
    ?_ ?_ ?_
  · refine h1.trans ?_
    rw [Finset.sum_image hf.injOn, Finset.card_eq_sum_card_image (fun i => B i b) I, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h2 (ζ : ℂ) : z + s * ((f y).1 + (f y).2 * ζ) = y + ε * ζ := by
      simp only [f, Complex.ofReal_div]
      field_simp
      ring
    simp only [Function.comp_def, h2, (hS y hy).2]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, I]
    refine ⟨fun h3 => ⟨?_, h3⟩, fun h3 => h3.2⟩
    rw [h3, mem_ball, dist_eq_norm]
    linarith [(hS y hy).1]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨div_pos hε hs, closedBall_subset_ball' ?_⟩
    rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, ← add_div,
      div_lt_one hs]
    linarith [(hS y hy).1]
  · intro x hx x' hx' hxx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy'
    refine closedBall_disjoint_closedBall ?_
    have h2 := (hsep i j).resolve_left (fun h2 => hxx (by rw [h2 b hb])) b hb
    rw [dist_eq_norm, ← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hs.le, ← add_div]
    gcongr
    linarith
  · intro ζ hζ hZζ
    have h2 : z + s * ζ ∈ closedBall z s := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le hζ
    obtain ⟨i, hi⟩ := hZ b hb _ (mem_closedBall_zero_iff.1 (hzs h2)) hZζ
    refine ⟨f (B i b), Finset.mem_image_of_mem f (Finset.mem_image_of_mem _ ?_), ?_⟩
    · have h3 := h i
      have h4 := norm_sub_le_norm_sub_add_norm_sub (B i b) (z + s * ζ) z
      rw [norm_sub_rev (B i b) (z + _)] at h4
      rw [mem_closedBall, dist_eq_norm] at h2
      have h5 : ‖B i b - z‖ < s := by
        by_contra! h5
        rw [abs_of_nonneg (by linarith)] at h3
        linarith
      simpa [I, dist_eq_norm] using h5
    · rw [mem_ball, dist_eq_norm, hd]
      exact div_lt_div_of_pos_right hi hs

end EmbeddedContact
