/-
The two parts of a curve in an annulus on the sides of a graph slide independently.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.LocalCurves
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Slide

/-!
# Cutting a curve in an annulus

A graph over the vertical axis cuts the annulus `A_{j,k}` into a left and a right part. The parts of
a curve that does not meet the graph slide up or down independently of each other, as long as they
stay beside the hole when they pass it. This is an isotopy relative to the annulus.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ} {T : Set ℂ} {P : List ℂ} {w : List Entry}

/-- Near each of its points the curve is smoothly parametrised, and it is not horizontal at the
marked points. -/
theorem IsPlotted.exists_param (h : IsPlotted j k T P w) {p : ℂ} (hp : p ∈ T) :
    ∃ x y : ℝ → ℝ, ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ y ∧ x 0 = p.re ∧ y 0 = p.im ∧
      (∀ ε > 0, ∀ᶠ z in 𝓝 p, z ∈ T → ∃ t, |t| < ε ∧ x t = z.re ∧ y t = z.im) ∧
      (deriv y 0 ≠ 0 ∨ (p ∉ annulusMarks j k ∧ deriv y 0 = 0 ∧ deriv x 0 ≠ 0)) := by
  obtain ⟨γ, hγ, rfl, hT, hd, hf⟩ := h.exists_localCurve hp
  have hx : ContDiff ℝ ∞ fun t => (γ t).re := Complex.reCLM.contDiff.comp hγ
  have hy : ContDiff ℝ ∞ fun t => (γ t).im := Complex.imCLM.contDiff.comp hγ
  have h1 : deriv γ 0 = ⟨deriv (fun t => (γ t).re) 0, deriv (fun t => (γ t).im) 0⟩ :=
    deriv_mk hx hy 0
  rw [h1] at hd hf
  refine ⟨_, _, hx, hy, rfl, rfl, fun ε hε => (hT ε hε).mono fun z hz hzT => ?_,
    or_iff_not_imp_left.2 fun h2 => ⟨fun h3 => h2 (hf (annulusMarks_subset_frontier h3)),
      not_not.1 h2, fun h3 => hd (Complex.ext h3 (not_not.1 h2))⟩⟩
  obtain ⟨t, ht, rfl⟩ := hz hzT
  exact ⟨t, ht, rfl, rfl⟩

/-- A scale with positive changes does not degenerate. -/
theorem ne_of_scale_pos {c : ℝ → ℝ} {e : ℝ} (h : ∀ y y', 0 < (c y' - e) / (c y - e)) (y : ℝ) :
    c y ≠ e := fun h1 => by
  simpa [h1] using h y y

/-- The graph `c` cuts the curve `T` in the annulus into a left and a right part, whose heights can
move under `φ` and `ψ`: inside the annulus the graph does not meet `T` at the heights that move, and
only parts beside the hole move past it. -/
structure IsCut (j k : ℕ) (T : Set ℂ) (c φ ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  mem_Ioo : ∀ y, c y ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2)
  left : IsIncrDiffeo φ
  right : IsIncrDiffeo ψ
  exists_window : ∃ K, IsClosed K ∧ K ⊆ Ioo (-(1 / 2) : ℝ) (j + 3 / 2) ∧ (∀ y ∈ K, c y ∉ row T y) ∧
    ∀ y ∉ K, φ y = y ∧ ψ y = y
  neg_of_ne : ∀ y ∈ Icc (0 : ℝ) 1, φ y ≠ y → c y < 0
  lt_of_ne : ∀ y ∈ Icc (0 : ℝ) 1, ψ y ≠ y → (j : ℝ) + 1 < c y

/-- The place of a point at the time `σ` when the left part slides under `φ` and the right part
under `ψ`. -/
noncomputable def shift (j k : ℕ) (c φ ψ : ℝ → ℝ) (σ : ℝ) (z : ℂ) : ℂ :=
  if z.re < c z.im then slide c (-(1 / 2)) φ σ z
  else slide c (((j : ℝ) + 2) * (k + 1) - 1 / 2) ψ σ z

namespace IsCut

variable {c φ ψ : ℝ → ℝ}

/-- The graph does not meet the left edge of the outer rectangle. -/
theorem ne_left (h : IsCut j k T c φ ψ) (y : ℝ) : c y ≠ -(1 / 2) :=
  (h.mem_Ioo y).1.ne'

/-- The graph does not meet the right edge of the outer rectangle. -/
theorem ne_right (h : IsCut j k T c φ ψ) (y : ℝ) : c y ≠ ((j : ℝ) + 2) * (k + 1) - 1 / 2 :=
  (h.mem_Ioo y).2.ne

/-- The horizontal scale on the left changes by a positive factor. -/
theorem scale_left_pos (h : IsCut j k T c φ ψ) (y y' : ℝ) :
    0 < (c y' - -(1 / 2)) / (c y - -(1 / 2)) :=
  div_pos (sub_pos.2 (h.mem_Ioo y').1) (sub_pos.2 (h.mem_Ioo y).1)

/-- The horizontal scale on the right changes by a positive factor. -/
theorem scale_right_pos (h : IsCut j k T c φ ψ) (y y' : ℝ) :
    0 < (c y' - (((j : ℝ) + 2) * (k + 1) - 1 / 2)) / (c y - (((j : ℝ) + 2) * (k + 1) - 1 / 2)) :=
  div_pos_of_neg_of_neg (sub_neg.2 (h.mem_Ioo y').2) (sub_neg.2 (h.mem_Ioo y).2)

/-- A point whose height does not move on its side is fixed. -/
theorem shift_eq_self (h : IsCut j k T c φ ψ) {z : ℂ} (hφ : z.re < c z.im → φ z.im = z.im)
    (hψ : c z.im ≤ z.re → ψ z.im = z.im) (σ : ℝ) : shift j k c φ ψ σ z = z := by
  rw [shift]
  split_ifs with h1
  · exact slide_of_eq (h.ne_left _) (hφ h1)
  · exact slide_of_eq (h.ne_right _) (hψ (not_lt.1 h1))

/-- Near a point of the curve one of the two parts slides. -/
theorem exists_side (h : IsCut j k T c φ ψ) {p : ℂ} (hp : p ∈ T) :
    ∃ e χ, (∀ y y', 0 < (c y' - e) / (c y - e)) ∧ IsIncrDiffeo χ ∧
      ((p.re < c p.im ∧ χ = φ) ∨ (c p.im < p.re ∧ χ = ψ) ∨ ∀ᶠ y in 𝓝 p.im, χ y = y) ∧
      ∀ᶠ z in 𝓝 p, z ∈ T → ∀ σ, shift j k c φ ψ σ z = slide c e χ σ z := by
  obtain ⟨K, hK, -, hcK, hfix⟩ := h.exists_window
  have hcont : ContinuousAt (fun z : ℂ => z.re - c z.im) p := by
    have := h.contDiff.continuous
    fun_prop
  by_cases hpK : p.im ∈ K
  · rcases lt_trichotomy p.re (c p.im) with h1 | h1 | h1
    · refine ⟨_, φ, h.scale_left_pos, h.left, Or.inl ⟨h1, rfl⟩, ?_⟩
      filter_upwards [hcont.eventually_lt_const (sub_neg.2 h1)] with z hz _ σ
      rw [shift, if_pos (sub_neg.1 hz)]
    · exact absurd (show (⟨c p.im, p.im⟩ : ℂ) ∈ T by rw [← h1]; exact hp) (hcK _ hpK)
    · refine ⟨_, ψ, h.scale_right_pos, h.right, Or.inr (Or.inl ⟨h1, rfl⟩), ?_⟩
      filter_upwards [hcont.eventually_const_lt (sub_pos.2 h1)] with z hz _ σ
      rw [shift, if_neg (not_lt.2 (sub_pos.1 hz).le)]
  · have h1 : ∀ᶠ y in 𝓝 p.im, y ∉ K := hK.isOpen_compl.mem_nhds hpK
    refine ⟨_, φ, h.scale_left_pos, h.left, Or.inr (Or.inr (h1.mono fun y hy => (hfix y hy).1)), ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually h1] with z hz _ σ
    rw [slide_of_eq (h.ne_left _) (hfix _ hz).1]
    exact h.shift_eq_self (fun _ => (hfix _ hz).1) (fun _ => (hfix _ hz).2) σ

/-- The marked points do not move. -/
theorem shift_of_mem_annulusMarks (h : IsCut j k T c φ ψ) {z : ℂ} (hz : z ∈ annulusMarks j k)
    (σ : ℝ) : shift j k c φ ψ σ z = z := by
  obtain ⟨K, -, hKI, -, hfix⟩ := h.exists_window
  rcases mem_annulusMarks.1 hz with ⟨⟨i, h1, h2, h3⟩, h4⟩ | ⟨-, h4⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    have hI : z.im ∈ Icc (0 : ℝ) 1 := by rcases h4 with h4 | h4 <;> rw [h4] <;> simp
    refine h.shift_eq_self (fun h5 => ?_) (fun h5 => ?_) σ
    · by_contra hne
      linarith [h.neg_of_ne _ hI hne]
    · by_contra hne
      linarith [h.lt_of_ne _ hI hne]
  · have hK : z.im ∉ K := fun hzK => by
      have h5 := hKI hzK
      rcases h4 with h4 | h4
      · exact h5.1.ne' h4
      · exact h5.2.ne h4
    exact h.shift_eq_self (fun _ => (hfix _ hK).1) (fun _ => (hfix _ hK).2) σ

/-- Points inside the annulus stay inside. -/
theorem shift_notMem_frontier (h : IsCut j k T c φ ψ) {z : ℂ} (hz : z ∈ annulus j k)
    (hzf : z ∉ frontier (annulus j k)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    shift j k c φ ψ σ z ∉ frontier (annulus j k) := by
  obtain ⟨K, -, hKI, -, hfix⟩ := h.exists_window
  obtain ⟨hre, him⟩ := mem_Ioo_of_notMem_frontier hz hzf
  have hheight : ∀ χ, StrictMono χ → (∀ y ∉ K, χ y = y) →
      z.im + σ * (χ z.im - z.im) ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2) := fun χ hχ hfix => by
    have h1 := apply_mem_Ioo hχ (fun y hy => hfix y fun hyK => hy (hKI hyK)) him
    simpa using (convex_Ioo _ _).add_smul_sub_mem him h1 hσ
  have hout : ∀ {v : ℂ}, v.re ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2) →
      v.im ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2) →
      (v.im ∈ Icc (0 : ℝ) 1 → v.re < 0 ∨ (j : ℝ) + 1 < v.re) → v ∉ frontier (annulus j k) := by
    intro v h1 h2 h3
    rw [mem_frontier_annulus' rfl rfl rfl]
    rintro (⟨-, -, h5 | h5 | h5 | h5⟩ | ⟨h5, h6, -⟩)
    · exact h1.1.ne' h5
    · exact h1.2.ne h5
    · exact h2.1.ne' h5
    · exact h2.2.ne h5
    · rcases h3 h6 with h7 | h7
      · exact absurd h5.1 (not_le.2 h7)
      · exact absurd h5.2 (not_le.2 h7)
  by_cases hlt : z.re < c z.im
  · by_cases hne : φ z.im = z.im
    · rwa [h.shift_eq_self (fun _ => hne) fun h1 => absurd hlt (not_lt.2 h1)]
    rw [shift, if_pos hlt]
    have h1 := slide_re c (-(1 / 2)) φ σ z
    set v := slide c (-(1 / 2)) φ σ z
    have hvim : v.im = z.im + σ * (φ z.im - z.im) := rfl
    have h2 : 0 < c z.im - -(1 / 2) := by linarith [(h.mem_Ioo z.im).1]
    have h3 : 0 < c v.im - -(1 / 2) := by linarith [(h.mem_Ioo v.im).1]
    have h4 : 0 < (z.re - -(1 / 2)) / (c z.im - -(1 / 2)) := div_pos (by linarith [hre.1]) h2
    have h5 : (z.re - -(1 / 2)) / (c z.im - -(1 / 2)) < 1 := by
      rw [div_lt_one h2]
      linarith
    have h6 : v.re < c v.im := by nlinarith
    refine hout ⟨by nlinarith, h6.trans (h.mem_Ioo _).2⟩
      (hvim ▸ hheight φ h.left.strictMono fun y hy => (hfix y hy).1) fun hI => Or.inl ?_
    refine h6.trans (h.neg_of_ne _ hI ?_)
    rw [hvim]
    exact apply_ne_of_ne h.left.strictMono hσ hne
  · by_cases hne : ψ z.im = z.im
    · rwa [h.shift_eq_self (fun h1 => absurd h1 hlt) fun _ => hne]
    rw [shift, if_neg hlt]
    set e := ((j : ℝ) + 2) * (k + 1) - 1 / 2
    have h1 := slide_re c e ψ σ z
    set v := slide c e ψ σ z
    have hvim : v.im = z.im + σ * (ψ z.im - z.im) := rfl
    have h2 : c z.im - e < 0 := sub_neg.2 (h.mem_Ioo z.im).2
    have h3 : c v.im - e < 0 := sub_neg.2 (h.mem_Ioo v.im).2
    have h4 : 0 < (z.re - e) / (c z.im - e) := div_pos_of_neg_of_neg (by linarith [hre.2]) h2
    have h5 : (z.re - e) / (c z.im - e) ≤ 1 := by
      rw [div_le_one_of_neg h2]
      linarith
    have h6 : c v.im ≤ v.re := by nlinarith
    refine hout ⟨(h.mem_Ioo _).1.trans_le h6, by nlinarith⟩
      (hvim ▸ hheight ψ h.right.strictMono fun y hy => (hfix y hy).2) fun hI => Or.inr ?_
    refine lt_of_lt_of_le (h.lt_of_ne _ hI ?_) h6
    rw [hvim]
    exact apply_ne_of_ne h.right.strictMono hσ hne

/-- Points stay on their side of the graph. -/
theorem shift_re_lt_iff (h : IsCut j k T c φ ψ) (σ : ℝ) (z : ℂ) :
    (shift j k c φ ψ σ z).re < c (shift j k c φ ψ σ z).im ↔ z.re < c z.im := by
  rw [shift]
  split_ifs with hlt
  · have h1 := slide_re_sub φ σ (h.ne_left z.im)
    have h2 := h.scale_left_pos z.im (slide c (-(1 / 2)) φ σ z).im
    have h3 := mul_neg_of_neg_of_pos (sub_neg.2 hlt) h2
    rw [← h1] at h3
    exact iff_of_true (sub_neg.1 h3) hlt
  · have h1 := slide_re_sub ψ σ (h.ne_right z.im)
    have h2 := h.scale_right_pos z.im (slide c (((j : ℝ) + 2) * (k + 1) - 1 / 2) ψ σ z).im
    have h3 := mul_nonneg (sub_nonneg.2 (not_lt.1 hlt)) h2.le
    rw [← h1] at h3
    exact iff_of_false (not_lt.2 (sub_nonneg.1 h3)) hlt

/-- At every time different points are at different places. -/
theorem injective_shift (h : IsCut j k T c φ ψ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    Injective (shift j k c φ ψ σ) := by
  intro z z' he
  have hside := (h.shift_re_lt_iff σ z).symm.trans (he ▸ h.shift_re_lt_iff σ z')
  have hmono : ∀ χ, StrictMono χ → z.im + σ * (χ z.im - z.im) = z'.im + σ * (χ z'.im - z'.im) →
      z.im = z'.im := fun χ hχ h1 => by
    rcases lt_trichotomy z.im z'.im with h2 | h2 | h2
    · exact absurd h1 (add_mul_sub_lt hσ h2 (hχ h2)).ne
    · exact h2
    · exact absurd h1 (add_mul_sub_lt hσ h2 (hχ h2)).ne'
  by_cases hlt : z.re < c z.im
  · rw [shift, shift, if_pos hlt, if_pos (hside.1 hlt)] at he
    have h1 := hmono φ h.left.strictMono (congrArg Complex.im he)
    have h2 := slide_re_sub φ σ (h.ne_left z.im)
    have h3 := slide_re_sub φ σ (h.ne_left z'.im)
    rw [he, h3, ← h1] at h2
    have h4 := mul_right_cancel₀ (h.scale_left_pos _ _).ne' h2
    exact Complex.ext (by linarith) h1
  · rw [shift, shift, if_neg hlt, if_neg fun h1 => hlt (hside.2 h1)] at he
    have h1 := hmono ψ h.right.strictMono (congrArg Complex.im he)
    have h2 := slide_re_sub ψ σ (h.ne_right z.im)
    have h3 := slide_re_sub ψ σ (h.ne_right z'.im)
    rw [he, h3, ← h1] at h2
    have h4 := mul_right_cancel₀ (h.scale_right_pos _ _).ne' h2
    exact Complex.ext (by linarith) h1

end IsCut

/-- **The parts of a cut curve slide by an isotopy** relative to the annulus. -/
theorem IsPlotted.exists_isAmbientIsotopyRel_shift (h : IsPlotted j k T P w) {c φ ψ : ℝ → ℝ}
    (hc : IsCut j k T c φ ψ) :
    ∃ H, IsAmbientIsotopyRel (annulus j k) H ∧ ∀ p ∈ T, H 1 p = shift j k c φ ψ 1 p := by
  refine exists_isAmbientIsotopyRel_of_motion (isClosed_annulus j k) h.isCompact
    (Φ := shift j k c φ ψ) (fun p _ => ?_) (fun σ hσ => (hc.injective_shift hσ).injOn)
    fun p hp => ?_
  · rw [shift]
    split_ifs
    · exact slide_zero (hc.ne_left _)
    · exact slide_zero (hc.ne_right _)
  · obtain ⟨e, χ, hpos, hχ, -, hev⟩ := hc.exists_side hp
    have he := ne_of_scale_pos hpos
    obtain ⟨x, y, hx, hy, hx0, hy0, hcov, hreg⟩ := h.exists_param hp
    have hp0 : (⟨x 0, y 0⟩ : ℂ) = p := Complex.ext hx0 hy0
    refine ⟨fun σ t => slide c e χ σ ⟨x t, y t⟩, ?_, fun σ _ => ?_, fun ε hε => ?_, fun σ hσ => ?_⟩
    · exact (contDiff_slide hc.contDiff he hχ).comp
        (contDiff_fst.prodMk (contDiff_mk (hx.comp contDiff_snd) (hy.comp contDiff_snd)))
    · simp only [hp0]
      exact (hev.self_of_nhds hp σ).symm
    · filter_upwards [hcov ε hε, hev] with z h1 h2 hz
      obtain ⟨t, ht, h3, h4⟩ := h1 hz
      refine ⟨t, ht, fun σ _ => ?_⟩
      rw [h2 hz σ, h3, h4]
    · obtain ⟨h1, h2⟩ := deriv_slide_ne_zero hc.contDiff he hχ hσ hx hy 0
      by_cases hpm : p ∈ annulusMarks j k
      · refine Or.inr ⟨fun σ' _ => hc.shift_of_mem_annulusMarks hpm σ', Complex.imCLM,
          h1 (hreg.resolve_right fun h3 => h3.1 hpm), eventually_im_eq_of_mem_frontier hpm⟩
      · refine Or.inl ⟨fun h3 => ?_, hc.shift_notMem_frontier (h.subset_annulus hp)
          (h.notMem_frontier hp hpm) hσ⟩
        rcases hreg with h4 | ⟨-, h4, h5⟩
        · exact h1 h4 (congrArg Complex.im h3)
        · exact h2 h4 h5 (congrArg Complex.re h3)

end ComparisonTheorems.AnnularIsotopy
