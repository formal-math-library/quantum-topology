/-
The power series of the sheets of a curve at a node.
-/
import Canon.Lemmas.BareCurves.Node.LaurentSeries
import Canon.Lemmas.BareCurves.Node.Sheets
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The series of the sheets

The sheets of a surface with tails are graphs of holomorphic functions over the unit disc, or half
disc.  The power series of these functions depend smoothly on the time and the tails.

## Main results

* `BareCurves.exists_hasSheetSeries_two`: the two sheets at a hyperbolic node.
* `BareCurves.exists_hasSheetSeries_one`: the sheet at an elliptic node.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

open Series

/-- Holomorphic functions on a disc have complex power series, which depend smoothly on parameters
if the functions do. -/
theorem Series.exists_contDiffOn_inner_add {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set P} (hO : IsOpen O) {R : ℝ} (hR : 1 < R) {f : P → ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ (fun q : P × ℂ => f q.1 q.2) (O ×ˢ ball 0 R))
    (hh : ∀ e ∈ O, DifferentiableOn ℂ (f e) (ball 0 R)) :
    ∃ a b : P → Series, ContDiffOn ℝ ∞ a O ∧ ContDiffOn ℝ ∞ b O ∧
      ∀ e ∈ O, ∀ s, ‖s‖ ≤ 1 → (a e).inner s + Complex.I * (b e).inner s = f e s := by
  have hc : ∀ z ∈ ball (0 : ℂ) R, conj z ∈ ball (0 : ℂ) R := fun z hz => by simpa using hz
  have hs : halfDisc R ⊆ ball 0 R := fun z hz => mem_ball_zero_iff.2 hz.2
  have hf' : ContDiffOn ℝ ∞ (fun q : P × ℂ => conj (f q.1 (conj q.2))) (O ×ˢ ball 0 R) :=
    Complex.conjCLE.contDiff.comp_contDiffOn (hf.comp (f := fun q : P × ℂ => (q.1, conj q.2))
      (contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)).contDiffOn
        fun q hq => ⟨hq.1, hc _ hq.2⟩)
  have hh' : ∀ e ∈ O, DifferentiableOn ℂ (fun z => conj (f e (conj z))) (ball 0 R) :=
    fun e he z hz => by
      have h1 := ((hh e he).differentiableAt (isOpen_ball.mem_nhds (hc z hz))).conj_conj
      rw [Complex.conj_conj] at h1
      exact h1.differentiableWithinAt
  obtain ⟨a, ha, ha'⟩ := exists_contDiffOn_inner hO hR
    (f := fun e z => (2 : ℂ)⁻¹ * (f e z + conj (f e (conj z))))
    ((contDiffOn_const.mul (hf.add hf')).mono (prod_mono_right hs))
    (fun e he => (((hh e he).add (hh' e he)).const_mul _).mono (interior_subset.trans hs))
    fun e _ z _ hz => by
      rw [Complex.conj_eq_iff_im.2 hz]
      simp [Complex.mul_im]
  obtain ⟨b, hb, hb'⟩ := exists_contDiffOn_inner hO hR
    (f := fun e z => -(2 : ℂ)⁻¹ * Complex.I * (f e z - conj (f e (conj z))))
    ((contDiffOn_const.mul (hf.sub hf')).mono (prod_mono_right hs))
    (fun e he => (((hh e he).sub (hh' e he)).const_mul _).mono (interior_subset.trans hs))
    fun e _ z _ hz => by
      rw [Complex.conj_eq_iff_im.2 hz]
      simp [Complex.mul_im]
  refine ⟨a, b, ha, hb, fun e he z hz => ?_⟩
  have h1 : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ 1 → z ∈ halfDisc R := fun z hz hz' => ⟨hz, hz'.trans_lt hR⟩
  rcases le_total 0 z.im with h0 | h0
  · rw [ha' e he z (h1 z h0 hz) hz, hb' e he z (h1 z h0 hz) hz]
    linear_combination (-2⁻¹ * (f e z - conj (f e (conj z)))) * Complex.I_sq
  · obtain ⟨w, rfl⟩ : ∃ w, z = conj w := ⟨conj z, (Complex.conj_conj z).symm⟩
    rw [Complex.norm_conj] at hz
    have h2 : 0 ≤ w.im := by simpa using h0
    rw [inner_conj, inner_conj, ha' e he w (h1 w h2 hz) hz, hb' e he w (h1 w h2 hz) hz]
    simp only [map_mul, map_add, map_sub, map_neg, map_inv₀, map_ofNat, Complex.conj_conj,
      Complex.conj_I]
    linear_combination (2⁻¹ * (conj (f e w) - f e (conj w))) * Complex.I_sq

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {O : Set (ℝ × Series × Series)}
  {w : ℝ × Series × Series → S → X}

/-- The sheets of a smooth family of surfaces are smooth functions of parameter and point. -/
theorem HasSheets.contDiffOn_sheet_of_mem {u : S → X} {κ : Fin n → ℂ → S}
    (h : HasSheets J' i t₀ u φ U Ω κ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ)) (k : Fin n) {A : Set ℂ}
    (hA : A ⊆ Ω) (hU : ∀ e ∈ O, ∀ a ∈ A, (e.1, w e (κ k a)) ∈ U) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × Series × Series) × ℂ => φ q.1.1 (w q.1 (κ k q.2))) (O ×ˢ A) := by
  have h1 : ContMDiffOn 𝓘(ℝ, (ℝ × Series × Series) × ℂ) (𝓡∂ 2) ∞
      (fun q : (ℝ × Series × Series) × ℂ => κ k q.2) (O ×ˢ A) :=
    (h.contMDiffOn k).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hA hq.2
  have h2 := hw.comp (f := fun q : (ℝ × Series × Series) × ℂ => (q.1, κ k q.2))
    (contDiff_fst.contMDiff.contMDiffOn.prodMk h1) fun q hq => ⟨hq.1, mem_univ _⟩
  have h3 : ContDiff ℝ ∞ fun q : (ℝ × Series × Series) × ℂ => q.1.1 := contDiff_fst.fst
  exact contMDiffOn_iff_contDiffOn.1 (h.isFlatChart.contMDiffOn.comp
    (f := fun q : (ℝ × Series × Series) × ℂ => (q.1.1, w q.1 (κ k q.2)))
      (h3.contMDiff.contMDiffOn.prodMk h2) fun q hq => hU q.1 hq.1 q.2 hq.2)

/-- The sheets of surfaces with tails are smooth functions of the tails and the point. -/
theorem HasSheets.contDiffOn_sheet {u : S → X} {κ : Fin n → ℂ → S}
    (h : HasSheets J' i t₀ u φ U Ω κ) {ε : Fin n → ℂ}
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ))
    (hT : ∀ e ∈ O, IsTailed J' i φ U Ω κ ε e (w e)) (k : Fin n) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × Series × Series) × ℂ => φ q.1.1 (w q.1 (κ k q.2)))
      (O ×ˢ (Ω ∩ ball 0 (15 / 8))) :=
  h.contDiffOn_sheet_of_mem hw k inter_subset_left fun e he a ha =>
    (hT e he).mem k a ha.1 (mem_ball_zero_iff.1 ha.2)

/-- The half disc on which the sheets are holomorphic. -/
theorem halfDisc_sqrt_two_subset : halfDisc √2 ⊆ halfDisc 2 ∩ ball 0 (15 / 8) := fun z hz => by
  have h : √2 < 15 / 8 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact ⟨⟨hz.1, hz.2.trans (h.trans (by norm_num))⟩, mem_ball_zero_iff.2 (hz.2.trans h)⟩

/-- **The sheets at a hyperbolic node** are given by power series, which depend smoothly on the time
and the tails. -/
theorem exists_hasSheetSeries_two {κ : Fin 2 → ℂ → S} (hO : O ∈ 𝓝 (t₀, 0, 0))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ))
    (h : HasSheets J' i t₀ (w (t₀, 0, 0)) φ U (halfDisc 2) κ)
    (hT : ∀ e ∈ O, IsTailed J' i φ U (halfDisc 2) κ ![1, -1] e (w e)) :
    ∃ x y : ℝ × Series × Series → Series × Series, ∀ᶠ e in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ x e ∧
      ContDiffAt ℝ ∞ y e ∧ HasSheetSeries φ (halfDisc 2) κ ![1, -1] e.1 (w e) (x e) (y e) := by
  obtain ⟨O', hO'O, hO', h0⟩ := _root_.mem_nhds_iff.1 hO
  have key (k : Fin 2) (j : Fin 3) : ∃ a : ℝ × Series × Series → Series, ContDiffOn ℝ ∞ a O' ∧
      ∀ e ∈ O', ∀ z ∈ halfDisc √2, ‖z‖ ≤ 1 → (a e).inner z = φ e.1 (w e (κ k z)) j := by
    refine exists_contDiffOn_inner hO' Real.one_lt_sqrt_two ?_ (fun e he => ?_)
      (fun e he z hz hz' => ?_)
    · exact (contDiffOn_pi.1 (h.contDiffOn_sheet hw hT k) j).mono
        (prod_mono hO'O halfDisc_sqrt_two_subset)
    · refine (differentiableOn_pi.1 ((hT e (hO'O he)).differentiableOn_inner k) j).mono
        fun z hz => ⟨interior_mono (halfDisc_sqrt_two_subset.trans inter_subset_left) hz, ?_⟩
      exact (Real.lt_sqrt (norm_nonneg z)).1 (interior_subset hz).2
    · have h1 := halfDisc_sqrt_two_subset hz
      refine (h.isFlatChart.mem_range_iff _
        ((hT e (hO'O he)).mem k z h1.1 (mem_ball_zero_iff.1 h1.2))).1
          ((hT e (hO'O he)).mapsTo ((h.mem_boundary_iff k z h1.1).2 fun h2 => ?_)) j
      rw [interior_halfDisc] at h2
      exact h2.1.ne' hz'
  choose a ha ha' using key
  refine ⟨fun e => ((2 : ℝ)⁻¹ • (a 0 1 e + a 1 1 e), (2 : ℝ)⁻¹ • (a 0 2 e + a 1 2 e)),
    fun e => ((2 : ℝ)⁻¹ • (a 0 1 e - a 1 1 e), (2 : ℝ)⁻¹ • (a 0 2 e - a 1 2 e)), ?_⟩
  filter_upwards [hO'.mem_nhds h0] with e he
  have has (k j) : ContDiffAt ℝ ∞ (a k j) e := (ha k j).contDiffAt (hO'.mem_nhds he)
  refine ⟨(((has 0 1).add (has 1 1)).const_smul _).prodMk
    (((has 0 2).add (has 1 2)).const_smul _), (((has 0 1).sub (has 1 1)).const_smul _).prodMk
      (((has 0 2).sub (has 1 2)).const_smul _), fun k z hz hz1 => ?_⟩
  have h1 : z ∈ halfDisc √2 := ⟨hz.1, hz1.trans_lt Real.one_lt_sqrt_two⟩
  have h2 := (hT e (hO'O he)).apply_zero k z hz (hz1.trans_lt (by norm_num))
  simp only [inner_eq_sum hz1, map_smul, map_add, map_sub]
  simp only [← inner_eq_sum hz1, ha' _ _ e he z h1 hz1]
  ext j
  fin_cases k <;> fin_cases j
  · exact h2
  · simp
    ring
  · simp
    ring
  · exact h2
  · simp
    ring
  · simp
    ring

/-- **The sheet at an elliptic node** is given by power series, which depend smoothly on the time
and the tails. -/
theorem exists_hasSheetSeries_one {κ : Fin 1 → ℂ → S} (hO : O ∈ 𝓝 (t₀, 0, 0))
    (hw : ContMDiffOn (𝓘(ℝ, ℝ × Series × Series).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : (ℝ × Series × Series) × S => w q.1 q.2) (O ×ˢ univ))
    (h : HasSheets J' i t₀ (w (t₀, 0, 0)) φ U (ball 0 2) κ)
    (hT : ∀ e ∈ O, IsTailed J' i φ U (ball 0 2) κ ![Complex.I] e (w e)) :
    ∃ x y : ℝ × Series × Series → Series × Series, ∀ᶠ e in 𝓝 (t₀, 0, 0), ContDiffAt ℝ ∞ x e ∧
      ContDiffAt ℝ ∞ y e ∧ HasSheetSeries φ (ball 0 2) κ ![Complex.I] e.1 (w e) (x e) (y e) := by
  obtain ⟨O', hO'O, hO', h0⟩ := _root_.mem_nhds_iff.1 hO
  have hR' : √2 < 15 / 8 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h1 : ball (0 : ℂ) √2 ⊆ ball 0 2 := ball_subset_ball (hR'.le.trans (by norm_num))
  have key (j : Fin 3) := exists_contDiffOn_inner_add hO' Real.one_lt_sqrt_two
    (f := fun e z => φ e.1 (w e (κ 0 z)) j)
    ((contDiffOn_pi.1 (h.contDiffOn_sheet hw hT 0) j).mono
      (prod_mono hO'O (subset_inter h1 (ball_subset_ball hR'.le))))
    fun e he => (differentiableOn_pi.1 ((hT e (hO'O he)).differentiableOn_inner 0) j).mono
      fun z hz => ⟨interior_maximal h1 isOpen_ball hz,
        (Real.lt_sqrt (norm_nonneg z)).1 (mem_ball_zero_iff.1 hz)⟩
  choose a b ha hb hab using key
  refine ⟨fun e => (a 1 e, a 2 e), fun e => (b 1 e, b 2 e), ?_⟩
  filter_upwards [hO'.mem_nhds h0] with e he
  refine ⟨((ha 1).contDiffAt (hO'.mem_nhds he)).prodMk ((ha 2).contDiffAt (hO'.mem_nhds he)),
    ((hb 1).contDiffAt (hO'.mem_nhds he)).prodMk ((hb 2).contDiffAt (hO'.mem_nhds he)),
      fun k z hz hz1 => ?_⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  ext j
  fin_cases j
  · exact (hT e (hO'O he)).apply_zero 0 z hz (hz1.trans_lt (by norm_num))
  · exact (hab 1 e he z hz1).symm
  · exact (hab 2 e he z hz1).symm

end BareCurves
