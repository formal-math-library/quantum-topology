/-
Holomorphic triangles are smooth up to their edges and converge exponentially at their vertices.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TRI.PolygonRegularity

/-!
# Regularity of holomorphic triangles

For three families of circles of a multi-diagram and a family of nearly symmetric structures over
the triangle with prescribed paths at the vertices, a holomorphic triangle is smooth on the closed
disc without the vertices, and in the strip coordinates of each vertex it converges exponentially
with all derivatives.

## Main results

* `FloerAnalysis.stripMap_mem_incomingEnd_iff`, `FloerAnalysis.stripMap_mem_outgoingEnd_iff`: the
  ends of the triangle in the coordinates of the strip.
* `FloerAnalysis.MultiAnalyticData.triangle_regularity`: the theorem.
-/

open Complex Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The two distances that define the ends, in the coordinate of the strip. -/
theorem norm_one_sub_and_one_add_stripMap {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ∃ c > 0, ‖1 - I * stripMap w‖ = c ∧ ‖1 + I * stripMap w‖ = c * Real.exp (-(π * w.im)) := by
  have hE := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  refine ⟨2 / ‖cexp (π * I * w) + I‖, div_pos two_pos (norm_pos_iff.2 hE), ?_, ?_⟩
  · rw [show 1 - I * stripMap w = 2 * I / (cexp (π * I * w) + I) from by
      rw [stripMap, eq_div_iff hE, sub_mul, mul_assoc I, div_mul_cancel₀ _ hE]
      linear_combination (cexp (π * I * w) - I) * I_mul_I]
    simp
  · rw [show 1 + I * stripMap w = 2 * cexp (π * I * w) / (cexp (π * I * w) + I) from by
      rw [stripMap, eq_div_iff hE, add_mul, mul_assoc I, div_mul_cancel₀ _ hE]
      linear_combination (-(cexp (π * I * w) - I)) * I_mul_I]
    simp [norm_exp, div_mul_eq_mul_div]

/-- The end at `-i` is `t < -T`. -/
theorem stripMap_mem_incomingEnd_iff {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) {T : ℝ} :
    stripMap w ∈ incomingEnd T ↔ w.im < -T := by
  obtain ⟨c, hc, h1, h2⟩ := norm_one_sub_and_one_add_stripMap hw
  rw [incomingEnd, mem_ofPred_eq, h1, h2, mul_comm, mul_lt_mul_iff_right₀ hc, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

/-- The end at `i` is `T < t`. -/
theorem stripMap_mem_outgoingEnd_iff {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) {T : ℝ} :
    stripMap w ∈ outgoingEnd T ↔ T < w.im := by
  obtain ⟨c, hc, h1, h2⟩ := norm_one_sub_and_one_add_stripMap hw
  rw [outgoingEnd, mem_ofPred_eq, h1, h2, ← mul_assoc, mul_comm _ c, mul_assoc, ← Real.exp_add]
  conv_lhs => rhs; rw [← mul_one c, ← Real.exp_zero]
  rw [mul_lt_mul_iff_right₀ hc, Real.exp_lt_exp]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (A : MultiAnalyticData D)

/-- **Holomorphic triangles are smooth off the vertices and converge exponentially at them.**
For a family of nearly symmetric structures over the triangle every holomorphic triangle is smooth
on the closed disc without `-i`, `-1`, `i`, and read in the strip coordinates of each vertex, those
at `-1` turned by `-i`, it converges exponentially with all derivatives.

Route: as for disks (`REG/MapChart`): straightening charts for the constant path at the structure
of the boundary point, and at a vertex for the path of that vertex. -/
theorem triangle_regularity {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric Jac) {T : ℝ}
    {J : ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) A.marked
      A.nearDiagonal A.metric Jab Jbc Jac T J)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => cornerForm 1 (diskExtension u) (p.1, -p.2)) x.1 ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ)
        (fun p => cornerForm (-I) (diskExtension u) (p.1, -p.2)) y.1 ∧
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (cornerForm 1 (diskExtension u)) v.1 := by
  obtain ⟨hsmJ, hns, hend₁, hend₂, hend₃⟩ := hJ
  obtain ⟨⟨hwx, hwy, hwv, hwa, hwb, hwc⟩, -, hsm, heq⟩ := hu
  set f := diskExtension u with hfdef
  have hfu : ∀ {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1), f z = u ⟨z, hz⟩ := fun hz =>
    StripDisc.diskExtension_apply hz
  have hf : ContinuousOn f (Metric.closedBall 0 1) := StripDisc.continuousOn_diskExtension
  have hball : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ∈ puncturedTriangle := fun {z} hz =>
    ⟨Metric.ball_subset_closedBall hz, fun h => by
      rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J z p (J z p w) = -w :=
    fun z hz => (hns z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ torus (range ∘ D.curve i) := fun z h1 h2 => by
    rw [hfu (mem_closedBall_zero_iff.2 h1.le)]; exact hwa _ h1 h2
  have hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → f z ∈ torus (range ∘ D.curve j) :=
    fun z h1 h2 h3 => by rw [hfu (mem_closedBall_zero_iff.2 h1.le)]; exact hwb _ h1 h2 h3
  have hγ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → f z ∈ torus (range ∘ D.curve l) :=
    fun z h1 h2 h3 => by rw [hfu (mem_closedBall_zero_iff.2 h1.le)]; exact hwc _ h1 h2 h3
  refine ⟨fun z hz => ?_, ?_⟩
  · -- smoothness
    have key : ∀ (k k' : Fin n) (_ : k ≠ k') (N : Set ℂ), N ∈ 𝓝 z → ‖z‖ = 1 →
        Metric.closedBall 0 1 ∩ N ⊆ puncturedTriangle →
        (∀ z' ∈ N, ‖z'‖ = 1 → f z' ∈ torus (range ∘ D.curve k)) →
        ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ f (Metric.closedBall 0 1) z := by
      intro k k' hk N hN hz1 hsub hedge
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower
        (A.pairData k k' hk).toNearlySymmetricData (J := fun _ => J z) (hns z hz).1.2
        (hedge z (mem_of_mem_nhds hN) hz1)
      exact contMDiffWithinAt_circle hz1 hN hf hsm
        (fun z' hz' h => hsq z' (h.elim (fun h' => hsub ⟨hz', h'⟩)
          fun h' => hball (mem_ball_zero_iff.2 h')))
        (hsmJ.mono (prod_mono hsub subset_rfl)) heq hedge hG
    rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hlt | hz1
    · exact (hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 hlt))).contMDiffWithinAt
    refine ContMDiffWithinAt.mono ?_ (show puncturedTriangle ⊆ Metric.closedBall 0 1 from
      sdiff_subset)
    have hne : z ≠ -I ∧ z ≠ -1 ∧ z ≠ I := by simpa [puncturedTriangle, not_or] using hz.2
    have hsq1 : z.re * z.re + z.im * z.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, hz1, one_pow]
    rcases lt_trichotomy z.re 0 with hre | hre | hre
    · rcases lt_trichotomy z.im 0 with him | him | him
      · refine key j i hij.symm {w | w.re < 0 ∧ w.im < 0} ?_ hz1 ?_
          fun w hw h1 => hβ w h1 hw.1.le hw.2.le
        · exact ((isOpen_lt continuous_re continuous_const).inter
            (isOpen_lt continuous_im continuous_const)).mem_nhds ⟨hre, him⟩
        · rintro w ⟨hw1, hw2, hw3⟩
          refine ⟨hw1, fun h => ?_⟩
          rcases h with rfl | rfl | rfl <;> simp at hw2 hw3
      · refine absurd (Complex.ext ?_ (by simpa using him)) hne.2.1
        simp only [him, mul_zero, add_zero] at hsq1
        simp only [neg_re, one_re]
        nlinarith
      · refine key l i hil.symm {w | w.re < 0 ∧ 0 < w.im} ?_ hz1 ?_
          fun w hw h1 => hγ w h1 hw.1.le hw.2.le
        · exact ((isOpen_lt continuous_re continuous_const).inter
            (isOpen_lt continuous_const continuous_im)).mem_nhds ⟨hre, him⟩
        · rintro w ⟨hw1, hw2, hw3⟩
          refine ⟨hw1, fun h => ?_⟩
          rcases h with rfl | rfl | rfl <;> simp at hw2 hw3
    · simp only [hre, mul_zero, zero_add] at hsq1
      rcases mul_self_eq_one_iff.1 hsq1 with h | h
      · exact absurd (Complex.ext (by simpa using hre) (by simpa using h)) hne.2.2
      · exact absurd (Complex.ext (by simpa using hre) (by simpa using h)) hne.1
    · refine key i j hij {w | 0 < w.re} ((isOpen_lt continuous_const continuous_re).mem_nhds hre)
        hz1 ?_ fun w hw h1 => hα w h1 (le_of_lt hw)
      rintro w ⟨hw1, hw2⟩
      refine ⟨hw1, fun h => ?_⟩
      rcases h with rfl | rfl | rfl <;> norm_num at hw2
  -- the vertices
  have hline : ∀ r : ℂ, ‖r‖ = 1 → ∀ c t : ℝ, c = 0 ∨ c = 1 →
      ‖r * stripMap ((c : ℂ) + t * I)‖ = 1 := by
    rintro r hr c t (rfl | rfl) <;> rw [norm_mul, hr, one_mul]
    · exact norm_stripMap_of_re_eq_zero (by simp)
    · exact norm_stripMap_of_re_eq_one (by simp)
  have hmem : ∀ (r : ℂ), ‖r‖ = 1 → ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 →
      discChart r (p.1 + p.2 * I) ∈ puncturedTriangle := fun r hr p hp =>
    hball (mem_ball_zero_iff.2 (norm_discChart_lt hr (by rw [re_coord]; exact hp)))
  have hend : ∀ (k k' : Fin n) (hk : k ≠ k') (w : D.Generator k k') (r : ℂ) (τ R₀ : ℝ)
      (L : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
      ‖r‖ = 1 → (τ = 1 ∨ τ = -1) → f (r * (τ * I)) = w.1 →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric L →
      (∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → R₀ < τ * p.2 →
        J (discChart r (p.1 + p.2 * I)) = L p.1) →
      (∀ t, R₀ ≤ τ * t → cornerForm r f (0, t) ∈ torus (range ∘ D.curve k')) →
      (∀ t, R₀ ≤ τ * t → cornerForm r f (1, t) ∈ torus (range ∘ D.curve k)) →
      ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => cornerForm r f (p.1, τ * p.2)) w.1 := by
    intro k k' hk w r τ R₀ L hr hτ hval hL hJL he₀ he₁
    obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
      TorusChart.exists_straightening_generator (A.pairData k k' hk).toNearlySymmetricData hL w
    rw [← hval] at hGa hGb htame ⊢
    refine convergesExponentially_corner hr hτ hf hsm (fun z hz => hsq z (hball hz)) heq hL.1 hJL
      he₀ he₁ hGb hGa ?_ (fun a b => ?_) hfb hfa hκ htame
    · rw [Submodule.disjoint_def]
      intro a hre him
      funext m
      exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre m)
        (TorusChart.coordIm_eq_zero_iff.1 him m)
    · have h := hself (a + b)
      simp only [map_add, add_apply, hself a, hself b] at h
      linarith
  have hvertex : ∀ {z : ℂ} {q : SymmetricProductSpace D.Surface D.d} (hz : ‖z‖ = 1),
      u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ = q → f z = q := fun hz h => (hfu _).trans h
  refine ⟨?_, ?_, ?_⟩
  · -- `-i`
    have h := hend i j hij x 1 (-1) (max T 1) Jab norm_one (Or.inr rfl)
      (by simpa using hvertex (z := -I) (by simp) (hwx _ rfl)) hab (fun p hp ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_)
    · simpa using h
    · rw [hend₁ _ (hmem 1 norm_one p hp) ?_]
      · simp only [discChart, one_mul]
        rw [StripDisc.stripCoordinate_stripMap (by rw [re_coord]; exact hp), re_coord]
      · simp only [discChart, one_mul]
        rw [stripMap_mem_incomingEnd_iff (by rw [re_coord]; exact Ioo_subset_Icc_self hp), im_coord]
        linarith [le_max_left T 1]
    all_goals simp only [cornerForm, discChart, one_mul]
    · refine hβ _ (by simpa using hline 1 norm_one 0 t (Or.inl rfl))
        (re_stripMap_neg_of_re_eq_zero (by simp)).le ((im_stripMap_neg_iff (by simp)).2 ?_).le
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
        zero_add]
      linarith [le_max_right T 1]
    · exact hα _ (by simpa using hline 1 norm_one 1 t (Or.inr rfl))
        (re_stripMap_pos_of_re_eq_one (by simp)).le
  · -- `-1`
    have hI : ‖-I‖ = 1 := by simp
    have hflip : ∀ w : ℂ, I * (-I * w) = w := fun w => by linear_combination (-w) * I_mul_I
    have h := hend j l hjl y (-I) (-1) (max T 1) Jbc hI (Or.inr rfl)
      (by simpa using hvertex (z := -1) (by simp) (hwy _ rfl)) hbc (fun p hp ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_)
    · simpa using h
    · rw [hend₂ _ (hmem (-I) hI p hp) ?_]
      · simp only [discChart, hflip]
        rw [StripDisc.stripCoordinate_stripMap (by rw [re_coord]; exact hp), re_coord]
      · simp only [discChart, hflip]
        rw [stripMap_mem_incomingEnd_iff (by rw [re_coord]; exact Ioo_subset_Icc_self hp), im_coord]
        linarith [le_max_left T 1]
    all_goals
      simp only [cornerForm, discChart]
      have ht' : t < 0 := by linarith [le_max_right T 1]
      have him : (stripMap (((0 : ℝ) : ℂ) + t * I)).im < 0 ∧
          (stripMap (((1 : ℝ) : ℂ) + t * I)).im < 0 :=
        ⟨(im_stripMap_neg_iff (by simp)).2 (by simpa using ht'),
          (im_stripMap_neg_iff (by simp)).2 (by simpa using ht')⟩
    · refine hγ _ (hline (-I) hI 0 t (Or.inl rfl)) (by simp at him ⊢; linarith [him.1]) ?_
      have := re_stripMap_neg_of_re_eq_zero (w := ((0 : ℝ) : ℂ) + t * I) (by simp)
      simp only [neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
      linarith
    · refine hβ _ (hline (-I) hI 1 t (Or.inr rfl)) (by simp at him ⊢; linarith [him.2]) ?_
      have := re_stripMap_pos_of_re_eq_one (w := ((1 : ℝ) : ℂ) + t * I) (by simp)
      simp only [neg_mul, neg_im, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
      linarith
  · -- `i`
    have h := hend i l hil v 1 1 (max T 1) Jac norm_one (Or.inl rfl)
      (by simpa using hvertex (z := I) (by simp) (hwv _ rfl)) hac (fun p hp ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_)
    · simpa using h
    · rw [hend₃ _ (hmem 1 norm_one p hp) ?_]
      · simp only [discChart, one_mul]
        rw [StripDisc.stripCoordinate_stripMap (by rw [re_coord]; exact hp), re_coord]
      · simp only [discChart, one_mul]
        rw [stripMap_mem_outgoingEnd_iff (by rw [re_coord]; exact Ioo_subset_Icc_self hp), im_coord]
        linarith [le_max_left T 1]
    all_goals simp only [cornerForm, discChart, one_mul]
    · refine hγ _ (by simpa using hline 1 norm_one 0 t (Or.inl rfl))
        (re_stripMap_neg_of_re_eq_zero (by simp)).le ((im_stripMap_pos_iff (by simp)).2 ?_).le
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
        zero_add]
      linarith [le_max_right T 1]
    · exact hα _ (by simpa using hline 1 norm_one 1 t (Or.inr rfl))
        (re_stripMap_pos_of_re_eq_one (by simp)).le

end MultiAnalyticData

end FloerAnalysis
