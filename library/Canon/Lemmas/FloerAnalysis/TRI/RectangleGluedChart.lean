/-
Two joined triangle charts glued to a chart family along a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData

/-!
# The chart family of a rectangle with a long neck

The first of two joined triangle charts up to the time `T`, followed by the second moved on by
`2T`, is a chart family along a rectangle of height `2T`: deep in each of the four ends it is one
of the two, and between the two punctures the middle torus is the real vectors.

## Main results

* `FloerAnalysis.IsJoinedPair.isRectangleChart_glue`: the chart family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.IsJoinedPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ Tδ : Set X} {x₁ y₁ w y₂ v : X} {ρ R T : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- A point of the rectangle gives one of the second triangle. -/
theorem add_neg_mem_triangleStrip {p : ℝ × ℝ} (hp : p ∈ rectangleStrip (2 * T)) :
    p + (0, -(2 * T)) ∈ triangleStrip := by
  refine ⟨⟨by simpa using hp.1.1, mem_univ _⟩, fun he => hp.2 (Or.inr ?_)⟩
  have e₁ := congrArg Prod.fst (mem_singleton_iff.1 he)
  have e₂ := congrArg Prod.snd (mem_singleton_iff.1 he)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero] at e₁ e₂
  exact Prod.ext e₁ (show p.2 = 2 * T by linarith)

/-- **The glued family is a chart family along the rectangle of height `2T`.** -/
theorem isRectangleChart_glue
    (h : IsJoinedPair Tα Tβ Tγ Tδ x₁ y₁ w y₂ v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R + 1 ≤ T) :
    IsRectangleChart Tα Tβ Tγ Tδ (2 * T) x₁ y₁ y₂ v (glueTop T Φ₁ Φ₂) (glueTop T Ψ₁ Ψ₂)
      (glueTopSet T R V₁ V₂) (glueTopSet T R W₁ W₂) ρ (R + 2 * T) where
  height_pos := by linarith [h.fst.time_nonneg]
  radius_pos := h.fst.radius_pos
  time_nonneg := by linarith [h.fst.time_nonneg]
  isOpen_source := isOpen_glueTopSet h.fst.isOpen_source h.snd.isOpen_source
  isOpen_target := isOpen_glueTopSet h.fst.isOpen_target h.snd.isOpen_target
  subset_source := by
    rintro ⟨p, u⟩ ⟨hp, hu⟩
    rw [mem_glueTopSet_iff]
    have hR := h.fst.time_nonneg
    rcases le_or_gt p.2 T with h0 | h0
    · exact Or.inl ⟨show p.2 < 2 * T - R by linarith, h.fst.subset_source
        ⟨⟨hp.1, fun h' => hp.2 (Or.inl (mem_singleton_iff.1 h'))⟩, hu⟩⟩
    · exact Or.inr ⟨show R < p.2 by linarith,
        h.snd.subset_source ⟨add_neg_mem_triangleStrip hp, hu⟩⟩
  contMDiffOn := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
      exact ((h.fst.contMDiffOn.contMDiffAt
        (h.fst.isOpen_source.mem_nhds hm)).congr_of_eventuallyEq
        (glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm)).contMDiffWithinAt
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
      exact (((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).comp q
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq
        (glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm)).contMDiffWithinAt
  isInvertible := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
      have hev := glueTop_eventuallyEq_left h.agree h.fst.isOpen_source hlt hm
      have hf : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q = GLUB.fibreDeriv Φ₁ q := by
        simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
        rw [hev.mfderiv_eq]
      exact hf ▸ h.fst.isInvertible _ hm
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
      have hf : GLUB.fibreDeriv (glueTop T Φ₁ Φ₂) q =
          GLUB.fibreDeriv Φ₂ (q.1 + (0, -(2 * T)), q.2) :=
        ContinuousLinearMap.ext fun u => GLUB.mfderiv_congr_translate
          ((h.snd.contMDiffOn.contMDiffAt
            (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
          (glueTop_eventuallyEq_right h.agree h.snd.isOpen_source hlt hm) _
      exact hf ▸ h.snd.isInvertible _ hm
  contMDiffOn_inverse := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree_inverse hq h0
      exact ((h.fst.contMDiffOn_inverse.contMDiffAt
        (h.fst.isOpen_target.mem_nhds hm)).congr_of_eventuallyEq
        (glueTop_eventuallyEq_left h.agree_inverse h.fst.isOpen_target hlt hm)).contMDiffWithinAt
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree_inverse hq h0
      exact (((h.snd.contMDiffOn_inverse.contMDiffAt (h.snd.isOpen_target.mem_nhds hm)).comp q
        (((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffAt).congr_of_eventuallyEq
        (glueTop_eventuallyEq_right h.agree_inverse h.snd.isOpen_target hlt hm)).contMDiffWithinAt
  left_inv := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq h0
      obtain ⟨hW, hinv⟩ := h.fst.left_inv _ hm
      simp only [glueTop_of_le, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inl ⟨hlt, hW⟩), hinv⟩
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq h0
      obtain ⟨hW, hinv⟩ := h.snd.left_inv _ hm
      simp only [glueTop_of_lt, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inr ⟨hlt, hW⟩), hinv⟩
  right_inv := by
    intro q hq
    rcases le_or_gt q.1.2 T with h0 | h0
    · obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree_inverse hq h0
      obtain ⟨hV, hinv⟩ := h.fst.right_inv _ hm
      simp only [glueTop_of_le, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inl ⟨hlt, hV⟩), hinv⟩
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree_inverse hq h0
      obtain ⟨hV, hinv⟩ := h.snd.right_inv _ hm
      simp only [glueTop_of_lt, h0]
      exact ⟨mem_glueTopSet_iff.2 (Or.inr ⟨hlt, hV⟩), hinv⟩
  static_pos := by
    rintro ⟨⟨s, r⟩, u⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq (show T < r by linarith)
    obtain ⟨hm', he⟩ := h.snd.static_pos _ (t + -(2 * T)) hm
      (show R < r + -(2 * T) by linarith) (by linarith)
    have hm'' : (((s, t) : ℝ × ℝ) + (0, -(2 * T)), u) ∈ V₂ := by simpa using hm'
    refine ⟨mem_glueTopSet_iff.2 (Or.inr ⟨show R < t by linarith, hm''⟩), ?_⟩
    rw [glueTop_of_lt (show T < r by linarith), glueTop_of_lt (show T < t by linarith)]
    simpa using he
  static_neg := by
    rintro ⟨⟨s, r⟩, u⟩ t hq hr ht
    have hR := h.fst.time_nonneg
    simp only at hr
    obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq (show r ≤ T by linarith)
    obtain ⟨hm', he⟩ := h.fst.static_neg _ t hm (show r < -R by linarith) (by linarith)
    refine ⟨mem_glueTopSet_iff.2 (Or.inl ⟨show t < 2 * T - R by linarith, hm'⟩), ?_⟩
    rw [glueTop_of_le (show r ≤ T by linarith), glueTop_of_le (show t ≤ T by linarith)]
    exact he
  static_puncture := by
    intro c hc q p hq hqs hps hq' hp' hs
    have hR := h.fst.time_nonneg
    simp only [holoMap_cornerMap_eq] at hq' hp' hs
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := q.1 + (0, -c)) (by linarith))
    have h₂ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p + (0, -c)) (by linarith))
    simp only [Prod.snd_add] at h₁ h₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · have e : ∀ a : ℝ × ℝ, a + (0, -0) = a := fun a => by ext <;> simp
      rw [e] at hq' hp' hs
      rw [e] at hs
      have hne : ∀ a ∈ rectangleStrip (2 * T), a ∈ triangleStrip := fun a ha =>
        ⟨ha.1, fun h' => ha.2 (Or.inl (mem_singleton_iff.1 h'))⟩
      obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hq (by linarith)
      obtain ⟨hm', he⟩ := h.fst.static_corner q p hm (hne _ hqs) (hne _ hps) (by linarith)
        (by linarith) hs
      refine ⟨mem_glueTopSet_iff.2 (Or.inl ⟨show p.2 < 2 * T - R by linarith, hm'⟩), ?_⟩
      rw [glueTop_of_le (by linarith), glueTop_of_le (show p.2 ≤ T by linarith)]
      exact he
    · obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hq (by linarith)
      obtain ⟨hm', he⟩ := h.snd.static_corner _ _ hm (add_neg_mem_triangleStrip hqs)
        (add_neg_mem_triangleStrip hps) (by linarith) (by linarith) hs
      refine ⟨mem_glueTopSet_iff.2 (Or.inr ⟨show R < p.2 by linarith, hm'⟩), ?_⟩
      rw [glueTop_of_lt (by linarith), glueTop_of_lt (show T < p.2 by linarith)]
      exact he
  zero_pos := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨hlt, hm⟩ := mem_right_of_lt h.agree hp (show T < p.2 by linarith)
    rw [glueTop_of_lt (show T < p.2 by linarith)]
    exact h.snd.zero_pos _ hm (by simp only [Prod.snd_add]; linarith)
  zero_neg := by
    intro p hp hpR
    have hR := h.fst.time_nonneg
    obtain ⟨hlt, hm⟩ := mem_left_of_le h.agree hp (show p.2 ≤ T by linarith)
    rw [glueTop_of_le (show p.2 ≤ T by linarith)]
    exact h.fst.zero_neg _ hm (by linarith)
  zero_origin := by
    intro p hp hlt
    have hR := h.fst.time_nonneg
    rw [holoMap_cornerMap_eq, show p + (0, -0) = p by ext <;> simp] at hlt
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p) (by linarith))
    rw [glueTop_of_le (show p.2 ≤ T by linarith)]
    exact h.fst.zero_corner p ⟨hp.1, fun h' => hp.2 (Or.inl (mem_singleton_iff.1 h'))⟩
      (by linarith)
  zero_height := by
    intro p hp hlt
    have hR := h.fst.time_nonneg
    rw [holoMap_cornerMap_eq] at hlt
    have h₁ := abs_lt.1 (abs_snd_lt_of_cornerCoord_lt (p := p + (0, -(2 * T))) (by linarith))
    simp only [Prod.snd_add] at h₁
    rw [glueTop_of_lt (show T < p.2 by linarith)]
    exact h.snd.zero_corner _ (add_neg_mem_triangleStrip hp) (by linarith)
  edge_one := by
    intro t u hu
    rcases le_or_gt t T with h0 | h0
    · rw [glueTop_of_le h0]
      exact h.fst.edge_one t u hu
    · rw [glueTop_of_lt h0]
      simpa using h.snd.edge_one (t + -(2 * T)) u hu
  edge_lower := by
    intro t ht u hu
    have hR := h.fst.time_nonneg
    rw [glueTop_of_le (show t ≤ T by linarith)]
    exact h.fst.edge_lower t ht u hu
  edge_middle := by
    intro t ht ht' u hu
    rcases le_or_gt t T with h0 | h0
    · rw [glueTop_of_le h0]
      exact h.fst.edge_upper t ht u hu
    · rw [glueTop_of_lt h0]
      simpa using h.snd.edge_lower (t + -(2 * T)) (by linarith) u hu
  edge_upper := by
    intro t ht u hu
    have hR := h.fst.time_nonneg
    rw [glueTop_of_lt (show T < t by linarith)]
    simpa using h.snd.edge_upper (t + -(2 * T)) (by linarith) u hu

end FloerAnalysis.IsJoinedPair
