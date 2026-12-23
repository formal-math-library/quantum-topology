/-
Closeness to a triangle spliced with a disc at its top vertex.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedClose
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices

/-!
# Closeness to a triangle spliced with a disc

In joined chart families a triangle and a disc are sections `ξ₁`, `ξ₂` that tend to zero at the
joined ends.  For large `T` the glued family turns sections uniformly near their spliced section
into maps uniformly near the splice of the two maps at the times `0` and `2T`, and conversely; and
a triangle near that splice has the class of the triangle spliced with the disc at the third
vertex.

## Main statements

* `FloerAnalysis.IsJoinedTop.exists_dist_glue_splice_le`: sections near the spliced one.
* `FloerAnalysis.IsJoinedTop.exists_dist_preSection_le`: maps near the splice.
* `FloerAnalysis.exists_triangleClass_eq_spliceThird`: the class of a triangle near the splice.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open HeegaardFloer (strip realVectors IsWhitneyDisk WhitneyClass)

noncomputable section

namespace FloerAnalysis

namespace IsJoinedTop

open GLUA (preSection norm_preSection_sub_le exists_norm_preSection_sub_le)

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v z : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ} {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → X}
  (hJ : IsJoinedTop Tα Tβ Tγ x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
  (hb₁ : ∀ q ∈ triangleStrip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ strip, ‖ξ₂ q‖ ≤ r)
  (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
  (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ)
  (hf₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
    f₁ s t = Φ₁ (((s : ℝ), t), ξ₁ ((s : ℝ), t)))
  (hf₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₂ s t = Φ₂ (((s : ℝ), t), ξ₂ ((s : ℝ), t)))

include hJ hr hb₁ hb₂ hs₁ hs₂ hf₁ hf₂

/-- Sections uniformly near the spliced one give maps uniformly near the splice of the triangle
and the disc. -/
theorem exists_dist_glue_splice_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ T₀, ∀ T > T₀, ∀ η : ℝ × ℝ → Fin d → ℂ, (∀ q ∈ triangleStrip, ‖η q‖ ≤ m) →
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        preSection T ξ₁ ξ₂ (((s : ℝ), t) + (0, -T)) + η ((s : ℝ), t) ∈
            ball (0 : Fin d → ℂ) ρ ∧
        dist (glueTop T Φ₁ Φ₂
            (((s : ℝ), t), preSection T ξ₁ ξ₂ (((s : ℝ), t) + (0, -T)) + η ((s : ℝ), t)))
          (GLUB.splice f₁ f₂ 0 (2 * T) s t) ≤ ε := by
  obtain ⟨r', hr', hr'ρ⟩ := exists_between hr
  obtain ⟨δ₁, hδ₁, H₁⟩ := hJ.fst.exists_dist_chart_le hr'ρ hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := GLUA.exists_dist_chart_le hJ.snd hr'ρ hε
  set m := min (min δ₁ δ₂ / 3) (r' - r)
  have hm : 0 < m := lt_min (by positivity) (sub_pos.2 hr')
  obtain ⟨T₀, hT₀⟩ := exists_norm_preSection_sub_le hs₁ hs₂ hm
  refine ⟨m, hm, T₀, fun T hT η hη s t hst => ?_⟩
  set p : ℝ × ℝ := ((s : ℝ), t) with hp
  have hq : p + (0, -T) ∈ strip := ⟨by simp [hp], mem_univ _⟩
  have hm1 : m ≤ min δ₁ δ₂ / 3 := min_le_left _ _
  have hm2 : m ≤ r' - r := min_le_right _ _
  have hη' := hη p hst
  simp only [GLUB.splice, zero_add, sub_zero]
  rcases le_or_gt t T with h0 | h0
  · have h0' : (p + (0, -T)).2 ≤ 0 := by simp [hp]; linarith
    have hback : p + (0, -T) + (0, T) = p := by ext <;> simp
    have hd := (hT₀ T hT _ hq).1 h0'
    have hn := ((norm_preSection_sub_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) T (p + (0, -T))).1 h0').1
    rw [hback] at hd hn
    have hv : ‖preSection T ξ₁ ξ₂ (p + (0, -T)) + η p‖ ≤ r' :=
      (norm_add_le _ _).trans (by linarith [hb₁ p hst])
    refine ⟨mem_ball_zero_iff.2 (hv.trans_lt hr'ρ), ?_⟩
    rw [glueTop_of_le (show p.2 ≤ T from h0),
      if_pos (show t ≤ 2 * T / 2 by linarith), hf₁ s t hst]
    refine H₁ p hst _ (mem_closedBall_zero_iff.2 hv) _
      (mem_closedBall_zero_iff.2 ((hb₁ p hst).trans hr'.le)) ?_
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
  · have h0' : 0 ≤ (p + (0, -T)).2 := by simp [hp]; linarith
    have hback : p + (0, -T) + (0, -T) = ((s : ℝ), t - 2 * T) := by
      ext <;> simp [hp]; ring
    have hmove : p + (0, -(2 * T)) = ((s : ℝ), t - 2 * T) := by
      ext <;> simp [hp, sub_eq_add_neg]
    have hq₂ : (((s : ℝ), t - 2 * T) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    have hd := (hT₀ T hT _ hq).2 h0'
    have hn := ((norm_preSection_sub_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) T (p + (0, -T))).2 h0').1
    rw [hback] at hd hn
    have hv : ‖preSection T ξ₁ ξ₂ (p + (0, -T)) + η p‖ ≤ r' :=
      (norm_add_le _ _).trans (by linarith [hb₂ _ hq₂])
    refine ⟨mem_ball_zero_iff.2 (hv.trans_lt hr'ρ), ?_⟩
    rw [glueTop_of_lt (show T < p.2 from h0),
      if_neg (show ¬ t ≤ 2 * T / 2 by linarith), hf₂, hmove]
    refine H₂ _ hq₂ _ (mem_closedBall_zero_iff.2 hv) _
      (mem_closedBall_zero_iff.2 ((hb₂ _ hq₂).trans hr'.le)) ?_
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])

/-- Maps near the splice of the triangle and the disc have chart values uniformly near the spliced
section. -/
theorem exists_dist_preSection_le {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ u : Icc (0 : ℝ) 1 → ℝ → X,
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (u s t) (GLUB.splice f₁ f₂ 0 (2 * T) s t) ≤ ε) →
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        ((((s : ℝ), t) : ℝ × ℝ), u s t) ∈ glueTopSet T R W₁ W₂ ∧
        glueTop T Φ₁ Φ₂ (((s : ℝ), t), glueTop T Ψ₁ Ψ₂ (((s : ℝ), t), u s t)) = u s t ∧
        ‖glueTop T Ψ₁ Ψ₂ (((s : ℝ), t), u s t) -
          preSection T ξ₁ ξ₂ (((s : ℝ), t) + (0, -T))‖ ≤ m := by
  obtain ⟨ε₁, hε₁, H₁⟩ := hJ.fst.exists_dist_inverse_le hr (half_pos hm)
  obtain ⟨ε₂, hε₂, H₂⟩ := GLUA.exists_dist_inverse_le hJ.snd hr (half_pos hm)
  obtain ⟨T₀, hT₀⟩ := exists_norm_preSection_sub_le hs₁ hs₂ (half_pos hm)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max T₀ R, fun T hT u hu s t hst => ?_⟩
  obtain ⟨hT₀', hTR⟩ := max_lt_iff.1 hT
  have hd := hu s t hst
  set p : ℝ × ℝ := ((s : ℝ), t) with hp
  have hq : p + (0, -T) ∈ strip := ⟨by simp [hp], mem_univ _⟩
  simp only [GLUB.splice, zero_add, sub_zero] at hd
  rcases le_or_gt t T with h0 | h0
  · have hback : p + (0, -T) + (0, T) = p := by ext <;> simp
    rw [if_pos (show t ≤ 2 * T / 2 by linarith), hf₁ s t hst] at hd
    obtain ⟨hW, hv⟩ := H₁ p hst _ (mem_closedBall_zero_iff.2 (hb₁ p hst)) _
      (hd.trans (min_le_left _ _))
    simp only [glueTop_of_le, show p.2 ≤ T from h0]
    refine ⟨mem_glueTopSet_iff.2 (Or.inl ⟨show t < 2 * T - R by linarith, hW⟩),
      (hJ.fst.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hq).1 (show (p + (0, -T)).2 ≤ (0 : ℝ) by simp [hp]; linarith)
    rw [hback, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₁ p) _).trans (by linarith)
  · have hback : p + (0, -T) + (0, -T) = ((s : ℝ), t - 2 * T) := by
      ext <;> simp [hp]; ring
    have hmove : p + (0, -(2 * T)) = ((s : ℝ), t - 2 * T) := by
      ext <;> simp [hp, sub_eq_add_neg]
    have hq₂ : (((s : ℝ), t - 2 * T) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    rw [if_neg (show ¬ t ≤ 2 * T / 2 by linarith), hf₂] at hd
    obtain ⟨hW, hv⟩ := H₂ _ hq₂ _ (mem_closedBall_zero_iff.2 (hb₂ _ hq₂)) _
      (hd.trans (min_le_right _ _))
    simp only [glueTop_of_lt, show T < p.2 from h0, hmove]
    refine ⟨mem_glueTopSet_iff.2 (Or.inr ⟨show R < t by linarith, by rw [hmove]; exact hW⟩),
      (hJ.snd.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hq).2 (show (0 : ℝ) ≤ (p + (0, -T)).2 by simp [hp]; linarith)
    rw [hback, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₂ ((s : ℝ), t - 2 * T)) _).trans (by linarith)

end IsJoinedTop

/-! ### The class -/

variable {X : Type*} [MetricSpace X] [CompactSpace X] {Ta Tb Tc : Set X} {x y v z : X}
  {U D : C(closedBall (0 : ℂ) 1, X)} {N : Set (X × X)}

open CloseMaps in
/-- **The class of a triangle near the splice.**  For large `T` a triangle with vertices `x`, `y`,
`z` that is uniformly near the triangle `U` followed by the disc `D` at the time `2T` has the
class of `U` spliced with `D` at the third vertex. -/
theorem exists_triangleClass_eq_spliceThird (hN : JoinsCloseMaps ![Ta, Tb, Tc] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (hU : IsWhitneyTriangle Ta Tb Tc x y v U)
    (hD : IsWhitneyDisk Ta Tc v z D) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (u : C(closedBall (0 : ℂ) 1, X))
      (hu : IsWhitneyTriangle Ta Tb Tc x y z u),
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ∈ triangleStrip →
        dist (u (GLUB.stripPointIn s t)) (GLUB.splice (fun s t => U (GLUB.stripPointIn s t))
          (fun s t => D (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ ε) →
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass Ta Tb Tc x y z) =
        spliceThird (Quot.mk _ ⟨U, hU⟩) (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  have he : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), endPoint 1 1 (s, t) = GLUB.stripPointIn s t :=
    fun s t => Subtype.ext (by simp [endPoint, GLUB.stripPointIn, StripPath.stripPoint,
      StripPath.stripPair])
  have h4 : 0 < ε / 4 := by positivity
  -- deep in the joined ends both maps are near the vertex
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 (σ := 1) (Or.inl rfl) U) (ε / 4) h4)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 (σ := -1) (Or.inr rfl) D) (ε / 4) h4)
  rw [hU.2.2.1 _ (by simp [endVertex])] at hA
  rw [hD.1 _ (by simp [endVertex])] at hB
  refine ⟨ε / 4, h4, max 1 (max (A + 1) (B + 1)), fun T hT u hu hclose => ?_⟩
  obtain ⟨hT1, hTA, hTB⟩ : 1 < T ∧ A + 1 < T ∧ B + 1 < T :=
    ⟨(le_max_left _ _).trans_lt hT, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT⟩
  obtain ⟨α, φ, ψ, h, -, -, hsp⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hT1.le (2 * T)
  have hn := h.fits_third.eq_node (boundaryIn_triangleBoundary.2 hU)
    (boundaryIn_discBoundary.2 hD)
  have hM := h.isWhitneyTriangle_third hU hD hn
  have hs := hsp D U hn
  rw [spliceThird_eq h hU hD hn]
  refine triangleClass_eq_of_close hN hu hM fun w => hεN ?_
  by_cases hw : (w : ℂ) = Complex.I
  · rw [hu.2.2.1 w hw, hM.2.2.1 w hw, dist_self]; exact hε
  by_cases hw' : (w : ℂ) = -Complex.I
  · rw [hu.1 w hw', hM.1 w hw', dist_self]; exact hε
  obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl) (z := w)
    (by simpa using hw) (by simpa using hw')
  by_cases h0 : (((s : ℝ), t) : ℝ × ℝ) = 0
  · have hm1 : (endPoint 1 1 (s, t) : ℂ) = -1 := by
      obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h0
      simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
      simp [endPoint, hs0, ht0, stripMap_zero_eq]
    rw [hu.2.1 _ hm1, hM.2.1 _ hm1, dist_self]; exact hε
  have hcl := hclose s t ⟨⟨s.2, mem_univ _⟩, h0⟩
  rw [← he] at hcl
  simp only [GLUB.splice, ← he, zero_add, sub_zero] at hcl
  set M := h.pinch.splice U D hn
  have hmid : ∀ u' ∈ Icc (T - 1) (T + 1),
      dist (M (endPoint 1 1 (s, u'))) v ≤ ε / 4 := fun u' hu' =>
    (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 M u')
      (g := ContinuousMap.const _ v) s).trans (hs.middle (ContinuousMap.const _ v) (ε / 4)
        (fun a ha => (hA a (by linarith)).le)
        (fun a ha => by
          have := (hB (-a) (by linarith)).le
          rwa [endSlice_neg 1 1 D (-a) |>.symm, neg_neg] at this)
        u' hu')
  have hUv : A ≤ t → dist (U (endPoint 1 1 (s, t))) v ≤ ε / 4 := fun ht =>
    (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 U t)
      (g := ContinuousMap.const _ v) s).trans (hA t ht).le
  have hDv : B ≤ 2 * T - t → dist (D (endPoint 1 1 (s, t - 2 * T))) v ≤ ε / 4 := fun ht => by
    have := (hB _ ht).le
    rw [← endSlice_neg 1 1 D, neg_sub] at this
    exact (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 D (t - 2 * T))
      (g := ContinuousMap.const _ v) s).trans this
  rcases le_or_gt t (T - 1) with ht₁ | ht₁
  · rw [if_pos (show t ≤ 2 * T / 2 by linarith)] at hcl
    rw [hs.outside _ (by simpa using hw) ?_]
    · linarith
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq⟩
    have hh := congrArg (fun q : closedBall (0 : ℂ) 1 => discHeight ((1 : Circle) * (q : ℂ))) heq
    have e : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
    simp only [(discHeight_endPoint e _ _ _).2, one_mul] at hh
    nlinarith [strictMono_tanh.injective hh, Real.pi_pos, show T - 1 < t' from ht']
  rcases le_or_gt t (T + 1) with ht₂ | ht₂
  · have hmv := hmid t ⟨ht₁.le, ht₂⟩
    split_ifs at hcl with hle
    · linarith [dist_triangle4 (u (endPoint 1 1 (s, t))) (U (endPoint 1 1 (s, t))) v
        (M (endPoint 1 1 (s, t))), hUv (by linarith),
        dist_comm v (M (endPoint 1 1 (s, t)))]
    · linarith [dist_triangle4 (u (endPoint 1 1 (s, t))) (D (endPoint 1 1 (s, t - 2 * T))) v
        (M (endPoint 1 1 (s, t))), hDv (by linarith),
        dist_comm v (M (endPoint 1 1 (s, t)))]
  · rw [if_neg (show ¬ t ≤ 2 * T / 2 by linarith)] at hcl
    have hfar : M (endPoint 1 1 (s, t)) = D (endPoint 1 1 (s, t - 2 * T)) :=
      congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s) (hs.far t ht₂.le)
    rw [hfar]
    linarith

end FloerAnalysis
