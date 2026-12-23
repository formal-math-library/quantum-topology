/-
Rectangles near two spliced triangles have the class of the pair.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClose
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairs
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip

/-!
# The class of a rectangle near two triangles

In the coordinate of the strip in which the first left vertex is the origin a rectangle of
modulus `2T` has its second left vertex at the height `tanh (2πT)` of the circle.  When it is
uniformly near a triangle followed by a second one moved to the time `2T`, its class is that of
the pair, since the splice of the two by the neck at the time `T` is near both.

## Main results

* `FloerAnalysis.translationHeight_tanh`: the height of the second left vertex.
* `FloerAnalysis.exists_rectangleClass_eq_spliceFirstPair`: the class.
-/

open Complex Metric Set Filter Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The height that a translation by `2a` carries to zero is the one of the time `2a`. -/
theorem translationHeight_tanh (a : ℝ) : translationHeight (Real.tanh a) = Real.tanh (2 * a) := by
  have hc := Real.cosh_pos a
  have h2 : Real.cosh (2 * a) ≠ 0 := (Real.cosh_pos _).ne'
  rw [translationHeight, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  rw [Real.cosh_two_mul] at h2
  rw [Real.sinh_two_mul, Real.cosh_two_mul]
  field_simp

/-- The positive times of the left edge of the strip go to the left half of the circle. -/
theorem stripMap_left_edge {t : ℝ} (ht : 0 ≤ t) :
    ‖stripMap (t * I)‖ = 1 ∧ (stripMap (t * I)).re ≤ 0 := by
  have he : cexp (π * I * (t * I)) = ((Real.exp (-(π * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * t) * I_mul_I
  have h1 : Real.exp (-(π * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le ht))
  have h0 := Real.exp_pos (-(π * t))
  rw [stripMap, he]
  generalize Real.exp (-(π * t)) = e at h0 h1 ⊢
  have hn : Complex.normSq ((e : ℂ) - I) = Complex.normSq ((e : ℂ) + I) := by
    simp [Complex.normSq_apply]
  have hpos : 0 < Complex.normSq ((e : ℂ) + I) := by
    simp [Complex.normSq_apply]
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [norm_div, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_def, Complex.norm_def, hn,
      div_self (Real.sqrt_pos.2 hpos).ne']
  · rw [Complex.div_re]
    simp [Complex.normSq_apply]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)

variable {X : Type*} [MetricSpace X] {Ta Tb Tc Td : Set X} {x y z v w : X}
  {U₁ U₂ : C(closedBall (0 : ℂ) 1, X)} {N : Set (X × X)}

open CloseMaps in
/-- **The class of a rectangle near the pair.**  For large `T` a rectangle with the left heights
`0` and `tanh (2πT)` that is uniformly near the triangle `U₁` followed by `U₂` at the time `2T`
has the class of the pair. -/
theorem exists_rectangleClass_eq_spliceFirstPair [CompactSpace X]
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y w U₁) (h₂ : IsWhitneyTriangle Ta Tc Td w z v U₂) :
    ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hlm : -1 < (0 : ℝ) ∧ 0 < Real.tanh (2 * π * T) ∧
        Real.tanh (2 * π * T) < 1) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (2 * π * T)) Ta Tb Tc Td x y z v) u),
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), (((s : ℝ), t) : ℝ × ℝ) ≠ 0 →
        (((s : ℝ), t) : ℝ × ℝ) ≠ (0, 2 * T) →
        dist (u (GLUB.stripPointIn s t)) (GLUB.splice (fun s t => U₁ (GLUB.stripPointIn s t))
          (fun s t => U₂ (GLUB.stripPointIn s t)) 0 (2 * T) s t) ≤ ε) →
      rectangleClassAt hlm u hu = spliceFirstPair (Quot.mk _ ⟨U₁, h₁⟩) (Quot.mk _ ⟨U₂, h₂⟩) := by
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
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 (σ := 1) (Or.inl rfl) U₁) (ε / 4) h4)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 (σ := -1) (Or.inr rfl) U₂) (ε / 4) h4)
  rw [h₁.2.2.1 _ (by simp [endVertex])] at hA
  rw [h₂.1 _ (by simp [endVertex])] at hB
  refine ⟨ε / 4, h4, max 1 (max (A + 1) (B + 1)), fun T hT hlm u hu hclose => ?_⟩
  obtain ⟨hT1, hTA, hTB⟩ : 1 < T ∧ A + 1 < T ∧ B + 1 < T :=
    ⟨(le_max_left _ _).trans_lt hT, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hT,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hT⟩
  obtain ⟨α, φ, ψ, h, -, hψ, hsp⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hT1.le (2 * T)
  have hk : shiftParam (-(2 * T)) = Real.tanh (π * T) := by
    rw [shiftParam, show π * -(2 * T) / 2 = -(π * T) by ring, Real.tanh_neg, neg_neg]
  have hheight : translationHeight (Real.tanh (π * T)) = Real.tanh (2 * π * T) := by
    rw [translationHeight_tanh, mul_assoc]
  rw [hk] at hψ
  have hn' : IsFirstPairNeck (Real.tanh (π * T)) α φ ψ := by
    refine ⟨⟨?_, Real.tanh_lt_one _⟩, h, fun t => (hψ t).1, fun t ht => (hψ t).2 ?_⟩
    · simpa using strictMono_tanh (show (0 : ℝ) < π * T by positivity)
    · refine le_trans ?_ ht.1
      rw [hheight]
      exact strictMono_tanh.monotone (by nlinarith [Real.pi_pos])
  have hn := hn'.fits.eq_node (boundaryIn_triangleBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)
  have hM := hn'.boundaryIn (z := z) h₁ h₂ hn
  have hs := hsp U₂ U₁ hn
  rw [spliceFirstPair_eq hn' h₁ h₂, IsFirstPairNeck.classOf]
  set M := h.pinch.splice U₁ U₂ hn
  have hM' : BoundaryIn (rectangleBoundary 0 (Real.tanh (2 * π * T)) Ta Tb Tc Td x y z v) M := by
    rw [← hheight]; exact hM
  refine Eq.trans (rectangleClassAt_eq_of_close hN hlm hu hM' fun p => hεN ?_)
    (rectangleClassAt_congr hlm (translationHeights_admissible hn'.mem).1 hM' hM rfl
      hheight.symm rfl)
  by_cases hp : (p : ℂ) = Complex.I
  · have hn1 : ‖(p : ℂ)‖ = 1 := by rw [hp, norm_I]
    rw [(hu p hn1).2.2.2.1 hp, (hM' p hn1).2.2.2.1 hp, dist_self]; exact hε
  by_cases hp' : (p : ℂ) = -Complex.I
  · have hn1 : ‖(p : ℂ)‖ = 1 := by rw [hp', norm_neg, norm_I]
    rw [(hu p hn1).1 hp', (hM' p hn1).1 hp', dist_self]; exact hε
  obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl) (z := p)
    (by simpa using hp) (by simpa using hp')
  have hcoe : (endPoint 1 1 (s, t) : ℂ) = stripMap ((s : ℝ) + t * I) := by simp [endPoint]
  by_cases h0 : (((s : ℝ), t) : ℝ × ℝ) = 0
  · obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h0
    simp only [Prod.fst_zero, Prod.snd_zero] at hs0 ht0
    have hm1 : (endPoint 1 1 (s, t) : ℂ) = -1 := by
      rw [hcoe, hs0, ht0]
      simp [stripMap_zero_eq]
    have hn1 : ‖(endPoint 1 1 (s, t) : ℂ)‖ = 1 := by simp [hm1]
    rw [(hu _ hn1).2.1 (by simp [hm1]) (by simp [hm1]),
      (hM' _ hn1).2.1 (by simp [hm1]) (by simp [hm1]), dist_self]
    exact hε
  by_cases h1 : (((s : ℝ), t) : ℝ × ℝ) = (0, 2 * T)
  · obtain ⟨hs0, ht0⟩ := Prod.ext_iff.1 h1
    simp only at hs0 ht0
    obtain ⟨hn1, hre⟩ := stripMap_left_edge (t := 2 * T) (by linarith)
    have hm1 : (endPoint 1 1 (s, t) : ℂ) = stripMap (((2 * T : ℝ) : ℂ) * I) := by
      rw [hcoe, hs0, ht0]
      simp
    have him : (stripMap (((2 * T : ℝ) : ℂ) * I)).im = Real.tanh (2 * π * T) := by
      rw [← discHeight_of_norm_eq_one hn1, discHeight_stripMap (by simp)]
      congr 1
      simp
      ring
    rw [(hu _ (hm1 ▸ hn1)).2.2.1 (hm1 ▸ hre) (hm1 ▸ him),
      (hM' _ (hm1 ▸ hn1)).2.2.1 (hm1 ▸ hre) (hm1 ▸ him), dist_self]
    exact hε
  have hcl := hclose s t h0 h1
  rw [← he] at hcl
  simp only [GLUB.splice, ← he, zero_add, sub_zero] at hcl
  have hmid : ∀ u' ∈ Icc (T - 1) (T + 1),
      dist (M (endPoint 1 1 (s, u'))) w ≤ ε / 4 := fun u' hu' =>
    (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 M u')
      (g := ContinuousMap.const _ w) s).trans (hs.middle (ContinuousMap.const _ w) (ε / 4)
        (fun a ha => (hA a (by linarith)).le)
        (fun a ha => by
          have := (hB (-a) (by linarith)).le
          rwa [endSlice_neg 1 1 U₂ (-a) |>.symm, neg_neg] at this)
        u' hu')
  have hUv : A ≤ t → dist (U₁ (endPoint 1 1 (s, t))) w ≤ ε / 4 := fun ht =>
    (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 U₁ t)
      (g := ContinuousMap.const _ w) s).trans (hA t ht).le
  have hDv : B ≤ 2 * T - t → dist (U₂ (endPoint 1 1 (s, t - 2 * T))) w ≤ ε / 4 := fun ht => by
    have := (hB _ ht).le
    rw [← endSlice_neg 1 1 U₂, neg_sub] at this
    exact (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 U₂ (t - 2 * T))
      (g := ContinuousMap.const _ w) s).trans this
  rcases le_or_gt t (T - 1) with ht₁ | ht₁
  · rw [if_pos (show t ≤ 2 * T / 2 by linarith)] at hcl
    rw [hs.outside _ (by simpa using hp) ?_]
    · linarith
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq⟩
    have hh := congrArg (fun q : closedBall (0 : ℂ) 1 => discHeight ((1 : Circle) * (q : ℂ))) heq
    have e : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
    simp only [(discHeight_endPoint e _ _ _).2, one_mul] at hh
    nlinarith [strictMono_tanh.injective hh, Real.pi_pos, show T - 1 < t' from ht']
  rcases le_or_gt t (T + 1) with ht₂ | ht₂
  · have hmv := hmid t ⟨ht₁.le, ht₂⟩
    split_ifs at hcl with hle
    · linarith [dist_triangle4 (u (endPoint 1 1 (s, t))) (U₁ (endPoint 1 1 (s, t))) w
        (M (endPoint 1 1 (s, t))), hUv (by linarith),
        dist_comm w (M (endPoint 1 1 (s, t)))]
    · linarith [dist_triangle4 (u (endPoint 1 1 (s, t))) (U₂ (endPoint 1 1 (s, t - 2 * T))) w
        (M (endPoint 1 1 (s, t))), hDv (by linarith),
        dist_comm w (M (endPoint 1 1 (s, t)))]
  · rw [if_neg (show ¬ t ≤ 2 * T / 2 by linarith)] at hcl
    have hfar : M (endPoint 1 1 (s, t)) = U₂ (endPoint 1 1 (s, t - 2 * T)) :=
      congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s) (hs.far t ht₂.le)
    rw [hfar]
    linarith

end FloerAnalysis
