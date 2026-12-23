/-
The class of a rectangle near a rectangle with a disc at an infinite end.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexNeck

/-!
# The class at an infinite end

A rectangle of a nearby height that is uniformly near a rectangle spliced with a disc at one of
the infinite ends, read in the frame of the rectangle, is near it also after the band has moved it
to the height of the rectangle.  There it is near the map spliced by a neck at the depth of the
middle, so it has the class spliced at the first or at the last vertex (Ozsváth and Szabó,
§8.4.3).

## Main results

* `FloerAnalysis.exists_rectangleMap_near_vertexSplice`: the rectangle moved by the band.
* `FloerAnalysis.exists_rectangleClass_eq_spliceRectangleLast`,
  `FloerAnalysis.exists_rectangleClass_eq_spliceRectangleFirst`: the class.
-/

open Complex Set Metric Filter Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)
open CloseMaps (JoinsCloseMaps)

variable {X : Type*} [MetricSpace X]

/-- A point of an end of the unturned strip. -/
theorem endPoint_one_eq_stripPointIn (σ : ℝ) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    endPoint 1 σ (s, t) = stripPointIn s (σ * t) :=
  Subtype.ext (by simp [endPoint, GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair])

/-- **A rectangle of a nearby height moved by the band is near the splice.** -/
theorem exists_rectangleMap_near_vertexSplice {h₀ : ℝ} (hh₀ : 0 < h₀)
    (U : C(closedBall (0 : ℂ) 1, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (j : Bool) (ℓ : ℝ) (D u : C(closedBall (0 : ℂ) 1, X)),
      |ℓ - h₀| ≤ e →
      (∀ q ∈ strip, dist (stripForm u q) (vertexSplice j T (stripForm U) (stripForm D) q) ≤ e) →
      ∃ p, IsRectangleMap 0 (Real.tanh (π * h₀)) 0 (Real.tanh (π * ℓ)) p ∧
        ∀ q ∈ strip,
          dist (stripForm (u.comp p) q) (vertexSplice j T (stripForm U) (stripForm D) q) ≤ ε := by
  obtain ⟨p, hpc, hp0, -, hpm, hout, -⟩ := exists_rectangleBand hh₀
  set a₁ := Real.tanh (π * (h₀ / 4))
  set b₁ := Real.tanh (π * (3 * h₀))
  have ha₁ : 0 < a₁ := by simpa using strictMono_tanh (show (0 : ℝ) < π * (h₀ / 4) by positivity)
  have hb₁ : b₁ < Real.tanh (π * (4 * h₀)) := strictMono_tanh (by nlinarith [Real.pi_pos])
  set κ := min a₁ (Real.tanh (π * (4 * h₀)) - b₁)
  have hκ : 0 < κ := lt_min ha₁ (sub_pos.2 hb₁)
  set H : C(closedBall (0 : ℂ) 1, ℝ) :=
    ⟨fun z => discHeight (z : ℂ), continuous_discHeight.comp continuous_subtype_val⟩
  obtain ⟨η₁, hη₁, hUη⟩ := Metric.tendsto_nhds_nhds.1
    ((continuous_const.compCM hpc).tendsto 0 :
      Tendsto (fun δ => U.comp (p δ)) (𝓝 0) (𝓝 (U.comp (p 0)))) (ε / 2) (half_pos hε)
  obtain ⟨η₂, hη₂, hHη⟩ := Metric.tendsto_nhds_nhds.1
    ((continuous_const.compCM hpc).tendsto 0 :
      Tendsto (fun δ => H.comp (p δ)) (𝓝 0) (𝓝 (H.comp (p 0)))) κ hκ
  set e := min (ε / 2) (min (min η₁ η₂ / 2) (h₀ / 4))
  have he : 0 < e := lt_min (half_pos hε) (lt_min (half_pos (lt_min hη₁ hη₂)) (by positivity))
  refine ⟨e, he, 4 * h₀, fun T hT j ℓ D u hℓ hclose => ⟨p (ℓ - h₀), ?_, fun q hq => ?_⟩⟩
  · simpa using hpm (ℓ - h₀) (hℓ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : ∀ η, min η₁ η₂ ≤ η → dist (ℓ - h₀) 0 < η := fun η hη => by
    rw [Real.dist_eq, sub_zero]
    exact ((hℓ.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (half_lt_self (lt_min hη₁ hη₂))).trans_le hη
  set z := stripPointIn ⟨q.1, hq.1⟩ q.2 with hz
  have hform : ∀ f : C(closedBall (0 : ℂ) 1, X), stripForm f q = f z := fun f =>
    (GLUB.apply_stripPointIn f ⟨q.1, hq.1⟩ q.2).symm
  have hheight : H z = Real.tanh (π * q.2) := by
    have e₁ := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) 1 ⟨q.1, hq.1⟩ q.2).2
    rw [endPoint_one_eq_stripPointIn] at e₁
    show discHeight (z : ℂ) = _
    simpa [hz] using e₁
  by_cases hband : H z ≤ a₁ ∨ b₁ ≤ H z
  · rw [hform (u.comp (p _)), ContinuousMap.comp_apply, hout _ z hband, ← hform]
    exact (hclose q hq).trans ((min_le_left _ _).trans (by linarith))
  simp only [not_or, not_le] at hband
  have hqT : |q.2| ≤ T := by
    rw [hheight] at hband
    have h₁ : h₀ / 4 < q.2 :=
      lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 hband.1) Real.pi_pos.le
    have h₂ : q.2 < 3 * h₀ :=
      lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 hband.2) Real.pi_pos.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the moved point stays between the necks
  have hmove : H (p (ℓ - h₀) z) ∈ Ioo (0 : ℝ) (Real.tanh (π * (4 * h₀))) := by
    have h₁ := (ContinuousMap.dist_apply_le_dist z).trans_lt
      (hHη (hsmall η₂ (min_le_right _ _)))
    simp only [ContinuousMap.comp_apply, hp0, ContinuousMap.id_apply, Real.dist_eq, abs_lt] at h₁
    constructor <;> linarith [h₁.1, h₁.2, hband.1, hband.2, min_le_left a₁
      (Real.tanh (π * (4 * h₀)) - b₁), min_le_right a₁ (Real.tanh (π * (4 * h₀)) - b₁)]
  set z' := p (ℓ - h₀) z with hz'
  have hne : ∀ c : ℂ, c = I ∨ c = -I → (z' : ℂ) ≠ c := fun c hc hzc => by
    have hH : H z' = discHeight c := congrArg discHeight hzc
    rcases hc with rfl | rfl
    · have : discHeight I = 1 := by rw [discHeight_of_norm_eq_one (by simp)]; simp
      linarith [hmove.2, Real.tanh_lt_one (π * (4 * h₀))]
    · have : discHeight (-I) = -1 := by rw [discHeight_of_norm_eq_one (by simp)]; simp
      linarith [hmove.1]
  obtain ⟨s', t', hst⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl) (z := z')
    (by simpa using hne I (Or.inl rfl)) (by simpa using hne (-I) (Or.inr rfl))
  rw [endPoint_one_eq_stripPointIn, one_mul] at hst
  have ht' : |t'| ≤ T := by
    have e₁ := (discHeight_endPoint (ρ := 1) (r := 1) (by simp) 1 s' t').2
    rw [endPoint_one_eq_stripPointIn, one_mul, hst] at e₁
    simp only [Circle.coe_one, one_mul] at e₁
    have hmove' : 0 < Real.tanh (π * t') ∧ Real.tanh (π * t') < Real.tanh (π * (4 * h₀)) :=
      e₁ ▸ hmove
    have h₁ : 0 < t' := by
      by_contra hle
      linarith [hmove'.1, tanh_pi_mul_le (not_lt.1 hle), show Real.tanh (π * 0) = 0 by simp]
    have h₂ : t' < 4 * h₀ :=
      lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 hmove'.2) Real.pi_pos.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hu := hclose ((s' : ℝ), t') ⟨s'.2, mem_univ _⟩
  rw [vertexSplice_of_abs_le ht', ← GLUB.apply_stripPointIn, ← GLUB.apply_stripPointIn, hst] at hu
  have hU := (ContinuousMap.dist_apply_le_dist z).trans_lt (hUη (hsmall η₁ (min_le_left _ _)))
  simp only [ContinuousMap.comp_apply, hp0, ContinuousMap.id_apply, ← hz'] at hU
  rw [vertexSplice_of_abs_le hqT, hform (u.comp (p _)), hform U, ContinuousMap.comp_apply, ← hz']
  linarith [dist_triangle (u z') (U z') (U z), min_le_left (ε / 2) (min (min η₁ η₂ / 2) (h₀ / 4))]

/-- A map near the spliced points is near a map spliced by a neck in the middle, when both pieces
are near one point beyond it. -/
theorem dist_le_of_isSplicedEnd {j : Bool} {σ : ℝ} (hσ : σ = bif j then -1 else 1)
    {T ε : ℝ} (hε : 0 ≤ ε) {U D M u : C(closedBall (0 : ℂ) 1, X)} {a : X}
    (hs : IsSplicedEnd 1 σ U (endSlice 1 σ D) M T (2 * T))
    (hA : ∀ t, T - 1 ≤ t → dist (endSlice 1 σ U t) (ContinuousMap.const _ a) ≤ ε)
    (hB : ∀ t, t ≤ 1 - T → dist (endSlice 1 σ D t) (ContinuousMap.const _ a) ≤ ε)
    (hend : ∀ c : closedBall (0 : ℂ) 1, (c : ℂ) = I ∨ (c : ℂ) = -I → u c = M c)
    (hclose : ∀ q ∈ strip,
      dist (stripForm u q) (vertexSplice j T (stripForm U) (stripForm D) q) ≤ ε) :
    ∀ z, dist (u z) (M z) ≤ 3 * ε := by
  have hσ' : σ = 1 ∨ σ = -1 := by cases j <;> simp [hσ]
  intro z
  by_cases hv : (z : ℂ) = I ∨ (z : ℂ) = -I
  · rw [hend z hv, dist_self]; positivity
  have hv' : (z : ℂ) ≠ σ * I ∧ (z : ℂ) ≠ -(σ * I) := by
    rcases hσ' with rfl | rfl <;>
      simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul, neg_neg] <;> tauto
  obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 hσ' (z := z) (by simpa using hv'.1)
    (by simpa using hv'.2)
  have hval : ∀ (f : C(closedBall (0 : ℂ) 1, X)) (t : ℝ),
      f (endPoint 1 σ (s, t)) = stripForm f ((s : ℝ), σ * t) := fun f t => by
    rw [endPoint_one_eq_stripPointIn, GLUB.apply_stripPointIn]
  have hq : (((s : ℝ), σ * t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
  have hspl : vertexSplice j T (stripForm U) (stripForm D) ((s : ℝ), σ * t) =
      if t ≤ T then U (endPoint 1 σ (s, t)) else D (endPoint 1 σ (s, t - 2 * T)) := by
    split_ifs with ht
    · rw [vertexSplice_of_mem (by cases j <;> simp [hσ] <;> linarith), hval]
    · rw [vertexSplice_of_notMem (by cases j <;> simp [hσ] <;> linarith), hval]
      congr 1
      cases j <;> simp [hσ, discMove, GLUA.pieceShift] <;> ring
  have hu := hclose _ hq
  rw [hspl, ← hval] at hu
  have hcst : ∀ {f : C(closedBall (0 : ℂ) 1, X)} {t' : ℝ},
      dist (endSlice 1 σ f t') (ContinuousMap.const _ a) ≤ ε →
        dist (f (endPoint 1 σ (s, t'))) a ≤ ε := fun hle =>
    (ContinuousMap.dist_apply_le_dist s).trans hle
  rcases le_or_gt t (T - 1) with ht₁ | ht₁
  · rw [if_pos (show t ≤ T by linarith)] at hu
    rw [hs.outside _ (by simpa using hv'.1) ?_]
    · linarith
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq⟩
    have hh := congrArg (fun c : closedBall (0 : ℂ) 1 => discHeight ((1 : Circle) * (c : ℂ))) heq
    have e₁ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
    simp only [(discHeight_endPoint e₁ _ _ _).2] at hh
    have : σ * t' = σ * t :=
      mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective hh)
    rcases hσ' with rfl | rfl <;> linarith [show T - 1 < t' from ht']
  rcases le_or_gt t (T + 1) with ht₂ | ht₂
  · have hM := hcst (hs.middle (ContinuousMap.const _ a) ε hA
      (fun t' ht' => hB t' (by linarith)) t ⟨ht₁.le, ht₂⟩)
    split_ifs at hu
    · linarith [dist_triangle4 (u (endPoint 1 σ (s, t))) (U (endPoint 1 σ (s, t))) a
        (M (endPoint 1 σ (s, t))), hcst (hA t ht₁.le), dist_comm a (M (endPoint 1 σ (s, t)))]
    · linarith [dist_triangle4 (u (endPoint 1 σ (s, t))) (D (endPoint 1 σ (s, t - 2 * T))) a
        (M (endPoint 1 σ (s, t))), hcst (hB (t - 2 * T) (by linarith)),
        dist_comm a (M (endPoint 1 σ (s, t)))]
  · rw [if_neg (show ¬t ≤ T by linarith)] at hu
    have hfar : M (endPoint 1 σ (s, t)) = D (endPoint 1 σ (s, t - 2 * T)) :=
      congrArg (fun f : C(Icc (0 : ℝ) 1, X) => f s) (hs.far t ht₂.le)
    rw [hfar]
    linarith

variable [CompactSpace X] {Ta Tb Tc Td : Set X} {N : Set (X × X)} {x y z v w : X} {h₀ : ℝ}
  {U D : C(closedBall (0 : ℂ) 1, X)}

omit [CompactSpace X] in
/-- Beyond some time both pieces are near the common vertex. -/
theorem exists_forall_endSlice_le {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a : X}
    (hU : ∀ c : closedBall (0 : ℂ) 1, (c : ℂ) = σ * I → U c = a)
    (hD : ∀ c : closedBall (0 : ℂ) 1, (c : ℂ) = -(σ * I) → D c = a) {ε : ℝ} (hε : 0 < ε) :
    ∃ A, (∀ t, A ≤ t → dist (endSlice 1 σ U t) (ContinuousMap.const _ a) ≤ ε) ∧
      ∀ t, t ≤ -A → dist (endSlice 1 σ D t) (ContinuousMap.const _ a) ≤ ε := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (tendsto_endSlice 1 hσ U) ε hε)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (tendsto_endSlice 1 hσ' D) ε hε)
  rw [hU _ (by simp [endVertex])] at hA
  rw [hD _ (by simp [endVertex])] at hB
  refine ⟨max A B, fun t ht => (hA t ((le_max_left _ _).trans ht)).le, fun t ht => ?_⟩
  have h := (hB (-t) (by linarith [le_max_right A B])).le
  rwa [endSlice_neg, neg_neg] at h

variable (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
  (hh₀ : 0 < h₀)
include hN hopen hdiag hh₀

/-- **The class at the end `i`:** that of the rectangle spliced with the disc at the last
vertex. -/
theorem exists_rectangleClass_eq_spliceRectangleLast
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z v) U)
    (hD : IsWhitneyDisk Ta Td v w D) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td x y z w) u),
      |ℓ - h₀| ≤ e →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn false u (stripPointIn s t))
        (GLUB.splice (fun s t => frameTurn false U (stripPointIn s t))
          (fun s t => frameTurn false D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      rectangleClassAt (tanh_heights hℓ) u hu =
        spliceRectangleLast (rectangleClassAt (tanh_heights hh₀) U hU)
          (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  obtain ⟨A, hA, hB⟩ := exists_forall_endSlice_le (U := U) (D := D) (σ := 1) (Or.inl rfl) (a := v)
    (fun c hc => (hU c (by simp [hc])).2.2.2.1 (by simpa using hc))
    (fun c hc => hD.1 c (by simpa using hc)) (show 0 < ε / 4 by positivity)
  obtain ⟨e, he, T₀, hband⟩ := exists_rectangleMap_near_vertexSplice hh₀ U
    (show 0 < ε / 4 by positivity)
  refine ⟨e, he, max (max T₀ 1) (max (A + 1) (h₀ + 1)), fun T hT ℓ hℓ u hu hℓe hclose => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨⟨hT₀, hT1⟩, hTA, hTh⟩ := hT
  obtain ⟨p, hp, hnear⟩ :=
    hband T hT₀ false ℓ D u hℓe ((forall_dist_splice_le_iff U D u).1 hclose)
  obtain ⟨α, f, g, hneck, hf, -, hsp⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hT1.le (2 * T)
  have hm : ∀ t ∈ Icc (-1) (Real.tanh (π * h₀)), f.toFun t = 0 := fun t ht =>
    hf t ⟨ht.1, ht.2.trans (strictMono_tanh.monotone (by nlinarith [Real.pi_pos]))⟩
  have hlm := tanh_heights hh₀
  have hfit := hneck.fits_rectangle_last (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
    (y := y) (z := z) (v := w) (v' := v) hlm.2.1.le hm
  have hn := hfit.eq_node hU (boundaryIn_discBoundary.2 hD)
  have hM := Pinch.boundaryIn_splice (h := hn) hU (boundaryIn_discBoundary.2 hD) hfit.lower
    hfit.upper
  rw [spliceRectangleLast_eq hneck hlm hm hU hD, Pinch.Fits.classOf,
    ← rectangleClassAt_comp hlm (tanh_heights hℓ) hp hu]
  have hu₁ := hp.boundaryIn_comp hu
  refine rectangleClassAt_eq_of_close hN hlm hu₁ hM fun c => hεN (lt_of_le_of_lt
    (dist_le_of_isSplicedEnd (j := false) rfl (by positivity) (hsp D U hn)
      (fun t ht => hA t (by linarith)) (fun t ht => hB t (by linarith)) (fun c hc => ?_) hnear c)
    (by linarith))
  have hn1 : ‖(c : ℂ)‖ = 1 := by rcases hc with hc | hc <;> simp [hc]
  rcases hc with hc | hc
  · rw [(hu₁ c hn1).2.2.2.1 hc, (hM c hn1).2.2.2.1 hc]
  · rw [(hu₁ c hn1).1 hc, (hM c hn1).1 hc]

/-- **The class at the end `-i`:** that of the disc spliced with the rectangle at the first
vertex. -/
theorem exists_rectangleClass_eq_spliceRectangleFirst
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z v) U)
    (hD : IsWhitneyDisk Ta Tb w x D) :
    ∃ e > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ) (u : C(closedBall (0 : ℂ) 1, X))
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) Ta Tb Tc Td w y z v) u),
      |ℓ - h₀| ≤ e →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn true u (stripPointIn s t))
        (GLUB.splice (fun s t => frameTurn true U (stripPointIn s t))
          (fun s t => frameTurn true D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      rectangleClassAt (tanh_heights hℓ) u hu =
        spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩)
          (rectangleClassAt (tanh_heights hh₀) U hU) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  obtain ⟨A, hA, hB⟩ := exists_forall_endSlice_le (U := U) (D := D) (σ := -1) (Or.inr rfl)
    (a := x) (fun c hc => (hU c (by simp [hc])).1 (by simpa using hc))
    (fun c hc => hD.2.1 c (by simpa using hc)) (show 0 < ε / 4 by positivity)
  obtain ⟨e, he, T₀, hband⟩ := exists_rectangleMap_near_vertexSplice hh₀ U
    (show 0 < ε / 4 by positivity)
  refine ⟨e, he, max (max T₀ 1) (A + 1), fun T hT ℓ hℓ u hu hℓe hclose => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨⟨hT₀, hT1⟩, hTA⟩ := hT
  obtain ⟨p, hp, hnear⟩ :=
    hband T hT₀ true ℓ D u hℓe ((forall_dist_splice_le_iff U D u).1 hclose)
  obtain ⟨α, f, g, hneck, hg, -, hsp⟩ :=
    exists_isIncomingNeck_isSplicedEnd (X := X) (ρ := 1) (r := 1) (by simp) hT1.le (2 * T)
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, g.toFun t = 0 := fun t ht =>
    hg t ⟨le_trans (by simpa using tanh_pi_mul_le (show -(T - 1) ≤ 0 by linarith)) ht.1, ht.2⟩
  have hlm := tanh_heights hh₀
  have hfit := hneck.fits_rectangle_first (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := w)
    (x' := x) (y := y) (z := z) (v := v) hlm.2.1.le hl
  have hn := hfit.eq_node (boundaryIn_discBoundary.2 hD) hU
  have hM := Pinch.boundaryIn_splice (h := hn) (boundaryIn_discBoundary.2 hD) hU hfit.lower
    hfit.upper
  rw [spliceRectangleFirst_eq hneck hlm hl hD hU, Pinch.Fits.classOf,
    ← rectangleClassAt_comp hlm (tanh_heights hℓ) hp hu]
  have hu₁ := hp.boundaryIn_comp hu
  refine rectangleClassAt_eq_of_close hN hlm hu₁ hM fun c => hεN (lt_of_le_of_lt
    (dist_le_of_isSplicedEnd (j := true) rfl (by positivity) (hsp D U hn)
      (fun t ht => hA t (by linarith)) (fun t ht => hB t (by linarith)) (fun c hc => ?_) hnear c)
    (by linarith))
  have hn1 : ‖(c : ℂ)‖ = 1 := by rcases hc with hc | hc <;> simp [hc]
  rcases hc with hc | hc
  · rw [(hu₁ c hn1).2.2.2.1 hc, (hM c hn1).2.2.2.1 hc]
  · rw [(hu₁ c hn1).1 hc, (hM c hn1).1 hc]

end FloerAnalysis
