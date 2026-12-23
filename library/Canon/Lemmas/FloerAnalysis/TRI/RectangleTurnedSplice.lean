/-
The turned classes of rectangles spliced with a disc.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamilyCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexReread
import Canon.Lemmas.FloerAnalysis.TRI.VertexRotation

/-!
# Turned classes with a disc at a vertex

A model of a rectangle with a disc spliced at its vertex `-i`, `-1` or at the moving one, turned so
that this vertex is at `i`, is near the turned rectangle followed by the half turn of the disc.
So the turn moves a splice at a vertex to one at the vertex before, the disc being half turned
where its tori change their order (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.exists_forall_rectangleClassAt_eq_spliceRectangleLast`: the class of rectangles
  near a configuration at `i`.
* `FloerAnalysis.turnClass_spliceRectangleFirst`, `FloerAnalysis.turnClass_spliceRectangleSecond`,
  `FloerAnalysis.turnClass_spliceRectangleThird`, `FloerAnalysis.turnClass_spliceRectangleLast`:
  the turned classes.
-/

open Complex Set Filter Topology Metric HeegaardFloer FloerAnalysis.CloseMaps
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn splice)

variable {X : Type*} [MetricSpace X] [CompactSpace X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {N : Set (X × X)}

/-- **The class of a rectangle near a configuration at `i`** is the splice at the last vertex. -/
theorem exists_forall_rectangleClassAt_eq_spliceRectangleLast
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    {h : ℝ} (hh : 0 < h) {v' : X} {U D : C(closedBall (0 : ℂ) 1, X)}
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v') U)
    (hD : IsWhitneyDisk Ta Td v' v D) :
    ∃ ε > 0, ∀ (M : C(closedBall (0 : ℂ) 1, X))
      (hM : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) M),
      IsNearVertex (fun s t => U (stripPointIn s t)) (fun s t => D (stripPointIn s t)) ε
        (fun s t => M (stripPointIn s t)) →
      rectangleClassAt (tanh_heights hh) M hM =
        spliceRectangleLast (rectangleClassAt (tanh_heights hh) U hU) (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  have h4 : 0 < ε / 4 := by positivity
  have hUv : U (endVertex 1 1 (Or.inl rfl)) = v' := apply_rectangleVertex hU 3
  have hDv : D (endVertex 1 (-1) (Or.inr rfl)) = v' := hD.1 _ (by simp [endVertex])
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 (σ := 1) (Or.inl rfl) U) (ε / 4) h4)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 (σ := -1) (Or.inr rfl) D) (ε / 4) h4)
  rw [hUv] at hA
  rw [hDv] at hB
  set T₀ := |A| + |B| + h + 2 with hT₀
  have hT₀p : 0 < T₀ := by positivity
  refine ⟨min (ε / 4) (2 * T₀)⁻¹, lt_min h4 (by positivity), fun M hMb hnear => ?_⟩
  obtain ⟨b, δ, hδ, hb, hclose⟩ := hnear
  replace hδ : δ ≤ ε / 4 := hδ.le.trans (min_le_left _ _)
  replace hb : 2 * T₀ < b := lt_of_le_of_lt
    ((inv_inv (2 * T₀)).symm.trans_le (inv_anti₀ (by positivity) (min_le_right _ _))) hb
  obtain ⟨hT1, hTA, hTB, hTh⟩ : 1 < b / 2 ∧ A + 1 < b / 2 ∧ B + 1 < b / 2 ∧ h + 1 < b / 2 := by
    have := le_abs_self A
    have := le_abs_self B
    have := abs_nonneg A
    have := abs_nonneg B
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨α, φ, ψ, hk, hz, -, hsp⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hT1.le b
  have hl : ∀ t ∈ Icc (-1 : ℝ) (Real.tanh (π * h)), φ.toFun t = 0 := fun t ht =>
    hz t ⟨ht.1, ht.2.trans (tanh_pi_mul_le (by linarith))⟩
  have hfit := hk.fits_rectangle_last (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td)
    (x := x) (y := y) (z := z) (v' := v') (v := v) (tanh_heights hh).2.1.le hl
  have hn := hfit.eq_node hU (boundaryIn_discBoundary.2 hD)
  rw [spliceRectangleLast_eq hk (tanh_heights hh) hl hU hD]
  have hM' := Pinch.boundaryIn_splice (h := hn) hU (boundaryIn_discBoundary.2 hD) hfit.lower
    hfit.upper
  refine rectangleClassAt_eq_of_close hN (tanh_heights hh) hMb hM' fun w => hεN ?_
  have hs := hsp D U hn
  set M' := hk.pinch.splice U D hn
  by_cases hw : (w : ℂ) = Complex.I
  · rw [(hMb w (by simp [hw])).2.2.2.1 hw, (hM' w (by simp [hw])).2.2.2.1 hw, dist_self]
    exact hε
  by_cases hw' : (w : ℂ) = -Complex.I
  · rw [(hMb w (by simp [hw'])).1 hw', (hM' w (by simp [hw'])).1 hw', dist_self]
    exact hε
  obtain ⟨s, t, rfl⟩ := exists_endPoint_eq 1 (σ := 1) (Or.inl rfl) (z := w)
    (by simpa using hw) (by simpa using hw')
  have he : ∀ (t : ℝ), endPoint 1 1 (s, t) = stripPointIn s t := fun t =>
    Subtype.ext (by simp [endPoint, stripPointIn, StripPath.stripPoint, StripPath.stripPair])
  have hcl := hclose s t
  simp only [splice, ← he, zero_add, sub_zero] at hcl
  have hUd : A ≤ t → dist (U (endPoint 1 1 (s, t))) v' ≤ ε / 4 := fun ht =>
    (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 U t)
      (g := ContinuousMap.const _ v') s).trans (hA t ht).le
  have hDd : B ≤ b - t → dist (D (endPoint 1 1 (s, t - b))) v' ≤ ε / 4 := fun ht => by
    have := (hB _ ht).le
    rw [← endSlice_neg 1 1 D, neg_sub] at this
    exact (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 D (t - b))
      (g := ContinuousMap.const _ v') s).trans this
  rcases le_or_gt t (b / 2 - 1) with ht₁ | ht₁
  · rw [if_pos (show t ≤ b / 2 by linarith)] at hcl
    rw [hs.outside _ (by simpa using hw) ?_]
    · linarith
    rintro ⟨⟨s', t'⟩, ⟨-, ht'⟩, heq⟩
    have hc := congrArg (fun q : closedBall (0 : ℂ) 1 => discHeight ((1 : Circle) * (q : ℂ))) heq
    have e : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
    simp only [(discHeight_endPoint e _ _ _).2, one_mul] at hc
    nlinarith [strictMono_tanh.injective hc, Real.pi_pos, show b / 2 - 1 < t' from ht']
  rcases le_or_gt t (b / 2 + 1) with ht₂ | ht₂
  · have hmv : dist (M' (endPoint 1 1 (s, t))) v' ≤ ε / 4 :=
      (ContinuousMap.dist_apply_le_dist (f := endSlice 1 1 M' t)
        (g := ContinuousMap.const _ v') s).trans (hs.middle (ContinuousMap.const _ v') (ε / 4)
          (fun a ha => (hA a (by linarith)).le)
          (fun a ha => by
            have := (hB (-a) (by linarith)).le
            rwa [endSlice_neg 1 1 D (-a) |>.symm, neg_neg] at this)
          t ⟨ht₁.le, ht₂⟩)
    split_ifs at hcl with hle
    · linarith [dist_triangle4 (M (endPoint 1 1 (s, t))) (U (endPoint 1 1 (s, t))) v'
        (M' (endPoint 1 1 (s, t))), hUd (by linarith), dist_comm v' (M' (endPoint 1 1 (s, t)))]
    · linarith [dist_triangle4 (M (endPoint 1 1 (s, t))) (D (endPoint 1 1 (s, t - b))) v'
        (M' (endPoint 1 1 (s, t))), hDd (by linarith), dist_comm v' (M' (endPoint 1 1 (s, t)))]
  · rw [if_neg (show ¬ t ≤ b / 2 by linarith)] at hcl
    have hfar : M' (endPoint 1 1 (s, t)) = D (endPoint 1 1 (s, t - b)) :=
      congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s) (hs.far t ht₂.le)
    rw [hfar]
    linarith

omit [MetricSpace X] [CompactSpace X] in
/-- The points of an end downwards have one coordinate. -/
theorem endPoint_down_injective (r : Circle) : Function.Injective (endPoint r (-1)) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ e
  have h : stripPointIn s (-t) = stripPointIn s' (-t') := by
    refine Subtype.ext (mul_left_cancel₀ (Circle.coe_ne_zero r) ?_)
    have e' := congrArg Subtype.val e
    rw [coe_endPoint_eq_stripMap, coe_endPoint_eq_stripMap, neg_one_mul, neg_one_mul] at e'
    exact e'
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (StripPath.stripPoint_injective h)
  simp only [neg_inj] at h₁
  exact Prod.ext h₂ h₁

omit [MetricSpace X] [CompactSpace X] in
/-- Coordinates for a constant sequence of readings can be taken constant. -/
theorem exists_coordinates_of_seq {r : Circle} {π₀ : Icc (0 : ℝ) 1 → ℝ → closedBall (0 : ℂ) 1}
    {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} {η : ℕ → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ} {c T₀ : ℝ}
    (hη : ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ s t, T ≤ t →
      dist (η n (s, t)).1 (φ s) ≤ ε ∧ |(η n (s, t)).2 - (t + c)| ≤ ε)
    (hπ : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → π₀ s t = endPoint r (-1) (η n (s, t))) :
    ∃ η₀ : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ,
      (∀ ε > 0, ∃ T, ∀ s t, T ≤ t →
        dist (η₀ (s, t)).1 (φ s) ≤ ε ∧ |(η₀ (s, t)).2 - (t + c)| ≤ ε) ∧
      ∀ s t, T₀ ≤ t → π₀ s t = endPoint r (-1) (η₀ (s, t)) := by
  obtain ⟨n₀, h₀⟩ := hπ.exists
  refine ⟨η n₀, fun ε hε => ?_, h₀⟩
  obtain ⟨T, hT⟩ := hη ε hε
  obtain ⟨n, hn, hn'⟩ := (hT.and hπ).exists
  refine ⟨max T T₀, fun s t ht => ?_⟩
  have e := endPoint_down_injective r
    ((h₀ s t ((le_max_right _ _).trans ht)).symm.trans (hn' s t ((le_max_right _ _).trans ht)))
  rw [e]
  exact hn s t ((le_max_left _ _).trans ht)

omit [MetricSpace X] [CompactSpace X] in
/-- Bounded times of an injective reading avoid a neighbourhood of the vertex on top. -/
theorem exists_nhds_apply_stripPointIn_notMem
    {g : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hinj : Function.Injective g)
    {V : closedBall (0 : ℂ) 1} (hV : g (vertexPoint 0) = V) (T : ℝ) :
    ∃ W ∈ 𝓝 V, ∀ s t, t ≤ T → g (stripPointIn s t) ∉ W := by
  obtain ⟨W₀, hW₀, hW₀'⟩ := exists_nhds_stripPointIn_notMem T
  obtain ⟨r, hr, hfar⟩ := exists_forall_le_dist_of_notMem hinj hW₀
  exact ⟨_, ball_mem_nhds V hr, fun s t ht hm =>
    (hfar _ (hW₀' s t ht)).not_gt (by rw [hV]; exact hm)⟩

omit [MetricSpace X] [CompactSpace X] in
/-- Close maps with boundary in the tori are joined for the turned order. -/
theorem joinsCloseMaps_turn [TopologicalSpace X] {Ta Tb Tc Td : Set X} {N : Set (X × X)}
    (h : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) : JoinsCloseMaps ![Tb, Tc, Td, Ta] N := by
  convert h.comp_equiv (finRotate 4) using 1
  funext i
  fin_cases i <;> rfl

variable {x' y' z' v' : X}

/-- **A splice at the first vertex, turned**, is one at the last. -/
theorem turnClass_spliceRectangleFirst (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (φ : WhitneyClass Ta Tb x x')
    (R : RectangleClass Ta Tb Tc Td x' y z v) :
    turnClass (spliceRectangleFirst φ R) =
      spliceRectangleLast (turnClass R) (Duality.classMap φ) := by
  obtain ⟨U, hU, rfl⟩ := exists_rectangleClassAt_one R
  induction φ using Quot.ind with | mk D => ?_
  obtain ⟨D, hD⟩ := D
  have hρ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  have hspl := fun n : ℕ => exists_isIncomingNeck_isSplicedEnd (X := X) hρ
    (d := (n : ℝ) + 1) (by simp) (2 * ((n : ℝ) + 1))
  choose α f g hk hz _ hs using hspl
  have hl : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, (g n).toFun t = 0 := fun n t ht => hz n t ⟨le_trans
    ((tanh_pi_mul_le (show -((n : ℝ) + 1 - 1) ≤ 0 by simp)).trans_eq (by simp)) ht.1, ht.2⟩
  have hfit := fun n => (hk n).fits_rectangle_first (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td)
    (x := x) (x' := x') (y := y) (z := z) (v := v) (tanh_heights one_pos).2.1.le (hl n)
  have hn := fun n => (hfit n).eq_node (boundaryIn_discBoundary.2 hD) hU
  have hMb := fun n => Pinch.boundaryIn_splice (h := hn n) (boundaryIn_discBoundary.2 hD) hU
    (hfit n).lower (hfit n).upper
  have hnode : D (endVertex 1 1 (Or.inl rfl)) = U (endVertex 1 (-1) (Or.inr rfl)) :=
    (hD.2.1 _ (by simp [endVertex])).trans (apply_rectangleVertex hU 0).symm
  obtain ⟨η, c, T₀, hη, hπ⟩ := exists_rectangleReading_bottom
    (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)) one_pos
  obtain ⟨η₀, hη₀, hπ₀⟩ := exists_coordinates_of_seq hη hπ
  have hav := exists_nhds_apply_stripPointIn_notMem (injective_vertexTurn 0 1)
    (vertexTurn_I 0 one_pos (ζ := vertexPoint 0) (by simp [vertexPoint]))
  obtain ⟨ε, hε, hclass⟩ := exists_forall_rectangleClassAt_eq_spliceRectangleLast
    (joinsCloseMaps_turn hN) hopen hdiag (dualHeight_pos one_pos) (boundaryIn_turn one_pos hU)
    (Duality.isWhitneyDisk_halfTurn hD)
  obtain ⟨n, hn'⟩ := (eventually_isNearVertex_splicedEnd hρ hnode (fun n => hs n D U (hn n))
    hη₀ hπ₀ hav hε).exists
  have key := hclass _ (boundaryIn_turn one_pos (hMb n)) (by
    simp only [halfTurn_stripPointIn]
    exact hn')
  rw [spliceRectangleFirst_eq (hk n) (tanh_heights one_pos) (hl n) hD hU,
    turnClass_rectangleClassAt one_pos hU]
  exact (turnClass_rectangleClassAt one_pos (hMb n)).trans key

/-- Two turns carry a splice at the second vertex to one at the last. -/
theorem turnClass_turnClass_spliceRectangleSecond (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (φ : WhitneyClass Tb Tc y y')
    (R : RectangleClass Ta Tb Tc Td x y' z v) :
    turnClass (turnClass (spliceRectangleSecond φ R)) =
      spliceRectangleLast (turnClass (turnClass R)) (Duality.classMap φ) := by
  obtain ⟨U, hU, rfl⟩ := exists_rectangleClassAt_one R
  induction φ using Quot.ind with | mk D => ?_
  obtain ⟨D, hD⟩ := D
  have h1 := dualHeight_pos one_pos
  set m₀ := Real.tanh (π * 1)
  obtain ⟨-, hm₀0, hm₀1⟩ := tanh_heights one_pos
  obtain ⟨k₀, hk₀, hk₀m, -⟩ := exists_mem_Ioo_sq ⟨hm₀0, hm₀1⟩
  have hρ : (circleI : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
  have hspl := fun n : ℕ => exists_isIncomingNeck_isSplicedEnd (X := X) hρ
    (d := (n : ℝ) + 1) (by simp) (2 * ((n : ℝ) + 1))
  choose α f g hk hz _ hs using hspl
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (Real.artanh k₀ / π)
  have hl : ∀ n, n₀ ≤ n → ∀ t ∈ Icc (-k₀) 1, (g n).toFun t = 0 := fun n hn t ht => by
    refine hz n t ⟨le_trans ?_ ht.1, ht.2⟩
    have h := tanh_pi_mul_le (hn₀.trans (Nat.cast_le.2 hn))
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh ⟨by linarith [hk₀.1], hk₀.2⟩] at h
    rw [add_sub_cancel_right, mul_neg, Real.tanh_neg]
    linarith
  have hn : ∀ n, D ((hk n).pinch circleI circleNegI).node₁ =
      U ((hk n).pinch circleI circleNegI).node₂ := fun n =>
    (hD.2.1 _ (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI])).trans
      ((hU _ (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])).2.1
        (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])
        (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])).symm
  have hV : endVertex circleNegI (-1) (Or.inr rfl) = rectangleVertex 1 1 := heightPoint_zero.symm
  have hnode : D (endVertex 1 1 (Or.inl rfl)) = U (endVertex circleNegI (-1) (Or.inr rfl)) :=
    (hD.2.1 _ (by simp [endVertex])).trans (hV ▸ (apply_rectangleVertex hU 1).symm)
  obtain ⟨η, c, T₀, hη, hπ⟩ := exists_rectangleReading_side
    (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)) one_pos
  obtain ⟨η₀, hη₀, hπ₀⟩ := exists_coordinates_of_seq hη hπ
  have hav := exists_nhds_apply_stripPointIn_notMem (injective_vertexTurn 1 1)
    ((vertexTurn_I 1 one_pos (ζ := vertexPoint 0) (by simp [vertexPoint])).trans hV.symm)
  obtain ⟨ε, hε, hclass⟩ := exists_forall_rectangleClassAt_eq_spliceRectangleLast
    (joinsCloseMaps_turn (joinsCloseMaps_turn hN)) hopen hdiag (dualHeight_pos h1)
    (boundaryIn_turn h1 (boundaryIn_turn one_pos hU)) (Duality.isWhitneyDisk_halfTurn hD)
  obtain ⟨n, hn', hge⟩ := ((eventually_isNearVertex_splicedEnd hρ hnode
    (fun n => hs n D U (hn n)) hη₀ hπ₀ hav hε).and (eventually_ge_atTop n₀)).exists
  have hfit := (hk n).fits_rectangle_second (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
    (y := y) (y' := y') (z := z) (v := v) hk₀ ⟨hm₀0, hm₀1⟩ hk₀m (hl n hge)
  have hMb := Pinch.boundaryIn_splice (h := hn n) (boundaryIn_discBoundary.2 hD) hU hfit.lower
    hfit.upper
  have key := hclass _ (boundaryIn_turn h1 (boundaryIn_turn one_pos hMb)) (by
    simp only [halfTurn_stripPointIn]
    simpa [rectangleReading, vertexTurn, dualHeight_dualHeight one_pos] using hn')
  rw [spliceRectangleSecond_eq (hk n) hk₀ ⟨hm₀0, hm₀1⟩ hk₀m (hl n hge) hD hU,
    turnClass_rectangleClassAt one_pos hU, turnClass_rectangleClassAt h1]
  refine Eq.trans ?_ key
  exact (congrArg turnClass (turnClass_rectangleClassAt one_pos hMb)).trans
    (turnClass_rectangleClassAt h1 _)

/-- **A splice at the second vertex, turned**, is one at the first. -/
theorem turnClass_spliceRectangleSecond (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (φ : WhitneyClass Tb Tc y y')
    (R : RectangleClass Ta Tb Tc Td x y' z v) :
    turnClass (spliceRectangleSecond φ R) = spliceRectangleFirst φ (turnClass R) :=
  turnClass_bijective.1
    ((turnClass_turnClass_spliceRectangleSecond hN hopen hdiag φ R).trans
      (turnClass_spliceRectangleFirst (joinsCloseMaps_turn hN) hopen hdiag φ (turnClass R)).symm)

/-- Three turns carry a splice at the third vertex to one at the last. -/
theorem turnClass_turnClass_turnClass_spliceRectangleThird
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    (φ : WhitneyClass Tc Td z z') (R : RectangleClass Ta Tb Tc Td x y z' v) :
    turnClass (turnClass (turnClass (spliceRectangleThird φ R))) =
      spliceRectangleLast (turnClass (turnClass (turnClass R))) (Duality.classMap φ) := by
  obtain ⟨U, hU, rfl⟩ := exists_rectangleClassAt_one R
  induction φ using Quot.ind with | mk D => ?_
  obtain ⟨D, hD⟩ := D
  have h1 := dualHeight_pos one_pos
  have h2 := dualHeight_pos h1
  set m₀ := Real.tanh (π * 1) with hm₀
  obtain ⟨-, hm₀0, hm₀1⟩ := tanh_heights one_pos
  obtain ⟨k₀, hk₀, hk₀m, -⟩ := exists_mem_Ioo_sq ⟨hm₀0, hm₀1⟩
  -- the coordinates in which the moving vertex is `-1`
  have hT : IsRectangleMap (-m₀) 0 0 m₀ (diskShift 1) := by
    have h' := isRectangleMap_diskShift (u := -1) (v := 0) (by norm_num) 1
    simpa [hm₀, Real.tanh_neg] using h'
  have hT' : IsRectangleMap 0 m₀ (-m₀) 0 (diskShift (-1)) := by
    have h' := isRectangleMap_diskShift (u := 0) (v := 1) zero_le_one (-1)
    simpa [hm₀, Real.tanh_neg] using h'
  have hTT : ∀ ζ, diskShift 1 (diskShift (-1) ζ) = ζ := fun ζ => by
    rw [← ContinuousMap.comp_apply, ← diskShift_add, add_neg_cancel, diskShift_zero]
    rfl
  have hTT' : ∀ ζ, diskShift (-1) (diskShift 1 ζ) = ζ := fun ζ => by
    rw [← ContinuousMap.comp_apply, ← diskShift_add, neg_add_cancel, diskShift_zero]
    rfl
  have hlm' : -1 < -m₀ ∧ -m₀ < 0 ∧ (0 : ℝ) < 1 :=
    ⟨neg_lt_neg hm₀1, neg_lt_zero.2 hm₀0, zero_lt_one⟩
  have hU' := hT.boundaryIn_comp hU
  have hρ : (circleI : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
  have hspl := fun n : ℕ => exists_isIncomingNeck_isSplicedEnd (X := X) hρ
    (d := (n : ℝ) + 1) (by simp) (2 * ((n : ℝ) + 1))
  choose α f g hk hz _ hs using hspl
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (Real.artanh k₀ / π)
  have hl : ∀ n, n₀ ≤ n → ∀ t ∈ Icc (-k₀) 1, (g n).toFun t = 0 := fun n hn t ht => by
    refine hz n t ⟨le_trans ?_ ht.1, ht.2⟩
    have h := tanh_pi_mul_le (hn₀.trans (Nat.cast_le.2 hn))
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh ⟨by linarith [hk₀.1], hk₀.2⟩] at h
    rw [add_sub_cancel_right, mul_neg, Real.tanh_neg]
    linarith
  have hn : ∀ n, D ((hk n).pinch circleI circleNegI).node₁ =
      (U.comp (diskShift 1)) ((hk n).pinch circleI circleNegI).node₂ := fun n =>
    (hD.2.1 _ (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI])).trans
      ((hU' _ (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])).2.2.1
        (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])
        (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])).symm
  have hV : endVertex circleNegI (-1) (Or.inr rfl) = heightPoint 0 := heightPoint_zero.symm
  have hV₂ : diskShift (-1) (rectangleVertex 1 2) = endVertex circleNegI (-1) (Or.inr rfl) := by
    rw [hV, show rectangleVertex 1 2 = heightPoint 1 from rfl, diskShift_heightPoint,
      add_neg_cancel]
  have hnode : D (endVertex 1 1 (Or.inl rfl)) =
      (U.comp (diskShift 1)) (endVertex circleNegI (-1) (Or.inr rfl)) := by
    refine (hD.2.1 _ (by simp [endVertex])).trans ((apply_rectangleVertex hU 2).symm.trans ?_)
    rw [ContinuousMap.comp_apply, ← hV₂, hTT]
  obtain ⟨η, c, T₀, hη, hπ⟩ := exists_rectangleReading_moving
    (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)) one_pos
  set p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := (diskShift (-1)).comp (vertexTurn 2 1)
  obtain ⟨η₀, hη₀, hπ₀⟩ := exists_coordinates_of_seq (r := circleNegI) (T₀ := T₀)
    (π₀ := fun s t => p (stripPointIn s t)) hη (hπ.mono fun n hn s t ht =>
      (congrArg (diskShift (-1)) (hn s t ht)).trans (hTT' _))
  have hinj : Function.Injective p := fun a b e => injective_vertexTurn 2 1
    (Function.LeftInverse.injective hTT e)
  have hav := exists_nhds_apply_stripPointIn_notMem hinj
    ((congrArg (diskShift (-1))
      (vertexTurn_I 2 one_pos (ζ := vertexPoint 0) (by simp [vertexPoint]))).trans hV₂)
  obtain ⟨ε, hε, hclass⟩ := exists_forall_rectangleClassAt_eq_spliceRectangleLast
    (joinsCloseMaps_turn (joinsCloseMaps_turn (joinsCloseMaps_turn hN))) hopen hdiag
    (dualHeight_pos h2) (boundaryIn_turn h2 (boundaryIn_turn h1 (boundaryIn_turn one_pos hU)))
    (Duality.isWhitneyDisk_halfTurn hD)
  obtain ⟨n, hn', hge⟩ := ((eventually_isNearVertex_splicedEnd hρ hnode
    (fun n => hs n D _ (hn n)) hη₀ hπ₀ hav hε).and (eventually_ge_atTop n₀)).exists
  have hfit := (hk n).fits_rectangle_third (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
    (y := y) (z := z) (z' := z') (v := v) hk₀ ⟨hm₀0, hm₀1⟩ hk₀m (hl n hge)
  have hMb := Pinch.boundaryIn_splice (h := hn n) (boundaryIn_discBoundary.2 hD) hU' hfit.lower
    hfit.upper
  have hMb' := hT'.boundaryIn_comp hMb
  have key := hclass _ (boundaryIn_turn h2 (boundaryIn_turn h1 (boundaryIn_turn one_pos hMb')))
    (by
      simp only [halfTurn_stripPointIn]
      simpa [p, hTT, rectangleReading, vertexTurn, dualHeight_dualHeight one_pos] using hn')
  rw [← rectangleClassAt_comp hlm' (tanh_heights one_pos) hT hU,
    spliceRectangleThird_eq (hk n) hk₀ ⟨hm₀0, hm₀1⟩ hk₀m (hl n hge) hD hU',
    rectangleClassAt_comp hlm' (tanh_heights one_pos) hT hU,
    turnClass_rectangleClassAt one_pos hU, turnClass_rectangleClassAt h1,
    turnClass_rectangleClassAt h2]
  refine Eq.trans ?_ key
  rw [show (hfit.classOf hlm' (boundaryIn_discBoundary.2 hD) hU') =
      rectangleClassAt (tanh_heights one_pos) _ hMb' from
    (rectangleClassAt_comp (tanh_heights one_pos) hlm' hT' hMb).symm,
    turnClass_rectangleClassAt one_pos hMb', turnClass_rectangleClassAt h1,
    turnClass_rectangleClassAt h2]

/-- **A splice at the third vertex, turned**, is one at the second. -/
theorem turnClass_spliceRectangleThird (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (φ : WhitneyClass Tc Td z z')
    (R : RectangleClass Ta Tb Tc Td x y z' v) :
    turnClass (spliceRectangleThird φ R) = spliceRectangleSecond φ (turnClass R) :=
  turnClass_bijective.1 (turnClass_bijective.1
    ((turnClass_turnClass_turnClass_spliceRectangleThird hN hopen hdiag φ R).trans
      (turnClass_turnClass_spliceRectangleSecond (joinsCloseMaps_turn hN) hopen hdiag φ
        (turnClass R)).symm))

/-- **A splice at the last vertex, turned**, is one at the third. -/
theorem turnClass_spliceRectangleLast (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N)
    (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N) (R : RectangleClass Ta Tb Tc Td x y z v')
    (φ : WhitneyClass Ta Td v' v) :
    turnClass (spliceRectangleLast R φ) =
      spliceRectangleThird (Duality.classMap φ) (turnClass R) := by
  have h := turnClass_turnClass_turnClass_spliceRectangleThird (joinsCloseMaps_turn hN) hopen
    hdiag (Duality.classMap φ) (turnClass R)
  rw [turnClass_four, Duality.classMap_classMap] at h
  rw [← h, turnClass_four]

end FloerAnalysis
