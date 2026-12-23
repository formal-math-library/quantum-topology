/-
Models of rectangles of one height that break at the four vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.BrokenEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBand
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDiscs
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSubsequence
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChainClass

/-!
# Models of a broken rectangle

Maps of the disc that converge away from the four vertices of the rectangle of a height to a
rectangle, and break at each vertex into a chain of discs, are uniformly close to rectangles of
one class, obtained from that of the limit by splicing in the classes of the discs; the maps
themselves need not be rectangles.  The upper middle vertex is treated last, in the coordinates
in which it is `-1`.  If there is no disc the convergence is uniform, and if there is one the maps
break once, at one vertex (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.exists_rectangle_models_of_chains`: the models, with the count of discs.
-/

open Complex Filter Set Topology HeegaardFloer FloerAnalysis.CloseMaps
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X] {g : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {U : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- The left heights of the rectangle of height `h`. -/
theorem tanh_heights {h : ℝ} (hh : 0 < h) :
    -1 < (0 : ℝ) ∧ 0 < Real.tanh (π * h) ∧ Real.tanh (π * h) < 1 :=
  ⟨by norm_num, by simpa using strictMono_tanh (mul_pos Real.pi_pos hh), Real.tanh_lt_one _⟩

/-- The middle vertex `-1` is the puncture `0`. -/
theorem heightPoint_zero {hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1} :
    heightPoint 0 = endVertex circleNegI (-1) hσ := by
  refine Subtype.ext ?_
  simp only [heightPoint, endVertex, circleNegI, stripMap, ofReal_zero, zero_mul, mul_zero,
    Complex.exp_zero, ofReal_neg, ofReal_one]
  rw [div_eq_iff (by intro h; simpa using congrArg Complex.im h)]
  linear_combination (-I) * I_mul_I

variable {Ta Tb Tc Td : Set X} {x y z v x' y' z' v' : X}

/-- **Models of a broken rectangle.**  The chains at the vertices are read in the strip downwards
at `-i` and at `-1`, upwards at `i`, and at the upper middle vertex after the translation that
carries it to `-1`. -/
theorem exists_rectangle_models_of_chains {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x' y' z' v') U)
    (hconv : ConvergesOff g (fun _ => U) (range (rectangleVertex h₀)))
    {Line : Fin 4 → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {a : ℝ} (ha : 0 < a)
    (hc₀ : Chain (Line 0) (fun n => endSlice 1 (-1) (g n)) (fun _ => a)
      (ContinuousMap.const _ x') (ContinuousMap.const _ x))
    (hc₁ : Chain (Line 1) (fun n => endSlice circleNegI (-1) (g n)) (fun _ => a)
      (ContinuousMap.const _ y') (ContinuousMap.const _ y))
    (hc₂ : Chain (Line 2) (fun n => endSlice circleNegI (-1) ((g n).comp (diskShift h₀)))
      (fun _ => a) (ContinuousMap.const _ z') (ContinuousMap.const _ z))
    (hc₃ : Chain (Line 3) (fun n => endSlice 1 1 (g n)) (fun _ => a)
      (ContinuousMap.const _ v') (ContinuousMap.const _ v))
    (hL₁ : ∀ w, Line 0 w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line 1 w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line 2 w → ∃ D p p', IsWhitneyDisk Tc Td p p' D ∧ endSlice 1 (-1) D = w)
    (hL₄ : ∀ w, Line 3 w → ∃ D p p', IsWhitneyDisk Ta Td p p' D ∧ endSlice 1 1 D = w)
    (R : ℕ → ∀ p q o m : X, RectangleClass Ta Tb Tc Td p q o m → Prop)
    (hR : R 0 x' y' z' v' (rectangleClassAt (tanh_heights hh₀) U hU))
    (h₁ : ∀ b p p' q o m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line 0 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ p') →
        R b p' q o m c → R (b + 1) p q o m (spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' o m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line 1 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ q') →
        R b p q' o m c → R (b + 1) p q o m (spliceRectangleSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q o o' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tc Td o o' D) c, Line 2 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ o') →
        R b p q o' m c → R (b + 1) p q o m (spliceRectangleThird (Quot.mk _ ⟨D, hD⟩) c))
    (h₄ : ∀ b p q o m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Td m' m D) c, Line 3 (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        R b p q o m' c → R (b + 1) p q o m (spliceRectangleLast c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b : ℕ) (c : RectangleClass Ta Tb Tc Td x y z v), R b x y z v c ∧
      (∃ M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X),
        (∀ n, ∃ hb : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x y z v)
          (M n), rectangleClassAt (tanh_heights hh₀) (M n) hb = c) ∧
        ∀ δ > 0, ∀ᶠ n in atTop, ∀ ζ, dist (g n ζ) (M n ζ) ≤ δ) ∧
      (b = 0 → ∀ δ > 0, ∀ᶠ n in atTop, ∀ ζ, dist (g n ζ) (U ζ) ≤ δ) ∧
      (b = 1 →
        (BreaksOnceAt 1 (σ := -1) (Or.inr rfl) (Line 0) g U a (ContinuousMap.const _ x) ∧
          y = y' ∧ z = z' ∧ v = v') ∨
        (BreaksOnceAt circleNegI (σ := -1) (Or.inr rfl) (Line 1) g U a
            (ContinuousMap.const _ y) ∧ x = x' ∧ z = z' ∧ v = v') ∨
        (BreaksOnceAt circleNegI (σ := -1) (Or.inr rfl) (Line 2)
            (fun n => (g n).comp (diskShift h₀)) (U.comp (diskShift h₀)) a
            (ContinuousMap.const _ z) ∧ x = x' ∧ y = y' ∧ v = v') ∨
        (BreaksOnceAt 1 (σ := 1) (Or.inl rfl) (Line 3) g U a (ContinuousMap.const _ v) ∧
          x = x' ∧ y = y' ∧ z = z')) := by
  classical
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm' : -(-1 : ℝ) = 1 ∨ -(-1 : ℝ) = -1 := Or.inl (neg_neg 1)
  have hp' : -(1 : ℝ) = 1 ∨ -(1 : ℝ) = -1 := Or.inr rfl
  have hρ₁ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  have hρ₂ : (circleI : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
  set m₀ := Real.tanh (π * h₀) with hm₀
  obtain ⟨-, hm₀0, hm₀1⟩ := tanh_heights hh₀
  have hlm : -1 < (0 : ℝ) ∧ 0 < m₀ ∧ m₀ < 1 := tanh_heights hh₀
  have hlm' : -1 < -m₀ ∧ -m₀ < 0 ∧ (0 : ℝ) < 1 :=
    ⟨neg_lt_neg hm₀1, neg_lt_zero.2 hm₀0, zero_lt_one⟩
  obtain ⟨k₀, hk₀, hk₀m, -⟩ := exists_mem_Ioo_sq ⟨hm₀0, hm₀1⟩
  have hside : ∀ d, 1 + Real.artanh k₀ / π ≤ d → Real.tanh (π * -(d - 1)) ≤ -k₀ := fun d hd => by
    have h := tanh_pi_mul_le (show Real.artanh k₀ / π ≤ d - 1 by linarith)
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh ⟨by linarith [hk₀.1], hk₀.2⟩] at h
    rw [mul_neg, Real.tanh_neg]
    linarith
  -- the four vertices
  set V₀ := endVertex 1 (-1) hm with hV₀
  set V₁ := endVertex circleNegI (-1) hm with hV₁
  set V₂ := heightPoint h₀ with hV₂
  set V₃ := endVertex 1 1 hp with hV₃
  have t₀ : discHeight (V₀ : ℂ) = -1 := by simp [hV₀, endVertex, discHeight_neg_I]
  have t₁ : discHeight (V₁ : ℂ) = 0 := by simp [hV₁, endVertex, circleNegI, discHeight]
  have t₂ : discHeight (V₂ : ℂ) = m₀ := by
    simp only [hV₂, heightPoint]
    rw [discHeight_stripMap (by simp)]
    simp [hm₀]
  have t₃ : discHeight (V₃ : ℂ) = 1 := by simp [hV₃, endVertex, discHeight_I]
  have sep : ∀ {P Q : Metric.closedBall (0 : ℂ) 1},
      discHeight (P : ℂ) ≠ discHeight (Q : ℂ) → P ≠ Q := fun hne e => hne (by rw [e])
  have hrange : range (rectangleVertex h₀) = {V₀, V₃, V₁, V₂} := by
    ext ζ
    simp only [mem_range, Fin.exists_fin_succ, mem_insert_iff,
      mem_singleton_iff, rectangleVertex]
    constructor
    · rintro (rfl | rfl | rfl | rfl | ⟨i, -⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl heightPoint_zero))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inl rfl)
      · exact i.elim0
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inl heightPoint_zero)
      · exact Or.inr (Or.inr (Or.inl rfl))
  have hnear₀ : ConvergesOff g (fun _ => U) (insert V₀ (insert V₃ {V₁, V₂})) := by
    rwa [hrange] at hconv
  have hW₀ : ∀ q, ∃ W ∈ 𝓝 q, ∀ᶠ _n : ℕ in atTop, ∀ ζ ∈ W, U ζ = U ζ := fun q =>
    ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => rfl⟩
  have eV₀ : U V₀ = x' := (hU V₀ (by simp [hV₀, endVertex])).1 (by simp [hV₀, endVertex])
  have eV₁ : U V₁ = y' := (hU V₁ (by simp [hV₁, endVertex, circleNegI])).2.1
    (by simp [hV₁, endVertex, circleNegI]) (by simp [hV₁, endVertex, circleNegI])
  have eV₂ : U V₂ = z' := by
    have hn : ‖(V₂ : ℂ)‖ = 1 := norm_stripMap_of_re_eq_zero (by simp)
    exact (hU V₂ hn).2.2.1 (re_stripMap_neg_of_re_eq_zero (by simp)).le
      (by rw [← discHeight_of_norm_eq_one hn, t₂])
  have eV₃ : U V₃ = v' := (hU V₃ (by simp [hV₃, endVertex])).2.2.2.1 (by simp [hV₃, endVertex])
  set T := diskShift h₀ with hT_def
  have hTV : T V₁ = V₂ := by
    rw [hV₁, ← heightPoint_zero, hT_def, diskShift_heightPoint, zero_add]
  have hT : IsRectangleMap (-m₀) 0 0 m₀ T := by
    have h' := isRectangleMap_diskShift (u := -h₀) (v := 0) (by linarith) h₀
    simpa [hm₀, Real.tanh_neg] using h'
  -- the first vertex
  obtain ⟨⟨p₀, b₀, c₀, hc₀R⟩, M₀, hM₀, hnear₁, hkeep₀, -, hnil₀, hone₀⟩ :=
    exists_brokenModel hm (d₀ := 1) (len := fun k => k.2.1)
    (K := Σ' (q : X) (b : ℕ), {c : RectangleClass Ta Tb Tc Td q y' z' v' // R b q y' z' v' c})
    (C := fun G k M => G = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U) ∧
      ∃ hb : BoundaryIn (rectangleBoundary 0 m₀ Ta Tb Tc Td k.1 y' z' v') M,
        rectangleClassAt hlm M hb = k.2.2.1)
    (fun G G₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, q₁, q₂, hD, rfl⟩ := hL₁ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hm hm' D hbot htop
      obtain ⟨q, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.2.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨q₁, b + 1, _, h₁ b q₁ q y' z' v' D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d s hd _ => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, hk, hz, -, hs⟩ := exists_isIncomingNeck_isSplicedEnd (X := X) hρ₁ hd s
      have hl : ∀ t ∈ Icc (0 : ℝ) 1, ψ.toFun t = 0 := fun t ht => hz t ⟨le_trans
        ((tanh_pi_mul_le (show -(d - 1) ≤ 0 by linarith)).trans_eq (by simp)) ht.1, ht.2⟩
      have hfit := hk.fits_rectangle_first (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td)
        (x := q₁) (x' := q) (y := y') (z := z') (v := v') hlm.2.1.le hl
      have hn := hfit.eq_node (boundaryIn_discBoundary.2 hD) hMt
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        Pinch.boundaryIn_splice (boundaryIn_discBoundary.2 hD) hMt hfit.lower
          hfit.upper, ?_⟩, hs D M hn⟩
      exact (spliceRectangleFirst_eq hk hlm hl hD hMt).symm.trans
        (congrArg (spliceRectangleFirst _) hMc))
    ha.le (U := U) (by rw [← hV₀, eV₀]; exact hc₀) ⟨x', 0, _, hR⟩
    (fun _ => ⟨congrArg _ eV₀, fun _ => rfl, hU, rfl⟩) hnear₀ (hW₀ V₀)
  obtain rfl : x = p₀ := eq_of_const_eq (hM₀ 0).1
  -- the last vertex
  obtain ⟨⟨p₃, b₃, c₃, hc₃R⟩, M₃, hM₃, hnear₂, hkeep₃, hle₃, hnil₃, hone₃⟩ :=
    exists_brokenModel hp (d₀ := h₀ + 1) (len := fun k => k.2.1)
    (K := Σ' (q : X) (b : ℕ), {c : RectangleClass Ta Tb Tc Td x y' z' q // R b x y' z' q c})
    (C := fun G k M => G = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U) ∧
      ∃ hb : BoundaryIn (rectangleBoundary 0 m₀ Ta Tb Tc Td x y' z' k.1) M,
        rectangleClassAt hlm M hb = k.2.2.1)
    (fun G G₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, q₁, q₂, hD, rfl⟩ := hL₄ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hp hp' D hbot htop
      obtain ⟨q, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.2.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨q₂, b + 1, _, h₄ b x y' z' q₂ q D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d s hd hd' => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, hk, hz, -, hs⟩ := exists_isOutgoingNeck_isSplicedEnd (X := X) hd s
      have hl : ∀ t ∈ Icc (-1 : ℝ) m₀, φ.toFun t = 0 := fun t ht => hz t ⟨ht.1, ht.2.trans
        (tanh_pi_mul_le (show h₀ ≤ d - 1 by linarith))⟩
      have hfit := hk.fits_rectangle_last (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td)
        (x := x) (y := y') (z := z') (v' := q) (v := q₂) hlm.2.1.le hl
      have hn := hfit.eq_node hMt (boundaryIn_discBoundary.2 hD)
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        Pinch.boundaryIn_splice hMt (boundaryIn_discBoundary.2 hD) hfit.lower
          hfit.upper, ?_⟩, hs D M hn⟩
      exact (spliceRectangleLast_eq hk hlm hl hMt hD).symm.trans
        (congrArg (fun e => spliceRectangleLast e _) hMc))
    ha.le (U := U) (by rw [← hV₃, eV₃]; exact hc₃) ⟨v', b₀, c₀, hc₀R⟩
    (fun n => ⟨congrArg _ eV₃, (hM₀ n).2⟩) hnear₁
    (exists_nhds_eq_of_keep (sep (by rw [t₀, t₃]; norm_num)) hkeep₀ (hW₀ V₃))
  obtain rfl : v = p₃ := eq_of_const_eq (hM₃ 0).1
  -- the second vertex
  obtain ⟨⟨p₁, b₁, c₁, hc₁R⟩, M₁, hM₁, hnear₃, hkeep₁, hle₁, hnil₁, hone₁⟩ := exists_brokenModel hm
    (len := fun k => k.2.1)
    (d₀ := 1 + Real.artanh k₀ / π)
    (K := Σ' (q : X) (b : ℕ), {c : RectangleClass Ta Tb Tc Td x q z' v // R b x q z' v c})
    (C := fun G k M => G = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U) ∧
      ∃ hb : BoundaryIn (rectangleBoundary 0 m₀ Ta Tb Tc Td x k.1 z' v) M,
        rectangleClassAt hlm M hb = k.2.2.1)
    (fun G G₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, q₁, q₂, hD, rfl⟩ := hL₂ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hm hm' D hbot htop
      obtain ⟨q, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.2.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨q₁, b + 1, _, h₂ b x q₁ q z' v D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d s hd hd' => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, hk, hz, -, hs⟩ := exists_isIncomingNeck_isSplicedEnd (X := X) hρ₂ hd s
      have hl : ∀ t ∈ Icc (-k₀) 1, ψ.toFun t = 0 := fun t ht =>
        hz t ⟨(hside d hd').trans ht.1, ht.2⟩
      have hfit := hk.fits_rectangle_second (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
        (y := q₁) (y' := q) (z := z') (v := v) hk₀ ⟨hm₀0, hm₀1⟩ hk₀m hl
      have hn := hfit.eq_node (boundaryIn_discBoundary.2 hD) hMt
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        Pinch.boundaryIn_splice (boundaryIn_discBoundary.2 hD) hMt hfit.lower
          hfit.upper, ?_⟩, hs D M hn⟩
      exact (spliceRectangleSecond_eq hk hk₀ ⟨hm₀0, hm₀1⟩ hk₀m hl hD hMt).symm.trans
        (congrArg (spliceRectangleSecond _) hMc))
    ha.le (U := U) (by rw [← hV₁, eV₁]; exact hc₁) ⟨y', b₃, c₃, hc₃R⟩
    (fun n => ⟨congrArg _ eV₁, (hM₃ n).2⟩) hnear₂
    (exists_nhds_eq_of_keep (sep (by rw [t₁, t₃]; norm_num)) hkeep₃
      (exists_nhds_eq_of_keep (sep (by rw [t₀, t₁]; norm_num)) hkeep₀ (hW₀ V₁)))
  obtain rfl : y = p₁ := eq_of_const_eq (hM₁ 0).1
  -- the third vertex, in its own coordinates
  have hTinv : ∀ ζ, diskShift (-h₀) (T ζ) = ζ := fun ζ => by
    rw [hT_def, ← ContinuousMap.comp_apply, ← diskShift_add, neg_add_cancel, diskShift_zero]
    rfl
  have hnearT : ConvergesOff (fun n => (g n).comp T) (fun n => (M₁ n).comp T)
      (insert V₁ (∅ : Set (Metric.closedBall (0 : ℂ) 1))) :=
    hnear₃.comp hTinv fun ζ hζ => by
      rw [mem_singleton_iff] at hζ
      rw [hζ, ← hTV, hTinv]
      exact mem_insert _ _
  obtain ⟨W, hW, hWU⟩ := exists_nhds_eq_of_keep (p := V₂)
    (sep (by rw [t₁, t₂]; exact hm₀0.ne')) hkeep₁
    (exists_nhds_eq_of_keep (sep (by rw [t₂, t₃]; exact hm₀1.ne)) hkeep₃
      (exists_nhds_eq_of_keep (sep (by rw [t₀, t₂]; linarith)) hkeep₀ (hW₀ V₂)))
  have eVT : (U.comp T) V₁ = z' := by rw [ContinuousMap.comp_apply, hTV, eV₂]
  obtain ⟨⟨p₂, b₂, c₂, hc₂R⟩, M₂, hM₂, hnear₄, -, hle₂, hnil₂, hone₂⟩ := exists_brokenModel hm
    (len := fun k => k.2.1)
    (P := (∅ : Set (Metric.closedBall (0 : ℂ) 1))) (d₀ := 1 + Real.artanh k₀ / π)
    (K := Σ' (q : X) (b : ℕ), {c : RectangleClass Ta Tb Tc Td x y q v // R b x y q v c})
    (C := fun G k M => G = ContinuousMap.const _ k.1 ∧ (k.2.1 = 0 → M = U.comp T) ∧
      ∃ hb : BoundaryIn (rectangleBoundary (-m₀) 0 Ta Tb Tc Td x y k.1 v) M,
        rectangleClassAt hlm' M hb = k.2.2.1)
    (fun G G₁ w k M₀ hw hne hbot htop hC₀ => by
      obtain ⟨D, q₁, q₂, hD, rfl⟩ := hL₃ w hw
      obtain ⟨hg, hg₁⟩ := ends_of_endSlice hm hm' D hbot htop
      obtain ⟨q, b, c, hc⟩ := k
      obtain ⟨rfl, -⟩ := hC₀
      rw [hD.2.1 _ (by simp [endVertex])] at hg
      obtain rfl := eq_of_const_eq hg
      rw [hD.1 _ (by simp [endVertex])] at hg₁
      refine ⟨⟨q₁, b + 1, _, h₃ b x y q₁ q v D hD c hw (exists_apply_ne hne) hc⟩,
        rfl, fun M hM d s hd hd' => ?_⟩
      obtain ⟨-, -, hMt, hMc⟩ := hM
      obtain ⟨α, φ, ψ, hk, hz, -, hs⟩ := exists_isIncomingNeck_isSplicedEnd (X := X) hρ₂ hd s
      have hl : ∀ t ∈ Icc (-k₀) 1, ψ.toFun t = 0 := fun t ht =>
        hz t ⟨(hside d hd').trans ht.1, ht.2⟩
      have hfit := hk.fits_rectangle_third (Ta := Ta) (Tb := Tb) (Tc := Tc) (Td := Td) (x := x)
        (y := y) (z := q₁) (z' := q) (v := v) hk₀ ⟨hm₀0, hm₀1⟩ hk₀m hl
      have hn := hfit.eq_node (boundaryIn_discBoundary.2 hD) hMt
      refine ⟨_, ⟨hg₁, fun hb => absurd hb (Nat.succ_ne_zero b),
        Pinch.boundaryIn_splice (boundaryIn_discBoundary.2 hD) hMt hfit.lower
          hfit.upper, ?_⟩, hs D M hn⟩
      exact (spliceRectangleThird_eq hk hk₀ ⟨hm₀0, hm₀1⟩ hk₀m hl hD hMt).symm.trans
        (congrArg (spliceRectangleThird _) hMc))
    ha.le (U := U.comp T) (by rw [← hV₁, eVT]; exact hc₂) ⟨z', b₁, c₁, hc₁R⟩
    (M := fun n => (M₁ n).comp T)
    (fun n => ⟨congrArg _ eVT, fun hb => by rw [(hM₁ n).2.1 hb],
      hT.boundaryIn_comp (hM₁ n).2.2.fst,
      (rectangleClassAt_comp hlm' hlm hT (hM₁ n).2.2.fst).trans (hM₁ n).2.2.snd⟩) hnearT
    ⟨T ⁻¹' W, T.continuous.continuousAt.preimage_mem_nhds (by rw [← hV₁, hTV]; exact hW),
      hWU.mono fun n hn ζ hζ => hn (T ζ) hζ⟩
  obtain rfl : z = p₂ := eq_of_const_eq (hM₂ 0).1
  have hT' : IsRectangleMap 0 m₀ (-m₀) 0 (diskShift (-h₀)) := by
    have h' := isRectangleMap_diskShift (u := 0) (v := h₀) hh₀.le (-h₀)
    simpa [hm₀, Real.tanh_neg] using h'
  have hTT : ∀ ζ, T (diskShift (-h₀) ζ) = ζ := fun ζ => by
    rw [hT_def, ← ContinuousMap.comp_apply, ← diskShift_add, add_neg_cancel, diskShift_zero]
    rfl
  refine ⟨b₂, c₂, hc₂R, ⟨fun n => (M₂ n).comp (diskShift (-h₀)),
      fun n => ⟨hT'.boundaryIn_comp (hM₂ n).2.2.fst,
        (rectangleClassAt_comp hlm hlm' hT' (hM₂ n).2.2.fst).trans (hM₂ n).2.2.snd⟩,
      fun δ hδ => (hnear₄.eventually_dist_le hδ).mono fun n hn ζ => ?close⟩,
    fun hb δ hδ => (hnear₄.eventually_dist_le hδ).mono fun n hn ζ => ?unif, fun hb => ?once⟩
  case close =>
    have h := hn (diskShift (-h₀) ζ)
    simpa only [ContinuousMap.comp_apply, hTT] using h
  case unif =>
    have h := hn (diskShift (-h₀) ζ)
    rw [(hM₂ n).2.1 hb] at h
    simpa only [ContinuousMap.comp_apply, hTT] using h
  case once =>
    dsimp only at hnil₀ hone₀ hle₃ hnil₃ hone₃ hle₁ hnil₁ hone₁ hle₂ hnil₂ hone₂
    -- an end without strips adds no vertex
    have hdrop₂ : ∀ {P : Set (Metric.closedBall (0 : ℂ) 1)},
        (∀ δ > 0, ∃ L, ∀ᶠ n in atTop, ∀ t, a + L ≤ t →
          dist (endSlice circleNegI (-1) ((g n).comp T) t)
            (ContinuousMap.const _ ((U.comp T) V₁)) ≤ δ) →
        ConvergesOff g (fun _ => U) (insert V₂ P) → ConvergesOff g (fun _ => U) P := by
      intro P hnil hc
      have h1 : ConvergesOff (fun n => (g n).comp T) (fun _ => U.comp T)
          (insert V₁ (T ⁻¹' P)) :=
        hc.comp hTinv fun ζ hζ => by
          rcases hζ with rfl | hζ
          · rw [← hTV, hTinv]
            exact mem_insert _ _
          · exact Or.inr (by rwa [mem_preimage, hTT])
      have h2 := (h1.of_nil hm hnil).comp (T := diskShift (-h₀)) (T' := T) hTT
        (mapsTo_preimage T P)
      simpa only [ContinuousMap.comp_assoc, hT_def, ← diskShift_add, add_neg_cancel,
        diskShift_zero, ContinuousMap.comp_id] using h2
    rcases Nat.eq_zero_or_pos b₀ with e₀ | e₀
    · obtain ⟨g₀, n₀⟩ := hnil₀ e₀
      have d₀ : ConvergesOff g (fun _ => U) (insert V₃ {V₁, V₂}) := hnear₀.of_nil hm n₀
      rcases Nat.eq_zero_or_pos b₃ with e₃ | e₃
      · obtain ⟨g₃, n₃⟩ := hnil₃ (by omega)
        have d₃ : ConvergesOff g (fun _ => U) {V₁, V₂} := d₀.of_nil hp n₃
        rcases Nat.eq_zero_or_pos b₁ with e₁ | e₁
        · obtain ⟨g₁, n₁⟩ := hnil₁ (by omega)
          refine Or.inr (Or.inr (Or.inl ⟨⟨?_, hone₂ (by omega)⟩,
            (eq_of_const_eq g₀).trans eV₀, (eq_of_const_eq g₁).trans eV₁,
            (eq_of_const_eq g₃).trans eV₃⟩))
          refine (d₃.of_nil hm n₁).comp hTinv fun ζ hζ => ?_
          rw [mem_singleton_iff] at hζ ⊢
          rw [hζ, ← hTV, hTinv]
        · obtain ⟨g₂, n₂⟩ := hnil₂ (by omega)
          refine Or.inr (Or.inl ⟨⟨hdrop₂ n₂ (by rwa [Set.pair_comm] at d₃),
            hone₁ (by omega)⟩, (eq_of_const_eq g₀).trans eV₀,
            (eq_of_const_eq g₂).trans eVT, (eq_of_const_eq g₃).trans eV₃⟩)
      · obtain ⟨g₁, n₁⟩ := hnil₁ (by omega)
        obtain ⟨g₂, n₂⟩ := hnil₂ (by omega)
        refine Or.inr (Or.inr (Or.inr ⟨⟨hdrop₂ n₂ ?_, hone₃ (by omega)⟩,
          (eq_of_const_eq g₀).trans eV₀, (eq_of_const_eq g₁).trans eV₁,
          (eq_of_const_eq g₂).trans eVT⟩))
        rw [Set.insert_comm] at d₀
        have d₁ := d₀.of_nil hm n₁
        rwa [Set.pair_comm] at d₁
    · obtain ⟨g₃, n₃⟩ := hnil₃ (by omega)
      obtain ⟨g₁, n₁⟩ := hnil₁ (by omega)
      obtain ⟨g₂, n₂⟩ := hnil₂ (by omega)
      refine Or.inl ⟨⟨hdrop₂ n₂ ?_, hone₀ (by omega)⟩,
        (eq_of_const_eq g₁).trans eV₁, (eq_of_const_eq g₂).trans eVT,
        (eq_of_const_eq g₃).trans eV₃⟩
      rw [Set.insert_comm] at hnear₀
      have d₃ := hnear₀.of_nil hp n₃
      rw [Set.insert_comm] at d₃
      have d₁ := d₃.of_nil hm n₁
      rwa [Set.pair_comm] at d₁

end FloerAnalysis
