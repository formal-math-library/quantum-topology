/-
The turned class of a pair of the second kind.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairClose
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli

/-!
# A pair of the second kind, turned

A triangle for `Tb, Tc, Td` spliced by a long neck at the middle vertex of one for `Ta, Tb, Td`
gives a rectangle of small height.  Read in the turned coordinates it is uniformly near the first
triangle followed by the second one rotated twice.  So the turned class of a pair of the second
kind is the class of that pair of the first kind (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.turnClass_spliceSecondPair`: the turned class.
-/

open Complex Metric Set Filter Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FloerAnalysis

open GLUB (stripPointIn)

/-- The coheight of the length `tanh a`. -/
theorem translationCoheight_tanh (a : ℝ) :
    translationCoheight (Real.tanh a) = 1 / Real.cosh (2 * a) := by
  have hc := Real.cosh_pos a
  have h1 := Real.cosh_sq_sub_sinh_sq a
  have hcs : Real.cosh a ^ 2 + Real.sinh a ^ 2 ≠ 0 := by positivity
  rw [translationCoheight, Real.tanh_eq_sinh_div_cosh, Real.cosh_two_mul]
  field_simp
  exact h1

/-- The coheight of the modulus of the flipped model is the height of the rectangle. -/
theorem translationCoheight_tanh_dualModulus {h : ℝ} (hh : 0 < h) :
    translationCoheight (Real.tanh (π * dualModulus (h / 2))) = Real.tanh (π * h) := by
  have e := (tanh_two_mul_of_tanh_eq_exp (A := π * (h / 2)) (B := π * dualModulus (h / 2)) (by
    rw [← exp_neg_dualModulus (half_pos hh), mul_assoc 2 π])).1
  rw [translationCoheight_tanh, ← e]
  ring_nf

/-- The modulus of the flipped model at the dual of the height `k` is about `k / 2`. -/
theorem abs_dualModulus_dualHeight_sub_le {k : ℝ} (hk : 0 < k) :
    Real.exp (-(2 * π * dualModulus (dualHeight k / 2))) ≤ Real.exp (-(π * k)) ∧
      k / 2 ≤ dualModulus (dualHeight k / 2) ∧ dualModulus (dualHeight k / 2) ≤ k / 2 + 1 := by
  have ha := exp_neg_pi_mul_lt_one hk
  have ha0 := Real.exp_pos (-(π * k))
  set R := dualModulus (dualHeight k / 2)
  have e : Real.exp (-(2 * π * R)) = Real.exp (-(π * k)) / (2 - Real.exp (-(π * k))) :=
    exp_neg_dualModulus_dualHeight hk
  have h1 : Real.exp (-(2 * π * R)) ≤ Real.exp (-(π * k)) := by
    rw [e]; exact div_le_self ha0.le (le_sub_comm.1 (ha.le.trans (by norm_num)))
  have h2 : Real.exp (-(π * k + 1)) ≤ Real.exp (-(2 * π * R)) := by
    rw [e, neg_add, Real.exp_add, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    rw [Real.exp_neg]
    exact inv_anti₀ (sub_pos.2 (ha.trans_le one_le_two)) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h1' := Real.exp_le_exp.1 h1
  have h2' := Real.exp_le_exp.1 h2
  exact ⟨h1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_gt_three]⟩

variable {X : Type*} [MetricSpace X] {Ta Tb Tc Td : Set X} {x y z v w : X} {N : Set (X × X)}

/-- The slices of a map at an end are near the value at its vertex. -/
theorem exists_forall_dist_endPoint_le (r : Circle) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (f : C(closedBall (0 : ℂ) 1, X)) {η : ℝ} (hη : 0 < η) :
    ∃ A, ∀ t, A ≤ t → dist (endSlice r σ f t) (ContinuousMap.const _ (f (endVertex r σ hσ))) ≤ η ∧
      ∀ s, dist (f (endPoint r σ (s, t))) (f (endVertex r σ hσ)) ≤ η := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (tendsto_endSlice r hσ f) η hη)
  exact ⟨A, fun t ht => ⟨(hA t ht).le, fun s =>
    (ContinuousMap.dist_apply_le_dist (f := endSlice r σ f t)
      (g := ContinuousMap.const _ (f (endVertex r σ hσ))) s).trans (hA t ht).le⟩⟩

/-- Exponentials of depths compare as the depths. -/
theorem le_of_exp_neg_pi_mul_le {a b : ℝ} (h : Real.exp (-(π * a)) ≤ Real.exp (-(π * b))) :
    b ≤ a := by
  nlinarith [Real.exp_le_exp.1 h, Real.pi_pos]

/-- A unit of depth more than halves. -/
theorem two_mul_exp_neg_pi_mul_le (a : ℝ) :
    2 * Real.exp (-(π * (a + 1))) ≤ Real.exp (-(π * a)) := by
  have h : 2 * Real.exp (-π) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  rw [show -(π * (a + 1)) = -π + -(π * a) by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h

/-- A point of the turned rectangle in the coordinates of the neck at the depth `d`: either it is
outside and high, or it is the point of depth `u` in the end, low and, in the neck, high, and the
point of the first triangle there is that below the neck. -/
theorem exists_turned_endPoint {k : ℝ} (hk10 : 10 ≤ k) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    ((turnMap k (stripPointIn s t) : ℂ) ≠ -1) ∧
    ((turnMap k (stripPointIn s t) ∉ endPoint circleNegI (-1) ''
        (univ ×ˢ Ioi (dualModulus (dualHeight k / 2) - 1)) ∧
      dualModulus (dualHeight k / 2) ≤ t) ∨
    ∃ (s' : Icc (0 : ℝ) 1) (u : ℝ), dualModulus (dualHeight k / 2) - 1 < u ∧
      endPoint circleNegI (-1) (s', u) = turnMap k (stripPointIn s t) ∧
      t ≤ 2 * dualModulus (dualHeight k / 2) - u + 2 ∧
      (u < dualModulus (dualHeight k / 2) + 1 → dualModulus (dualHeight k / 2) - 2 ≤ t) ∧
      (endPoint 1 (-1) (s', u - 2 * dualModulus (dualHeight k / 2)) : ℂ) =
        turnedLowerPoint k (stripPointIn s t)) := by
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk10
  obtain ⟨htk, hd1, -⟩ := abs_dualModulus_dualHeight_sub_le hk
  set d := dualModulus (dualHeight k / 2) with hd
  have hd0 : 0 < d := dualModulus_pos (half_pos (dualHeight_pos hk))
  set ζ : ℂ := (s : ℝ) + (t : ℝ) * I with hζ
  have hζre : ζ.re ∈ Icc (0 : ℝ) 1 := by simp [hζ]
  have hcoe : (stripPointIn s t : ℂ) = stripMap ζ := by
    simp [stripPointIn, StripPath.stripPoint, StripPath.stripPair, hζ]
  have hE := exp_pi_I_mul_add_I_ne_zero hζre.1 hζre.2
  have hnI : stripMap ζ ≠ -I := stripMap_ne_neg_I hE
  have hnrm : ‖stripMap ζ‖ ≤ 1 := norm_stripMap_le hζre.1 hζre.2
  have hne : (turnMap k (stripPointIn s t) : ℂ) ≠ -1 := fun e => hnI (by
    rw [coe_turnMap, hcoe] at e
    rw [← stripShift_vertexShiftFun_rectangleTurn k hnrm, e, vertexShiftFun_vertices.2.1,
      stripShift_neg_I])
  have hB0 : ‖halfPlanePoint (stripMap ζ)‖ = Real.exp (-(π * t)) := by
    rw [halfPlanePoint_stripMap hE, Complex.norm_exp]
    congr 1
    simp [hζ]
  set q := I * rectangleTurn k (stripMap ζ) with hqdef
  have hq : ‖q‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact norm_rectangleTurn_le k hnrm
  obtain ⟨-, hPH⟩ := halfPlanePoint_turnedLowerPoint hk hnrm hnI
  rw [← hd] at hPH
  set τ := Real.exp (-(2 * π * d)) with hτ
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτd : τ = Real.exp (-(π * (2 * d))) := by simp only [τ]; ring_nf
  have hmul : ∀ a : ℝ, τ * Real.exp (π * a) = Real.exp (-(π * (2 * d - a))) := fun a => by
    rw [hτd, ← Real.exp_add]; ring_nf
  set H := halfPlanePoint (turnedLowerPoint k (stripMap ζ))
  have hHq : ‖H‖ = τ * ‖halfPlanePoint q‖ := by
    show ‖halfPlanePoint (stripShift (2 * d) q)‖ = _
    rw [halfPlanePoint_stripShift _ hq, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hτd]
  obtain ⟨hB1, hB2⟩ : Real.exp (-(π * t)) ≤ ‖H‖ + τ ∧ ‖H‖ - τ ≤ 2 * Real.exp (-(π * t)) := by
    have hτ1 : τ ≤ 1 := htk.trans (exp_neg_pi_mul_lt_one hk).le
    have eH : H = ((1 + τ : ℝ) : ℂ) * halfPlanePoint (stripMap ζ) - (τ : ℂ) := by
      rw [hPH]; push_cast; ring
    have h1 := norm_sub_le (((1 + τ : ℝ) : ℂ) * halfPlanePoint (stripMap ζ)) (τ : ℂ)
    have h2 := norm_sub_norm_le (((1 + τ : ℝ) : ℂ) * halfPlanePoint (stripMap ζ)) (τ : ℂ)
    rw [← eH, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hτ0.le,
      Real.norm_of_nonneg (add_nonneg zero_le_one hτ0.le), hB0] at h1 h2
    constructor <;> nlinarith [Real.exp_pos (-(π * t))]
  have hqe : ∀ (s' : Icc (0 : ℝ) 1) (u : ℝ),
      endPoint circleNegI (-1) (s', u) = turnMap k (stripPointIn s t) →
      q = stripMap ((s' : ℝ) + ((-1 : ℝ) * u : ℝ) * I) ∧
        ‖H‖ = Real.exp (-(π * (2 * d - u))) := fun s' u hsu => by
    have e : q = stripMap ((s' : ℝ) + ((-1 : ℝ) * u : ℝ) * I) := by
      rw [hqdef, ← hcoe, ← coe_turnMap, ← hsu]
      simp only [endPoint, circleNegI, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    refine ⟨e, ?_⟩
    rw [hHq, ← hmul, e, halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero
      (by simpa using s'.2.1) (by simpa using s'.2.2)), Complex.norm_exp]
    simp
  refine ⟨hne, ?_⟩
  by_cases hin : turnMap k (stripPointIn s t) ∈ endPoint circleNegI (-1) '' (univ ×ˢ Ioi (d - 1))
  · obtain ⟨⟨s', u⟩, ⟨-, hu1⟩, hsu⟩ := hin
    have hu1 : d - 1 < u := hu1
    obtain ⟨e, hH⟩ := hqe s' u hsu
    refine Or.inr ⟨s', u, hu1, hsu, le_of_exp_neg_pi_mul_le ?_,
      fun hu2 => le_of_exp_neg_pi_mul_le (hB1.trans ?_), ?_⟩
    · have h1 := two_mul_exp_neg_pi_mul_le (2 * d - u)
      have h2 := two_mul_exp_neg_pi_mul_le (2 * d - u + 1)
      have h3 : τ ≤ Real.exp (-(π * (2 * d - u + 1))) :=
        hτd.le.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
      rw [show 2 * d - u + 1 + 1 = 2 * d - u + 2 by ring] at h2
      linarith
    · have h1 : ‖H‖ ≤ Real.exp (-(π * (d - 1))) :=
        hH.le.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
      have h2 := two_mul_exp_neg_pi_mul_le (d - 2)
      rw [show d - 2 + 1 = d - 1 by ring] at h2
      have h3 : τ ≤ Real.exp (-(π * (d - 1))) :=
        hτd.le.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
      exact (add_le_add h1 h3).trans ((two_mul _).symm.trans_le h2)
    · rw [hcoe]
      show _ = stripShift (2 * d) q
      have e' := stripShift_trianglePoint (2 * d)
        (show (((s' : ℝ), -u) : ℝ × ℝ) ∈ strip from ⟨s'.2, mem_univ _⟩)
      rw [e]
      simp only [trianglePoint, endPoint, Prod.fst_add, Prod.snd_add, add_zero, Circle.coe_one,
        one_mul] at e' ⊢
      rw [show ((-1 : ℝ) * u : ℝ) = -u by ring, e',
        show (-1 : ℝ) * (u - 2 * d) = -u + 2 * d by ring]
  refine Or.inl ⟨hin, le_of_exp_neg_pi_mul_le (hB1.trans ?_)⟩
  have hqH : ‖halfPlanePoint q‖ ≤ Real.exp (π * (d - 1)) := by
    by_cases h1 : (turnMap k (stripPointIn s t) : ℂ) = 1
    · rw [coe_turnMap, hcoe] at h1
      rw [hqdef, h1, mul_one]
      simpa [halfPlanePoint] using (Real.exp_pos _).le
    obtain ⟨s', u, hsu⟩ := exists_endPoint_eq circleNegI (σ := -1) (Or.inr rfl)
      (z := turnMap k (stripPointIn s t)) (by simpa [circleNegI] using hne) (by simpa [circleNegI] using h1)
    have hu : u ≤ d - 1 := not_lt.1 fun hlt => hin ⟨(s', u), ⟨mem_univ _, hlt⟩, hsu⟩
    rw [(hqe s' u hsu).1, halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero
      (by simpa using s'.2.1) (by simpa using s'.2.2)), Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    simp
    exact mul_le_mul_of_nonneg_left hu Real.pi_pos.le
  have h1 : ‖H‖ ≤ Real.exp (-(π * (d + 1))) := by
    rw [hHq]
    refine (mul_le_mul_of_nonneg_left hqH hτ0.le).trans (le_of_eq ?_)
    rw [hmul]; ring_nf
  have h2 : τ ≤ Real.exp (-(π * (d + 1))) :=
    hτd.le.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  linarith [two_mul_exp_neg_pi_mul_le d]

open CloseMaps in
/-- **The turned class of a pair of the second kind** is the class of the pair of the first kind
of the first triangle and the second rotated twice.

Route: a splice with a long neck, turned, is near the two triangles placed at a large distance. -/
theorem turnClass_spliceSecondPair [CompactSpace X]
    (hN : JoinsCloseMaps ![Tb, Tc, Td, Ta] N) (hopen : IsOpen N) (hdiag : ∀ p, (p, p) ∈ N)
    (ψ : TriangleClass Tb Tc Td y z w) (ψ' : TriangleClass Ta Tb Td x w v) :
    turnClass (spliceSecondPair ψ ψ') = spliceFirstPair ψ (rotateClass (rotateClass ψ')) := by
  induction ψ using Quot.ind with | mk U => ?_
  induction ψ' using Quot.ind with | mk U' => ?_
  obtain ⟨U, hU⟩ := U
  obtain ⟨U', hU'⟩ := U'
  set U₂ := rotateTriangle (rotateTriangle U')
  have hU₂ : IsWhitneyTriangle Tb Td Ta w v x U₂ := hU'.rotate.rotate
  obtain ⟨ε, hε, T₀, hclass⟩ := exists_rectangleClass_eq_spliceFirstPair hN hopen hdiag hU hU₂
  show turnClass _ = spliceFirstPair (Quot.mk _ ⟨U, hU⟩) (Quot.mk _ ⟨U₂, hU₂⟩)
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, 4 * η ≤ ε := ⟨ε / 4, by linarith, by linarith⟩
  -- both triangles are near `w` at their ends
  obtain ⟨A, hA⟩ := exists_forall_dist_endPoint_le 1 (σ := 1) (Or.inl rfl) U hη
  obtain ⟨B, hB⟩ := exists_forall_dist_endPoint_le 1 (σ := -1) (Or.inr rfl) U₂ hη
  obtain ⟨C, hC⟩ := exists_forall_dist_endPoint_le circleNegI (σ := -1) (Or.inr rfl) U' hη
  rw [hU.2.2.1 _ (by simp [endVertex])] at hA
  rw [hU₂.1 _ (by simp [endVertex])] at hB
  rw [hU'.2.1 _ (by simp [endVertex, circleNegI])] at hC
  -- the uniform continuity of the first triangle
  obtain ⟨δ, hδ, hUc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous U.continuous) η hη
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 tendstoUniformlyOn_turnedLowerPoint δ hδ)
  obtain ⟨k, hk8, hkT, hkA, hkB, hkC, hkK⟩ : ∃ k : ℝ, 10 < k ∧ 2 * T₀ < k ∧ 2 * A + 10 < k ∧
      2 * B + 10 < k ∧ 2 * C + 10 < k ∧ K₀ ≤ k := by
    refine ⟨max (max (max 10 (2 * T₀)) (max (2 * A + 10) (2 * B + 10)))
      (max (2 * C + 10) K₀) + 1, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left (10 : ℝ) (2 * T₀), le_max_right (10 : ℝ) (2 * T₀),
        le_max_left (2 * A + 10) (2 * B + 10), le_max_right (2 * A + 10) (2 * B + 10),
        le_max_left (2 * C + 10) K₀, le_max_right (2 * C + 10) K₀,
        le_max_left (max 10 (2 * T₀)) (max (2 * A + 10) (2 * B + 10)),
        le_max_right (max 10 (2 * T₀)) (max (2 * A + 10) (2 * B + 10)),
        le_max_left (max (max 10 (2 * T₀)) (max (2 * A + 10) (2 * B + 10))) (max (2 * C + 10) K₀),
        le_max_right (max (max 10 (2 * T₀)) (max (2 * A + 10) (2 * B + 10))) (max (2 * C + 10) K₀)]
  have hk : 0 < k := lt_of_le_of_lt (by norm_num) hk8
  set h := dualHeight k with hh'
  have hh : 0 < h := dualHeight_pos hk
  set d := dualModulus (h / 2) with hd'
  obtain ⟨htk, hd1, hd2⟩ := abs_dualModulus_dualHeight_sub_le hk
  rw [← hh', ← hd'] at htk hd1 hd2
  -- the splice with the neck at the depth `d`
  have hρ : (circleI : ℂ) * circleNegI = 1 := by simp [circleI, circleNegI]
  obtain ⟨α, f, g, hin, -, hf, hsp⟩ := exists_isIncomingNeck_isSplicedEnd (X := X) hρ
    (d := d) (((one_le_div₀ zero_lt_two).2 (le_trans (by norm_num) hk8.le)).trans hd1) (2 * d)
  have hsh : shiftParam (2 * d) = -Real.tanh (π * d) := by
    rw [shiftParam]; ring_nf
  have hneck : IsSecondPairNeck (Real.tanh (π * d)) α f g := by
    refine ⟨⟨tanh_pos_of_pos (mul_pos Real.pi_pos (by linarith)), Real.tanh_lt_one _⟩, hin,
      fun t => hsh ▸ (hf t).1, fun t ht => ((hf t).2 (ht.2.trans ?_)).trans hsh⟩
    rw [translationHeight_tanh, mul_neg, Real.tanh_neg, neg_le_neg_iff, ← mul_assoc, mul_comm 2 π,
      mul_assoc]
    exact tanh_pi_mul_le (by linarith)
  have hn := hneck.fits.eq_node (boundaryIn_triangleBoundary.2 hU)
    (boundaryIn_triangleBoundary.2 hU')
  have hM := hneck.boundaryIn (z := z) hU hU' hn
  have hs := hsp U U' hn
  rw [spliceSecondPair_eq hneck hU hU', IsSecondPairNeck.classOf]
  set M := (hin.pinch circleI circleNegI).splice U U' hn
  have hco : translationCoheight (Real.tanh (π * d)) = Real.tanh (π * h) :=
    translationCoheight_tanh_dualModulus hh
  have hM' : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) M := by
    rw [← hco]; exact hM
  rw [rectangleClassAt_congr (translationHeights_admissible hneck.mem).2 (tanh_heights hh) hM hM'
    rfl hco rfl, turnClass_rectangleClassAt hh hM']
  have hdk : dualHeight h = k := dualHeight_dualHeight hk
  have e2 : Real.tanh (2 * π * (k / 2)) = Real.tanh (π * k) := by ring_nf
  have hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (2 * π * (k / 2))) Tb Tc Td Ta y z v x)
      (M.comp (turnMap k)) := by
    rw [e2]
    have hb := boundaryIn_turn hh hM'
    rwa [hdk] at hb
  refine Eq.trans ?_ (hclass (k / 2) (by linarith)
    (by rw [e2]; exact tanh_heights hk) (M.comp (turnMap k)) hu fun s t hst₀ hst₁ => ?_)
  · exact rectangleClassAt_congr _ _ _ _ rfl (by rw [e2, hdk]) (by rw [hdk])
  -- the two triangles near `w`
  obtain ⟨hne, hgeo⟩ := exists_turned_endPoint hk8.le s t
  rw [← hh', ← hd'] at hgeo
  have he : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), endPoint 1 1 (s, t) = stripPointIn s t :=
    fun s t => Subtype.ext (by simp [endPoint, GLUB.stripPointIn, StripPath.stripPoint,
      StripPath.stripPair])
  have hUw : d - 2 ≤ t → dist (U (stripPointIn s t)) w ≤ η := fun ht => by
    rw [← he]; exact (hA t (by linarith)).2 s
  have hU₂w : t - k ≤ -(k / 2) + 4 → dist (U₂ (stripPointIn s (t - k))) w ≤ η := fun ht => by
    have h' := (hB (k - t) (by linarith)).2 s
    have e' : endPoint 1 (-1) (s, k - t) = stripPointIn s (t - k) := Subtype.ext (by
      simp [endPoint, GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair])
    rwa [e'] at h'
  show dist (M (turnMap k (stripPointIn s t))) (GLUB.splice (fun s t => U (stripPointIn s t))
    (fun s t => U₂ (stripPointIn s t)) 0 (2 * (k / 2)) s t) ≤ ε
  simp only [GLUB.splice, zero_add, sub_zero, show 2 * (k / 2) = k by ring]
  rcases hgeo with ⟨hno, ht⟩ | ⟨s', u, hu1, hsu, hup, hlow, hlp⟩
  · -- the second triangle
    have hout : M (turnMap k (stripPointIn s t)) = U₂ (stripPointIn s (t - k)) := by
      rw [hs.outside _ (by simpa [circleNegI] using hne) hno]
      refine congrArg U' (Subtype.ext ?_)
      show rectangleTurn k (stripPointIn s t) =
        vertexShiftFun (vertexShiftFun (stripPointIn s (t - k) : ℂ))
      rw [rectangleTurn]
      congr 2
      have e' := stripShift_trianglePoint (-k)
        (show (((s : ℝ), t) : ℝ × ℝ) ∈ strip from ⟨s.2, mem_univ _⟩)
      simpa [trianglePoint, GLUB.stripPointIn, StripPath.stripPoint, StripPath.stripPair,
        sub_eq_add_neg] using e'
    rw [hout]
    split_ifs with htk'
    · linarith [dist_triangle_right (U₂ (stripPointIn s (t - k))) (U (stripPointIn s t)) w,
        hU₂w (by linarith), hUw (sub_le_iff_le_add.2 (le_add_of_le_of_nonneg ht zero_le_two))]
    · rw [dist_self]; exact hε.le
  rcases lt_or_ge u (d + 1) with hu2 | hu2
  · -- the neck
    have hmid : dist (M (turnMap k (stripPointIn s t))) w ≤ η := by
      rw [← hsu]
      refine (ContinuousMap.dist_apply_le_dist (f := endSlice circleNegI (-1) M u)
        (g := ContinuousMap.const _ w) s').trans (hs.middle (ContinuousMap.const _ w) η
          (fun a ha => (hC a (by linarith)).1) (fun a ha => ?_) u ⟨hu1.le, hu2.le⟩)
      have h' := (hA (-a) (by linarith)).1
      rwa [endSlice_neg] at h'
    split_ifs with htk'
    · linarith [dist_triangle_right (M (turnMap k (stripPointIn s t))) (U (stripPointIn s t)) w,
        hUw (hlow hu2)]
    · linarith [dist_triangle_right (M (turnMap k (stripPointIn s t)))
        (U₂ (stripPointIn s (t - k))) w, hU₂w (by linarith)]
  -- the first triangle
  have hfar : M (turnMap k (stripPointIn s t)) = U (endPoint 1 (-1) (s', u - 2 * d)) := by
    rw [← hsu]
    exact congrArg (fun c : C(Icc (0 : ℝ) 1, X) => c s') (hs.far u hu2)
  have hnear : dist (U (endPoint 1 (-1) (s', u - 2 * d))) (U (stripPointIn s t)) ≤ η := by
    refine (hUc ?_).le
    rw [Subtype.dist_eq, hlp, dist_comm]
    exact hK₀ k hkK _ (stripPointIn s t).2
  rw [hfar]
  split_ifs with htk'
  · exact (hnear.trans (le_mul_of_one_le_left hη.le (by norm_num))).trans hηε
  · linarith [dist_triangle (U (endPoint 1 (-1) (s', u - 2 * d))) (U (stripPointIn s t))
        (U₂ (stripPointIn s (t - k))),
      dist_triangle_right (U (stripPointIn s t)) (U₂ (stripPointIn s (t - k))) w,
      hUw (by linarith), hU₂w (by linarith)]

end FloerAnalysis

end
