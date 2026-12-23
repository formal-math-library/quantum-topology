/-
Lemmas only: the crossing relation near a node.
-/
import Canon.Lemmas.BareCurves.NodeCharts
import Canon.Lemmas.BareCurves.NodeStrands

/-!
# The crossing relation at a node

The boundaries of the curves on the two sides of a node differ in the sign of one crossing, and
that of the curve with a node is its smoothing.

## Main results

* `BareCurves.IsSkeinValue.sub_eq_of_isNodeBox`: the relation between their values.
-/

open Filter Function Homfly Set Skein Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The paths of the strands -/

namespace IsNodeParameter

variable {e r η θ : ℝ} {u : ℝ → ℝ}

private theorem abs_mul_cutInv_le (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (a : ℝ) :
    |r * cutInv a| ≤ 1 / 8 := by
  rw [abs_mul, abs_of_pos hr.1]
  nlinarith [abs_cutInv_le a, hr.1, hr.2, abs_nonneg (cutInv a)]

/-- The difference of the first two coordinates of a point of a strand. -/
private theorem abs_sub_le (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (θ : ℝ) :
    |u θ + r * cutInv (u θ) - θ / 2| ≤ 1 / 4 := by
  have h1 : u θ + r * cutInv (u θ) - θ / 2 = 2 * (r * cutInv (u θ)) := by linarith [hu.sub_eq θ]
  rw [h1, abs_mul, abs_two]
  linarith [abs_mul_cutInv_le hr (u θ)]

private theorem le_abs' (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (hθ : 2 ≤ |θ|) : 3 / 4 ≤ |u θ| := by
  have h1 := abs_sub_abs_le_abs_sub (θ / 2) (-(r * cutInv (u θ)))
  rw [abs_neg, sub_neg_eq_add, ← hu.sub_eq θ, sub_add_cancel, hu.sub_eq θ, abs_div, abs_two] at h1
  linarith [abs_mul_cutInv_le hr (u θ)]

private theorem nodePath_eq (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (hθ : 2 ≤ |θ|) : nodePath e r η u θ = ⟨-e * (u θ + r * cutInv (u θ)) / 2, 0⟩ := by
  rw [nodePath, nodeCut_of_le_abs (hu.le_abs' hr hθ), mul_zero]

private theorem hyperbolaPath_eq (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (hθ : 2 ≤ |θ|) : hyperbolaPath e r θ = ⟨e * |u θ + r * cutInv (u θ)| / 2, 0⟩ := by
  have h1 : u θ ≠ 0 := abs_pos.1 ((by norm_num : (0 : ℝ) < 3 / 4).trans_le (hu.le_abs' hr hθ))
  have h2 := hu.sub_eq θ
  have h3 : cutInv (u θ) = 1 / u θ := by rw [cutInv, nodeCut_of_le_abs (hu.le_abs' hr hθ), sub_zero]
  have h4 : √(θ ^ 2 / 4 + 4 * r) = |u θ + r * cutInv (u θ)| := by
    rw [← Real.sqrt_sq_eq_abs]
    refine congrArg _ ?_
    rw [h3] at h2 ⊢
    linear_combination (-(u θ - r * (1 / u θ)) - θ / 2) * h2 - 4 * r * mul_one_div_cancel h1
  rw [hyperbolaPath, h4]

/-- Before the crossing the hyperbola follows the strands. -/
theorem hyperbolaPath_of_le (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (hθ : θ ≤ -2) : hyperbolaPath e r θ = nodePath e r η u θ := by
  have h0 : 2 ≤ |θ| := le_abs.2 (.inr (by linarith))
  have h1 := (abs_le.1 (hu.abs_sub_le hr θ)).2
  rw [hu.hyperbolaPath_eq hr h0, hu.nodePath_eq hr h0, abs_of_neg (by linarith), mul_neg, neg_mul]

/-- After the crossing the hyperbola follows the other strands. -/
theorem hyperbolaPath_of_ge (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (hθ : 2 ≤ θ) : hyperbolaPath e r θ = -nodePath e r η u θ := by
  have h0 : 2 ≤ |θ| := le_abs.2 (.inl hθ)
  have h1 := (abs_le.1 (hu.abs_sub_le hr θ)).1
  rw [hu.hyperbolaPath_eq hr h0, hu.nodePath_eq hr h0, abs_of_pos (by linarith)]
  apply Complex.ext <;> simp [neg_div]

/-- The strands lie in the standard ball. -/
theorem norm_nodePath_le (hu : IsNodeParameter r u) (hr : r ∈ Ioc (0 : ℝ) (1 / 16))
    (he : e * e = 1) (hη : |η| ≤ 1 / 4) (hθ : θ ∈ Icc (-3 : ℝ) 3) : ‖nodePath e r η u θ‖ ≤ 1 := by
  have h0 := abs_le.1 (hu.abs_sub_le hr θ)
  have h1 : |u θ + r * cutInv (u θ)| ≤ 7 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h2 : |η * nodeCut (u θ)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (nodeCut_mem _).1]
    nlinarith [(nodeCut_mem (u θ)).1, (nodeCut_mem (u θ)).2, abs_nonneg η]
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, nodePath, Complex.normSq_mk]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h3 h4
  have h5 : -e * (u θ + r * cutInv (u θ)) / 2 * (-e * (u θ + r * cutInv (u θ)) / 2) =
      (u θ + r * cutInv (u θ)) ^ 2 / 4 := by
    linear_combination (u θ + r * cutInv (u θ)) ^ 2 / 4 * he
  linarith

end IsNodeParameter

/-- The hyperbola lies in the standard ball. -/
theorem norm_hyperbolaPath_le {e r θ : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (he : e * e = 1)
    (hθ : θ ∈ Icc (-3 : ℝ) 3) : ‖hyperbolaPath e r θ‖ ≤ 1 := by
  have h1 := Real.sq_sqrt (show 0 ≤ θ ^ 2 / 4 + 4 * r by linarith [sq_nonneg θ, hr.1])
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, hyperbolaPath, Complex.normSq_mk]
  have h2 : θ ^ 2 ≤ 9 := by nlinarith [hθ.1, hθ.2]
  have h3 : e * √(θ ^ 2 / 4 + 4 * r) / 2 * (e * √(θ ^ 2 / 4 + 4 * r) / 2) =
      (θ ^ 2 / 4 + 4 * r) / 4 := by
    linear_combination √(θ ^ 2 / 4 + 4 * r) ^ 2 / 4 * he + h1 / 4
  rw [h3]
  linarith [hr.2]

/-! ### The angles of the strands -/

/-- A curve in the upper half plane turns by half a turn. -/
private theorem exists_angle {D : ℝ → ℂ} (hD : Continuous D) (h0 : ∀ θ, D θ ≠ 0)
    (him : ∀ θ, 0 ≤ (D θ).im) (h1 : 0 < (D (-3)).re) (h1' : (D (-3)).im = 0) (h2 : (D 3).re < 0)
    (h2' : (D 3).im = 0) : ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ ϑ (-3) = 0 ∧ ϑ 3 = Real.pi ∧
      ∀ θ, D θ = ‖D θ‖ * Complex.exp (ϑ θ * Complex.I) := by
  refine ⟨fun θ => (D θ).arg, continuous_iff_continuousAt.2 fun θ => ?_, ?_, ?_,
    fun θ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  · by_cases h : D θ ∈ Complex.slitPlane
    · exact (Complex.continuousAt_arg h).comp hD.continuousAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
      have h3 : (D θ).re < 0 := h.1.lt_of_ne fun h4 => h0 θ (Complex.ext h4 h.2)
      exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h3 h.2).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hD.continuousAt, .of_forall him⟩)
  · exact Complex.arg_eq_zero_iff.2 ⟨h1.le, h1'⟩
  · exact Complex.arg_eq_pi_iff.2 ⟨h2, h2'⟩

/-- The strands turn by half a turn around each other. -/
private theorem IsNodeParameter.exists_angle {r h : ℝ} {u : ℝ → ℝ} (hu : IsNodeParameter r u)
    (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (hh : 0 < h) :
    ∃ (D : ℝ → ℂ) (ϑ : ℝ → ℝ), (∀ θ, D θ = ⟨-(u θ + r * cutInv (u θ)), 2 * h * nodeCut (u θ)⟩) ∧
      (∀ θ, D θ ≠ 0) ∧ Continuous ϑ ∧ ϑ (-3) = 0 ∧ ϑ 3 = Real.pi ∧
        ∀ θ, D θ = ‖D θ‖ * Complex.exp (ϑ θ * Complex.I) := by
  let D (θ : ℝ) : ℂ := ⟨-(u θ + r * cutInv (u θ)), 2 * h * nodeCut (u θ)⟩
  have hD0 (θ : ℝ) : D θ ≠ 0 := fun h0 => by
    have h1 : u θ + r * cutInv (u θ) = 0 := neg_eq_zero.1 (congrArg Complex.re h0)
    have h2 : 2 * h * nodeCut (u θ) = 0 := congrArg Complex.im h0
    have h3 : nodeCut (u θ) = 0 := (mul_eq_zero.1 h2).resolve_left (by linarith)
    have h4 : u θ ≠ 0 := fun h4 => by
      rw [h4, nodeCut_of_abs_le (by norm_num)] at h3
      exact one_ne_zero h3
    have h5 : u θ * (u θ + r * cutInv (u θ)) = u θ ^ 2 + r := by
      simp only [cutInv, h3]
      field_simp
      ring
    rw [h1, mul_zero] at h5
    nlinarith [sq_nonneg (u θ), hr.1]
  have hDc : Continuous D := (contDiff_mk (hu.contDiff.add (contDiff_const.mul
    (contDiff_nodeCut_div.comp hu.contDiff))).neg
      (contDiff_const.mul (contDiff_nodeCut.comp hu.contDiff))).continuous
  have hDim {θ : ℝ} (hθ : 2 ≤ |θ|) : (D θ).im = 0 := by
    simp only [D, nodeCut_of_le_abs (hu.le_abs' hr hθ), mul_zero]
  have h1 := (abs_le.1 (hu.abs_sub_le hr (-3))).2
  have h2 := (abs_le.1 (hu.abs_sub_le hr 3)).1
  obtain ⟨ϑ, h3⟩ := BareCurves.exists_angle hDc hD0
    (fun θ => mul_nonneg (by linarith) (nodeCut_mem _).1) (neg_pos.2 (by linarith))
    (hDim (by norm_num)) (neg_lt_zero.2 (by linarith)) (hDim (by norm_num))
  exact ⟨D, ϑ, fun _ => rfl, hD0, h3⟩

/-- The angle of the difference of two strands. -/
private theorem turnBy_of_eq {s : Fin 2 → ℝ → ℂ} {α : ℝ} {ϑ ρ : ℝ → ℝ} (hϑ : Continuous ϑ)
    (h3 : ϑ 3 = ϑ (-3) + α) (hρ : ∀ θ, 0 < ρ θ)
    (h : ∀ θ, s 0 θ - s 1 θ = ρ θ * Complex.exp (ϑ θ * Complex.I)) : TurnBy s α := by
  refine ⟨ϑ, hϑ, h3, fun θ _ => ?_⟩
  have h1 : ‖s 0 θ - s 1 θ‖ = ρ θ := by
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρ θ).le]
  rw [h1]
  exact ⟨sub_ne_zero.1 (norm_pos_iff.1 (h1 ▸ hρ θ)), h θ⟩

/-! ### The relation -/

/-- Off the cube the pictures of two pairs of strands are the same if the strands are. -/
private theorem mem_image_of_notMem {e : ℝ} {s s' : Fin 2 → ℝ → ℂ}
    (hs : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s r θ‖ ≤ 1)
    (h : ∀ r θ, 2 < |θ| → ∃ r', s r =ᶠ[𝓝 θ] s' r') {q : R3 × R3 × R3}
    (hq : q ∈ pushPoints (nodeTurn e) '' twoStrands s ∩ Prod.fst ⁻¹' nodeCube)
    (hq' : q.1 ∉ nodeTurn e '' standardBall) :
    q ∈ pushPoints (nodeTurn e) '' twoStrands s' ∩ Prod.fst ⁻¹' nodeCube := by
  obtain ⟨⟨p, hp, rfl⟩, hq⟩ := hq
  refine ⟨⟨p, mem_twoStrands_of_eventuallyEq hp fun r => h r _ ?_, rfl⟩, hq⟩
  by_contra! h1
  refine hq' ⟨p.1, ?_, rfl⟩
  obtain ⟨r, θ, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hp
  have h2 : |θ| ≤ 2 := h1
  have h3 := hs r θ (abs_le.1 (h2.trans (by norm_num)))
  intro k
  fin_cases k
  · exact h2.trans (by norm_num)
  · exact ((Complex.abs_re_le_norm _).trans h3).trans (by norm_num)
  · exact ((Complex.abs_im_le_norm _).trans h3).trans (by norm_num)

variable {F : Set ℂ} {ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {part : R3 → ι} {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V} {e : ℤˣ} {ψ : R3 → R3} {r h : ℝ}
  {Q : Set (R3 × R3 × R3)} {Tp Tm Tz : ClosedLink F}

/-- **The crossing relation at a node.** -/
theorem IsSkeinValue.sub_eq_of_isNodeBox (hΦ : IsSkeinValue part a z Φ)
    (hψ : IsNodeBox e (Homfly.thickening F) ψ) (hQ : ∀ q ∈ Q, q.1 ∉ ψ '' nodeCube)
    (hr : r ∈ Ioc 0 (1 / 16)) (hh : h ∈ Ioc 0 (1 / 4))
    (hp : Tp.1.points = Q ∪ pushPoints ψ '' nodeCrossing r h)
    (hm : Tm.1.points = Q ∪ pushPoints ψ '' nodeCrossing r (-h))
    (hz : Tz.1.points = Q ∪ pushPoints ψ '' nodeSmoothing r) :
    Φ Tp - Φ Tm = e • z • Φ Tz := by
  have hee : (e : ℝ) * e = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  have he1 : |(e : ℝ)| = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  obtain ⟨u, hu⟩ := exists_isNodeParameter hr
  obtain ⟨D, A, hD, hD0, hA, hA3, hA3', hAD⟩ := hu.exists_angle hr hh.1
  let sc (η : ℝ) : Fin 2 → ℝ → ℂ := ![nodePath e r η u, -nodePath e r η u]
  let sz : Fin 2 → ℝ → ℂ := ![hyperbolaPath e r, -hyperbolaPath e r]
  -- the cube
  have hdet : 0 < (e : ℝ) * (nodeTurn e).det := by
    rw [det_eq_det_apply_single]
    simp [Matrix.det_fin_three, nodeTurn_apply]
    linarith
  have hcube : ∀ p : R3, (∀ k, |p k| < 4) → nodeTurn e p ∈ nodeCube := fun p hp k => by
    have h0 := abs_lt.1 (hp 0)
    have h1 : |e * p 1| < 4 := by rw [abs_mul, he1, one_mul]; exact hp 1
    rw [abs_lt] at h1
    rw [nodeTurn_apply]
    fin_cases k
    · simp [abs_lt]
      constructor <;> linarith
    · simp [abs_lt]
      constructor <;> linarith
    · simpa using (hp 2).trans (by norm_num)
  have hsub : nodeTurn e '' standardBall ⊆ nodeCube := by
    rintro _ ⟨p, hp, rfl⟩
    exact hcube p fun k => (hp k).trans_lt (by norm_num)
  -- the strands
  have hs1 {η : ℝ} (hη : |η| ≤ 1 / 4) (k : Fin 2) : ∀ θ ∈ Icc (-3 : ℝ) 3, ‖sc η k θ‖ ≤ 1 := by
    intro θ hθ
    have h1 := hu.norm_nodePath_le hr hee hη hθ
    fin_cases k
    exacts [h1, (norm_neg _).trans_le h1]
  have hz1 : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖sz r θ‖ ≤ 1 := fun k θ hθ => by
    have h1 := norm_hyperbolaPath_le hr hee hθ
    fin_cases k
    exacts [h1, (norm_neg _).trans_le h1]
  have hss (η η' : ℝ) : ∀ r θ, 2 ≤ |θ| → sc η' r θ = sc η r θ := fun k θ hθ => by
    have h1 : nodePath e r η' u θ = nodePath e r η u θ :=
      (hu.nodePath_eq hr hθ).trans (hu.nodePath_eq hr hθ).symm
    fin_cases k
    exacts [h1, congrArg Neg.neg h1]
  have hsz (η : ℝ) : ∀ r, ∀ θ ≤ -2, sz r θ = sc η r θ := fun k θ hθ => by
    have h1 : hyperbolaPath e r θ = nodePath e r η u θ := hu.hyperbolaPath_of_le hr hθ
    fin_cases k
    exacts [h1, congrArg Neg.neg h1]
  have hsz' (η : ℝ) : ∀ r θ, 2 ≤ θ → sz r θ = sc η (Fin.rev r) θ := fun k θ hθ => by
    have h1 : hyperbolaPath e r θ = -nodePath e r η u θ := hu.hyperbolaPath_of_ge hr hθ
    fin_cases k
    exacts [h1, (congrArg Neg.neg h1).trans (neg_neg _)]
  have hsC (η : ℝ) : ∀ r, ContDiff ℝ ∞ (sc η r) := fun k => by
    have h1 := hu.contDiff_nodePath e η
    fin_cases k
    exacts [h1, h1.neg]
  have hzC : ∀ r, ContDiff ℝ ∞ (sz r) := fun k => by
    have h1 := contDiff_hyperbolaPath e hr.1
    fin_cases k
    exacts [h1, h1.neg]
  have hη : |e * h| ≤ 1 / 4 := by
    rw [abs_mul, he1, one_mul, abs_of_pos hh.1]
    exact hh.2
  have hη' : |-(e * h)| ≤ 1 / 4 := (abs_neg _).trans_le hη
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Complex.exp (c * Complex.I) = (e : ℝ) := by
    rcases Int.units_eq_one_or e with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨Real.pi, by simp⟩
  -- the pictures
  have hNc {η : ℝ} (hη : |η| ≤ 1 / 4) : nodeCrossing r η =
      pushPoints (nodeTurn e) '' twoStrands (sc η) ∩ Prod.fst ⁻¹' nodeCube :=
    hu.nodeCrossing_eq hee hr hη
  have hNz : nodeSmoothing r =
      pushPoints (nodeTurn e) '' twoStrands sz ∩ Prod.fst ⁻¹' nodeCube := nodeSmoothing_eq hee hr.1
  have hshow {T : FramedCurves} {N : Set (R3 × R3 × R3)} {s : Fin 2 → ℝ → ℂ}
      (hT : T.points = Q ∪ pushPoints ψ '' N)
      (hN : N = pushPoints (nodeTurn e) '' twoStrands s ∩ Prod.fst ⁻¹' nodeCube) :
      ShowsPicture (fun p => ψ (nodeTurn e (ballCompress 1 p))) (twoStrands s) T :=
    hψ.showsPicture hdet hcube hQ hT (fun q hq => (hN.le hq).2) (by
      rw [hN, inter_assoc, inter_eq_self_of_subset_right (preimage_mono hsub)])
  have hoff {N N' : Set (R3 × R3 × R3)} {s s' : Fin 2 → ℝ → ℂ}
      (hN : N = pushPoints (nodeTurn e) '' twoStrands s ∩ Prod.fst ⁻¹' nodeCube)
      (hN' : N' = pushPoints (nodeTurn e) '' twoStrands s' ∩ Prod.fst ⁻¹' nodeCube)
      (hs : ∀ r, ∀ θ ∈ Icc (-3 : ℝ) 3, ‖s r θ‖ ≤ 1)
      (h : ∀ r θ, 2 < |θ| → ∃ r', s r =ᶠ[𝓝 θ] s' r') :
      ∀ q ∈ N, q.1 ∉ nodeTurn e '' standardBall → q ∈ N' := fun q hq hq' =>
    hN'.ge (mem_image_of_notMem hs h (hN.le hq) hq')
  have hcc (η η' : ℝ) : ∀ k θ, 2 < |θ| → ∃ k', sc η k =ᶠ[𝓝 θ] sc η' k' := fun k θ hθ =>
    ⟨k, (continuous_abs.continuousAt.eventually_const_lt hθ).mono fun t ht => hss _ _ k t ht.le⟩
  -- the relation
  have key {Ta Tb : ClosedLink F} (ha : Ta.1.points = Q ∪ pushPoints ψ '' nodeCrossing r (e * h))
      (hb : Tb.1.points = Q ∪ pushPoints ψ '' nodeCrossing r (-(e * h))) :
      Φ Ta - Φ Tb = z • Φ Tz := by
    refine hΦ.sub_eq_of_twoStrands (hψ.isChartIn hdet hcube) (sp := sc (e * h))
      (sm := sc (-(e * h))) (sz := sz) (α := 0) (hsC _) (hsC _) hzC (hs1 hη) (hs1 hη') hz1
      (hss _ _) (hsz _) (hsz' _)
      (turnBy_of_eq (ϑ := fun θ => A θ + c) (hA.add continuous_const) (by rw [hA3, hA3']; ring)
        (fun θ => norm_pos_iff.2 (hD0 θ)) fun θ => ?_)
      (turnBy_of_eq (ϑ := fun θ => -A θ + c) (hA.neg.add continuous_const)
        (by rw [hA3, hA3']; ring) (fun θ => norm_pos_iff.2 (hD0 θ)) fun θ => ?_)
      (turnBy_of_eq (ϑ := fun _ => c) continuous_const (by simp)
        (fun θ => Real.sqrt_pos.2 (by linarith [sq_nonneg θ, hr.1] : 0 < θ ^ 2 / 4 + 4 * r))
        fun θ => ?_) (hshow ha (hNc hη)) (hshow hb (hNc hη')) (hshow hz hNz)
      (agreeOff_nodeChart ha hb (hoff (hNc hη) (hNc hη') (hs1 hη) (hcc _ _))
        (hoff (hNc hη') (hNc hη) (hs1 hη') (hcc _ _)))
      (agreeOff_nodeChart ha hz (hoff (hNc hη) hNz (hs1 hη) fun k θ hθ => ?_)
        (hoff hNz (hNc hη) hz1 fun k θ hθ => ?_))
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hc, ← mul_assoc, ← hAD, hD]
      apply Complex.ext
      · simp [sc, nodePath]
        ring
      · simp [sc, nodePath]
        ring
    · have h1 : ‖D θ‖ * Complex.exp ((-A θ : ℝ) * Complex.I) = starRingEnd ℂ (D θ) := by
        conv_rhs => rw [hAD, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        rw [Complex.ofReal_neg, neg_mul_comm]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, hc, ← mul_assoc, h1, hD]
      apply Complex.ext
      · simp [sc, nodePath]
        ring
      · simp [sc, nodePath]
        ring
    · rw [hc]
      apply Complex.ext
      · simp [sz, hyperbolaPath]
        ring
      · simp [sz, hyperbolaPath]
    · rcases lt_abs.1 hθ with h1 | h1
      · exact ⟨k.rev, (eventually_gt_nhds h1).mono fun t ht => by
          rw [hsz' (e * h) _ t (le_of_lt ht), Fin.rev_rev]⟩
      · exact ⟨k, (eventually_lt_nhds (lt_neg_of_lt_neg h1)).mono fun t ht =>
          (hsz _ k t (le_of_lt ht)).symm⟩
    · rcases lt_abs.1 hθ with h1 | h1
      · exact ⟨k.rev, (eventually_gt_nhds h1).mono fun t ht => hsz' _ k t (le_of_lt ht)⟩
      · exact ⟨k, (eventually_lt_nhds (lt_neg_of_lt_neg h1)).mono fun t ht =>
          hsz _ k t (le_of_lt ht)⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · have h1 := key (by simpa using hp) (by simpa using hm)
    simpa using h1
  · have h1 := key (by simpa using hm) (by simpa using hp)
    rw [← neg_sub, h1]
    simp

end BareCurves
