/-
The legs of a piece at small scales.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.ShortMotion

/-!
# A piece at small scales

Up to `2 e` a leg of a piece is straight in the prism, seen outside the square, with the front
up; from `1 - 2 e` on it is the leg of the model and nearer to the face than the square.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.eventually_isSmallScale`: all small scales have these properties.
* `FieldTheoryResults.Orbifold.Rigidity.linearIndependent_of_frontSide`: framings on the front side.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The side of the middle sheet is linear. -/
theorem frontSide_combo (j : Fin 4) (a b : ℝ) (d d' : ℝ × ℝ) :
    frontSide j (a • d + b • d') = a * frontSide j d + b * frontSide j d' := by
  unfold frontSide
  split_ifs <;> simp <;> ring

/-- A velocity that descends and a framing on the front side are independent. -/
theorem linearIndependent_of_frontSide (j : Fin 4) {v : ℝ × ℝ × ℝ} {G : ℝ × ℝ} {ζ : ℝ}
    (hv : v.2.2 < 0) (hζ : ζ ∈ Icc (0 : ℝ) 1)
    (hd : 0 < ζ → 0 < frontSide j (v.1, v.2.1)) (hG : 0 < frontSide j G) :
    LinearIndependent ℝ ![legVector j v, frameVector j G ζ] := by
  have hv0 : v ≠ 0 := fun e => by simp [e] at hv
  rw [LinearIndependent.pair_iff' fun e => hv0 ((legVector j).map_eq_zero_iff.1 e)]
  intro r hr
  rw [frameVector, ← map_smul] at hr
  obtain ⟨e1, e2, e3⟩ : r * v.1 = faceSide j * ((1 - ζ) * G.1) ∧
      r * v.2.1 = faceSide j * ((1 - ζ) * G.2) ∧
      r * v.2.2 = faceSide j * (ζ * (Real.sqrt 2 / 4)) := by
    simpa [Prod.ext_iff] using (legVector j).injective hr
  have hside : r * frontSide j (v.1, v.2.1) = faceSide j * ((1 - ζ) * frontSide j G) := by
    unfold frontSide
    split_ifs
    · linear_combination 2 * e1 + e2
    · linear_combination e1 + 2 * e2
  have hb : v.2.2 * ((1 - ζ) * frontSide j G) -
      ζ * (Real.sqrt 2 / 4) * frontSide j (v.1, v.2.1) < 0 := by
    rcases eq_or_lt_of_le hζ.1 with h | h
    · rw [← h]
      simpa using mul_neg_of_neg_of_pos hv hG
    · have h1 : v.2.2 * ((1 - ζ) * frontSide j G) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hv.le (mul_nonneg (sub_nonneg.2 hζ.2) hG.le)
      have h2 : 0 < ζ * (Real.sqrt 2 / 4) * frontSide j (v.1, v.2.1) := by
        have := hd h
        positivity
      linarith
  have hz : r * (v.2.2 * ((1 - ζ) * frontSide j G) -
      ζ * (Real.sqrt 2 / 4) * frontSide j (v.1, v.2.1)) = 0 := by
    linear_combination ((1 - ζ) * frontSide j G) * e3 - ζ * (Real.sqrt 2 / 4) * hside
  obtain rfl : r = 0 := (mul_eq_zero.1 hz).resolve_right hb.ne
  have hs := faceSide_ne_zero j
  have h3 : ζ = 0 := by
    have : faceSide j * (ζ * (Real.sqrt 2 / 4)) = 0 := by rw [← e3, zero_mul]
    simpa [hs] using this
  rw [h3, zero_mul, sub_zero, one_mul] at hside
  exact hG.ne' ((mul_eq_zero.1 hside.symm).resolve_left hs)

variable {β : ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {γ f : ℝ → ℝ × ℝ × ℝ}

/-- The leg in coordinates along it is smooth. -/
theorem IsPieceLeg.contDiff_coord (h : IsPieceLeg β j γ f) :
    ContDiff ℝ ∞ fun u => legCoord j (γ u) :=
  (contDiff_legCoord j).comp h.contDiff

/-- Near the port the leg is the line of the prism, with its velocity. -/
theorem IsPieceLeg.start_deriv (hβ : ContDiff ℝ ∞ β) (h : IsPieceLeg β j γ f) :
    ∀ᶠ u in 𝓝[≥] (0 : ℝ), legCoord j (γ u) = portPath j β u ∧ f u = front 0 ∧
      deriv (fun v => legCoord j (γ v)) u = deriv (portPath j β) u := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h.start
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hr)]
    with u hu0 hu
  obtain ⟨h1, h2⟩ := hsub ⟨hu, hu0⟩
  refine ⟨congrArg (legCoord j) h1, h2, ?_⟩
  have hi : u ∈ Ico (0 : ℝ) r := ⟨hu0, lt_of_abs_lt (by simpa [Real.dist_eq] using hu)⟩
  have hud : UniqueDiffWithinAt ℝ (Ico (0 : ℝ) r) u := uniqueDiffOn_Ico 0 r u hi
  have hp : ContDiff ℝ ∞ (portPath j β) :=
    (contDiff_legCoord j).comp ((contDiff_prism hβ).comp (by unfold portLine; fun_prop))
  rw [← (h.contDiff_coord.differentiable (by simp) u).derivWithin hud,
    ← (hp.differentiable (by simp) u).derivWithin hud]
  refine derivWithin_congr (fun v hv => congrArg (legCoord j) (hsub ⟨?_, hv.1⟩).1)
    (congrArg (legCoord j) h1)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
  exact hv.2

/-- The properties of a piece at the scale `e`, with the bound `τ₁` on depths near the face. -/
structure IsSmallScale (β : ℝ × ℝ → ℝ × ℝ × ℝ) (j : Fin 4) (γ f : ℝ → ℝ × ℝ × ℝ) (e τ₁ : ℝ) :
    Prop where
  /-- The scale is small. -/
  small : 0 < e ∧ e < 1 / 20
  /-- The leg starts in the prism with the front up, deeper than landing starts. -/
  start : ∀ t ∈ Icc 0 (2 * e), legCoord j (γ t) = portPath j β t ∧ f t = front 0 ∧
    deriv (fun v => legCoord j (γ v)) t = deriv (portPath j β) t ∧
    0 < frontSide j (horizontal (deriv (fun v => legCoord j (γ v)) t)) ∧
    17 / 40 * e < (legCoord j (γ t)).2.2
  /-- The start lies well inside the tetrahedron. -/
  slice : ∀ t ∈ Icc 0 (2 * e), ∀ u ∈ Icc 0 (2 * e),
    (legCoord j (γ t)).1 < 1 - 2 * (legCoord j (γ u)).2.2 ∧
      (legCoord j (γ t)).2.1 < 1 - 2 * (legCoord j (γ u)).2.2
  /-- The start is seen outside the square. -/
  outside : ∀ t ∈ Ioc 0 (2 * e), ∀ q ∈ unitSquare, frontView (γ t) ≠ frontView (β q)
  /-- The leg ends as that of the model, near the face. -/
  finish : ∀ u ∈ Icc (1 - 2 * e) 1, γ u = leg j u ∧ f u = legVector j (faceFraming j) ∧
    (legCoord j (γ u)).2.2 < τ₁
  /-- The depth of short legs is small near the face. -/
  depth : ∀ u ∈ Icc (1 - 2 * e) 1, ∀ x ≤ (1 : ℝ), (1 - descent e u) * x + 17 / 40 * e < τ₁

/-- **All small scales are good.** -/
theorem eventually_isSmallScale (hβ : IsSpread β) (h : IsPieceLeg β j γ f) {τ₁ : ℝ}
    (hτ₁ : 0 < τ₁) : ∀ᶠ e in 𝓝[>] (0 : ℝ), IsSmallScale β j γ f e τ₁ := by
  set W := fun u => legCoord j (γ u)
  have hW : ContDiff ℝ ∞ W := h.contDiff_coord
  have hW0 : 0 < (W 0).1 ∧ 0 < (W 0).2.1 ∧ 0 < (W 0).2.2 ∧
      (W 0).1 < 1 - 2 * (W 0).2.2 ∧ (W 0).2.1 < 1 - 2 * (W 0).2.2 := by
    obtain ⟨a, b⟩ := h.quarter 0 (left_mem_Icc.2 zero_le_one)
    have hm := h.mem 0 ⟨le_rfl, zero_lt_one⟩
    rw [← legPoint_legCoord j (γ 0), legPoint_mem_openTetrahedron_iff j a b] at hm
    exact ⟨a, b, hm⟩
  have hW1 : (W 1).2.2 = 0 := by
    have := (h.finish.self_of_nhdsWithin (mem_Iic.2 le_rfl)).1
    simp only [W, this, legCoord_leg j (by norm_num : (4 / 5 : ℝ) ≤ 1)]
    ring
  -- the start
  obtain ⟨r, hr, hstart⟩ := Metric.mem_nhdsWithin_iff.1 (h.start_deriv hβ.contDiff)
  have hfs : 0 < frontSide j (horizontal (deriv W 0)) :=
    (det3_sheet_front j (deriv W 0)).1 h.frontUp
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ ball (0 : ℝ) r ∧ 0 < frontSide j (horizontal (deriv W t)) ∧
      (W 0).2.2 / 2 < (W t).2.2 := by
    refine Filter.Eventually.and (ball_mem_nhds (0 : ℝ) hr) (Filter.Eventually.and ?_ ?_)
    · refine ((continuous_iff_continuousAt.1 ?_ 0)).eventually (Ioi_mem_nhds hfs)
      have hc : Continuous fun t => horizontal (deriv W t) :=
        horizontal.continuous.comp (hW.continuous_deriv (by simp))
      unfold frontSide
      split_ifs <;> fun_prop
    · exact hW.continuous.snd.snd.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  -- well inside
  have hslice : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0),
      (W z.1).1 + 2 * (W z.2).2.2 < 1 ∧ (W z.1).2.1 + 2 * (W z.2).2.2 < 1 := by
    have c1 : Continuous fun z : ℝ × ℝ => (W z.1).1 + 2 * (W z.2).2.2 :=
      ((hW.continuous.comp continuous_fst).fst).add
        (((hW.continuous.comp continuous_snd).snd.snd).const_mul 2)
    have c2 : Continuous fun z : ℝ × ℝ => (W z.1).2.1 + 2 * (W z.2).2.2 :=
      ((hW.continuous.comp continuous_fst).snd.fst).add
        (((hW.continuous.comp continuous_snd).snd.snd).const_mul 2)
    exact (c1.continuousAt.eventually (Iio_mem_nhds (show _ < (1 : ℝ) by simp; linarith))).and
      (c2.continuousAt.eventually (Iio_mem_nhds (show _ < (1 : ℝ) by simp; linarith)))
  obtain ⟨r₂, hr₂, hslice⟩ := Metric.eventually_nhds_iff.1 hslice
  -- outside
  obtain ⟨N, hN, hNinj⟩ := exists_injOn_frontView
    (B := fun z : ℝ × (ℝ × ℝ) => β z.2) (hβ.contDiff.comp contDiff_snd) fun _ _ => hβ
  -- the end
  obtain ⟨r₃, hr₃, hend⟩ : ∃ r₃ > 0, ∀ u ∈ Icc (1 - r₃) 1, γ u = leg j u ∧
      f u = legFraming j u ∧ (W u).2.2 < τ₁ := by
    have he : ∀ᶠ u in 𝓝[≤] (1 : ℝ), γ u = leg j u ∧ f u = legFraming j u ∧ (W u).2.2 < τ₁ := by
      filter_upwards [h.finish, (hW.continuous.snd.snd.continuousAt.eventually
        (Iio_mem_nhds (show (W 1).2.2 < τ₁ by rw [hW1]; exact hτ₁))).filter_mono
          nhdsWithin_le_nhds] with u hu hu'
      exact ⟨hu.1, hu.2, hu'⟩
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 he
    exact ⟨1 - l, sub_pos.2 hl, fun u hu => hsub (by rwa [sub_sub_cancel] at hu)⟩
  filter_upwards [eventually_forall_short hs,
    eventually_forall_short (eventually_portLine_mem hN j), eventually_depth_small 1 hτ₁,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min (min (1 / 20) (r₂ / 2)) (min (r₃ / 2) ((W 0).2.2)) by
      have := hW0.2.2.1
      positivity)] with e hs hN' hdepth he
  obtain ⟨he, he'⟩ := he
  simp only [lt_min_iff] at he'
  obtain ⟨⟨he1, he2⟩, he3, he4⟩ := he'
  refine ⟨⟨he, he1⟩, fun t ht => ?_, fun t ht u hu => ?_, fun t ht q hq h' => ?_,
    fun u hu => ?_, fun u hu => hdepth u hu.1⟩
  · obtain ⟨a, b, c⟩ := hs t ht
    obtain ⟨d1, d2, d3⟩ := hstart ⟨a, ht.1⟩
    refine ⟨d1, d2, d3, b, lt_trans ?_ c⟩
    linarith
  · have hd : dist ((t, u) : ℝ × ℝ) (0, 0) < r₂ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg ht.1,
        abs_of_nonneg hu.1]
      exact max_lt (by linarith [ht.2]) (by linarith [hu.2])
    obtain ⟨a, b⟩ := hslice hd
    exact ⟨by linarith, by linarith⟩
  · have ht' : t ∈ Icc 0 (2 * e) := Ioc_subset_Icc_self ht
    have e0 := (hstart ⟨(hs t ht').1, ht.1.le⟩).1
    have e1 : frontView (γ t) = frontView (β ((portLine j t).1, (portLine j t).2.1)) := by
      rw [← frontView_prism β (portLine j t)]
      exact horizontal_legCoord_inj j (congrArg horizontal e0)
    have hm : ((0 : ℝ), q) ∈ N := subset_of_mem_nhdsSet hN ⟨left_mem_Icc.2 zero_le_one, hq⟩
    have h0 := hNinj (hN' t ht' 0 (left_mem_Icc.2 zero_le_one)) hm
      (Prod.ext rfl (e1.symm.trans h'))
    have h2 : q.2 ∈ Icc (0 : ℝ) 1 := hq.2
    rw [← congrArg (fun z : ℝ × (ℝ × ℝ) => z.2.2) h0] at h2
    obtain ⟨l1, l2⟩ := h2
    have := ht.1
    fin_cases j <;> simp [portLine, isUpper, outward, level] at l1 l2 <;> linarith
  · obtain ⟨a, b, c⟩ := hend u ⟨by linarith [hu.1], hu.2⟩
    refine ⟨a, b.trans ?_, c⟩
    rw [legFraming_eq (by linarith [hu.1]), legVector_faceFraming]

end FieldTheoryResults.Orbifold.Rigidity

end
