/-
Space off the lines and off the straightened cap is connected.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.CubeTangle
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Tubes
import Mathlib.Analysis.Normed.Module.Connected

/-!
# What lies off the straightened cap

Off the lines, the complement of the chart of the cube without tubes round the bent straight
arcs is connected: it is made of what lies above and below the slab, of the chart of what lies
off the cube, which reaches to the end discs of the tubes, and of the tubes off their cores.

## Main results

* `FiniteTypeFoundations.LineCap.isPreconnected_diff_chart`.
-/

open Set Filter Topology Metric
open Canon (BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle (straight braidTangle)

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- A layer of space off finitely many vertical lines is connected. -/
theorem isPreconnected_layer {F : Set (ℝ × ℝ)} (hF : F.Finite) {I : Set ℝ}
    (hI : IsPreconnected I) : IsPreconnected {x : Space | (x 0, x 1) ∉ F ∧ x 2 ∈ I} := by
  have hpl : IsPreconnected Fᶜ :=
    (hF.countable.isConnected_compl_of_one_lt_rank
      (by rw [rank_prod', Module.rank_self]; norm_num)).isPreconnected
  have e : {x : Space | (x 0, x 1) ∉ F ∧ x 2 ∈ I} =
      (fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2, p.2] : Space)) '' (Fᶜ ×ˢ I) := by
    ext x
    refine ⟨fun h => ⟨((x 0, x 1), x 2), ⟨h.1, h.2⟩, ?_⟩, ?_⟩
    · ext j
      fin_cases j <;> simp
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨by simpa using h1, by simpa using h2⟩
  rw [e]
  exact (hpl.prod hI).image _ (by fun_prop : Continuous _).continuousOn

theorem mem_lineTubes_iff {x : Space} :
    x ∈ lineTubes m 0 ↔ (x 0, x 1) ∈ range fun p : Fin m => ((p : ℝ) + 1, (0 : ℝ)) := by
  simp only [lineTubes, mem_ofPred_eq, norm_le_zero_iff, mem_range, Prod.mk.injEq]
  refine exists_congr fun p => ?_
  rw [Complex.ext_iff]
  simp only [lineCoord, Complex.zero_re, Complex.zero_im]
  exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩ eq_comm

/-- The points off the lines in a layer. -/
theorem isPreconnected_layer_off_lines {I : Set ℝ} (hI : IsPreconnected I) :
    IsPreconnected {x : Space | x ∉ lineTubes m 0 ∧ x 2 ∈ I} := by
  simp only [mem_lineTubes_iff]
  exact isPreconnected_layer (finite_range _) hI

/-- The unit disc off its centre is connected. -/
theorem isPreconnected_ball_diff : IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  have e : ball (0 : ℂ) 1 \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hr.1.le]
      refine ⟨mem_ball_zero_iff.2 (lt_of_eq_of_lt hn hr.2), fun h => hr.1.ne' ?_⟩
      exact hn.symm.trans ((congrArg norm (mem_singleton_iff.1 h)).trans norm_zero)
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (by fun_prop : Continuous _).continuousOn

/-- The first two coordinates of a foot in the cube. -/
def footPoint (e : Fin m × Bool) : ℝ × ℝ := (2 * footPlace e / ((m : ℝ) + 1) - 1, 0)

theorem abs_footPoint_lt (e : Fin m × Bool) : |(footPoint e).1| < 1 := by
  obtain ⟨a, b⟩ := e
  have : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
  have h0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [footPoint, abs_lt]
  constructor
  · have : 0 < 2 * footPlace (a, b) / ((m : ℝ) + 1) := by
      have : 0 < footPlace (a, b) := by cases b <;> simp [footPlace] <;> linarith
      positivity
    linarith
  · have := (div_lt_iff₀ hm).2 (show 2 * footPlace (a, b) < 2 * ((m : ℝ) + 1) by
      cases b <;> simp [footPlace] <;> linarith)
    linarith

theorem footPlace_footPoint (e : Fin m × Bool) :
    ((m : ℝ) + 1) * ((footPoint e).1 + 1) / 2 = footPlace e := by
  simp only [footPoint, sub_add_cancel]
  field_simp

variable {K₀ : ArcIndex m 0 → ℝ × ℂ → Space} {J : Fin 0 → ℝ × ℂ → Space}
  (hT : AreTubesOf (isDrawing_bent (w := ([] : BraidWord m)) toPerm_ofWord_nil).tangle K₀ J)

include hT

/-- The points over the lines are the cores and the rays over the feet. -/
theorem chart_mem_lines_cases {q : Space} (h : chart m q ∈ lineTubes m 0) :
    (∃ a, ∃ t ∈ Icc (0 : ℝ) 1, q = K₀ a (t, 0)) ∨
      1 < q 2 ∧ (q 0, q 1) ∈ range (footPoint (m := m)) := by
  obtain ⟨a, t, rfl⟩ := chart_mem_lineTubes.1 h
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · refine .inl ⟨.inl a, t, ht, ?_⟩
    rw [((hT.1 (.inl a)).2 t ht).1]
    show _ = boxToCube _ (_)
    rw [boxToCube_drawnArc toPerm_ofWord_nil, braidTangle_nil_toFun, chartInv_straight]
    rfl
  · refine .inr ?_
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · refine ⟨by simp [unstretch, legHeight_of_le (show t ≤ 1 / 4 by linarith)]; linarith,
        (a, false), ?_⟩
      simp [unstretch, footPoint, footPlace, legShift_of_le (show t ≤ 1 / 4 by linarith),
        legDepth_left _ (show t ≤ 1 / 4 by linarith)]
    · refine ⟨by simp [unstretch, legHeight_of_ge (show 5 / 8 ≤ t by linarith)]; linarith,
        (a, true), ?_⟩
      simp [unstretch, footPoint, footPlace, legShift_of_ge (show 5 / 8 ≤ t by linarith),
        legDepth_right _ (show 5 / 8 ≤ t by linarith)]
      ring

theorem tube_mem_cube {a : ArcIndex m 0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℂ}
    (hv : ‖v‖ ≤ 2) : K₀ a (t, v) ∈ standardCube :=
  tube_mem_standardCube hT a (⟨t, ht⟩, ⟨v, mem_closedBall_zero_iff.2 hv⟩)

/-- Off the cores the tubes are off the lines. -/
theorem chart_tube_notMem {a : ArcIndex m 0} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ℂ}
    (hv : ‖v‖ ≤ 2) (hv0 : v ≠ 0) : chart m (K₀ a (t, v)) ∉ lineTubes m 0 := fun h => by
  rcases chart_mem_lines_cases hT h with ⟨b, s, hs, e⟩ | ⟨h2, -⟩
  · have := hT.2.2.2.2.2.1 (x₁ := (a, t, v)) (x₂ := (b, s, 0)) ⟨ht, hv⟩ ⟨hs, by simp⟩ e
    simp only [Prod.mk.injEq] at this
    exact hv0 this.2.2
  · linarith [(abs_le.1 (tube_mem_cube hT (a := a) ht hv).2.2).2]

omit hT in
theorem not_chart_mem_lines_foot {q : Space} (h2 : 1 < q 2) (hf : chart m q ∉ lineTubes m 0) :
    (q 0, q 1) ∉ range (footPoint (m := m)) := by
  rintro ⟨⟨a, b⟩, e⟩
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
  refine hf (chart_mem_lineTubes.2 ?_)
  cases b
  · refine ⟨a, (1 - q 2) / 3, ?_⟩
    conv_lhs => rw [← unstretch_stretch (m := m) q]
    congr 1
    ext j
    fin_cases j <;> simp [stretch, legShift_of_le (show (1 - q 2) / 3 ≤ 1 / 4 by linarith),
      legDepth_left _ (show (1 - q 2) / 3 ≤ 1 / 4 by linarith),
      legHeight_of_le (show (1 - q 2) / 3 ≤ 1 / 4 by linarith)]
    · simp only at e0
      rw [← e0, footPlace_footPoint]
      simp [footPlace]
    · exact e1.symm
    · ring
  · refine ⟨a, (q 2 + 2) / 3, ?_⟩
    conv_lhs => rw [← unstretch_stretch (m := m) q]
    congr 1
    ext j
    fin_cases j <;> simp [stretch, legShift_of_ge (show 5 / 8 ≤ (q 2 + 2) / 3 by linarith),
      legDepth_right _ (show 5 / 8 ≤ (q 2 + 2) / 3 by linarith),
      legHeight_of_ge (show 5 / 8 ≤ (q 2 + 2) / 3 by linarith)]
    · simp only at e0
      rw [← e0, footPlace_footPoint]
      simp [footPlace]
      ring
    · exact e1.symm
    · ring

/-- What lies off the cube and over no line. -/
theorem isPreconnected_off_cube :
    IsPreconnected {q : Space | q ∉ standardCube ∧ chart m q ∉ lineTubes m 0} := by
  set S : Set Space := {q | q ∉ standardCube ∧ chart m q ∉ lineTubes m 0}
  let half : Fin 3 → ℝ → Set Space := fun i σ => {q | 1 < σ * q i}
  have hhalf : ∀ i σ, IsPreconnected (half i σ) := fun i σ => by
    have e : half i σ =
        (σ • PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i) ⁻¹' Ioi (1 : ℝ) := by
      ext q
      simp [half]
    rw [e]
    exact ((convex_Ioi (1 : ℝ)).linear_preimage _).isPreconnected
  let top : Set Space := {q | (q 0, q 1) ∉ range (footPoint (m := m)) ∧ q 2 ∈ Ioi (1 : ℝ)}
  have hS : S =
      half 0 1 ∪ half 1 1 ∪ half 0 (-1) ∪ half 1 (-1) ∪ half 2 (-1) ∪ top := by
    ext q
    constructor
    · rintro ⟨hc, hl⟩
      simp only [standardCube, mem_ofPred_eq, not_and_or, not_le, lt_abs] at hc
      rcases hc with (h | h) | (h | h) | (h | h)
      · exact .inl <| .inl <| .inl <| .inl <| .inl (by simpa [half] using h)
      · exact .inl <| .inl <| .inl <| .inr (by simpa [half] using h)
      · exact .inl <| .inl <| .inl <| .inl <| .inr (by simpa [half] using h)
      · exact .inl <| .inl <| .inr (by simpa [half] using h)
      · exact .inr ⟨not_chart_mem_lines_foot h hl, h⟩
      · exact .inl <| .inr (by simpa [half] using h)
    · intro hq
      have hl : q ∉ standardCube ∧
          ((q 0, q 1) ∈ range (footPoint (m := m)) ∧ 1 < q 2 → False) := by
        rcases hq with ((((h | h) | h) | h) | h) | h <;>
          simp only [half, top, mem_ofPred_eq, one_mul, neg_mul, mem_Ioi] at h
        all_goals refine ⟨fun hc => ?_, fun hf => ?_⟩
        all_goals first
          | linarith [abs_le.1 hc.1, abs_le.1 hc.2.1, abs_le.1 hc.2.2, h]
          | linarith [h.2, (abs_le.1 hc.2.2).2]
          | exact h.1 hf.1
          | skip
        all_goals
          obtain ⟨⟨e, he⟩, h2⟩ := hf
          obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
          have := abs_lt.1 (abs_footPoint_lt e)
          simp only [footPoint] at e0 e1 this
          linarith
      refine ⟨hl.1, fun hm => ?_⟩
      rcases chart_mem_lines_cases hT hm with ⟨a, t, ht, e⟩ | ⟨h2, hf⟩
      · exact hl.1 (e ▸ tube_mem_cube hT ht (by simp))
      · exact hl.2 ⟨hf, h2⟩
  rw [hS]
  have htop : IsPreconnected top := isPreconnected_layer (finite_range _) isPreconnected_Ioi
  refine IsPreconnected.union !₂[2, 0, 2] (.inl <| .inl <| .inl <| .inl ?_) ?_
    (IsPreconnected.union !₂[2, 0, -2] (.inl <| .inl <| .inl ?_) ?_
      (IsPreconnected.union !₂[2, -2, 0] (.inl <| .inl ?_) ?_
        (IsPreconnected.union !₂[-2, 2, 0] (.inr ?_) ?_
          (IsPreconnected.union !₂[2, 2, 0] ?_ ?_ (hhalf 0 1) (hhalf 1 1))
          (hhalf 0 (-1)))
        (hhalf 1 (-1)))
      (hhalf 2 (-1)))
    htop
  all_goals simp [half, top]
  intro a
  have h0 := abs_lt.1 (abs_footPoint_lt (a, false))
  have h1 := abs_lt.1 (abs_footPoint_lt (a, true))
  constructor <;> intro e <;> have := congrArg Prod.fst e <;> simp at this <;> linarith

/-- **Off the lines and off the straightened cap space is connected.** -/
theorem isPreconnected_diff_chart :
    IsPreconnected ((lineTubes m 0)ᶜ \ chart m ''
      (standardCube \ ⋃ a, K₀ a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1))) := by
  set T := ⋃ a, K₀ a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)
  set A := (lineTubes m 0)ᶜ \ chart m '' (standardCube \ T)
  set Out : Set Space := {q | q ∉ standardCube ∧ chart m q ∉ lineTubes m 0}
  set D : Set Space := ⋃ a, (fun v : ℂ => K₀ a (0, v)) '' (ball 0 1 \ {0})
  set R : Set Space := {x | (m : ℝ) + 2 < x 0}
  set Top : Set Space := {x | x ∉ lineTubes m 0 ∧ x 2 ∈ Ici (1 : ℝ)}
  set Bot : Set Space := {x | x ∉ lineTubes m 0 ∧ x 2 ∈ Iic (0 : ℝ)}
  -- the end discs are at the top of what lies off the cube
  have hDout : D ⊆ closure Out := by
    rintro q hq
    obtain ⟨a, v, ⟨hv, hv0⟩, rfl⟩ := mem_iUnion.1 hq
    rw [mem_ball_zero_iff] at hv
    have hcube := tube_mem_cube hT (a := a) (left_mem_Icc.2 zero_le_one) (v := v) (by linarith)
    have hnl := chart_tube_notMem hT (a := a) (left_mem_Icc.2 zero_le_one) (by linarith)
      (by simpa using hv0)
    have h1 : K₀ a (0, v) 2 = 1 := by
      rw [(hT.2.2.1 a v (by linarith)).1, coe_endPoint a false (by linarith)]
      rcases a with a | a
      · simp [ArcIndex.isTop, faceHeight]
      · exact a.elim0
    have hf : Continuous fun s : ℝ => K₀ a (0, v) + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
      by fun_prop
    refine mem_closure_of_tendsto (f := fun s : ℝ => K₀ a (0, v) + s •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · simpa using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((contDiff_chart (m := m)).continuous.comp hf
        |>.continuousAt.preimage_mem_nhds ((isClosed_lineTubes 0).isOpen_compl.mem_nhds
          (by simpa using hnl)))] with s hs hl
    rw [mem_Ioi] at hs
    refine ⟨fun hc => ?_, hl⟩
    have := (abs_le.1 hc.2.2).2
    simp [h1] at this
    linarith
  have hOut : IsPreconnected (chart m '' (Out ∪ D)) :=
    ((isPreconnected_off_cube hT).subset_closure subset_union_left
      (union_subset subset_closure hDout)).image _ contDiff_chart.continuous.continuousOn
  -- the parts are in the complement
  have hRA : R ⊆ A := fun x hx => ⟨fun ⟨p, hp⟩ => by
      have := (Complex.abs_re_le_norm (lineCoord p x)).trans hp
      have hp' : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
      simp only [R, mem_ofPred_eq] at hx
      simp [lineCoord] at this
      linarith,
    fun h => by
      obtain ⟨h01, hc, -⟩ := mem_image_chart.1 h
      have h0 := (abs_le.1 hc.1).2
      have hb : 0 ≤ crossOver (foldDepth (boxPlace x)) := Real.smoothTransition.nonneg _
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp [chartInv, unstretch, bend, boxPlace] at h0 hb
      rw [div_le_iff₀ hm] at h0
      simp only [R, mem_ofPred_eq] at hx
      linarith⟩
  have hTopA : Top ⊆ A := fun x hx => ⟨hx.1, fun h => by
    linarith [(mem_image_chart.1 h).1.2, show (1 : ℝ) ≤ x 2 from hx.2]⟩
  have hBotA : Bot ⊆ A := fun x hx => ⟨hx.1, fun h => by
    linarith [(mem_image_chart.1 h).1.1, show x 2 ≤ (0 : ℝ) from hx.2]⟩
  have hD_T : ∀ q ∈ D, q ∈ T ∧ chart m q ∉ lineTubes m 0 := fun q hq => by
    obtain ⟨a, v, ⟨hv, hv0⟩, rfl⟩ := mem_iUnion.1 hq
    exact ⟨mem_iUnion.2 ⟨a, (0, v), ⟨left_mem_Icc.2 zero_le_one, hv⟩, rfl⟩,
      chart_tube_notMem hT (left_mem_Icc.2 zero_le_one)
        (by linarith [mem_ball_zero_iff.1 hv]) (by simpa using hv0)⟩
  have hOutA : chart m '' (Out ∪ D) ⊆ A := by
    rintro x ⟨q, hq, rfl⟩
    refine ⟨hq.elim (fun h => h.2) fun h => (hD_T q h).2, ?_⟩
    rintro ⟨q', hq', e⟩
    obtain rfl := injective_chart e
    exact hq.elim (fun h => h.1 hq'.1) fun h => hq'.2 (hD_T q' h).1
  set B := ((R ∪ Top) ∪ Bot) ∪ chart m '' (Out ∪ D)
  have hBA : B ⊆ A := union_subset (union_subset (union_subset hRA hTopA) hBotA) hOutA
  have hl : ∀ z : ℝ, (!₂[(m : ℝ) + 3, 0, z] : Space) ∉ lineTubes m 0 := fun z h =>
    (hRA (show (m : ℝ) + 2 < _ by simp; norm_num)).1 h
  have hR : IsPreconnected R :=
    ((convex_Ioi ((m : ℝ) + 2)).linear_preimage
      (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) 0)).isPreconnected
  have hside : (!₂[(m : ℝ) + 3, 0, 1 / 2] : Space) ∈ chart m '' (Out ∪ D) := by
    refine ⟨chartInv m !₂[(m : ℝ) + 3, 0, 1 / 2], .inl ⟨fun hc => ?_, ?_⟩,
      chart_chartInv (by simp; norm_num)⟩
    · have h0 := (abs_le.1 hc.1).2
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hb : 0 ≤ crossOver (foldDepth (boxPlace !₂[(m : ℝ) + 3, 0, 1 / 2])) :=
        Real.smoothTransition.nonneg _
      simp [chartInv, unstretch, bend, boxPlace] at h0 hb
      rw [div_le_iff₀ hm] at h0
      linarith
    · rw [chart_chartInv (by simp; norm_num)]
      exact hl _
  have hB : IsPreconnected B :=
    IsPreconnected.union _ (Or.inl (Or.inl (show (!₂[(m : ℝ) + 3, 0, 1 / 2] : Space) ∈ R by
      simp [R]; norm_num))) hside
      (IsPreconnected.union (!₂[(m : ℝ) + 3, 0, 0] : Space) (Or.inl (by simp [R]; norm_num))
        ⟨hl 0, by simp⟩
        (IsPreconnected.union (!₂[(m : ℝ) + 3, 0, 1] : Space) (by simp [R]; norm_num)
          ⟨hl 1, by simp⟩ hR
          (isPreconnected_layer_off_lines isPreconnected_Ici))
        (isPreconnected_layer_off_lines isPreconnected_Iic)) hOut
  refine isPreconnected_of_forall (!₂[(m : ℝ) + 3, 0, 1 / 2] : Space) fun x hx => ?_
  by_cases hxB : x ∈ B
  · exact ⟨B, hBA, .inr hside, hxB, hB⟩
  -- a point of a tube
  obtain ⟨hxl, hxc⟩ := hx
  have h01 : x 2 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨not_le.1 fun h => hxB (.inl (.inr ⟨hxl, h⟩)),
      not_le.1 fun h => hxB (.inl (.inl (.inr ⟨hxl, h⟩)))⟩
  have hq : chartInv m x ∈ standardCube := by_contra fun h => hxB (.inr
    ⟨chartInv m x, .inl ⟨h, by rwa [chart_chartInv h01]⟩, chart_chartInv h01⟩)
  have hqT : chartInv m x ∈ T := by_contra fun h =>
    hxc ⟨chartInv m x, ⟨hq, h⟩, chart_chartInv h01⟩
  obtain ⟨a, ⟨t, v⟩, ⟨ht, hv⟩, e⟩ := mem_iUnion.1 hqT
  have hv0 : v ≠ 0 := fun h => hxl <| by
    subst h
    rw [← chart_chartInv (m := m) h01, ← e, ((hT.1 a).2 t ht).1, chart_bentLine]
    rw [Slots.lineTubes_zero_eq_iUnion]
    exact mem_iUnion.2 ⟨_, mem_range_self _⟩
  set P := Icc (0 : ℝ) 1 ×ˢ (ball (0 : ℂ) 1 \ {0})
  have hP : IsPreconnected (chart m '' (K₀ a '' P)) :=
    ((isPreconnected_Icc.prod isPreconnected_ball_diff).image _
      (hT.1 a).1.continuous.continuousOn).image _
      contDiff_chart.continuous.continuousOn
  have h12 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 \ {0} := by
    simp; norm_num
  refine ⟨B ∪ chart m '' (K₀ a '' P), union_subset hBA ?_, .inl (.inr hside),
    .inr ⟨_, ⟨(t, v), ⟨ht, hv, hv0⟩, e⟩, chart_chartInv h01⟩,
    IsPreconnected.union (chart m (K₀ a (0, ((1 / 2 : ℝ) : ℂ))))
      (.inr ⟨_, .inr (mem_iUnion.2 ⟨a, _, h12, rfl⟩), rfl⟩)
      ⟨_, ⟨_, ⟨left_mem_Icc.2 zero_le_one, h12⟩, rfl⟩, rfl⟩ hB hP⟩
  rintro y ⟨q, ⟨⟨s, u⟩, ⟨hs, hu, hu0⟩, rfl⟩, rfl⟩
  rw [mem_ball_zero_iff] at hu
  refine ⟨chart_tube_notMem hT hs (by linarith) (by simpa using hu0), ?_⟩
  rintro ⟨q', hq', e'⟩
  obtain rfl := injective_chart e'
  exact hq'.2 (mem_iUnion.2 ⟨a, (s, u), ⟨hs, mem_ball_zero_iff.2 hu⟩, rfl⟩)

end FiniteTypeFoundations.LineCap

end
