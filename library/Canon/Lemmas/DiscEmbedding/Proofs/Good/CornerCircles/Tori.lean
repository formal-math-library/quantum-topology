/-
Dual tori of discs on the circles of the corners.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Fins
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Gathered
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist

/-!
# Dual tori at the double points

The circle round a double point in the first sheet meets the discs and the filled corners
in itself only, and when it is thin its two kinds of pushed loops contract near the first sheet,
inside every open set holding that sheet.  So where the discs and the filled corners are
negligible, also with a closed set missing the first sheets round the double points in question,
the tori of these circles are dual to discs on the gathered circles of the corners whose open
discs miss them.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.crossCircle_mem_iff`: the circles meet what is removed in
  their zero sections only.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.isNullIn_circleTorus`: the two loops die.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.nonempty_dualTori`: the dual tori.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {W Y : Set M}

/-- An open set holding the first sheets near the double points holds thin boxes over them. -/
theorem exists_thin (hW : IsOpen W) (hsheet : ∀ pq ∈ C.pairs, ∀ a : ℂ, ‖a‖ ≤ 3 * P.scale →
      C.toFun pq.1.1 (pq.1.2 + a, 0) ∈ W) :
    ∃ r ∈ Ioc 0 P.scale, ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hev : ∀ᶠ b : ℂ in 𝓝 0, ∀ pq ∈ C.pairs, ∀ a ∈ closedBall (0 : ℂ) (3 * P.scale),
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W := by
    refine (Filter.eventually_all_finset C.pairs).2 fun pq h => ?_
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun a ha => ?_
    rw [mem_closedBall_zero_iff] at ha
    refine ContinuousAt.preimage_mem_nhds
      (f := fun u : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + (u.2, u.1))) ?_
      (hW.mem_nhds (by simpa using hsheet pq h a ha))
    refine ContinuousAt.comp ((C.contMDiffOn pq.1.1).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (P.box_subset_domain h ?_))) (by fun_prop)
    exact max_lt (show ‖a‖ < _ by linarith) (by simpa using ht)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min (δ / 2) P.scale, ⟨lt_min (half_pos hδ) ht, min_le_right _ _⟩,
    fun pq h a b ha hb => hball b ?_ pq h a (mem_closedBall_zero_iff.2 ha)⟩
  rw [mem_ball_zero_iff]
  linarith [min_le_left (δ / 2) P.scale]

variable {r : ℝ}

/-- Thin box points away from the centre and off the first sheet are left. -/
theorem thin_mem_diff (hthin : ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W)
    (hY : ∀ a b : ℂ, P.scale < ‖a‖ → ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∉ Y)
    (hr : r ≤ P.scale) (h : pq ∈ C.pairs) {a b : ℂ} (ha : P.scale < ‖a‖)
    (ha' : ‖a‖ ≤ 3 * P.scale) (hb : ‖b‖ ≤ r) (hb0 : b ≠ 0) :
    C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W \ (C.support ∪ P.fins ∪ Y) := by
  have ht := P.scale_pos.1
  exact ⟨hthin pq h a b ha' hb, fun hm => hm.elim
    (P.box_notMem h ha (by linarith) (by linarith) hb0) (hY a b ha ha' hb)⟩

/-- **Thin circles round the double points meet what is removed in their zero sections only.** -/
theorem crossCircle_mem_iff (hthin : ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W)
    (hY : ∀ a b : ℂ, P.scale < ‖a‖ → ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∉ Y)
    (hr : r ≤ P.scale) (h : pq ∈ C.pairs) {η δ : ℝ} (hη : 0 < η) (hηt : η ≤ P.scale)
    (hδ : ∀ x : ℂ, ‖x‖ < δ → ‖OpenPartialHomeomorph.univBall (0 : ℂ) η x‖ ≤ r) (j : ℤ) (z : ℂ)
    {w : ℂ} (hw : ‖w‖ < δ) :
    P.crossCircle η j pq (z, w) ∈ W \ (C.support ∪ P.fins ∪ Y) ↔ w ≠ 0 := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  obtain ⟨a, b, he, ha, ha', hb, hbn, hb0⟩ :=
    P.exists_crossCircle_box (pq := pq) hη hηt j z w
  rw [he]
  refine ⟨fun hm hw0 => hm.2 (Or.inl (Or.inl ?_)),
    fun hw0 => P.thin_mem_diff hthin hY hr h ha ha'.le
      (hbn ▸ hδ _ (by rwa [norm_mul, norm_circlePoint, one_mul])) fun e => hw0 (hb0.1 e)⟩
  rw [hb0.2 hw0]
  exact mem_support_of_fst h (by linarith)

/-- A thin loop away from the centre and off the first sheet dies off what is negligible. -/
theorem isNullIn_of_thin (hthin : ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W)
    (hY : ∀ a b : ℂ, P.scale < ‖a‖ → ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∉ Y)
    (hr : r ∈ Ioc 0 P.scale) (hneg : IsNegligible W (C.support ∪ P.fins ∪ Y))
    (h : pq ∈ C.pairs) (β : C(Circle, ℂ × ℂ))
    (hβ : ∀ x, P.scale < ‖(β x).1‖ ∧ ‖(β x).1‖ ≤ 3 * P.scale ∧ ‖(β x).2‖ ≤ r ∧ (β x).2 ≠ 0)
    {R : ℂ × ℂ → M} {c d w : ℂ}
    (hR : ∀ s : ℝ,
      R (c + s * d, w) = C.toFun pq.1.1 ((pq.1.2, 0) + β (Circle.exp (2 * Real.pi * s)))) :
    IsNullIn (W \ (C.support ∪ P.fins ∪ Y)) R c d w := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hc : ContinuousOn (fun q : ℂ × ℂ => C.toFun pq.1.1 ((pq.1.2, 0) + q))
      (closedBall 0 (3 * P.scale) ×ˢ closedBall 0 r) := by
    refine (C.contMDiffOn pq.1.1).continuousOn.comp (by fun_prop) fun q hq => ?_
    obtain ⟨h1, h2⟩ := hq
    rw [mem_closedBall_zero_iff] at h1 h2
    exact P.box_subset_domain h (max_lt (by linarith) (by linarith [hr.2]))
  have hmem : ∀ (u : unitInterval) (x : Circle),
      (1 - (u : ℝ)) • β x ∈ closedBall (0 : ℂ) (3 * P.scale) ×ˢ closedBall (0 : ℂ) r :=
    fun u x => by
    obtain ⟨-, h1, h2, -⟩ := hβ x
    have h3 : ∀ {y : ℂ} {s : ℝ}, ‖y‖ ≤ s → ‖(1 - (u : ℝ)) • y‖ ≤ s := fun hy => by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 u.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [u.2.1])).trans hy
    exact ⟨mem_closedBall_zero_iff.2 (h3 h1), mem_closedBall_zero_iff.2 (h3 h2)⟩
  let γ : C(Circle, ↥(W \ (C.support ∪ P.fins ∪ Y))) :=
    { toFun := fun x => ⟨C.toFun pq.1.1 ((pq.1.2, 0) + β x),
        P.thin_mem_diff hthin hY hr.2 h (hβ x).1 (hβ x).2.1 (hβ x).2.2.1 (hβ x).2.2.2⟩
      continuous_toFun := Continuous.subtype_mk (hc.comp_continuous β.continuous fun x =>
        ⟨mem_closedBall_zero_iff.2 (hβ x).2.1, mem_closedBall_zero_iff.2 (hβ x).2.2.1⟩) _ }
  let F : C(↥unitInterval × Circle, ↥W) :=
    { toFun := fun q => ⟨C.toFun pq.1.1 ((pq.1.2, 0) + (1 - (q.1 : ℝ)) • β q.2),
        hthin pq h _ _ (mem_closedBall_zero_iff.1 (hmem q.1 q.2).1)
          (mem_closedBall_zero_iff.1 (hmem q.1 q.2).2)⟩
      continuous_toFun := Continuous.subtype_mk (hc.comp_continuous
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (β.continuous.comp continuous_snd)) fun q => hmem q.1 q.2) _ }
  have h0 : C.toFun pq.1.1 ((pq.1.2, 0) + (0, 0)) ∈ W :=
    hthin pq h 0 0 (by rw [norm_zero]; linarith) (by rw [norm_zero]; exact hr.1.le)
  have hnull : ((ContinuousMap.inclusion
      (sdiff_subset : W \ (C.support ∪ P.fins ∪ Y) ⊆ W)).comp γ).Nullhomotopic :=
    ⟨⟨_, h0⟩, ⟨{
      toContinuousMap := F
      map_zero_left := fun x => by
        refine Subtype.ext ?_
        show C.toFun pq.1.1 (_ + (1 - ((0 : unitInterval) : ℝ)) • β x) = C.toFun pq.1.1 (_ + β x)
        rw [Set.Icc.coe_zero, sub_zero, one_smul]
      map_one_left := fun x => by
        refine Subtype.ext ?_
        show C.toFun pq.1.1 (_ + (1 - ((1 : unitInterval) : ℝ)) • β x) =
          C.toFun pq.1.1 (_ + (0, 0))
        rw [Set.Icc.coe_one, sub_self, zero_smul]
        rfl }⟩⟩
  exact ⟨γ, fun s => (hR s).symm, hneg γ hnull⟩

/-- **The two loops of the torus of a thin circle round a double point die.** -/
theorem isNullIn_circleTorus (hthin : ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W)
    (hY : ∀ a b : ℂ, P.scale < ‖a‖ → ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∉ Y)
    (hr : r ∈ Ioc 0 P.scale) (hneg : IsNegligible W (C.support ∪ P.fins ∪ Y))
    (h : pq ∈ C.pairs) {η δ ε : ℝ}
    (hδ : ∀ x : ℂ, ‖x‖ < δ → ‖OpenPartialHomeomorph.univBall (0 : ℂ) η x‖ ≤ r)
    (hε : ε ≠ 0) (hεδ : |ε| < δ) (j : ℤ) :
    IsNullIn (W \ (C.support ∪ P.fins ∪ Y)) (circleTorus (P.crossCircle η j pq) ε) (I / 2) 1 0 ∧
      IsNullIn (W \ (C.support ∪ P.fins ∪ Y))
        (circleTorus (P.crossCircle η j pq) ε) (1 / 2) I 0 := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  set v : ℂ → ℂ := fun x =>
    (starRingEnd ℂ) ((starRingEnd ℂ) cornerPhase * OpenPartialHomeomorph.univBall (0 : ℂ) η x)
  have hv : ∀ x : ℂ, ‖x‖ = 1 → ‖v ((ε : ℂ) * x)‖ ≤ r ∧ v ((ε : ℂ) * x) ≠ 0 := fun x hx => by
    refine ⟨?_, fun h0 => ?_⟩
    · rw [norm_fibre]
      exact hδ _ (by rwa [norm_mul, hx, mul_one, norm_real, Real.norm_eq_abs])
    · simp [v, cornerPhase_ne_zero] at h0
      have := univBall_injective (0 : ℂ) η
        (h0.trans (OpenPartialHomeomorph.univBall_apply_zero _ _).symm)
      exact mul_ne_zero (ofReal_ne_zero.2 hε) (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))
        this
  have hvc : Continuous v := continuous_conj.comp
    (continuous_const.mul (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).continuous)
  have ha : ∀ x : ℂ, ‖x‖ = 1 → P.scale < ‖((2 * P.scale : ℝ) : ℂ) * x‖ ∧
      ‖((2 * P.scale : ℝ) : ℂ) * x‖ ≤ 3 * P.scale := fun x hx => by
    rw [norm_mul, hx, norm_real, Real.norm_of_nonneg (by linarith), mul_one]
    constructor <;> linarith
  have hturn : P.crossTurn η j 0 = 0 := by
    simp [crossTurn, OpenPartialHomeomorph.univBall_apply_zero]
  have hcp : circlePoint 0 = 1 := circlePoint_eq_one_iff.2 ⟨0, by simp⟩
  have key : ∀ (x : ℝ) (y : ℂ), P.crossCircle η j pq ((x : ℂ), y) = C.toFun pq.1.1 ((pq.1.2, 0) +
      (((2 * P.scale : ℝ) : ℂ) * circlePoint x, v y)) := fun x y => by
    simp [crossCircle, bandCircle, crossMap, crossPlace, polarPoint, hturn, hcp, v,
      OpenPartialHomeomorph.univBall_apply_zero]
  constructor
  · refine P.isNullIn_of_thin hthin hY hr hneg h
      ⟨fun x => (((2 * P.scale : ℝ) : ℂ) * (x : ℂ), v ((ε : ℂ) * circlePoint (1 / 2))),
        by fun_prop⟩ (fun x => ?_) fun s => ?_
    · exact ⟨(ha _ (Circle.norm_coe x)).1, (ha _ (Circle.norm_coe x)).2,
        hv _ (norm_circlePoint _)⟩
    · rw [IsTube.circleTorus_apply_zero, key]
      simp [circlePoint, Circle.coe_exp]
  · refine P.isNullIn_of_thin hthin hY hr hneg h
      ⟨fun x => (((2 * P.scale : ℝ) : ℂ) * circlePoint (1 / 2), v ((ε : ℂ) * (x : ℂ))),
        by fun_prop⟩ (fun x => ?_) fun s => ?_
    · exact ⟨(ha _ (norm_circlePoint _)).1, (ha _ (norm_circlePoint _)).2,
        hv _ (Circle.norm_coe x)⟩
    · rw [IsTube.circleTorus_apply_zero, key]
      simp [circlePoint, Circle.coe_exp]

/-- A time whose place beside the crossing is within a width is within a sixteenth. -/
theorem abs_le_of_place {η s : ℝ} (hηt : 4 * η ≤ P.scale) (hs : |4 * P.scale * s| < η) :
    |s| ≤ 1 / 16 := by
  have ht := P.scale_pos.1
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 4 * P.scale)] at hs
  nlinarith [abs_nonneg s]

variable [T2Space M]

/-- Near a circle round a double point a disc on a circle of a corner whose open disc misses these
circles is the positive normal ray over the crossing. -/
theorem eventually_crossCircle_eq_disc {η : ℝ} (hη : 0 < η) (hηt : 4 * η ≤ P.scale)
    {κ : Type*} (D : PlumbedDiscs J M κ) (e : κ → C.pairs) (he : Injective e) (j : κ → ℤ)
    (htube : ∀ i, IsTube J circlePeriods (P.crossCircle η (j i) (e i).1))
    (hcollar : ∀ i, D.HasCollar i (turnCircle (j i) (P.gatheredCircle η (e i).1)))
    (hmiss : ∀ i k, ∀ x : ℂ, ‖x‖ < 1 → ∀ s : ℝ,
      D.toFun i (x, 0) ≠ P.crossMap (e k).1 ((s : ℂ), 0)) (k i : κ) :
    ∀ᶠ q : ℝ × ℂ in 𝓝 0, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      P.crossCircle η (j k) (e k).1 (⟨y.1, q.1⟩, q.2) = D.toFun i (y.2, 0) →
        k = i ∧ (∃ n : ℤ, y.1 = n) ∧ q.2.im = 0 ∧ 0 ≤ q.2.re := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  refine ((isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
    (P := fun (q : ℝ × ℂ) (y : ℝ × ℂ) => ‖y.2‖ ≤ 1 →
      P.crossCircle η (j k) (e k).1 (⟨y.1, q.1⟩, q.2) = D.toFun i (y.2, 0) →
        k = i ∧ (∃ n : ℤ, y.1 = n) ∧ q.2.im = 0 ∧ 0 ≤ q.2.re)
    fun y hy => ?_).mono fun q h y hy => h y hy (mem_closedBall_zero_iff.1 hy.2)
  obtain ⟨θ, x⟩ := y
  obtain ⟨-, hx⟩ := hy
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
  set B := P.crossCircle η (j k) (e k).1
  have hBc : Continuous fun u : (ℝ × ℂ) × (ℝ × ℂ) => B (⟨u.2.1, u.1.1⟩, u.1.2) :=
    (htube k).contMDiff.continuous.comp ((Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_fst))
  have hDc : ContinuousAt (fun u : (ℝ × ℂ) × (ℝ × ℂ) => D.toFun i (u.2.2, 0))
      ((0, 0), (θ, x)) :=
    ContinuousAt.comp (g := D.toFun i) ((D.contMDiffOn i).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 (hx1.trans_lt one_lt_two), mem_ball_self D.radius_pos⟩))
      ((continuous_snd.comp continuous_snd).prodMk continuous_const).continuousAt
  by_cases hne : B ((θ : ℂ), 0) = D.toFun i (x, 0)
  swap
  · filter_upwards [((hBc.continuousAt (x := ((0, 0), (θ, x)))).prodMk hDc).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds (x := (B (⟨θ, 0⟩, 0), D.toFun i (x, 0)))
        (by simpa [show (⟨θ, 0⟩ : ℂ) = (θ : ℂ) from rfl] using hne))] with u hu
    exact fun _ he' => absurd he' hu
  have hxn : ‖x‖ = 1 := hx1.antisymm (not_lt.1 fun hlt => hmiss i k x hlt θ
    (by rw [← hne]; exact P.crossCircle_line η (j k) θ))
  obtain ⟨δ, hδ, hcol⟩ := hcollar i
  have hrep : ∀ u : ℂ, u = (‖u‖ : ℝ) * exp ((2 * Real.pi * (arg u / (2 * Real.pi)) : ℝ) * I) :=
    fun u => by
      rw [show 2 * Real.pi * (arg u / (2 * Real.pi)) = arg u by field_simp]
      exact (norm_mul_exp_arg_mul_I u).symm
  have hdisc : ∀ u : ℂ, |1 - ‖u‖| < δ → D.toFun i (u, 0) =
      P.gatheredCircle η (e i).1 (((arg u / (2 * Real.pi) : ℝ) : ℂ),
        circlePoint ((j i : ℝ) * (arg u / (2 * Real.pi))) * ((1 - ‖u‖ : ℝ) : ℂ)) := fun u hu => by
    have h1 := hcol (arg u / (2 * Real.pi)) (1 - ‖u‖) 0 hu (by simpa using hδ)
    rw [sub_sub_cancel, ← hrep] at h1
    exact h1
  have hd := hdisc x (by simpa [hxn] using hδ)
  rw [hxn, sub_self, ofReal_zero, mul_zero, P.gatheredCircle_line, ← hne,
    show B ((θ : ℂ), 0) = _ from P.crossCircle_line η (j k) θ] at hd
  obtain ⟨hki, ⟨n, hn⟩, -⟩ := P.eq_of_loop_line_eq_crossMap (e i).2 (e k).2 hd.symm
  replace hn : arg x / (2 * Real.pi) = n :=
    strictMono_cornerGather.injective (hn.trans (cornerGather_intCast n).symm)
  obtain rfl : k = i := he (Subtype.ext hki.symm)
  have harg : arg x = 0 := by
    have h1 := neg_pi_lt_arg x
    have h2 := arg_le_pi x
    rw [div_eq_iff (by positivity)] at hn
    have h3 : n = 0 := by
      have h4 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
      have h5 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h4' : (-1 : ℤ) < n := by exact_mod_cast h4
      have h5' : n < (1 : ℤ) := by exact_mod_cast h5
      omega
    simp [h3] at hn
    exact hn
  have hslit : x ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]
    exact ⟨by rw [harg]; exact Real.pi_pos.ne, norm_ne_zero_iff.1 (by simp [hxn])⟩
  have hu2 : Continuous fun u : (ℝ × ℂ) × (ℝ × ℂ) => u.2.2 := continuous_snd.comp continuous_snd
  have e1 : ∀ᶠ u : (ℝ × ℂ) × (ℝ × ℂ) in 𝓝 ((0, 0), (θ, x)), |1 - ‖u.2.2‖| < δ :=
    ((continuous_abs.comp (continuous_const.sub hu2.norm)).tendsto' _ (0 : ℝ)
      (by simp [hxn])).eventually_lt_const hδ
  have e2 : ∀ᶠ u : (ℝ × ℂ) × (ℝ × ℂ) in 𝓝 ((0, 0), (θ, x)),
      |4 * P.scale * (arg u.2.2 / (2 * Real.pi))| < η := by
    have hc : ContinuousAt (fun u : (ℝ × ℂ) × (ℝ × ℂ) =>
        |4 * P.scale * (arg u.2.2 / (2 * Real.pi))|) ((0, 0), (θ, x)) :=
      ((((continuousAt_arg hslit).comp_of_eq hu2.continuousAt rfl).div_const _).const_mul _).abs
    exact hc.eventually_lt continuousAt_const (by simp [harg, hη])
  filter_upwards [e1, e2] with u hu1 hu3 huy heq
  obtain ⟨t, -, ht'⟩ := P.exists_crossCircle_eq (e k).2 hη hηt (j k) hu3
  rw [hdisc _ hu1, P.gatheredCircle_eq_circle η (n := 0) (by
    simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      using P.abs_le_of_place hηt hu3), ht', (htube k).eq_iff] at heq
  obtain ⟨h1, h2⟩ := heq
  obtain ⟨m, hm⟩ := mem_circlePeriods.1 h2
  have hre := congrArg Complex.re hm
  simp at hre
  refine ⟨rfl, ⟨-m, by simp; linarith⟩, by rw [h1]; simp, ?_⟩
  rw [h1, ofReal_re, sub_nonneg]
  exact huy

/-- **The dual tori.**  Discs on gathered circles of corners, each turned some number of times,
whose open discs miss the circles round the double points have dual tori in every open set holding
the first sheets near the double points, off the discs, the filled corners and any closed set
missing the first sheets round their double points, if these are negligible. -/
theorem nonempty_dualTori [Finite ι] (hW : IsOpen W) (hWi : W ⊆ J.interior M)
    (hsheet : ∀ pq ∈ C.pairs, ∀ a : ℂ, ‖a‖ ≤ 3 * P.scale → C.toFun pq.1.1 (pq.1.2 + a, 0) ∈ W)
    {κ : Type*} [Finite κ] (D : PlumbedDiscs J M κ) (e : κ → C.pairs) (he : Injective e)
    (hYc : IsClosed Y) (hY : ∀ i, ∀ a : ℂ, P.scale ≤ ‖a‖ → ‖a‖ ≤ 3 * P.scale →
      C.toFun (e i).1.1.1 ((e i).1.1.2 + a, 0) ∉ Y)
    (hneg : IsNegligible W (C.support ∪ P.fins ∪ Y)) {η : ℝ} (hη : 0 < η) (hηt : 4 * η ≤ P.scale)
    (j : κ → ℤ) (htube : ∀ i, IsTube J circlePeriods (P.crossCircle η (j i) (e i).1))
    (hcollar : ∀ i, D.HasCollar i (turnCircle (j i) (P.gatheredCircle η (e i).1)))
    (hmiss : ∀ i k, ∀ x : ℂ, ‖x‖ < 1 → ∀ s : ℝ,
      D.toFun i (x, 0) ≠ P.crossMap (e k).1 ((s : ℂ), 0)) :
    Nonempty (DualTori J (W \ (C.support ∪ P.fins ∪ Y))ᶜ D) := by
  obtain ⟨ht, htr, -⟩ := P.scale_pos
  have hη' : η ≤ P.scale := by linarith
  obtain ⟨r₁, hr₁, hthin₁⟩ := P.exists_thin hW hsheet
  have hevY : ∀ᶠ b : ℂ in 𝓝 0, ∀ i, ∀ a ∈ {a : ℂ | P.scale ≤ ‖a‖ ∧ ‖a‖ ≤ 3 * P.scale},
      C.toFun (e i).1.1.1 (((e i).1.1.2, 0) + (a, b)) ∉ Y := by
    refine eventually_all.2 fun i => IsCompact.eventually_forall_of_forall_eventually ?_ ?_
    · exact (isCompact_closedBall (0 : ℂ) (3 * P.scale)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun a ha => mem_closedBall_zero_iff.2 ha.2
    · intro a ha
      refine ContinuousAt.preimage_mem_nhds
        (f := fun u : ℂ × ℂ => C.toFun (e i).1.1.1 (((e i).1.1.2, 0) + (u.2, u.1))) ?_
        (hYc.isOpen_compl.mem_nhds (by simpa using hY i a ha.1 ha.2))
      refine ContinuousAt.comp ((C.contMDiffOn (e i).1.1.1).continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds (P.box_subset_domain (e i).2 ?_))) (by fun_prop)
      exact max_lt (show ‖a‖ < _ by linarith [ha.2]) (by simpa using ht)
  obtain ⟨r₂, hr₂, hthin₂⟩ := Metric.eventually_nhds_iff_ball.1 hevY
  set r := min r₁ (r₂ / 2) with hrdef
  have hr : r ∈ Ioc 0 P.scale :=
    ⟨lt_min hr₁.1 (half_pos hr₂), (min_le_left _ _).trans hr₁.2⟩
  have hthin : ∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) ∈ W := fun pq h a b ha hb =>
    hthin₁ pq h a b ha (hb.trans (min_le_left _ _))
  have hYr : ∀ i, ∀ a b : ℂ, P.scale < ‖a‖ → ‖a‖ ≤ 3 * P.scale → ‖b‖ ≤ r →
      C.toFun (e i).1.1.1 (((e i).1.1.2, 0) + (a, b)) ∉ Y := fun i a b ha ha' hb =>
    hthin₂ b (by rw [mem_ball_zero_iff]; linarith [min_le_right r₁ (r₂ / 2)]) i a ⟨ha.le, ha'⟩
  obtain ⟨δ₃, hδ₃, hsmall⟩ : ∃ d > 0, ∀ x : ℂ, ‖x‖ < d →
      ‖OpenPartialHomeomorph.univBall (0 : ℂ) η x‖ ≤ r := by
    obtain ⟨d, hd, hx⟩ := Metric.eventually_nhds_iff_ball.1
      (((((OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞)) (c := (0 : ℂ))
        (r := η)).continuous).norm).tendsto' 0 0
          (by simp [OpenPartialHomeomorph.univBall_apply_zero])).eventually_le_const hr.1)
    exact ⟨d, hd, fun x h => hx x (mem_ball_zero_iff.2 h)⟩
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 0, ∀ k i, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1,
      P.crossCircle η (j k) (e k).1 (⟨y.1, q.1⟩, q.2) = D.toFun i (y.2, 0) →
        k = i ∧ (∃ n : ℤ, y.1 = n) ∧ q.2.im = 0 ∧ 0 ≤ q.2.re :=
    eventually_all.2 fun k => eventually_all.2 fun i =>
      P.eventually_crossCircle_eq_disc hη hηt D e he j htube hcollar hmiss k i
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  choose δc hδc hcol using hcollar
  obtain ⟨δ₂, hδ₂, hle⟩ : ∃ d > 0, ∀ i, d ≤ δc i :=
    ((eventually_all.2 fun i => eventually_le_nhds (hδc i)).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists.elim
      fun d hd => ⟨d, hd.2, hd.1⟩
  have hWY : J.interior M \ (W \ (C.support ∪ P.fins ∪ Y))ᶜ = W \ (C.support ∪ P.fins ∪ Y) := by
    rw [Set.sdiff_compl]
    exact inter_eq_right.2 (sdiff_subset.trans hWi)
  set δ := min (min δ₁ δ₂) (min δ₃ 1) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ one_pos)
  have hδδ₃ : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ₃ : |δ / 2| < δ₃ := by rw [abs_of_pos (half_pos hδ0)]; linarith
  refine (exists_dualTori_of_circles (fun i => P.crossCircle η (j i) (e i).1) htube hδ0
    (fun i k hik z w z' w' _ _ _ _ => ?_) (fun i z w _ hw => ?_) (fun k i z w hz hw hm => ?_)
    (fun i t ρ _ hρ hρδ => ?_) (fun i => ⟨δ / 2, ⟨half_pos hδ0, half_lt_self hδ0⟩, ?_⟩)
    (fun i => ⟨δ / 2, ⟨half_pos hδ0, half_lt_self hδ0⟩, ?_⟩)).nonempty
  · obtain ⟨a, b, e1, -, ha, hb, -, -⟩ :=
      P.exists_crossCircle_box (pq := (e i).1) hη hη' (j i) z w
    obtain ⟨a', b', e2, -, ha', hb', -, -⟩ :=
      P.exists_crossCircle_box (pq := (e k).1) hη hη' (j k) z' w'
    rw [e1, e2, Prod.mk_add_mk, zero_add, Prod.mk_add_mk, zero_add]
    exact box_ne_box (e i).2 (e k).2 (fun h => hik (he (Subtype.ext h))) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · rw [mem_compl_iff, P.crossCircle_mem_iff hthin (hYr i) hr.2 (e i).2 hη hη' hsmall (j i) z
      (hw.trans_le hδδ₃), not_not]
  · obtain ⟨x, hx, hxe⟩ := hm
    have hq : ((z.im, w) : ℝ × ℂ) ∈ ball 0 δ₁ := by
      rw [mem_ball_zero_iff]
      exact max_lt
        (by rw [Real.norm_eq_abs]; linarith [min_le_left (min δ₁ δ₂) (min δ₃ 1), min_le_left δ₁ δ₂])
        (by linarith [min_le_left (min δ₁ δ₂) (min δ₃ 1), min_le_left δ₁ δ₂])
    have hper : P.crossCircle η (j k) (e k).1 (⟨Int.fract z.re, z.im⟩, w) =
        P.crossCircle η (j k) (e k).1 (z, w) := by
      refine ((htube k).eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨⌊z.re⌋, ?_⟩⟩
      exact Complex.ext (by simp) (by simp)
    obtain ⟨hki, ⟨n, hn⟩, him, hre⟩ := hball _ hq k i (Int.fract z.re, x)
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hx⟩ (hper.trans hxe.symm)
    exact ⟨hki, ⟨n + ⌊z.re⌋, by
      have := Int.fract_add_floor z.re
      push_cast
      linarith⟩, him, hre⟩
  · set s := OpenPartialHomeomorph.univBall (0 : ℝ) η t / (4 * P.scale) with hs
    have hu : 4 * P.scale * s = OpenPartialHomeomorph.univBall (0 : ℝ) η t := by
      rw [hs]; field_simp
    obtain ⟨t', ht', hB⟩ := P.exists_crossCircle_eq (e i).2 hη hηt (j i) (s := s) (by
      rw [hu]; simpa using univBall_mem_ball (0 : ℝ) hη t)
    obtain rfl : t' = t := univBall_injective (0 : ℝ) η (ht'.trans hu)
    have hs16 : |s| ≤ 1 / 16 := P.abs_le_of_place hηt (s := s) (by
      rw [hu]; simpa using univBall_mem_ball (0 : ℝ) hη t')
    have hρ' : ρ < δc i ∧ ρ < 1 := ⟨by
      linarith [hle i, min_le_left (min δ₁ δ₂) (min δ₃ 1), min_le_right δ₁ δ₂],
      by linarith [min_le_right (min δ₁ δ₂) (min δ₃ 1), min_le_right δ₃ 1]⟩
    refine ⟨((1 - ρ : ℝ) : ℂ) * exp ((2 * Real.pi * s : ℝ) * I), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [hρ'.2])]
      linarith
    · refine (hcol i s ρ 0 (by rw [abs_of_pos hρ]; exact hρ'.1) (by simpa using hδc i)).trans ?_
      exact (P.gatheredCircle_eq_circle η (n := 0) (by simpa using hs16)).trans (hB ρ)
  · rw [hWY]
    exact (P.isNullIn_circleTorus hthin (hYr i) hr hneg (e i).2 hsmall (half_pos hδ0).ne'
      hεδ₃ (j i)).1
  · rw [hWY]
    exact (P.isNullIn_circleTorus hthin (hYr i) hr hneg (e i).2 hsmall (half_pos hδ0).ne'
      hεδ₃ (j i)).2

end DiscEmbedding.PlumbedDiscs.CornerPlan
