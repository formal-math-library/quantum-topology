/-
Discs with exact collars on the circles of turned corners.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarExact
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Gathered
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Turned
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist

/-!
# Exact collars on turned corner circles

The gathered circle of a corner turned over the row is the gathered circle of the turned discs.
A collar turned at most once round a gathered circle is carried onto it, sweeping over the corner
only rays of the free cone: the discs stay attached.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.turnedCircle`: the turned gathered circle.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.gatheredCircle_eq_turnedCircle`: it is the circle of the
  turned discs.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_exact`: discs with exact collars on it.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_turned_gathered`: turned discs, as positive as the
  old ones, with these circles as gathered circles.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PlumbedDiscs.CornerPlan

open PairTube

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The angle of `j` turns over the row, in the time of the gathered circle. -/
def gatherAngle (j : ℤ) (s : ℝ) : ℝ := 2 * Real.pi * j * P.rowTurn (cornerGather s)

/-- The gathered circle of a corner turned `j` times over the row. -/
def turnedCircle (η : ℝ) (j : ℤ) (pq : (ι × ℂ) × (ι × ℂ)) (p : ℂ × ℂ) : M :=
  P.gatheredCircle η pq (p.1, exp ((P.gatherAngle j p.1.re : ℂ) * I) * p.2)

theorem gatherAngle_add_int (j : ℤ) (s : ℝ) (n : ℤ) :
    P.gatherAngle j (s + n) = P.gatherAngle j s + 2 * Real.pi * j * n := by
  simp only [gatherAngle, cornerGather_add_int, P.rowTurn_add_int]
  ring

theorem contDiff_gatherAngle (j : ℤ) : ContDiff ℝ ∞ (P.gatherAngle j) :=
  contDiff_const.mul (P.contDiff_rowTurn.comp contDiff_cornerGather)

theorem turnedCircle_line (η : ℝ) (j : ℤ) (x : ℝ) :
    P.turnedCircle η j pq ((x : ℂ), 0) = P.gatheredCircle η pq ((x : ℂ), 0) := by
  simp [turnedCircle]

/-- **The gathered circle of the turned discs.** -/
theorem gatheredCircle_eq_turnedCircle {C' : PlumbedDiscs J M ι} (P' : C'.CornerPlan) {η : ℝ}
    {j : ℤ} (hturn : ∀ z w, P'.circle η pq (z, w) = P.circle η pq
      (z, exp ((2 * Real.pi * j * P.rowTurn z.re : ℝ) * I) * w)) :
    P'.gatheredCircle η pq = P.turnedCircle η j pq := funext fun p => by
  simp only [gatheredCircle, turnedCircle, gatherAngle, hturn, gatherPlace_re]

/-- **Turned discs and their gathered circles.**  The turned discs have the cores, boxes and filled
corners of the old ones and keep their orientation; their thin gathered circles are the turned
gathered circles. -/
theorem exists_turned_gathered [IsManifold J ∞ M] [IsManifold J 1 M]
    (ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ))))
    (o : Manifold.Orientation J M) :
    ∃ η₀ ∈ Ioc 0 P.scale, ∀ j : (ι × ℂ) × (ι × ℂ) → ℤ,
    ∃ (C' : PlumbedDiscs J M ι) (P' : C'.CornerPlan),
      (C'.pairs = C.pairs ∧ C'.sign = C.sign ∧ C'.radius = 8 * P.scale) ∧
      (P'.move = P.move ∧ P'.start = P.start ∧ P'.len = P.len ∧ P'.scale = P.scale) ∧
      (∀ i x, C'.toFun i (x, 0) = C.toFun i (x, 0)) ∧
      (C'.support = C.support ∧ P'.fins = P.fins) ∧
      (∀ i C₀, C.HasCollar i C₀ → C'.HasCollar i C₀) ∧
      (∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ < 8 * P.scale →
        C'.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) = C.toFun pq.1.1 ((pq.1.2, 0) + (a, b))) ∧
      (C.PreservesOrientation ν o → C'.PreservesOrientation ν o) ∧
      ∀ η ∈ Ioc 0 η₀, ∀ pq ∈ C.pairs, (∀ k, P'.crossCircle η k pq = P.crossCircle η k pq) ∧
        P'.gatheredCircle η pq = P.turnedCircle η (j pq) pq := by
  obtain ⟨η₀, hη₀, h⟩ := P.exists_turned
  refine ⟨η₀, hη₀, fun j => ?_⟩
  obtain ⟨C', P', ⟨hpairs, hsign, hrad⟩, hdata, hfun, hboxes, hcol, hgerm, hfins, -, hturn⟩ := h j
  have hcore : ∀ i x, C'.toFun i (x, 0) = C.toFun i (x, 0) := fun i x => by
    obtain ⟨u, -, hu⟩ := hfun i x
    rw [hu, mul_zero]
  refine ⟨C', P', ⟨hpairs, hsign, hrad⟩, hdata, hcore, ⟨by simp only [support, disc, hcore], hfins⟩,
    hcol, hboxes, fun hC i p hp => ?_, fun η hη pq hpq => ⟨(hturn η hη pq hpq).1,
      P.gatheredCircle_eq_turnedCircle P' (hturn η hη pq hpq).2⟩⟩
  have hopen := (isOpen_ball (x := (0 : ℂ)) (ε := 2)).prod
    (isOpen_ball (x := (0 : ℂ)) (ε := C'.radius))
  refine Manifold.Orientation.PreservesAt.of_isPreconnected
    ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) C'.radius)).isPreconnected
    (fun q hq => ((C'.contMDiffOn i).contMDiffAt (hopen.mem_nhds hq)).of_le (by simp))
    (fun q hq => C'.bijective_mfderiv i q hq)
    (show ((1 : ℂ), (0 : ℂ)) ∈ _ from ⟨by simp, mem_ball_self C'.radius_pos⟩) ?_ hp
  exact (hC i _ ⟨by simp, mem_ball_self C.radius_pos⟩).congr_of_eventuallyEq (hgerm i).symm

/-- Small angles give directions in the cone round the positive ray. -/
theorem cone_of_abs_lt {θ ρ : ℝ} (hρ : 0 < ρ) (hθ : |θ| < Real.pi / 4) :
    0 < (exp ((θ : ℂ) * I) * ρ).re ∧
      |(exp ((θ : ℂ) * I) * ρ).im| < (exp ((θ : ℂ) * I) * ρ).re := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hθ
  have hc : √2 / 2 < Real.cos θ := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) hθ
  have hs : |Real.sin θ| < √2 / 2 := by
    rw [← Real.sin_pi_div_four, abs_lt, ← Real.sin_neg]
    exact ⟨Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h1,
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h2⟩
  simp only [re_mul_ofReal, im_mul_ofReal, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    abs_mul, abs_of_pos hρ]
  exact ⟨mul_pos ((by positivity : (0 : ℝ) ≤ √2 / 2).trans_lt hc) hρ,
    mul_lt_mul_of_pos_right (hs.trans hc) hρ⟩

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [IsManifold J 1 M] [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

/-- **Exact collars.**  Attached discs with collars turned at most once round gathered circles
have, after a move near the circles, exact collars on the turned circles and are still attached. -/
theorem exists_exact {η : ℝ} (hη : 0 < η) (hηt : η ≤ P.scale)
    (htube : ∀ pq ∈ C.pairs, IsTube J circlePeriods (P.circle η pq))
    {κ : Type*} [Finite κ] (D : PlumbedDiscs J M κ) (e : κ → C.pairs) (he : Injective e)
    {X Y : Set M} (hXY : X ⊆ C.support ∪ P.fins ∪ Y) (hY : IsClosed Y)
    (hline : ∀ k (s : ℝ), P.gatheredCircle η (e k).1 ((s : ℂ), 0) ∉ Y)
    (hatt : D.AttachedTo X) (ho : D.PreservesOrientation ν o) (j : κ → ℤ)
    (hj : ∀ k, j k = 0 ∨ j k = 1 ∨ j k = -1)
    (hcol : ∀ k, D.HasCollar k (turnCircle (j k) (P.gatheredCircle η (e k).1)))
    {W : Set M} (hW : IsOpen W)
    (hAW : ∀ k (s : ℝ), P.gatheredCircle η (e k).1 ((s : ℂ), 0) ∈ W) :
    ∃ (D' : PlumbedDiscs J M κ) (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ W ∧ (∀ x ∉ K, Φ x = x) ∧ (∀ i p, D'.toFun i p = Φ (D.toFun i p)) ∧
      (D'.radius = D.radius ∧ D'.pairs = D.pairs ∧ D'.sign = D.sign) ∧
      D'.AttachedTo X ∧ D'.PreservesOrientation ν o ∧
      ∀ k, D'.HasCollar k (P.turnedCircle η (j k) (e k).1) := by
  have hA : ∀ k, IsTube J circlePeriods (P.gatheredCircle η (e k).1) := fun k =>
    P.isTube_gatheredCircle (htube _ (e k).2)
  set g : κ → ℝ → ℂ := fun k s => exp ((2 * Real.pi * (j k * s) : ℝ) * I) with hg
  set β : κ → ℂ → ℝ := fun k z => P.gatherAngle (j k) z.re - 2 * Real.pi * (j k * z.re) with hβ
  have hsweep : ∀ k, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ s : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      P.gatheredCircle η (e k).1 ((s : ℂ), exp ((t * β k s : ℝ) * I) * g k s * ρ) ∉ X :=
    fun k => by
    obtain ⟨r, hr, hfree⟩ :=
      P.exists_gatheredCircle_notMem_of_corner (e k).2 hη hηt (htube _ (e k).2)
    obtain ⟨r', hmem, hr' : 0 < r'⟩ :=
      (((hA k).eventually_mem hY.isOpen_compl (hline k)).and self_mem_nhdsWithin).exists
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (lt_min hr hr')).filter_mono
      nhdsWithin_le_nhds] with ρ (hρ : 0 < ρ) hρr s t ht
    set θ : ℝ := t * β k s + 2 * Real.pi * (j k * s) with hθ
    rw [show exp ((t * β k s : ℝ) * I) * g k s * (ρ : ℂ) = exp ((θ : ℂ) * I) * ρ by
      rw [hθ, hg, ← exp_add]; congr 2; push_cast; ring]
    have hn : ‖exp ((θ : ℂ) * I) * (ρ : ℂ)‖ = ρ := by
      rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg hρ.le]
    refine fun hm => ?_
    rcases hXY hm with hm | hm
    swap
    · exact hmem _ _ (by simpa using hr') (by rw [hn]; exact hρr.trans_le (min_le_right _ _)) hm
    refine hfree _ _ (by simpa using hr.le) (fun h0 => by simp [h0] at hn; linarith)
      (by rw [hn]; linarith [min_le_left r r']) (fun hc => ?_) hm
    simp only [ofReal_re] at hc
    have hs := lt_of_fract_cornerGather hc
    set n : ℤ := ⌊s⌋ + 1 with hndef
    have hrow : P.rowTurn (cornerGather s) = n := by
      rw [P.rowTurn_of_le (by linarith), floor_cornerGather, hndef]
      push_cast
      ring
    set φ : ℝ := 2 * Real.pi * j k * ((1 - t) * (s - n)) with hφ
    have hper : exp ((θ : ℂ) * I) = exp ((φ : ℂ) * I) := by
      refine exp_eq_exp_iff_exists_int.2 ⟨j k * n, ?_⟩
      rw [hθ, hφ, hβ]
      simp only [gatherAngle, ofReal_re, hrow]
      push_cast
      ring
    rw [hper]
    refine cone_of_abs_lt hρ ?_
    have hsn : |s - (n : ℝ)| < 1 / 8 := by
      rw [hndef, Int.fract] at *
      push_cast
      rw [abs_lt]
      constructor <;> linarith [Int.lt_floor_add_one s]
    have hj' : |(j k : ℝ)| ≤ 1 := by rcases hj k with h | h | h <;> simp [h]
    rw [hφ, abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    have h1 : (1 - t) * |s - (n : ℝ)| < 1 / 8 :=
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans_lt hsn
    have h2 :=
      mul_le_of_le_one_left (mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg (s - (n : ℝ)))) hj'
    nlinarith [Real.pi_pos]
  obtain ⟨D', Φ, K, hK, hKW, hΦK, hD, hrest, hatt', ho', hcol'⟩ :=
    D.exists_straighten hatt ho hA (fun k l hkl s t heq => hkl (he (Subtype.ext (by
      simp only [gatheredCircle_line] at heq
      exact (P.eq_of_loop_line (e k).2 (e l).2 heq).1))))
      (g := g) (fun k s => norm_exp_ofReal_mul_I _) (β := β)
      (fun k => ((P.contDiff_gatherAngle (j k)).comp reCLM.contDiff).sub
        (contDiff_const.mul (contDiff_const.mul reCLM.contDiff)))
      (fun k z n => by simp [hβ, P.gatherAngle_add_int]; ring) hcol hsweep hW hAW
  refine ⟨D', Φ, K, hK, hKW, hΦK, hD, hrest, hatt', ho', fun k => ?_⟩
  convert hcol' k using 2 with p
  rw [turnedCircle, hg, hβ, ← exp_add]
  congr 4
  push_cast
  ring

end DiscEmbedding.PlumbedDiscs.CornerPlan
