/-
A marking by an arc that ends on the singular line.
-/
import Canon.InstantonFloer.Webs.Bifold.Sanity
import Canon.Lemmas.GaugeAnalysis.Marking.LinePairs
import Canon.Lemmas.TopManifold.FullDimensionClopen

/-!
# A marking by an arc that ends on the singular line

Along a singular line the fibre of a bundle makes a half turn.  Off this line and a half-line that
begins on it at right angles the bundle has a lift to `SU(2)` with monodromy `-1` around the
half-line: in the double covering `(t, z) ↦ (t, z²)` it is the lift of the trivial bundle off two
lines that cross.  So the half-line marks the bundle.

## Main results

* `InstantonWeb.ArcMarking.isMarking_of_eq`: a marking is one for all data that agree off the
  singular set.
* `InstantonWeb.ArcMarking.exists_markedConnection_ray`: the marking by the half-line.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Complex InstantonWeb.FlatModel InstantonWeb.BifoldSanity GaugeAnalysis.Marking

noncomputable section

namespace InstantonWeb.ArcMarking

/-- A marking is one for all data that agree off the singular set. -/
theorem isMarking_of_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U U' w w' R : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
    {L : SpinLift P R} (hU : U \ S = U' \ S) (hw : (w ∩ U) \ S = (w' ∩ U') \ S)
    (h : L.IsMarking U w) : L.IsMarking U' w' := by
  have hw' : ∀ x ∈ U \ S, x ∈ w ↔ x ∈ w' := fun x hx => by
    have hx' := hU ▸ hx
    have e := Set.ext_iff.1 hw x
    exact ⟨fun h => (e.1 ⟨⟨h, hx.1⟩, hx.2⟩).1.1, fun h => (e.2 ⟨⟨h, hx'.1⟩, hx'.2⟩).1.1⟩
  refine ⟨h.1.trans ?_, fun m hm => ?_⟩
  · rw [← sdiff_sdiff, ← sdiff_sdiff, ← hU]
    exact Set.ext fun x => and_congr_right fun hx => not_congr (hw' x hx)
  · obtain ⟨⟨hV, k, hk, hf⟩, h'⟩ := h.2 m (hw ▸ hm)
    obtain ⟨W, hWV, hW, hmW⟩ := mem_nhds_iff.1 hV
    refine ⟨⟨hU ▸ hV, k, hk, hf.of_inter_eq hW hmW (Set.ext fun x => ⟨fun hx =>
      ⟨(hw' x (hWV hx.2)).1 hx.1, hx.2⟩, fun hx => ⟨(hw' x (hWV hx.2)).2 hx.1, hx.2⟩⟩)⟩,
      fun N hN hmN hNU L' => ?_⟩
    rw [show N \ w' = N \ w from Set.ext fun x => and_congr_right fun hx =>
      not_congr (hw' x (hU ▸ hNU hx)).symm]
    exact h' N hN hmN (hU ▸ hNU) L'

attribute [local simp] unitI_re unitI_imI unitI_imJ unitI_imK

/-- The half-line that begins at the origin of the singular line, at right angles to it. -/
def ray : Set (Coord 3) := {p | p 0 = 0 ∧ p 2 = 0 ∧ 0 ≤ p 1}

theorem unitI_mul_self : unitI * unitI = -1 := by
  ext <;> simp

theorem quarterSlit_ne : quarterSlit 1 ≠ quarterSlit (-1) := fun h => by
  have h1 : pt 1 1 0 ∈ quarterSlit (-1) := h ▸ Or.inr (by simp)
  simp [quarterSlit] at h1
  linarith

theorem heightSign_eq (x : Coord 3) : heightSign x = 1 ∨ heightSign x = -1 := by
  unfold heightSign
  split_ifs <;> simp

theorem heightSign_turn {x : Coord 3} (hx : x 2 ≠ 0) :
    heightSign (signAct turn x) = -heightSign x := by
  rcases hx.lt_or_gt with h | h <;> simp [heightSign, signAct_turn, h, h.le, not_lt.2]

open Classical in
/-- The change of frames from one piece to another at a point. -/
def sign (p q : Unit × Set (Coord 3)) (x : Coord 3) : ℍ[ℝ] :=
  if p = q then 1 else heightSign x

open Classical in
/-- The change of frames from a point of one piece to the point of another that differs from it by
the half turn. -/
def half (p q : Unit × Set (Coord 3)) (x : Coord 3) : ℍ[ℝ] :=
  (if p.2 = quarterSlit 1 then 1 else -1) * (if p = q then -heightSign x else 1) * unitI

open Classical in
/-- The change of frames between two points over one point. -/
def change (p q : Unit × Set (Coord 3)) (x y : Coord 3) : ℍ[ℝ] :=
  if y = x then sign p q x else half p q x

theorem signAct_turn_ne {x : Coord 3} (h : ¬ (x 1 = 0 ∧ x 2 = 0)) : signAct turn x ≠ x := fun e =>
  h ⟨by have := congrArg (fun y : Coord 3 => y 1) e; simp [turn] at this; linarith,
    by have := congrArg (fun y : Coord 3 => y 2) e; simp [turn] at this; linarith⟩

theorem eventually_signAct_turn_ne {x : Coord 3} (h : ¬ (x 1 = 0 ∧ x 2 = 0)) :
    ∀ᶠ t in 𝓝 x, signAct turn t ≠ t := by
  have hc : ∀ k : Fin 3, ContinuousAt (fun t : Coord 3 => t k) x := fun k =>
    (PiLp.continuous_apply 2 _ k).continuousAt
  rcases not_and_or.1 h with h | h
  · filter_upwards [(hc 1).eventually_ne h] with t ht using signAct_turn_ne fun h => ht h.1
  · filter_upwards [(hc 2).eventually_ne h] with t ht using signAct_turn_ne fun h => ht h.2

theorem change_comp {p q o : Unit × Set (Coord 3)}
    (hp : p ∈ ({((), quarterSlit 1), ((), quarterSlit (-1))} : Set (Unit × Set (Coord 3))))
    (hq : q ∈ ({((), quarterSlit 1), ((), quarterSlit (-1))} : Set (Unit × Set (Coord 3))))
    (ho : o ∈ ({((), quarterSlit 1), ((), quarterSlit (-1))} : Set (Unit × Set (Coord 3))))
    {x y z : Coord 3} (hx : x ∈ p.2) (hy : y ∈ q.2) (hz : z ∈ o.2) (h1 : square x = square y)
    (h2 : square y = square z) : change q o y z * change p q x y = change p o x z := by
  have hxr : ¬ (x 1 = 0 ∧ x 2 = 0) := by
    rintro ⟨e1, e2⟩
    rcases hp with rfl | rfl <;> simp [quarterSlit, e1, e2] at hx
  have hT := signAct_turn_ne hxr
  have hTT : signAct turn (signAct turn x) = x :=
    coord_ext fun k => by fin_cases k <;> simp [turn]
  by_cases h : x 2 = 0
  · have h' : x 0 * x 1 ≠ 0 := by
      rcases hp with rfl | rfl <;> simp only [quarterSlit, h, mem_ofPred_eq] at hx <;>
        intro e <;> simp [e] at hx
    rcases (square_eq_iff x y).1 h1 with rfl | rfl <;>
      rcases (square_eq_iff _ z).1 h2 with rfl | rfl <;>
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases ho with rfl | rfl <;>
      simp [quarterSlit, h, signAct_turn] at hx hy hz <;>
      first
      | (exfalso; linarith)
      | simp [change, sign, half, hT, hT.symm, hTT, quarterSlit_ne, quarterSlit_ne.symm,
          unitI_mul_self]
  · have e := heightSign_turn h
    rcases heightSign_eq x with hs | hs <;>
      rcases (square_eq_iff x y).1 h1 with rfl | rfl <;>
      rcases (square_eq_iff _ z).1 h2 with rfl | rfl <;>
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases ho with rfl | rfl <;>
      simp [change, sign, half, hT, hT.symm, hTT, quarterSlit_ne, quarterSlit_ne.symm, e, hs,
        unitI_mul_self]

theorem continuousAt_sign {p q : Unit × Set (Coord 3)} {x : Coord 3} (h : p = q ∨ x 2 ≠ 0) :
    ContinuousAt (sign p q) x := by
  unfold sign
  split_ifs with h'
  exacts [continuousAt_const, continuousAt_heightSign (h.resolve_left h')]

theorem continuousAt_half {p q : Unit × Set (Coord 3)} {x : Coord 3} (h : p ≠ q ∨ x 2 ≠ 0) :
    ContinuousAt (half p q) x := by
  refine (continuousAt_const.mul ?_).mul continuousAt_const
  split_ifs with h'
  exacts [(continuousAt_heightSign (h.resolve_left (not_not.2 h'))).neg, continuousAt_const]

theorem liftsRotation_neg {q : ℍ[ℝ]} {h : End3} (hq : LiftsRotation q h) : LiftsRotation (-q) h :=
  ⟨by rw [norm_neg, hq.1], fun v => by rw [hq.2 v]; simp⟩

theorem isRegularPoint {σ : ℝ} {x : Coord 3} (hx : x ∈ quarterSlit σ) :
    lineAtlas.IsRegularPoint () x := (lineAtlas_isRegularPoint x).2 fun ⟨e1, e2⟩ => by
  simp [quarterSlit, e1, e2] at hx

theorem square_mem {σ : ℝ} {x : Coord 3} (hx : x ∈ quarterSlit σ) :
    square x ∈ univ \ (axis ∪ ray) := by
  refine ⟨mem_univ _, fun h => h.elim
    (fun h => (lineAtlas_isRegularPoint x).1 (isRegularPoint hx) ((square_mem_axis x).1 h)) ?_⟩
  rintro ⟨h0, h2, h1⟩
  simp only [square, pt_zero, pt_one, pt_two] at h0 h1 h2
  rcases hx with hx | hx
  · have h3 : x 1 = 0 := by simpa [hx] using h2
    exact hx (by nlinarith [sq_nonneg (x 2)])
  · simp [h0] at hx

variable (P : BifoldBundle lineAtlas)
  (hP : ∀ x y, square x = square y → y ≠ x → LiftsRotation unitI (P.transition () () x y))

/-- The lift off the singular line and the half-line. -/
def arcLift : SpinLift P (univ \ (axis ∪ ray)) where
  pieces := {((), quarterSlit 1), ((), quarterSlit (-1))}
  isOpen_piece := by
    rintro p (rfl | rfl)
    · exact ⟨isOpen_quarterSlit 1, fun x hx => ⟨isRegularPoint hx, square_mem hx⟩⟩
    · exact ⟨isOpen_quarterSlit (-1), fun x hx => ⟨isRegularPoint hx, square_mem hx⟩⟩
  exists_piece m hm := by
    obtain ⟨⟨⟩, x, -, rfl⟩ := lineAtlas.exists_chart m
    change square x ∈ _ at hm
    have h : x 2 ≠ 0 ∨ x 0 * x 1 ≠ 0 := by
      by_contra! h
      refine hm.2 ?_
      rcases mul_eq_zero.1 h.2 with h0 | h1
      · exact .inr (by simp [ray, square, h0, h.1, sq_nonneg])
      · exact .inl ((square_mem_axis x).2 ⟨h1, h.1⟩)
    by_cases h' : x ∈ quarterSlit 1
    · exact ⟨_, .inl rfl, x, h', rfl⟩
    · refine ⟨_, .inr rfl, x, ?_, rfl⟩
      simp only [quarterSlit, mem_ofPred_eq, not_or, not_not, not_lt] at h' ⊢
      have := lt_of_le_of_ne h'.2 (by simpa using h.resolve_left (not_not.2 h'.1))
      exact .inr (by linarith)
  lift := change
  liftsRotation p hp q _ x hx y hy h := by
    have hx' : lineAtlas.IsRegularPoint () x := by
      rcases hp with rfl | rfl <;> exact isRegularPoint hx
    show LiftsRotation _ (P.transition () () x y)
    by_cases e : y = x
    · subst e
      rw [P.transition_self () y hx']
      rcases heightSign_eq y with h | h <;> simp only [change, sign, if_true, h] <;> split_ifs
      exacts [liftsRotation_one, liftsRotation_one, liftsRotation_one, liftsRotation_neg_one]
    · have h1 := hP x y h e
      have h2 := liftsRotation_neg h1
      rcases heightSign_eq x with h | h <;> simp only [change, half, if_neg e, h] <;> split_ifs <;>
        simpa
  lift_comp p hp q hq o ho x hx y hy z hz h1 h2 := change_comp hp hq ho hx hy hz h1 h2
  continuousOn_lift p hp q hq U ψ hl := by
    rintro r ⟨⟨hrU, hrp⟩, hrq⟩
    have hf : ¬ (r 1 = 0 ∧ r 2 = 0) := (lineAtlas_isRegularPoint r).1 <| by
      rcases hp with rfl | rfl <;> exact isRegularPoint hrp
    refine ContinuousAt.continuousWithinAt ?_
    rcases lineAtlas_lift_eventually hl hrU hf with e | e <;> rw [e.eq_of_nhds] at hrq
    · refine (continuousAt_sign (p := p) (q := q) ?_).congr ?_
      · by_contra! h
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
          simp [quarterSlit, h.2] at hrp hrq h <;> linarith
      · filter_upwards [e] with t ht
        exact (if_pos ht).symm
    · refine (continuousAt_half (p := p) (q := q) ?_).congr ?_
      · by_contra! h
        obtain ⟨rfl, h⟩ := h
        rcases hp with rfl | rfl <;> simp [quarterSlit, h, signAct_turn] at hrp hrq <;> linarith
      · filter_upwards [e, eventually_signAct_turn_ne hf] with t ht ht'
        exact (if_neg (ht ▸ ht')).symm

variable {P} in
/-- The lift has monodromy `-1` around the half-line. -/
theorem isMarking_arcLift : (arcLift P hP).IsMarking univ ray := by
  refine ⟨rfl, fun m hm => ?_⟩
  obtain ⟨⟨⟨h0, h2, h1⟩, -⟩, hma⟩ := hm
  have h1 : 0 < m 1 := lt_of_le_of_ne h1 fun e => hma ⟨e.symm, h2⟩
  have hc : ∀ k : Fin 3, Continuous fun t : Coord 3 => t k := fun k => PiLp.continuous_apply 2 _ k
  refine ⟨isCodimTwoAt_of_coordinates (.refl _) (mem_univ _) (i := 0) (j := 2) (by decide) ?_ ?_,
    fun N hN hmN hNU L' => ?_⟩
  · filter_upwards [continuousAt_const.eventually_lt (hc 1).continuousAt h1] with z hz
    simp [ray, h0, h2, hz.le]
  · filter_upwards [continuousAt_const.eventually_lt (hc 1).continuousAt h1] with z hz
    exact ⟨mem_univ _, fun h => hz.ne' h.1⟩
  rintro ⟨u, hu, hu', huc⟩
  obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece m hmN
  change square y = m at e
  subst e
  simp only [square, pt_zero, pt_one, pt_two] at h0 h1 h2
  have hb : y 1 ≠ 0 := fun h => by nlinarith [sq_nonneg (y 2), congrArg (· ^ 2) h]
  have hy2 : y 2 = 0 := by simpa [hb] using h2
  set b := y 1
  let κ : ℂ → Coord 3 := fun z => pt (z.re / b) b z.im
  have hκ : Continuous κ := continuous_pt (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨hqo, hq'⟩ := L'.isOpen_piece q hq
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hqo.preimage hκ) 0 (by
    rw [mem_preimage, show κ 0 = y from coord_ext fun k => by fin_cases k <;> simp [κ, h0, hy2, b]]
    exact hy)
  have hr : ∀ z : ℂ, z.re / b * b = z.re := fun z => div_mul_cancel₀ _ hb
  have hV : ∀ z ∈ slitPlane, κ z ∈ quarterSlit 1 := fun z hz => by
    simpa [quarterSlit, κ, hr, or_comm, mem_slitPlane_iff] using hz
  have hW : ∀ z ∈ -slitPlane, κ z ∈ quarterSlit (-1) := fun z hz => by
    simpa [quarterSlit, κ, hr, or_comm, mem_slitPlane_iff] using hz
  have hm : ∀ {σ z}, z ∈ ball 0 δ → κ z ∈ quarterSlit σ → square (κ z) ∈ N \ ray :=
    fun hz h => ⟨(hq' _ (hball hz)).2, fun h' => (square_mem h).2 (.inr h')⟩
  have hcont : ∀ {o}, o ∈ (arcLift P hP).pieces → ∀ {D : Set ℂ} {σ : ℝ}, o.2 = quarterSlit σ →
      (∀ z ∈ D, κ z ∈ quarterSlit σ) →
        ContinuousOn (fun z => u o q (κ z) (κ z)) (ball 0 δ ∩ D) := fun ho D σ hσ hD =>
    (huc _ ho q hq univ id ⟨isOpen_univ, subset_rfl, fun _ _ => mem_univ _, contDiffOn_id,
      fun _ _ => rfl⟩).comp hκ.continuousOn fun z hz =>
        ⟨⟨mem_univ _, hσ ▸ hD z hz.2⟩, hball hz.1, hm hz.1 (hD z hz.2)⟩
  have hval : ∀ {o}, o ∈ (arcLift P hP).pieces → ∀ {D : Set ℂ} {σ : ℝ}, o.2 = quarterSlit σ →
      (∀ z ∈ D, κ z ∈ quarterSlit σ) →
        ∀ z ∈ ball 0 δ ∩ D, u o q (κ z) (κ z) = 1 ∨ u o q (κ z) (κ z) = -1 := by
    intro o ho D σ hσ hD z hz
    have h := hu o ho q hq (κ z) (hσ ▸ hD z hz.2) (κ z) (hball hz.1) rfl (hm hz.1 (hD z hz.2))
    rw [mul_one] at h
    exact FarTopology.Excision.CircleModel.eq_or_neg_of_lifts
      ((P.transition_self () _ (isRegularPoint (hD z hz.2))) ▸ h) liftsRotation_one
  refine not_exists_signs_slitDisc hδ (hcont (.inl rfl) rfl hV) (hcont (.inr rfl) rfl hW)
    (hval (.inl rfl) rfl hV) (hval (.inr rfl) rfl hW) fun z hz hz0 => ?_
  have hzV := hV z (.inr hz0)
  have hzW := hW z (.inr (by simpa using hz0))
  have h := hu' _ (.inr rfl) _ (.inl rfl) q hq q hq _ hzW _ hzV _ (hball hz) _ (hball hz) rfl rfl
    rfl (hm hz hzW)
  rw [GaugeAnalysis.lift_self L' hq (hball hz), one_mul] at h
  rw [← h, mul_assoc]
  have hs : change ((), quarterSlit (-1)) ((), quarterSlit 1) (κ z) (κ z) =
      if 0 < z.im then 1 else -1 := by
    by_cases hz : 0 < z.im <;> simp [change, sign, quarterSlit_ne.symm, heightSign, κ, hz]
  change _ = _ * (change _ _ _ _ * _)
  rw [hs]
  split_ifs <;> simp

include hP in
/-- Each connection on such a bundle is marked by the half-line. -/
theorem exists_markedConnection_ray {B : FrameOneForm lineAtlas} (hB : P.IsConnection B) :
    ∃ c : MarkedConnection lineAtlas univ ray, c.bundle = P ∧ c.form = B :=
  ⟨⟨P, B, hB, arcLift P hP, isMarking_arcLift hP⟩, rfl, rfl⟩

end InstantonWeb.ArcMarking

end
