/-
The cups of a drawing of hanging arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Drawing
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# The cups of hanging arcs

Below the band each arc of a drawing turns once, from left to right.  When the arcs are pulled up
by increasing amounts the diagram reads as a row of cups there.

## Main results

* `FiniteTypeFoundations.LineCap.IsDrawing.isWordIn_cups`.
* `FiniteTypeFoundations.LineCap.IsDrawing.hasVerticalEnds`.
-/

open Set Filter Topology TangleB
open Autonomous.WordCat (Slab)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- Half way the arc is over the middle of its feet. -/
theorem legShift_half : legShift (1 / 2) = 1 / 4 := by
  rw [legShift, crossOver, bendDepth_of_ge (by norm_num),
    show (4 : ℝ) * (1 / 2 - 7 / 24) - 1 / 3 = 1 / 2 by norm_num, smoothTransition_half]
  norm_num

theorem hasDerivAt_pulledHeight (l t : ℝ) :
    HasDerivAt (pulledHeight l) ((1 - l) * deriv legHeight t) t :=
  ((((contDiff_legHeight.differentiable (by simp) t).hasDerivAt).sub_const 1).const_mul _
    ).const_add 1

/-- The height has a nondegenerate lowest point. -/
theorem hasDerivAt_deriv_legHeight_half : HasDerivAt (deriv legHeight) 48 (1 / 2) := by
  have hs : HasDerivAt Real.smoothTransition 2 (4 * ((1 : ℝ) / 2) - 3 / 2) := by
    norm_num
    exact Canon.smoothTransition_hasDerivAt_half
  have h := ((hs.comp (1 / 2 : ℝ)
    (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 4).sub_const (3 / 2))).const_mul 6).const_add (-3 : ℝ)
  refine (h.congr_deriv (by norm_num)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (show (1 / 3 : ℝ) < 1 / 2 by norm_num)] with t ht
  rw [(hasDerivAt_legHeight t).deriv, bendDepth_of_ge ht.le,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 12 * t - 3 by linarith),
    show 4 * (t - 7 / 24) - 1 / 3 = 4 * t - 3 / 2 by ring, mul_one]
  rfl

/-- The lowest points are below the band and increase with the amount of the pull. -/
theorem pulledHeight_half {l : ℝ} (hl : l ∈ Icc (0 : ℝ) (1 / 4)) :
    pulledHeight l (1 / 2) < 1 / 2 ∧
      ∀ l', l < l' → pulledHeight l (1 / 2) < pulledHeight l' (1 / 2) :=
  ⟨by unfold pulledHeight; nlinarith [legHeight_half_le.1, hl.1, hl.2],
    fun l' h => by unfold pulledHeight; nlinarith [legHeight_half_le.1]⟩

variable {σ : ℝ} {up : Fin m → ℝ} {Q : Fin m × Bool → ℝ → ℝ × ℝ} (h : IsDrawing σ up Q)

namespace IsDrawing

include h

theorem half_le_pulledHeight_iff {a : Fin m} {t : ℝ} (hz : 1 / 2 ≤ pulledHeight (up a) t) :
    t < 1 / 4 ∨ 3 / 4 < t := by
  have hq : 1 / 4 < legHeight t := by
    unfold pulledHeight at hz
    nlinarith [(h.pull a).1, (h.pull a).2]
  rcases legHeight_ge_quarter hq.le with ht | ht
  · refine Or.inl (lt_of_le_of_ne ht fun e => ?_)
    rw [e, legHeight_of_le le_rfl] at hq
    linarith
  · refine Or.inr (lt_of_le_of_ne ht fun e => ?_)
    rw [← e, legHeight_of_ge (by norm_num)] at hq
    linarith

omit h in
/-- A leg is the graph of its motion, run through by the height. -/
theorem drawnArc_leg (a : Fin m) {b : Bool} {t : ℝ}
    (ht : b = false ∧ t ≤ 1 / 4 ∨ b = true ∧ 3 / 4 ≤ t) :
    drawnArc σ up Q a t = ((Q (a, b) (pulledHeight (up a) t)).1,
      (Q (a, b) (pulledHeight (up a) t)).2, pulledHeight (up a) t + 1) := by
  rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · rw [drawnArc, bandShift, if_pos (show t < 1 / 2 by linarith)]
    simp [footPlace, legShift_of_le ht, legDepth_left _ ht]
  · rw [drawnArc, bandShift, if_neg (show ¬ t < 1 / 2 by linarith)]
    simp [footPlace, legShift_of_ge (show 5 / 8 ≤ t by linarith),
      legDepth_right _ (show 5 / 8 ≤ t by linarith)]
    ring

/-- The velocity of a leg. -/
theorem deriv_drawnArc_leg (a : Fin m) {b : Bool} {t : ℝ}
    (ht : b = false ∧ t < 1 / 4 ∨ b = true ∧ 3 / 4 < t) :
    deriv (drawnArc σ up Q a) t = ((1 - up a) * deriv legHeight t) •
      ((deriv (Q (a, b)) (pulledHeight (up a) t)).1,
        (deriv (Q (a, b)) (pulledHeight (up a) t)).2, (1 : ℝ)) := by
  have hQ := ((h.contDiff (a, b)).differentiable (by simp) (pulledHeight (up a) t)).hasDerivAt
  have hΓ : HasDerivAt (fun z => ((Q (a, b) z).1, (Q (a, b) z).2, z + 1))
      ((deriv (Q (a, b)) (pulledHeight (up a) t)).1,
        (deriv (Q (a, b)) (pulledHeight (up a) t)).2, (1 : ℝ)) (pulledHeight (up a) t) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hQ).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ hQ).prodMk
        ((hasDerivAt_id' _).add_const 1))
  refine ((hΓ.scomp t (hasDerivAt_pulledHeight (up a) t)).congr_of_eventuallyEq ?_).deriv
  rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  · filter_upwards [eventually_lt_nhds ht] with s hs
    exact drawnArc_leg a (Or.inl ⟨rfl, hs.le⟩)
  · filter_upwards [eventually_gt_nhds ht] with s hs
    exact drawnArc_leg a (Or.inr ⟨rfl, hs.le⟩)

theorem deriv_drawnArc_height (a : Fin m) (t : ℝ) :
    (deriv (drawnArc σ up Q a) t).2.2 = (1 - up a) * deriv legHeight t :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((h.contDiff_drawnArc a).differentiable (by simp) t).hasDerivAt)).unique
    ((hasDerivAt_pulledHeight (up a) t).add_const 1)

theorem mem_jets_tangle {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ h.tangle.jets ↔ ∃ a : Fin m, ∃ t ∈ Icc (0 : ℝ) 1,
      j = (drawnArc σ up Q a t, deriv (drawnArc σ up Q a) t) :=
  ⟨fun hj => hj.elim id fun ⟨k, _⟩ => k.elim0, fun hj => Or.inl hj⟩

/-- Below the band the projection is injective and each arc stays over its pair of feet. -/
theorem drawnArc_low {a : Fin m} {t : ℝ} (hz : pulledHeight (up a) t ≤ 1 / 2) :
    (drawnArc σ up Q a t).1 = (a : ℝ) + 3 / 4 + legShift t ∧
      ∀ a' t', proj (drawnArc σ up Q a' t') = proj (drawnArc σ up Q a t) → a' = a ∧ t' = t := by
  have hx : ∀ {a t}, pulledHeight (up a) t ≤ 1 / 2 →
      (drawnArc σ up Q a t).1 = (a : ℝ) + 3 / 4 + legShift t := fun hz => by
    simp [drawnArc, h.bandShift_of_le hz]
  refine ⟨hx hz, fun a' t' e => ?_⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  have ez : pulledHeight (up a') t' = pulledHeight (up a) t :=
    add_right_cancel (show pulledHeight (up a') t' + 1 = pulledHeight (up a) t + 1 from e2)
  replace e1 : (a' : ℝ) + 3 / 4 + legShift t' = (a : ℝ) + 3 / 4 + legShift t := by
    simpa [proj, hx hz, hx (ez ▸ hz)] using e1
  obtain ⟨s0, s1⟩ := legShift_mem t
  obtain ⟨s0', s1'⟩ := legShift_mem t'
  obtain rfl : a' = a := Fin.ext (by
    have k1 : ((a : ℕ) : ℝ) < (a' : ℕ) + 1 := by linarith
    have k2 : ((a' : ℕ) : ℝ) < (a : ℕ) + 1 := by linarith
    norm_cast at k1 k2
    omega)
  exact ⟨rfl, injective_legShift_pulledHeight (h.pull a') (Prod.ext (by linarith) ez)⟩

/-- The lowest point of an arc is a cup passed from left to right. -/
theorem isTurn_half (a : Fin m) :
    h.tangle.IsTurn ((a : ℝ) + 1, pulledHeight (up a) (1 / 2) + 1) false true := by
  have hlow := (pulledHeight_half (h.pull a)).1
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hp : proj (drawnArc σ up Q a (1 / 2)) = ((a : ℝ) + 1, pulledHeight (up a) (1 / 2) + 1) :=
    Prod.ext (by simp only [proj, (h.drawnArc_low hlow.le).1, legShift_half]; ring) rfl
  have hdx : (deriv (drawnArc σ up Q a) (1 / 2)).1 = 4 := by
    refine ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      ((h.contDiff_drawnArc a).differentiable (by simp) _).hasDerivAt).unique
      ((hasDerivAt_legShift_half.const_add ((a : ℝ) + 3 / 4)).congr_of_eventuallyEq ?_)
    filter_upwards [(hasDerivAt_pulledHeight (up a) (1 / 2)).continuousAt.eventually_lt
      continuousAt_const hlow] with t ht
    exact (h.drawnArc_low ht.le).1
  refine ⟨Sum.inl a, 1 / 2, hI, hp, ?_, ?_, ?_, ?_, ?_⟩
  · show (deriv (drawnArc σ up Q a) (1 / 2)).2.2 = 0
    rw [h.deriv_drawnArc_height, deriv_legHeight_half, mul_zero]
  · show 0 < iteratedDeriv 2 (fun t => pulledHeight (up a) t + 1) (1 / 2)
    have e : deriv (fun t => pulledHeight (up a) t + 1) =
        fun t => (1 - up a) * deriv legHeight t :=
      funext fun t => ((hasDerivAt_pulledHeight (up a) t).add_const 1).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, e,
      (hasDerivAt_deriv_legHeight_half.const_mul (1 - up a)).deriv]
    linarith [(h.pull a).2]
  · show (deriv (drawnArc σ up Q a) (1 / 2)).1 ≠ 0
    rw [hdx]; norm_num
  · show true = true ↔ 0 < (deriv (drawnArc σ up Q a) (1 / 2)).1
    rw [hdx]
    norm_num
  · intro j hj e
    obtain ⟨a', t', -, rfl⟩ := h.mem_jets_tangle.1 hj
    obtain ⟨rfl, rfl⟩ := (h.drawnArc_low hlow.le).2 a' t' (e.trans hp.symm)
    rfl

/-- Between the lowest point and the band an arc has two points on a level, of opposite
directions, over the left and the right half of its place. -/
theorem exists_jets_level {a : Fin m} {z : ℝ} (h0 : pulledHeight (up a) (1 / 2) < z)
    (h1 : z ≤ 1 / 2) : ∃ t t' : ℝ, t < 1 / 2 ∧ 1 / 2 < t' ∧
      t ∈ Icc (0 : ℝ) 1 ∧ t' ∈ Icc (0 : ℝ) 1 ∧
      ∀ s, pulledHeight (up a) s = z ↔ s = t ∨ s = t' := by
  have hl := (h.pull a).2
  have hc : ∀ A B : ℝ, ContinuousOn (pulledHeight (up a)) (Icc A B) := fun _ _ =>
    continuousOn_of_forall_continuousAt fun s _ =>
      (hasDerivAt_pulledHeight (up a) s).continuousAt
  have e0 : pulledHeight (up a) 0 = 1 := by simp [pulledHeight, legHeight_zero]
  have e1 : pulledHeight (up a) 1 = 1 := by simp [pulledHeight, legHeight_one]
  obtain ⟨t, ht, et⟩ := intermediate_value_Ico' (show (0 : ℝ) ≤ 1 / 2 by norm_num) (hc _ _)
    (show z ∈ Ioc (pulledHeight (up a) (1 / 2)) (pulledHeight (up a) 0) from
      ⟨h0, by linarith⟩)
  obtain ⟨t', ht', et'⟩ := intermediate_value_Ioc (show (1 / 2 : ℝ) ≤ 1 by norm_num) (hc _ _)
    (show z ∈ Ioc (pulledHeight (up a) (1 / 2)) (pulledHeight (up a) 1) from
      ⟨h0, by linarith⟩)
  refine ⟨t, t', ht.2, ht'.1, ⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht'.1], ht'.2⟩,
    fun s => ⟨fun es => ?_, fun es => by rcases es with rfl | rfl <;> assumption⟩⟩
  have key : ∀ u, pulledHeight (up a) u = z → legHeight s = legHeight u := fun u eu => by
    have := es.trans eu.symm
    unfold pulledHeight at this
    linarith [mul_left_cancel₀ (show (1 - up a) ≠ 0 by linarith) (add_left_cancel this)]
  rcases le_total s (1 / 2) with hs | hs
  · exact Or.inl (strictAntiOn_legHeight.injOn hs ht.2.le (key t et))
  · exact Or.inr (strictMonoOn_legHeight.injOn hs ht'.1.le (key t' et'))

/-- The points of a level below the band over the places of the first `k` arcs, which turn
lower: their signs are those of `k` pairs. -/
theorem isStrandWord_pairs {z : ℝ} (hz : z ≤ 3 / 2) :
    ∀ k ≤ m, (∀ a : Fin m, (a : ℕ) < k → pulledHeight (up a) (1 / 2) + 1 < z) →
      h.tangle.IsStrandWord 0 ((k : ℝ) + 1 / 2) z (pairSigns k) := by
  have hplace : ∀ {a : Fin m} {t : ℝ}, pulledHeight (up a) t + 1 = z →
      (a : ℝ) + 3 / 4 ≤ (drawnArc σ up Q a t).1 ∧
        (drawnArc σ up Q a t).1 ≤ (a : ℝ) + 5 / 4 := fun {a t} e => by
    rw [(h.drawnArc_low (show pulledHeight (up a) t ≤ 1 / 2 by linarith)).1]
    constructor <;> linarith [(legShift_mem t).1, (legShift_mem t).2]
  intro k
  induction k with
  | zero =>
    refine fun _ _ => ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => ?_⟩,
      List.Pairwise.nil, fun _ hj => absurd hj List.not_mem_nil, rfl⟩
    obtain ⟨hj, e, -, h2⟩ := hj
    obtain ⟨a, t, -, rfl⟩ := h.mem_jets_tangle.1 hj
    have := (hplace (a := a) (t := t) e).1
    have h3 : (drawnArc σ up Q a t).1 < 1 / 2 := by simpa using h2
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (a : ℕ))]
  | succ k ih =>
    intro hk hlt
    have hp : pairSigns (k + 1) = pairSigns k ++ [true, false] := by
      simp [pairSigns, List.replicate_succ', List.flatten_append]
    rw [hp]
    refine (ih (by omega) fun a ha => hlt a (by omega)).append (x₁ := (k : ℝ) + 1 / 2) ?_
      (by positivity) (by push_cast; linarith) fun j hj e => ?_
    · set A : Fin m := ⟨k, by omega⟩ with hA
      obtain ⟨t, t', ht, ht', hI, hI', hiff⟩ := h.exists_jets_level (a := A) (z := z - 1)
        (by linarith [hlt A (by simp [hA])]) (by linarith)
      have et : ∀ s, s = t ∨ s = t' → (drawnArc σ up Q A s).1 = (k : ℝ) + 3 / 4 + legShift s ∧
          pulledHeight (up A) s + 1 = z := fun s hs => by
        have e := (hiff s).2 hs
        exact ⟨by rw [(h.drawnArc_low (by linarith)).1], by linarith⟩
      have hlx := legShift_lt ht
      have hlx' := lt_legShift ht'
      refine ⟨[(drawnArc σ up Q A t, deriv (drawnArc σ up Q A) t),
        (drawnArc σ up Q A t', deriv (drawnArc σ up Q A) t')], fun j => ⟨fun hj => ?_,
          fun hj => ?_⟩, ?_, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        have hJ : ∀ s, s = t ∨ s = t' → s ∈ Icc (0 : ℝ) 1 →
            (drawnArc σ up Q A s, deriv (drawnArc σ up Q A) s) ∈
              h.tangle.levelJets ((k : ℝ) + 1 / 2) (((k + 1 : ℕ) : ℝ) + 1 / 2) z :=
            fun s hs hsI => by
          obtain ⟨e1, e2⟩ := et s hs
          refine ⟨h.mem_jets_tangle.2 ⟨A, s, hsI, rfl⟩, e2, ?_, ?_⟩ <;> simp only [e1] <;>
            push_cast <;> linarith [(legShift_mem s).1, (legShift_mem s).2]
        rcases hj with rfl | rfl
        · exact hJ t (Or.inl rfl) hI
        · exact hJ t' (Or.inr rfl) hI'
      · obtain ⟨hj, e, h1, h2⟩ := hj
        obtain ⟨a, s, -, rfl⟩ := h.mem_jets_tangle.1 hj
        obtain ⟨p1, p2⟩ := hplace (a := a) (t := s) e
        simp only [Nat.cast_add, Nat.cast_one] at h1 h2
        obtain rfl : a = A := Fin.ext (by
          have k1 : ((a : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
          have k2 : ((k : ℕ) : ℝ) < (a : ℕ) + 1 := by linarith
          norm_cast at k1 k2
          simp only [hA]
          omega)
        rcases (hiff s).1 (by
          have e' : pulledHeight (up A) s + 1 = z := e
          linarith) with rfl | rfl <;> simp
      · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
        rw [(et t (Or.inl rfl)).1, (et t' (Or.inr rfl)).1]
        linarith
      · intro j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        have hne : (1 - up A) ≠ 0 := by linarith [(h.pull A).2]
        rcases hj with rfl | rfl <;> simp only [h.deriv_drawnArc_height] <;>
          refine mul_ne_zero hne fun e => ?_
        · linarith [deriv_legHeight_eq_zero e]
        · linarith [deriv_legHeight_eq_zero e]
      · have hpos : 0 < 1 - up A := by linarith [(h.pull A).2]
        simp [jetSigns, h.deriv_drawnArc_height, mul_neg_of_pos_of_neg hpos
          (deriv_legHeight_neg ht), (mul_pos hpos (deriv_legHeight_pos ht')).le]
    · obtain ⟨a, s, -, rfl⟩ := h.mem_jets_tangle.1 hj
      obtain ⟨p1, p2⟩ := hplace (a := a) (t := s) e
      intro e'
      rcases Nat.lt_or_ge (a : ℕ) k with hlt' | hge
      · have : ((a : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hlt'
        linarith
      · have : ((k : ℕ) : ℝ) ≤ (a : ℕ) := by exact_mod_cast hge
        linarith

/-- The level of the lowest point of an arc reads as a cup right of the earlier pairs. -/
theorem isLayerAt_cup (hup : StrictMono up) (a : Fin m) :
    h.tangle.IsLayerAt 0 h.tangle.width (pulledHeight (up a) (1 / 2) + 1)
      ⟨pairSigns a, .cup true, []⟩ := by
  have hlow := (pulledHeight_half (h.pull a)).1
  set z := pulledHeight (up a) (1 / 2) + 1 with hz
  have hmono : ∀ a' : Fin m, a' < a → pulledHeight (up a') (1 / 2) + 1 < z := fun a' ha' => by
    linarith [(pulledHeight_half (h.pull a')).2 _ (hup ha')]
  have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
  -- points right of the place of the earlier arcs are lowest points
  have hright : ∀ j ∈ h.tangle.jets, j.1.2.2 = z → (a : ℝ) + 1 / 2 < j.1.1 →
      j.1.1 = (a : ℝ) + 1 := by
    intro j hj e hx
    obtain ⟨a', t, ht, rfl⟩ := h.mem_jets_tangle.1 hj
    have e' : pulledHeight (up a') t = pulledHeight (up a) (1 / 2) :=
      add_right_cancel (show pulledHeight (up a') t + 1 = _ + 1 from e)
    have ex : (drawnArc σ up Q a' t).1 = (a' : ℝ) + 3 / 4 + legShift t :=
      (h.drawnArc_low (e' ▸ hlow.le)).1
    rcases lt_trichotomy a' a with hlt | rfl | hgt
    · have : ((a' : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast hlt
      simp only [ex] at hx
      linarith [(legShift_mem t).2]
    · obtain rfl : t = 1 / 2 := by
        by_contra hne
        unfold pulledHeight at e'
        have e'' := mul_left_cancel₀ (show (1 - up a') ≠ 0 by linarith [(h.pull a').2])
          (add_left_cancel e')
        rcases le_total t (1 / 2) with hs | hs
        · exact hne (strictAntiOn_legHeight.injOn hs self_mem_Iic (by linarith))
        · exact hne (strictMonoOn_legHeight.injOn hs self_mem_Ici (by linarith))
      show (drawnArc σ up Q a' (1 / 2)).1 = _
      rw [ex, legShift_half]
      ring
    · have h1 := (pulledHeight_half (h.pull a)).2 _ (hup hgt)
      have h2 : pulledHeight (up a') (1 / 2) ≤ pulledHeight (up a') t := by
        have : legHeight (1 / 2) ≤ legHeight t := by
          rcases le_total t (1 / 2) with hs | hs
          · exact strictAntiOn_legHeight.antitoneOn hs self_mem_Iic hs
          · exact strictMonoOn_legHeight.monotoneOn self_mem_Ici hs hs
        unfold pulledHeight
        nlinarith [(h.pull a').2]
      linarith
  refine ⟨h.tangle.isClearLevel_zero_width z, (a : ℝ) + 1, by positivity,
    by show (a : ℝ) + 1 < (m : ℝ) + 1; linarith, h.isTurn_half a, ?_, ?_⟩
  · refine (List.append_nil (pairSigns a)) ▸ (h.isStrandWord_pairs (by linarith) a a.isLt.le
      fun a' ha' => hmono a' ha').append (x₁ := (a : ℝ) + 1 / 2) ?_ (by positivity) (by linarith)
        fun j hj e e' => ?_
    · exact ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun ⟨hj, e, h1, h2⟩ =>
        absurd (hright j hj e h1) h2.ne⟩, List.Pairwise.nil,
        fun _ hj => absurd hj List.not_mem_nil, rfl⟩
    · obtain ⟨a', t, ht, rfl⟩ := h.mem_jets_tangle.1 hj
      have e2 : pulledHeight (up a') t + 1 = z := e
      have ex := (h.drawnArc_low (show pulledHeight (up a') t ≤ 1 / 2 by linarith)).1
      simp only [ex] at e'
      obtain ⟨s0, s1⟩ := legShift_mem t
      rcases Nat.lt_or_ge (a' : ℕ) a with hlt' | hge
      · have : ((a' : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast hlt'
        linarith
      · have : ((a : ℕ) : ℝ) ≤ (a' : ℕ) := by exact_mod_cast hge
        linarith
  · exact ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun ⟨hj, e, h1, _⟩ =>
      absurd (hright j hj e (by linarith)) h1.ne'⟩, List.Pairwise.nil,
      fun _ hj => absurd hj List.not_mem_nil, rfl⟩

/-- **Below the band the drawing reads as a row of cups.** -/
theorem isWordIn_cups (hup : StrictMono up) :
    h.tangle.IsWordIn 0 h.tangle.width 0 (3 / 2) [] (cupSlabs m) := by
  refine ⟨List.ofFn fun a => pulledHeight (up a) (1 / 2) + 1,
    List.ofFn fun a : Fin m => [(⟨pairSigns a, .cup true, []⟩ : Slab RibbonCat.sig)],
    List.pairwise_ofFn.2 fun a a' ha => by linarith [(pulledHeight_half (h.pull a)).2 _ (hup ha)],
    fun z hz => ?_, ?_, ?_, fun z hz hn => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz
    constructor <;> linarith [le_pulledHeight (h.pull a) (1 / 2),
      (pulledHeight_half (h.pull a)).1]
  · simp only [List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    exact fun a _ => isItemAt_nil_iff.2 ⟨_, h.isLayerAt_cup hup a, rfl⟩
  · rw [cupSlabs, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map,
      ← List.flatMap_def]
    simp [List.map_eq_flatMap, Function.comp_def]
  · refine h.tangle.exists_isLevelWord_of_alone fun j hj e => ?_
    obtain ⟨a, t, -, rfl⟩ := h.mem_jets_tangle.1 hj
    have e' : pulledHeight (up a) t + 1 = z := e
    refine ⟨?_, fun j' hj' hp => ?_⟩
    · show (deriv (drawnArc σ up Q a) t).2.2 ≠ 0
      rw [h.deriv_drawnArc_height]
      refine mul_ne_zero (by linarith [(h.pull a).2]) fun e0 => ?_
      refine hn (List.mem_ofFn.2 ⟨a, ?_⟩)
      rw [← e', deriv_legHeight_eq_zero e0]
    · obtain ⟨a', t', -, rfl⟩ := h.mem_jets_tangle.1 hj'
      obtain ⟨rfl, rfl⟩ := (h.drawnArc_low (show pulledHeight (up a) t ≤ 1 / 2 by
        linarith [hz.2])).2 a' t' hp
      rfl

/-- The drawing has no ends on the bottom line. -/
theorem botWord_eq_nil : h.tangle.botWord = [] := by
  refine (TangleB.IsLevelWord.eq_botWord (T := h.tangle.toTangleB)
    ⟨h.tangle.isClearLevel_zero_width 0, [],
      fun j => ⟨fun hj => absurd hj List.not_mem_nil, fun hj => ?_⟩, List.Pairwise.nil,
      fun _ hj => absurd hj List.not_mem_nil, rfl⟩).symm
  obtain ⟨hj, e, -, -⟩ := hj
  obtain ⟨a, t, -, rfl⟩ := h.mem_jets_tangle.1 hj
  have e' : pulledHeight (up a) t + 1 = 0 := e
  linarith [le_pulledHeight (h.pull a) t]

/-- The arcs are vertical near their ends. -/
theorem hasVerticalEnds : h.tangle.toTangleB.HasVerticalEnds := by
  refine fun a => ⟨1 / 24, by norm_num, fun t ht => ?_⟩
  have hz : ∀ b, (b = false ∧ t < 1 / 4 ∨ b = true ∧ 3 / 4 < t) →
      3 / 4 < pulledHeight (up a) t →
      (deriv (drawnArc σ up Q a) t).1 = 0 ∧ (deriv (drawnArc σ up Q a) t).2.1 = 0 := by
    intro b hb hp
    have hc : deriv (Q (a, b)) (pulledHeight (up a) t) = 0 := by
      refine ((hasDerivAt_const _ (footPlace (a, b), (0 : ℝ))).congr_of_eventuallyEq ?_).deriv
      filter_upwards [eventually_gt_nhds hp] with s hs
      exact h.outside _ s (Or.inr hs.le)
    rw [h.deriv_drawnArc_leg a hb, hc]
    simp
  rcases ht with ht | ht
  · refine hz false (Or.inl ⟨rfl, by linarith [ht.2]⟩) ?_
    rw [pulledHeight, legHeight_of_le (by linarith [ht.2])]
    nlinarith [(h.pull a).1, (h.pull a).2, ht.1, ht.2]
  · refine hz true (Or.inr ⟨rfl, by linarith [ht.1]⟩) ?_
    rw [pulledHeight, legHeight_of_ge (by linarith [ht.1])]
    nlinarith [(h.pull a).1, (h.pull a).2, ht.1, ht.2]

end IsDrawing

end FiniteTypeFoundations.LineCap

end
