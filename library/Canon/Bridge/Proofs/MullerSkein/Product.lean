import Canon.Bridge.Proofs.MullerSkein.Homotopy
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftProduct

/-!
# The class of a superposition is the product of the classes

A superposition is homotopic to the union of the two links with the first above the second.  The
lift of the union, the heights of the first moved up beyond those of the second, is isotopic to the
stack of the two lifts, and the exponents of `v` add up.  The empty link has the class `1`.

## Main results

* `Canon.MarkedSurface.isotopicB_stack_liftTangle`: the stack of two lifts is the lift of the
  union;
* `Canon.MarkedSurface.HasLiftExchange.liftValue_mul`, `Canon.MarkedSurface.liftValue_empty`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open CurveDiagram (IsInGeneralPosition)

variable {S : MarkedSurface}

/-- The heights of a lift are bounded. -/
lemma IsLiftHeight.exists_height_bound {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}
    (H : IsLiftHeight L h r) :
    ∃ K : ℝ, ∀ i, ∀ t ∈ paramDomain (L.isArc i), |h i t| + r ≤ K := by
  have hb : ∀ i, ∃ K : ℝ, ∀ t ∈ paramDomain (L.isArc i), |h i t| ≤ K := fun i => by
    rcases hi : L.isArc i with _ | _
    · have hc : Continuous (h i) := by
        have := (H.contDiffOn i).continuousOn
        rw [hi] at this
        exact continuousOn_univ.1 this
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨K, fun t _ => ?_⟩
      have := Function.Periodic.int_mul (H.periodic i hi) ⌊t⌋ (Int.fract t)
      rw [mul_one, Int.fract_add_floor] at this
      rw [this, ← Real.norm_eq_abs]
      exact hK _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    · have hc := (H.contDiffOn i).continuousOn
      rw [hi] at hc
      obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc
      exact ⟨K, fun t ht => (Real.norm_eq_abs (h i t)) ▸ hK t ht⟩
  choose K hK using hb
  obtain ⟨C, hC⟩ := Finite.exists_le K
  exact ⟨C + r, fun i t ht => add_le_add ((hK i t ht).trans (hC i)) le_rfl⟩

variable {X Y : Link S} (hG : X.toCurveDiagram.IsInGeneralPosition Y.toCurveDiagram)

/-- Heights of the union: those of the first link moved up by `M`, and those of the second. -/
def unionLiftHeight (hX : Fin X.numCurves → ℝ → ℝ) (hY : Fin Y.numCurves → ℝ → ℝ) (M : ℝ) :
    Fin (unionLink hG).numCurves → ℝ → ℝ :=
  Fin.append (fun i t => hX i t + M) hY

variable {hX : Fin X.numCurves → ℝ → ℝ} {hY : Fin Y.numCurves → ℝ → ℝ} {r K M : ℝ}

/-- Two lifts of one width, the first moved beyond the second, are a lift of the union. -/
theorem isLiftHeight_unionLiftHeight (HX : IsLiftHeight X hX r) (HY : IsLiftHeight Y hY r)
    (hKX : ∀ i, ∀ t ∈ paramDomain (X.isArc i), |hX i t| + r ≤ K)
    (hKY : ∀ j, ∀ t ∈ paramDomain (Y.isArc j), |hY j t| + r ≤ K) (hM : 2 * K < M) :
    IsLiftHeight (unionLink hG) (unionLiftHeight hG hX hY M) r := by
  have above : ∀ {i : Fin X.numCurves} {s : ℝ}, s ∈ paramDomain (X.isArc i) →
      ∀ {j : Fin Y.numCurves} {t : ℝ}, t ∈ paramDomain (Y.isArc j) →
      2 * r < hX i s + M - hY j t := fun {i s} hs {j t} ht => by
    have := (abs_le.1 (le_refl |hX i s|)).1
    have := (abs_le.1 (le_refl |hY j t|)).2
    linarith [hKX i s hs, hKY j t ht]
  have hr := HX.width_pos
  refine
    { contDiffOn := fun i => ?_, periodic := fun i hi t => ?_,
      crossing := fun i j s hs t ht he hne => ?_, end_ne := fun i hi a j hj b he hne => ?_,
      width_pos := hr, crossing_gap := fun i j s hs t ht he hne => ?_,
      end_gap := fun i hi a j hj b he hne => ?_ }
  · induction i using Fin.addCases with
    | left i =>
      simpa [unionLiftHeight, unionLink, IsInGeneralPosition.union] using
        (HX.contDiffOn i).add contDiffOn_const
    | right j =>
      simpa [unionLiftHeight, unionLink, IsInGeneralPosition.union] using HY.contDiffOn j
  · induction i using Fin.addCases with
    | left i =>
      simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left] at hi ⊢
      rw [HX.periodic i hi t]
    | right j =>
      simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_right] at hi ⊢
      rw [HY.periodic j hi t]
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          add_sub_add_right_eq_sub] at hs ht he ⊢
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos
          (HX.crossing i j s hs t ht he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩) with ⟨a, b⟩ | ⟨a, b⟩
        · exact mul_pos a (sub_pos.2 (squash_strictMono (sub_pos.1 b)))
        · exact mul_pos_of_neg_of_neg a (sub_neg.2 (squash_strictMono (sub_neg.1 b)))
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hs ht ⊢
        refine mul_pos ?_ ?_
        · linarith [above (innerDomain_subset _ hs) (innerDomain_subset _ ht)]
        · linarith [(squash_mem (X.height i s)).1, (squash_mem (Y.height j t)).2]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hs ht ⊢
        refine mul_pos_of_neg_of_neg ?_ ?_
        · linarith [above (innerDomain_subset _ ht) (innerDomain_subset _ hs)]
        · linarith [(squash_mem (X.height j t)).1, (squash_mem (Y.height i s)).2]
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_right]
          at hs ht he ⊢
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos
          (HY.crossing i j s hs t ht he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩) with ⟨a, b⟩ | ⟨a, b⟩
        · exact mul_pos a (sub_pos.2 (squash_strictMono (sub_pos.1 b)))
        · exact mul_pos_of_neg_of_neg a (sub_neg.2 (squash_strictMono (sub_neg.1 b)))
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left]
          at hi hj he ⊢
        exact fun e => HX.end_ne i hi a j hj b he (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
          (add_right_cancel e)
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hi hj ⊢
        linarith [above (hi ▸ endParam_mem_paramDomain a : endParam a ∈ paramDomain (X.isArc i))
          (hj ▸ endParam_mem_paramDomain b : endParam b ∈ paramDomain (Y.isArc j))]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hi hj ⊢
        linarith [above (hj ▸ endParam_mem_paramDomain b : endParam b ∈ paramDomain (X.isArc j))
          (hi ▸ endParam_mem_paramDomain a : endParam a ∈ paramDomain (Y.isArc i))]
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_right]
          at hi hj he ⊢
        exact HY.end_ne i hi a j hj b he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          add_sub_add_right_eq_sub] at hs ht he ⊢
        exact HX.crossing_gap i j s hs t ht he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hs ht ⊢
        exact (above (innerDomain_subset _ hs) (innerDomain_subset _ ht)).trans_le (le_abs_self _)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hs ht ⊢
        rw [abs_sub_comm]
        exact (above (innerDomain_subset _ ht) (innerDomain_subset _ hs)).trans_le (le_abs_self _)
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_right]
          at hs ht he ⊢
        exact HY.crossing_gap i j s hs t ht he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          add_sub_add_right_eq_sub] at hi hj he ⊢
        exact HX.end_gap i hi a j hj b he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hi hj ⊢
        exact (above (hi ▸ endParam_mem_paramDomain a : endParam a ∈ paramDomain (X.isArc i))
          (hj ▸ endParam_mem_paramDomain b : endParam b ∈ paramDomain (Y.isArc j))).trans_le
            (le_abs_self _)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          Fin.append_right] at hi hj ⊢
        rw [abs_sub_comm]
        exact (above (hj ▸ endParam_mem_paramDomain b : endParam b ∈ paramDomain (X.isArc j))
          (hi ▸ endParam_mem_paramDomain a : endParam a ∈ paramDomain (Y.isArc i))).trans_le
            (le_abs_self _)
      | right j =>
        simp only [unionLiftHeight, unionLink, IsInGeneralPosition.union, Fin.append_right]
          at hi hj he ⊢
        exact HY.end_gap i hi a j hj b he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩

/-- The points of the lift of the union: those of the second lift, and those of the first moved
up. -/
lemma liftTangle_union_points (hS : S.BoundaryMarked) (HX : IsLiftHeight X hX r)
    (HY : IsLiftHeight Y hY r)
    (H : IsLiftHeight (unionLink hG) (unionLiftHeight hG hX hY M) r) :
    (liftTangle hS H).1.1 = Prod.map (id : S.carrier → S.carrier) (· + M) ''
      (liftTangle hS HX).1.1 ∪ (liftTangle hS HY).1.1 := by
  ext p
  simp only [mem_union, mem_image, mem_liftTangle_iff]
  constructor
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [unionLink, IsInGeneralPosition.union, Fin.append_left] at ht
      refine .inl ⟨_, ⟨i, t, ht, s, hs, rfl⟩, ?_⟩
      simp [liftBand, _root_.Skein.verticalBand, unionLiftHeight, unionLink,
        IsInGeneralPosition.union]
      ring
    | right j =>
      simp only [unionLink, IsInGeneralPosition.union, Fin.append_right] at ht
      refine .inr ⟨j, t, ht, s, hs, ?_⟩
      simp [liftBand, _root_.Skein.verticalBand, unionLiftHeight, unionLink,
        IsInGeneralPosition.union]
  · rintro (⟨_, ⟨i, t, ht, s, hs, rfl⟩, rfl⟩ | ⟨j, t, ht, s, hs, rfl⟩)
    · refine ⟨Fin.castAdd _ i, t, ?_, s, hs, ?_⟩
      · simpa [unionLink, IsInGeneralPosition.union] using ht
      · simp [liftBand, _root_.Skein.verticalBand, unionLiftHeight, unionLink,
          IsInGeneralPosition.union]
        ring
    · refine ⟨Fin.natAdd _ j, t, ?_, s, hs, ?_⟩
      · simpa [unionLink, IsInGeneralPosition.union] using ht
      · simp [liftBand, _root_.Skein.verticalBand, unionLiftHeight, unionLink,
          IsInGeneralPosition.union]

/-- The stack of two lifts is isotopic to the lift of the union. -/
theorem isotopicB_stack_liftTangle (hS : S.BoundaryMarked) (HX : IsLiftHeight X hX r)
    (HY : IsLiftHeight Y hY r) (hKX : ∀ i, ∀ t ∈ paramDomain (X.isArc i), |hX i t| + r ≤ K)
    (hKY : ∀ j, ∀ t ∈ paramDomain (Y.isArc j), |hY j t| + r ≤ K) (hM : 2 * K < M) :
    ((liftTangle hS HX).stack (liftTangle hS HY)).IsotopicB
      (liftTangle hS (isLiftHeight_unionLiftHeight hG HX HY hKX hKY hM)) := by
  set H := isLiftHeight_unionLiftHeight hG HX HY hKX hKY hM
  set T := liftTangle hS HX
  set T' := liftTangle hS HY
  obtain ⟨n, m, c, a, σ, ht, hB, he⟩ := T.2
  obtain ⟨n', m', c', a', σ', ht', hB', he'⟩ := T'.2
  have hbd : ∀ {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} (HL : IsLiftHeight L h r),
      (∀ i, ∀ t ∈ paramDomain (L.isArc i), |h i t| + r ≤ K) →
      ∀ p ∈ (liftTangle hS HL).1.1, |p.2| ≤ K := by
    intro L h HL hK p hp
    obtain ⟨i, t, hi, s, hs, rfl⟩ := (mem_liftTangle_iff hS HL).1 hp
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos HL.width_pos]
    exact le_trans (add_le_add le_rfl
      (mul_le_of_le_one_right HL.width_pos.le (abs_le.2 hs))) (hK i t hi)
  set w : ℝ → ℝ := Real.smoothTransition
  set H₁ : ℝ → ℝ → ℝ := fun u x => (1 - w u) * Real.exp x + w u * (x + M)
  set H₂ : ℝ → ℝ → ℝ := fun u x => (1 - w u) * (-Real.exp (-x)) + w u * x
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff
  have hw0 : ∀ u, 0 ≤ w u := Real.smoothTransition.nonneg
  have hw1 : ∀ u, 0 ≤ 1 - w u := fun u => sub_nonneg.2 (Real.smoothTransition.le_one u)
  have hd₁ : ∀ u x, 0 < deriv (H₁ u) x := fun u x => by
    have h : HasDerivAt (H₁ u) ((1 - w u) * Real.exp x + w u * 1) x :=
      ((Real.hasDerivAt_exp x).const_mul (1 - w u)).add
        (((hasDerivAt_id x).add_const M).const_mul (w u))
    rw [h.deriv]
    have := Real.exp_pos x
    rcases (hw0 u).eq_or_lt with h | h
    · simp only [← h]
      linarith
    · nlinarith [hw1 u]
  have hd₂ : ∀ u x, 0 < deriv (H₂ u) x := fun u x => by
    have h : HasDerivAt (H₂ u) ((1 - w u) * -(Real.exp (-x) * -1) + w u * 1) x :=
      (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg.const_mul (1 - w u)).add
        ((hasDerivAt_id x).const_mul (w u))
    rw [h.deriv]
    have := Real.exp_pos (-x)
    rcases (hw0 u).eq_or_lt with h | h
    · simp only [← h]
      linarith
    · nlinarith [hw1 u]
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ _root_.Skein.bandSystemSet c a,
      ∀ q ∈ _root_.Skein.bandSystemSet c' a', H₁ u p.2 ≠ H₂ u q.2 := by
    intro u _ p hp q hq e
    have h1 := (abs_le.1 (hbd HX hKX p (hB.symm ▸ hp))).1
    have h2 := (abs_le.1 (hbd HY hKY q (hB'.symm ▸ hq))).2
    have := Real.exp_pos p.2
    have := Real.exp_pos (-q.2)
    simp only [H₁, H₂] at e
    rcases (hw0 u).eq_or_lt with h | h
    · simp only [← h] at e
      linarith
    · nlinarith [hw1 u]
  have h10 : H₁ 0 = _root_.Skein.Height.up := funext fun x => by
    simp [H₁, w, _root_.Skein.Height.up]
  have h20 : H₂ 0 = _root_.Skein.Height.down := funext fun x => by
    simp [H₂, w, _root_.Skein.Height.down]
  have h11 : H₁ 1 = (· + M) := funext fun x => by simp [H₁, w]
  have h21 : H₂ 1 = id := funext fun x => by simp [H₂, w]
  obtain ⟨hs, hT⟩ := _root_.Skein.TangleStack.layers_deformation
    (_root_.Skein.TangleStack.isSmoothBandDeformation_const ht.1) (fun _ _ => ht)
    (_root_.Skein.TangleStack.isSmoothBandDeformation_const ht'.1) (fun _ _ => ht')
    (H₁ := H₁) (H₂ := H₂) (by fun_prop) hd₁ (by fun_prop) hd₂ hsep
  refine ⟨n + n', m + m', _, _, Fin.append σ σ', hs, hT, ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [h10, h20, _root_.Skein.TangleStack.bandSystemSet_append,
        _root_.Skein.TangleStack.bandSystemSet_comp, ← hB, ← hB']
      rfl
    · simp only [h10, h20, _root_.Skein.TangleStack.bandEnds_append,
        _root_.Skein.TangleStack.bandEnds_comp, ← he, ← he']
      rfl
  · have hpts : (liftTangle hS H).1.1 =
        Prod.map (id : S.carrier → S.carrier) (· + M) '' T.1.1 ∪ T'.1.1 :=
      liftTangle_union_points hG hS HX HY H
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [h11, h21, _root_.Skein.TangleStack.bandSystemSet_append,
        _root_.Skein.TangleStack.bandSystemSet_comp, ← hB, ← hB', Prod.map_id, image_id]
      exact hpts
    · simp only [h11, h21, _root_.Skein.TangleStack.bandEnds_append,
        _root_.Skein.TangleStack.bandEnds_comp, ← he, ← he', Prod.map_id, image_id]
      ext p
      simp only [mem_union, mem_image]
      rw [mem_liftTangle_ends_iff, hpts]
      simp only [T, T', mem_union, mem_image, mem_liftTangle_ends_iff]
      constructor
      · rintro ⟨⟨q, hq, rfl⟩ | hq, hm⟩
        exacts [.inl ⟨q, ⟨hq, hm⟩, rfl⟩, .inr ⟨hq, hm⟩]
      · rintro (⟨q, ⟨hq, hm⟩, rfl⟩ | ⟨hq, hm⟩)
        exacts [⟨.inl ⟨q, hq, rfl⟩, hm⟩, ⟨.inr hq, hm⟩]

/-- The exponents of two lifts add up to the exponent of the lift of the union. -/
lemma liftExponent_unionLiftHeight
    (hKX : ∀ i, ∀ t ∈ paramDomain (X.isArc i), |hX i t| + r ≤ K)
    (hKY : ∀ j, ∀ t ∈ paramDomain (Y.isArc j), |hY j t| + r ≤ K) (hr : 0 ≤ r) (hM : 2 * K < M) :
    liftExponent (unionLink hG) (unionLiftHeight hG hX hY M) =
      liftExponent X hX + liftExponent Y hY := by
  classical
  simp only [liftExponent, ← Link.sum_pairWeight]
  let g : X.ends ⊕ Y.ends → (unionLink hG).ends := Sum.elim
    (fun c => ⟨(Fin.castAdd _ c.1.1, c.1.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Fin.append_left _ _ _).trans (CurveDiagram.isArc_of_mem_ends c)⟩⟩)
    fun c => ⟨(Fin.natAdd _ c.1.1, c.1.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Fin.append_right _ _ _).trans (CurveDiagram.isArc_of_mem_ends c)⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · intro x y e
      have e1 := congrArg (fun z : (unionLink hG).ends => z.1.1.val) e
      have e2 := congrArg (fun z : (unionLink hG).ends => z.1.2) e
      rcases x with c | c <;> rcases y with d | d <;> simp [g] at e1 e2
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext e1) e2))
      · have := c.1.1.isLt
        omega
      · have := d.1.1.isLt
        omega
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext e1) e2))
    · rintro ⟨⟨i, b⟩, ha⟩
      have hi := CurveDiagram.isArc_of_mem_ends (D := (unionLink hG).toCurveDiagram) ⟨(i, b), ha⟩
      induction i using Fin.addCases with
      | left i =>
        exact ⟨.inl ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Fin.append_left _ _ _).symm.trans hi⟩⟩, rfl⟩
      | right j =>
        exact ⟨.inr ⟨(j, b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Fin.append_right _ _ _).symm.trans hi⟩⟩, rfl⟩
  have hend : ∀ (L : Link S) (c : L.ends), endParam c.1.2 ∈ paramDomain (L.isArc c.1.1) :=
    fun L c => (congrArg paramDomain (CurveDiagram.isArc_of_mem_ends c)).ge
      (endParam_mem_paramDomain _)
  have hlt : ∀ (c : X.ends) (d : Y.ends),
      hY d.1.1 (endParam d.1.2) < hX c.1.1 (endParam c.1.2) + M := fun c d => by
    have := (abs_le.1 (le_refl |hX c.1.1 (endParam c.1.2)|)).1
    have := (abs_le.1 (le_refl |hY d.1.1 (endParam d.1.2)|)).2
    linarith [hKX _ _ (hend X c), hKY _ _ (hend Y d)]
  rw [← (Equiv.ofBijective g hg).sum_comp]
  simp only [Equiv.ofBijective_apply, fun a => ((Equiv.ofBijective g hg).sum_comp
    (fun b => (unionLink hG).pairWeight (unionLiftHeight hG hX hY M) a b)).symm,
    Fintype.sum_sum_type]
  have hXX : ∀ c d, (unionLink hG).pairWeight (unionLiftHeight hG hX hY M) (g (.inl c))
      (g (.inl d)) = X.pairWeight hX c d := fun c d => by
    simp [g, Link.pairWeight, unionLink, unionLiftHeight, IsInGeneralPosition.union,
      CurveDiagram.endPoint, CurveDiagram.endVec, Link.endHeight, sign_squash_sub]
    congr 1
  have hYY : ∀ c d, (unionLink hG).pairWeight (unionLiftHeight hG hX hY M) (g (.inr c))
      (g (.inr d)) = Y.pairWeight hY c d := fun c d => by
    simp [g, Link.pairWeight, unionLink, unionLiftHeight, IsInGeneralPosition.union,
      CurveDiagram.endPoint, CurveDiagram.endVec, Link.endHeight, sign_squash_sub]
    congr 1
  have hXY : ∀ c d, (unionLink hG).pairWeight (unionLiftHeight hG hX hY M) (g (.inl c))
      (g (.inr d)) = 0 := fun c d => by
    have h1 : squash (Y.height d.1.1 (endParam d.1.2)) <
        squash (X.height c.1.1 (endParam c.1.2)) + 1 := by
      linarith [(squash_mem (X.height c.1.1 (endParam c.1.2))).1,
        (squash_mem (Y.height d.1.1 (endParam d.1.2))).2]
    simp [g, Link.pairWeight, unionLink, unionLiftHeight, IsInGeneralPosition.union,
      Link.endHeight, sign_pos (sub_pos.2 h1), (hlt c d).not_gt]
  have hYX : ∀ c d, (unionLink hG).pairWeight (unionLiftHeight hG hX hY M) (g (.inr c))
      (g (.inl d)) = 0 := fun c d => by
    have h1 : squash (Y.height c.1.1 (endParam c.1.2)) <
        squash (X.height d.1.1 (endParam d.1.2)) + 1 := by
      linarith [(squash_mem (X.height d.1.1 (endParam d.1.2))).1,
        (squash_mem (Y.height c.1.1 (endParam c.1.2))).2]
    simp [g, Link.pairWeight, unionLink, unionLiftHeight, IsInGeneralPosition.union,
      Link.endHeight, sign_neg (sub_neg.2 h1), hlt d c]
  simp only [hXX, hYY, hXY, hYX, Finset.sum_const_zero, add_zero, zero_add]

/-- The empty link has the class `1`. -/
theorem liftValue_empty {hS : S.BoundaryMarked}
    {o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier} {R : Type*} [CommRing R] {v : Rˣ} :
    liftValue hS o v (Link.empty S) = 1 := by
  set h := fieldHeight (Link.exists_isLiftHeight hS (Link.empty S)).choose (Link.empty S)
  have he : ∀ a : (Link.empty S).ends, False := fun a => a.1.1.elim0
  have hE : liftExponent (Link.empty S) h = 0 := by
    rw [liftExponent, ← Link.sum_pairWeight]
    exact Finset.sum_eq_zero fun a _ => (he a).elim
  rw [liftValue, hE, zpow_zero, Units.val_one, one_smul, _root_.Skein.MullerSkein.one_def]
  refine congrArg (_root_.Skein.MullerSkein.mk o _ R (v ^ 2)) (Subtype.ext (Prod.ext ?_ ?_))
  · exact eq_empty_of_forall_notMem fun p hp => ((mem_liftTangle_iff hS _).1 hp).choose.elim0
  · exact funext fun l => eq_empty_of_forall_notMem fun p hp =>
      ((mem_liftTangle_iff hS _).1 ((mem_liftTangle_ends_iff hS _ l).1 hp).1).choose.elim0

/-- The class of a superposition is the product of the classes. -/
theorem HasLiftExchange.liftValue_mul {hS : S.BoundaryMarked}
    {o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier} {R : Type*} [CommRing R] {v : Rˣ}
    (hex : HasLiftExchange hS o v) {L : Link S} (h : Link.IsSuperposition X Y L) :
    liftValue hS o v X * liftValue hS o v Y = liftValue hS o v L := by
  obtain ⟨hu, ho⟩ := h
  have hG := hu.isInGeneralPosition
  have hU : L.IsHomotopic (unionLink hG) := .of_eq (hu.1.trans (image_unionLink hG).symm) <|
    funext fun x => funext₂ fun u w => propext ((ho x u w).trans (unionLink_isOver hG x u w).symm)
  obtain ⟨GX, -, rX, HX⟩ := Link.exists_isLiftHeight hS X
  obtain ⟨GY, -, rY, HY⟩ := Link.exists_isLiftHeight hS Y
  have hr := lt_min HX.width_pos HY.width_pos
  have HX' := HX.mono hr (min_le_left rX rY)
  have HY' := HY.mono hr (min_le_right rX rY)
  obtain ⟨KX, hKX⟩ := HX'.exists_height_bound
  obtain ⟨KY, hKY⟩ := HY'.exists_height_bound
  have hKX' := fun i t ht => (hKX i t ht).trans (le_max_left KX KY)
  have hKY' := fun i t ht => (hKY i t ht).trans (le_max_right KX KY)
  have hM : 2 * max KX KY < 2 * max KX KY + 1 := lt_add_one _
  rw [hex.liftValue_eq_of_isHomotopic hU, hex.liftValue_eq_smul_mk HX',
    hex.liftValue_eq_smul_mk HY',
    hex.liftValue_eq_smul_mk (isLiftHeight_unionLiftHeight hG HX' HY' hKX' hKY' hM),
    smul_mul_smul_comm, _root_.Skein.MullerSkein.mk_mul_mk,
    liftExponent_unionLiftHeight hG hKX' hKY' hr.le hM, zpow_add, Units.val_mul]
  exact congrArg _ (_root_.Skein.MullerSkein.mk_eq_of_isotopic _ _ _ _
    (isotopicB_stack_liftTangle hG hS HX' HY' hKX' hKY' hM))

end Canon.MarkedSurface

end
