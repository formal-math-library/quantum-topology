/-
The spliced section of two pieces and the defect of the glued equation at it.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections

/-!
# The spliced section and its defect

Where a piece is seen in patching the spliced section differs from the moved zero by the tails of
the two zeros.  So its values stay well inside the ball, and for glued coefficients the value of
the equation at it is small once the neck is long and the coefficients are near the moved ones.

## Main results

* `FloerAnalysis.Punctured.norm_gluedSection_sub_le`: the distance to the moved zeros.
* `FloerAnalysis.Punctured.ae_norm_val_gluedSection_le`: the values.
* `FloerAnalysis.Punctured.exists_norm_op_gluedSection_le`: the defect.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ}

/-- A sum over the two pieces, the piece `k` first. -/
theorem sum_bool_eq {M : Type*} [AddCommMonoid M] (f : Bool → M) (k : Bool) :
    ∑ j, f j = f k + f (!k) := by
  cases k <;> simp [add_comm]

/-- The jet of the zero of the piece `k` at a point of the glued strip. -/
def movedJet (T : ℝ) (k : Bool) (x : ℝ × ℝ) : V × V × V :=
  ((P k).jets.val (P k).sol (moveTime (glueShift T k) x),
    scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
      (P k).jets.ds (P k).sol (moveTime (glueShift T k) x),
    scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
      (P k).jets.dt (P k).sol (moveTime (glueShift T k) x))

/-- The moved jet is bounded by the stored jet of the zero. -/
theorem ae_norm_movedJet_le (T : ℝ) (k : Bool) :
    ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖movedJet P T k x‖ ≤
      ‖((P k).sol : Lp (V × V × V) p (puncturedMeasure (C k))) (moveTime (glueShift T k) x)‖ := by
  filter_upwards [ae_moveTime ((P k).isStoredJets (P k).sol) (gluePunctures C T) (glueShift T k)]
    with x ⟨h₁, h₂, h₃⟩
  have hsmul : ∀ v : V, ‖scaleRatio (C k) (gluePunctures C T) (glueShift T k) x • v‖ ≤ ‖v‖ :=
    fun v => by
      rw [norm_smul, Real.norm_of_nonneg (scaleRatio_nonneg ..)]
      exact mul_le_of_le_one_left (norm_nonneg v) (scaleRatio_le_one C T k x)
  rw [movedJet, h₁, h₂, h₃]
  exact norm_prod_le_iff.2 ⟨norm_fst_le
    (((P k).sol : Lp (V × V × V) p (puncturedMeasure (C k))) _), norm_prod_le_iff.2
    ⟨(hsmul _).trans ((norm_fst_le _).trans (norm_snd_le _)),
      (hsmul _).trans ((norm_snd_le _).trans (norm_snd_le _))⟩⟩

/-- The values and derivatives of the spliced section. -/
theorem coeFn_jets_gluedSection (hN : IsLongNeck C T)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      J.val (gluedSection P hN) x = ∑ k, spliceCut T k x.2 • (movedJet P T k x).1 ∧
      J.ds (gluedSection P hN) x = ∑ k, spliceCut T k x.2 • (movedJet P T k x).2.1 ∧
      J.dt (gluedSection P hN) x = ∑ k, (spliceCut T k x.2 • (movedJet P T k x).2.2 +
        (scale (gluePunctures C T) x * deriv (spliceCut T k) x.2) • (movedJet P T k x).1) := by
  have hk := fun k => coeFn_jets_shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_splice k)
    (P k).isStoredJets hJ (P k).sol
  filter_upwards [hk true, hk false,
    Lp.coeFn_add (J.val (shiftSections (hN.isShiftCut_splice true) (P true).sol))
      (J.val (shiftSections (hN.isShiftCut_splice false) (P false).sol)),
    Lp.coeFn_add (J.ds (shiftSections (hN.isShiftCut_splice true) (P true).sol))
      (J.ds (shiftSections (hN.isShiftCut_splice false) (P false).sol)),
    Lp.coeFn_add (J.dt (shiftSections (hN.isShiftCut_splice true) (P true).sol))
      (J.dt (shiftSections (hN.isShiftCut_splice false) (P false).sol))]
    with x ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ e₁ e₂ e₃
  simp only [gluedSection, Fintype.sum_bool, map_add, e₁, e₂, e₃, Pi.add_apply, a₁, a₂, a₃, b₁, b₂,
    b₃, movedJet]
  exact ⟨trivial, trivial, trivial⟩

/-- The slope of a cut-off seen by scaled jets. -/
theorem abs_scale_mul_le {C' : Finset ℝ} {x : ℝ × ℝ} {d L : ℝ} (h : |d| ≤ L) :
    |scale C' x * d| ≤ L := by
  rw [abs_mul, abs_of_pos (scale_spec C' x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (scale_spec C' x).2.1).trans h

/-- Away from the middle of the neck the cut-offs of splicing are constant. -/
theorem spliceCut_eq (T : ℝ) {t : ℝ} :
    (t - T < -2 → (spliceCut T false t = 1 ∧ deriv (spliceCut T false) t = 0) ∧
      spliceCut T true t = 0 ∧ deriv (spliceCut T true) t = 0) ∧
    (2 < t - T → (spliceCut T true t = 1 ∧ deriv (spliceCut T true) t = 0) ∧
      spliceCut T false t = 0 ∧ deriv (spliceCut T false) t = 0) := by
  have hd : ∀ k, deriv (spliceCut T k) t =
      deriv (bif k then GLUA.rightCutoff else GLUA.leftCutoff) (t - T) := fun k =>
    deriv_comp_sub_const ..
  simp only [hd, spliceCut, cond_true, cond_false]
  exact ⟨fun h => ⟨⟨GLUA.leftCutoff_eq_one h.le, GLUA.deriv_leftCutoff_eq_zero (Or.inl h)⟩,
      GLUA.rightCutoff_eq_zero (by linarith),
      GLUA.deriv_rightCutoff_eq_zero (Or.inl (by linarith))⟩,
    fun h => ⟨⟨GLUA.rightCutoff_eq_one h.le, GLUA.deriv_rightCutoff_eq_zero (Or.inr h)⟩,
      GLUA.leftCutoff_eq_zero (by linarith),
      GLUA.deriv_leftCutoff_eq_zero (Or.inr (by linarith))⟩⟩

/-- Within four units of the middle of a long neck both pieces are seen, in their tails. -/
theorem insCut_ne_zero_and_tail (hT : 16 ≤ T) {x : ℝ × ℝ} (h₁ : -4 ≤ x.2 - T) (h₂ : x.2 - T ≤ 4)
    (k : Bool) : insCut T k x.2 ≠ 0 ∧ T / 2 ≤ endHeight k (moveTime (glueShift T k) x) := by
  have hq : 4 * (x.2 - T) / T ≤ 1 ∧ -1 ≤ 4 * (x.2 - T) / T := by
    rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
    constructor <;> linarith
  cases k <;> simp only [insCut, GLUA.pieceCut, endHeight, moveTime, glueShift, cond_true,
    cond_false]
  · exact ⟨by rw [GLUA.lowerCut_eq_one (by linarith)]; exact one_ne_zero, by linarith⟩
  · exact ⟨by rw [GLUA.upperCut_eq_one (by linarith)]; exact one_ne_zero, by linarith⟩

/-- Where the piece `k` is seen, the cut-off of its own zero differs from one only in the tail, and
that of the other zero is not zero only where the other piece is seen in its tail. -/
theorem tail_of_spliceCut (hT : 16 ≤ T) {k : Bool} {x : ℝ × ℝ} (hk : insCut T k x.2 ≠ 0) :
    (spliceCut T k x.2 ≠ 1 ∨ deriv (spliceCut T k) x.2 ≠ 0 →
      T / 2 ≤ endHeight k (moveTime (glueShift T k) x)) ∧
    (spliceCut T (!k) x.2 ≠ 0 ∨ deriv (spliceCut T (!k)) x.2 ≠ 0 →
      insCut T (!k) x.2 ≠ 0 ∧ T / 2 ≤ endHeight (!k) (moveTime (glueShift T (!k)) x)) := by
  have hs := le_of_insCut_ne_zero (by linarith) hk
  obtain ⟨hl, hr⟩ := spliceCut_eq T (t := x.2)
  rcases lt_or_ge (x.2 - T) (-4) with h | h
  · obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hl (by linarith)
    cases k <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] at hs ⊢
    · exact ⟨fun h' => absurd h' (by simp [a₁, a₂]), fun h' => absurd h' (by simp [b₁, b₂])⟩
    · refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [endHeight, moveTime, glueShift, cond_true]
        linarith
      · simp only [insCut, GLUA.pieceCut, endHeight, moveTime, glueShift, cond_false, sub_zero]
        refine ⟨?_, by linarith⟩
        rw [GLUA.lowerCut_eq_one]
        · exact one_ne_zero
        · have : 4 * (x.2 - T) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          linarith
  rcases le_or_gt (x.2 - T) 4 with h' | h'
  · exact ⟨fun _ => (insCut_ne_zero_and_tail hT h h' k).2,
      fun _ => insCut_ne_zero_and_tail hT h h' (!k)⟩
  · obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hr (by linarith)
    cases k <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] at hs ⊢
    · refine ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [endHeight, moveTime, glueShift, cond_false, sub_zero]
        linarith
      · simp only [insCut, GLUA.pieceCut, endHeight, moveTime, glueShift, cond_true]
        refine ⟨?_, by linarith⟩
        rw [GLUA.upperCut_eq_one]
        · exact one_ne_zero
        · have : 0 ≤ 4 * (x.2 - T) / T := div_nonneg (by linarith) (by linarith)
          linarith
    · exact ⟨fun h' => absurd h' (by simp [a₁, a₂]), fun h' => absurd h' (by simp [b₁, b₂])⟩

/-- **The distance to the moved zeros.**  Where the piece `k` is seen, the spliced section differs
from the moved zero by a multiple of the bounds of the tails. -/
theorem norm_gluedSection_sub_le (hT : 16 ≤ T) (hN : IsLongNeck C T)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) {L : ℝ} (hL : ∀ T k t, |deriv (spliceCut T k) t| ≤ L) :
    ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ∀ k, insCut T k x.2 ≠ 0 →
      (∀ b : ℝ, 0 ≤ b → (∀ j, insCut T j x.2 ≠ 0 →
          T / 2 ≤ endHeight j (moveTime (glueShift T j) x) → ‖(movedJet P T j x).1‖ ≤ b) →
        ‖J.val (gluedSection P hN) x - (movedJet P T k x).1‖ ≤ 3 * b) ∧
      ∀ b : ℝ, 0 ≤ b → (∀ j, insCut T j x.2 ≠ 0 →
          T / 2 ≤ endHeight j (moveTime (glueShift T j) x) → ‖movedJet P T j x‖ ≤ b) →
        ‖J.dt (gluedSection P hN) x - (movedJet P T k x).2.2‖ ≤ (3 + L + L) * b := by
  filter_upwards [coeFn_jets_gluedSection P hN hJ] with x ⟨hv, _, hd⟩ k hk
  obtain ⟨hown, hother⟩ := tail_of_spliceCut hT hk
  have hcut := fun j => (isCutoff_spliceCut T j).abs_le_one x.2
  have hd₀ : ∀ j, scale (gluePunctures C T) x * deriv (spliceCut T j) x.2 ≠ 0 →
      deriv (spliceCut T j) x.2 ≠ 0 := fun j => right_ne_zero_of_mul
  refine ⟨fun b hb hbd => ?_, fun b hb hbd => ?_⟩
  · rw [hv, sum_bool_eq _ k]
    exact GLUA.norm_cut_sum_sub_le (hcut k) (hcut _) (fun h => hbd k hk (hown (Or.inl h)))
      (fun h => hbd _ (hother (Or.inl h)).1 (hother (Or.inl h)).2) hb
  · rw [hd, sum_bool_eq _ k, add_add_add_comm]
    set j' : V × V × V := if spliceCut T (!k) x.2 = 0 ∧ deriv (spliceCut T (!k)) x.2 = 0 then 0
      else movedJet P T (!k) x with hj'
    have hj : ‖j'‖ ≤ b := by
      rw [hj']
      split_ifs with h
      · simpa using hb
      · obtain ⟨h₁, h₂⟩ := hother (not_and_or.1 h)
        exact hbd _ h₁ h₂
    have he : spliceCut T (!k) x.2 • (movedJet P T (!k) x).2.2 =
        spliceCut T (!k) x.2 • j'.2.2 ∧
        (scale (gluePunctures C T) x * deriv (spliceCut T (!k)) x.2) • (movedJet P T (!k) x).1 =
          (scale (gluePunctures C T) x * deriv (spliceCut T (!k)) x.2) • j'.1 := by
      rw [hj']
      split_ifs with h
      · simp [h.1, h.2]
      · exact ⟨rfl, rfl⟩
    rw [he.1, he.2]
    exact (GLUA.norm_cut_jet_sub_le (hcut k) (hcut _) (abs_scale_mul_le (hL T k x.2))
      (abs_scale_mul_le (hL T (!k) x.2)) hb
      (fun h => hbd k hk (hown (h.imp_right (hd₀ k)))) hj).2

/-- The values of the spliced section are those of at most one cut off zero. -/
theorem ae_norm_val_gluedSection_le (hN : IsLongNeck C T) {r : ℝ}
    (hr : ∀ k, (P k).coeff.radius = r)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      ‖J.val (gluedSection P hN) x‖ ≤ r / 2 := by
  have hk := fun k => ae_moveTime (P k).ae_norm_sol_le (gluePunctures C T) (glueShift T k)
  filter_upwards [coeFn_jets_gluedSection P hN hJ, hk true, hk false] with x ⟨hv, _, _⟩ h₁ h₀
  rw [hr] at h₁ h₀
  have hb : ∀ k, ‖spliceCut T k x.2 • (movedJet P T k x).1‖ ≤ r / 2 := fun k => by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((isCutoff_spliceCut T k).abs_le_one _)).trans ?_
    cases k <;> assumption
  rw [hv, Fintype.sum_bool]
  rcases le_total (x.2 - T) 0 with h | h
  · rw [show spliceCut T true x.2 = 0 from GLUA.rightCutoff_eq_zero (h.trans zero_le_one),
      zero_smul, zero_add]
    exact hb false
  · rw [show spliceCut T false x.2 = 0 from GLUA.leftCutoff_eq_zero (by linarith), zero_smul,
      add_zero]
    exact hb true

/-- The bound of the operators between the pieces and the glued strip. -/
def neckFactor (C : Bool → Finset ℝ) : ℝ≥0 :=
  (1 + 18 * ((C false).card + (C true).card) : ℕ)

/-- Shifts between a piece and the glued strip are weighted moves with one constant. -/
theorem IsShiftCut.isWeightedMove_glue {k : Bool} {χ : ℝ → ℝ} {τ : ℝ}
    (h : IsShiftCut (C k) (gluePunctures C T) χ τ) :
    IsWeightedMove (puncturedMeasure (gluePunctures C T)) (puncturedMeasure (C k)) (shiftRegion χ)
        (moveTime τ) (scaleRatio (C k) (gluePunctures C T) τ) (neckFactor C) :=
  h.isWeightedMove.mono (Nat.cast_le.2 (by
    have := card_gluePunctures_le C T
    cases k <;> omega))

/-- The same for the shifts back to a piece. -/
theorem IsShiftCut.isWeightedMove_piece {k : Bool} {χ : ℝ → ℝ} {τ : ℝ}
    (h : IsShiftCut (gluePunctures C T) (C k) χ τ) :
    IsWeightedMove (puncturedMeasure (C k)) (puncturedMeasure (gluePunctures C T)) (shiftRegion χ)
        (moveTime τ) (scaleRatio (gluePunctures C T) (C k) τ) (neckFactor C) :=
  h.isWeightedMove.mono (Nat.cast_le.2 (by
    have := card_gluePunctures_le C T
    cases k <;> omega))

/-- The part of the zero of the piece `k` at heights beyond `T / 2` towards the common end tends to
zero in `L^p`. -/
theorem exists_sol_tail (hp : p ≠ ∞) (k : Bool) :
    ∃ u : ℝ → Lp (V × V × V) p (puncturedMeasure (C k)), Tendsto u atTop (𝓝 0) ∧
      ∀ T, ∀ᵐ y ∂puncturedMeasure (C k), T / 2 ≤ endHeight k y →
        u T y = ((P k).sol : Lp (V × V × V) p (puncturedMeasure (C k))) y := by
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp ((P k).sol : Lp (V × V × V) p (puncturedMeasure (C k)))
    (A := fun T => bif k then Iic (-T / 2) else Ici (T / 2))
    (fun T => by cases k <;> [exact measurableSet_Ici; exact measurableSet_Iic])
    (fun t => by
      filter_upwards [eventually_gt_atTop (2 * |t|)] with T hT h
      cases k <;> simp only [cond_true, cond_false, mem_Iic, mem_Ici] at h <;>
        linarith [le_abs_self t, neg_abs_le t])
  refine ⟨u, hu, fun T => (hue T).mono fun y hy h => hy ?_⟩
  cases k <;> simp only [endHeight, cond_true, cond_false, mem_Iic, mem_Ici] at h ⊢ <;> linarith

/-- The tails of both zeros, read on the glued strip. -/
theorem eventually_exists_tail (hp : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, IsLongNeck C T →
      ∃ g : Bool → Lp (V × V × V) p (puncturedMeasure (gluePunctures C T)),
        (∀ k, ‖g k‖ ≤ ε) ∧ ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ∀ k,
          insCut T k x.2 ≠ 0 → T / 2 ≤ endHeight k (moveTime (glueShift T k) x) →
            ‖movedJet P T k x‖ ≤ ‖g k x‖ := by
  choose u hu hue using exists_sol_tail P hp
  have hc : (0 : ℝ) < (1 + neckFactor C) ^ 2 := by positivity
  have hsmall : ∀ k, ∀ᶠ T in atTop, ‖u k T‖ ≤ ε / (1 + neckFactor C) ^ 2 := fun k =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (hu k)).eventually_le_const (div_pos hε hc)
  filter_upwards [eventually_all.2 hsmall] with T hT hN
  have hmove := fun k => (hN.isShiftCut_ins k).isWeightedMove_glue
  refine ⟨fun k => substitution (hmove k).isSubstitution_val (u k T), fun k => ?_,
    ae_all_iff.2 fun k => ?_⟩
  · refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (IsWeightedMove.norm_substitution_le _ (le_add_of_nonneg_right zero_le)) (hT k) (norm_nonneg _)
      (sq_nonneg _))).trans_eq ?_
    field_simp
  · filter_upwards [coeFn_substitution (hmove k).isSubstitution_val (u k T),
      ae_moveTime (hue k T) (gluePunctures C T) (glueShift T k), ae_norm_movedJet_le P T k,
      ae_mem_interior (gluePunctures C T)] with x hx htail hm hs hne hend
    have hA : x ∈ shiftRegion (insCut T k) :=
      ⟨interior_subset hs, subset_tsupport _ (Function.mem_support.2 hne)⟩
    refine hm.trans_eq ?_
    rw [hx, substitutionFun, indicator_of_mem hA, ContinuousLinearMap.id_apply, htail hend]

/-- The value of the glued expression at the spliced section, at one point: on either side of the
middle it is near the moved value of the equation of that piece, in the middle all is small. -/
theorem ae_norm_opFun_gluedSection_le (hT : 16 ≤ T) (hN : IsLongNeck C T) {R₀ B δ L : ℝ}
    (hR₀ : R₀ + 4 < T) (hP : IsJoinedPieces P R₀) (hL : ∀ T k t, |deriv (spliceCut T k) t| ≤ L)
    {J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p)}
    (hJ : IsStoredJets J) {c : Coefficients (puncturedMeasure (gluePunctures C T)) p V}
    (hc : IsGluedCoefficients P c R₀ B δ) (hin : c.InBall J (gluedSection P hN))
    (g : Bool → Lp (V × V × V) p (puncturedMeasure (gluePunctures C T)))
    (hg : ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ∀ k,
      insCut T k x.2 ≠ 0 → T / 2 ≤ endHeight k (moveTime (glueShift T k) x) →
        ‖movedJet P T k x‖ ≤ ‖g k x‖) :
    ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      ‖c.opFun J (gluedSection P hN) x‖ ≤ (2 + B * (4 + 2 * L)) * (‖g false x‖ + ‖g true x‖) ∨
      ∃ k, insCut T k x.2 ≠ 0 ∧ ‖c.opFun J (gluedSection P hN) x‖ ≤
        2 * δ * (‖movedJet P T k x‖ +
          (core (C k) R₀).indicator 1 (moveTime (glueShift T k) x)) := by
  have hzero : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      (P k).coeff.opFun (P k).jets (P k).sol (moveTime (glueShift T k) x) = 0 := fun k =>
    ae_moveTime (((P k).coeff.coeFn_op (P k).jets (P k).inBall).symm.trans
      ((Lp.ext_iff.1 (P k).op_sol).trans (Lp.coeFn_zero _ _ _))) _ _
  filter_upwards [coeFn_jets_gluedSection P hN hJ, hg, hin, c.ae_hasFDeriv_b, c.ae_bound,
    ae_all_iff.2 hc.near, ae_all_iff.2 hzero,
    ae_all_iff.2 fun k => ae_moveTime (P k).inBall (gluePunctures C T) (glueShift T k),
    ae_moveTime hP.zero_end (gluePunctures C T) (glueShift T false)]
    with x ⟨hv, hs, hd⟩ hgx hx hB hbd hnear hz' hi' hb0
  have side : ∀ k, x.2 ∈ neckSide T k → insCut T k x.2 ≠ 0 → spliceCut T k x.2 = 1 →
      deriv (spliceCut T k) x.2 = 0 → spliceCut T (!k) x.2 = 0 →
      deriv (spliceCut T (!k)) x.2 = 0 →
      ∃ k, insCut T k x.2 ≠ 0 ∧ ‖c.opFun J (gluedSection P hN) x‖ ≤
        2 * δ * (‖movedJet P T k x‖ +
          (core (C k) R₀).indicator 1 (moveTime (glueShift T k) x)) := by
    intro k hk hne e₁ e₂ e₃ e₄
    refine ⟨k, hne, ?_⟩
    have hz := hz' k
    have hi := hi' k
    obtain ⟨na, -, -, nb⟩ := hnear k hk _ hi
    rw [Coefficients.opFun] at hz ⊢
    rw [hv, hs, hd, sum_bool_eq _ k, sum_bool_eq _ k, sum_bool_eq _ k, e₁, e₂, e₃, e₄]
    simp only [one_smul, mul_zero, zero_smul, add_zero, movedJet]
    set ρ := scaleRatio (C k) (gluePunctures C T) (glueShift T k) x
    set y := moveTime (glueShift T k) x
    have : GLUB.quasilinear (c.a x) (c.b x) ((P k).jets.val (P k).sol y)
        (ρ • (P k).jets.ds (P k).sol y) (ρ • (P k).jets.dt (P k).sol y) =
        ρ • GLUB.quasilinear ((P k).coeff.a y) ((P k).coeff.b y) ((P k).jets.val (P k).sol y)
          ((P k).jets.ds (P k).sol y) ((P k).jets.dt (P k).sol y) +
        (c.a x ((P k).jets.val (P k).sol y) - (P k).coeff.a y ((P k).jets.val (P k).sol y))
          (ρ • (P k).jets.dt (P k).sol y) +
        (c.b x ((P k).jets.val (P k).sol y) -
          ρ • (P k).coeff.b y ((P k).jets.val (P k).sol y)) := by
      simp only [GLUB.quasilinear, sub_apply, smul_add, map_smul, smul_sub]
      abel
    have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans na
    have hind : 0 ≤ (core (C k) R₀).indicator (1 : ℝ × ℝ → ℝ) y :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    rw [this, hz, smul_zero, zero_add, two_mul, add_mul]
    exact norm_add_le_of_le
      ((ContinuousLinearMap.le_of_opNorm_le _ na _).trans (mul_le_mul_of_nonneg_left
        ((le_max_of_le_right (le_max_right _ _)).trans (le_add_of_nonneg_right hind)) hδ₀))
      (nb.trans (mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) le_rfl) hδ₀))
  obtain ⟨hl, hr⟩ := spliceCut_eq T (t := x.2)
  rcases lt_or_ge (x.2 - T) (-4) with h | h
  · obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hl (by linarith)
    refine Or.inr (side false (show x.2 ≤ 3 * T / 2 by linarith) ?_ a₁ a₂ b₁ b₂)
    rw [insCut, show GLUA.pieceCut T false = GLUA.lowerCut (-1) T from rfl, GLUA.lowerCut_eq_one]
    · exact one_ne_zero
    · have : 4 * (x.2 - T) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
  rcases le_or_gt (x.2 - T) 4 with h' | h'
  swap
  · obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hr (by linarith)
    refine Or.inr (side true (show T / 2 ≤ x.2 by linarith) ?_ a₁ a₂ b₁ b₂)
    rw [insCut, show GLUA.pieceCut T true = GLUA.upperCut 2 T from rfl, GLUA.upperCut_eq_one]
    · exact one_ne_zero
    · have : 0 ≤ 4 * (x.2 - T) / T := div_nonneg (by linarith) (by linarith)
      linarith
  -- in the middle of the neck both zeros are in their tails
  refine Or.inl ?_
  have hb : ∀ k, ‖movedJet P T k x‖ ≤ ‖g k x‖ := fun k =>
    have hm := insCut_ne_zero_and_tail hT h h' k
    hgx k hm.1 hm.2
  have hmem : (0 : V) ∈ closedBall (0 : V) (P false).coeff.radius :=
    mem_closedBall_self (P false).coeff.radius_pos.le
  have hc0 : c.b x 0 = 0 := by
    have hb0' : (P false).coeff.b (moveTime (glueShift T false) x) 0 = 0 :=
      hb0 (by simp only [moveTime, glueShift, cond_false, sub_zero]; linarith)
    have := (hnear false (show x.2 ≤ 3 * T / 2 by linarith) 0 hmem).2.2.2
    have hy : moveTime (glueShift T false) x ∉ core (C false) R₀ := fun hy => by
      have := hy.1.2.2
      simp only [moveTime, glueShift, cond_false, sub_zero] at this
      linarith
    rw [hb0', smul_zero, sub_zero, norm_zero, indicator_of_notMem hy, add_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hB₀ : 0 ≤ B := c.bound_nonneg.trans hc.bound_le
  refine (GLUB.norm_quasilinear_le (convex_closedBall _ _) (fun z hz => (hbd z hz).1) hB
    (fun z hz => (hbd z hz).2.2) (mem_closedBall_self c.radius_pos.le) hx _ _).trans ?_
  rw [hc0, norm_zero, add_zero, hv, hs, hd, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have key : ∀ (a : ℝ) (v : V) (M b : ℝ), |a| ≤ M → ‖v‖ ≤ b → ‖a • v‖ ≤ M * b := fun a v M b ha hv => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha hv (norm_nonneg _) ((abs_nonneg _).trans ha)
  have hcut := fun j => (isCutoff_spliceCut T j).abs_le_one x.2
  have n₁ := fun k => (norm_fst_le (movedJet P T k x)).trans (hb k)
  have n₂ := fun k => ((norm_fst_le _).trans (norm_snd_le (movedJet P T k x))).trans (hb k)
  have n₃ := fun k => ((norm_snd_le _).trans (norm_snd_le (movedJet P T k x))).trans (hb k)
  have hC := c.bound_nonneg
  refine (add_le_add (add_le_add (norm_add_le_of_le (key _ _ _ _ (hcut _) (n₂ _))
      (key _ _ _ _ (hcut _) (n₂ _))) (mul_le_mul hc.bound_le (norm_add_le_of_le
        (norm_add_le_of_le (key _ _ _ _ (hcut _) (n₃ _))
          (key _ _ _ _ (abs_scale_mul_le (hL T true x.2)) (n₁ _)))
        (norm_add_le_of_le (key _ _ _ _ (hcut _) (n₃ _))
          (key _ _ _ _ (abs_scale_mul_le (hL T false x.2)) (n₁ _)))) (norm_nonneg _) hB₀))
    (mul_le_mul hc.bound_le (norm_add_le_of_le (key _ _ _ _ (hcut _) (n₁ _))
      (key _ _ _ _ (hcut _) (n₁ _))) (norm_nonneg _) hB₀)).trans ?_
  have hL₀ : 0 ≤ L := (abs_nonneg _).trans (hL T true x.2)
  have hf := norm_nonneg (g false x)
  have ht := norm_nonneg (g true x)
  nlinarith [mul_nonneg hB₀ (add_nonneg hf ht), mul_nonneg (mul_nonneg hB₀ hL₀) (add_nonneg hf ht)]

/-- **The defect.**  For long necks and glued coefficients near the moved ones the value of the
equation at the spliced section is small. -/
theorem exists_norm_op_gluedSection_le (hp : p ≠ ∞) {R₀ B : ℝ} (hP : IsJoinedPieces P R₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → ∀ (c : Coefficients (puncturedMeasure (gluePunctures C T)) p V) (δ : ℝ),
      0 ≤ δ → IsGluedCoefficients P c R₀ B δ → c.InBall J (gluedSection P hN) →
        ‖c.op J (gluedSection P hN)‖ ≤ K * (ε + δ) := by
  obtain ⟨L, hL₀, hL⟩ := exists_slope_spliceCut
  set D : ℝ := |2 + B * (4 + 2 * L)|
  have hK : ∀ k, MemLp ((core (C k) R₀).indicator 1 : ℝ × ℝ → ℝ) p (puncturedMeasure (C k)) :=
    fun k => memLp_indicator_const p (isCompact_core _ _).measurableSet (1 : ℝ)
      (Or.inr (measure_core_lt_top _ _).ne)
  set M : ℝ := (1 + neckFactor C) ^ 2 * (‖(P false).sol‖ + ‖(hK false).toLp‖ +
    (‖(P true).sol‖ + ‖(hK true).toLp‖))
  refine ⟨2 * D + 2 * M, by positivity, fun ε hε => ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_gt_atTop (R₀ + 4),
    eventually_exists_tail P hp hε] with T hT hR₀ htail hN J hJ c δ hδ hc hin
  obtain ⟨g, hgn, hg⟩ := htail hN
  have hmove := fun k => (hN.isShiftCut_ins k).isWeightedMove_glue
  set w : Bool → Lp (V × V × V) p (puncturedMeasure (gluePunctures C T)) := fun k =>
    substitution (hmove k).isSubstitution_val
      ((P k).sol : Lp (V × V × V) p (puncturedMeasure (C k)))
  have hw : ∀ k, ‖w k‖ ≤ (1 + neckFactor C) ^ 2 * ‖(P k).sol‖ := fun k =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (IsWeightedMove.norm_substitution_le _ (le_add_of_nonneg_right zero_le)) (norm_nonneg _))
  have hwx : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T),
      insCut T k x.2 ≠ 0 → ‖movedJet P T k x‖ ≤ ‖w k x‖ := fun k => by
    filter_upwards [coeFn_substitution (hmove k).isSubstitution_val
      ((P k).sol : Lp (V × V × V) p (puncturedMeasure (C k))), ae_norm_movedJet_le P T k,
      ae_mem_interior (gluePunctures C T)] with x hx hm hs hne
    refine hm.trans_eq ?_
    rw [hx, substitutionFun, indicator_of_mem (show x ∈ shiftRegion (insCut T k) from
      ⟨interior_subset hs, subset_tsupport _ (Function.mem_support.2 hne)⟩), ContinuousLinearMap.id_apply]
  -- the cores of the pieces, moved, and the norms of the vector valued bounds
  set e : Bool → Lp ℝ p (puncturedMeasure (gluePunctures C T)) := fun k =>
    substitution (hmove k).isSubstitution_val (hK k).toLp
  have he : ∀ k, ‖e k‖ ≤ (1 + neckFactor C) ^ 2 * ‖(hK k).toLp‖ := fun k =>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (IsWeightedMove.norm_substitution_le _ (le_add_of_nonneg_right zero_le)) (norm_nonneg _))
  have hex : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), insCut T k x.2 ≠ 0 →
      (core (C k) R₀).indicator 1 (moveTime (glueShift T k) x) ≤ ‖e k x‖ := fun k => by
    filter_upwards [coeFn_substitution (hmove k).isSubstitution_val (hK k).toLp,
      ae_moveTime (hK k).coeFn_toLp (gluePunctures C T) (glueShift T k),
      ae_mem_interior (gluePunctures C T)] with x hx hi hs hne
    rw [hx, substitutionFun, indicator_of_mem (show x ∈ shiftRegion (insCut T k) from
      ⟨interior_subset hs, subset_tsupport _ (Function.mem_support.2 hne)⟩),
      ContinuousLinearMap.id_apply, hi]
    exact le_abs_self _
  set N : Lp (V × V × V) p (puncturedMeasure (gluePunctures C T)) →
      Lp ℝ p (puncturedMeasure (gluePunctures C T)) := fun f => (Lp.memLp f).norm.toLp _
  have hN' : ∀ f, ‖N f‖ = ‖f‖ := fun f => by
    simp only [N, Lp.norm_toLp, eLpNorm_norm]
    rfl
  refine (GLUB.Lp_norm_le_sum_of_ae_le (V := ℝ) (c := ![D, D, 2 * δ, 2 * δ, 2 * δ, 2 * δ])
    (g := ![N (g false), N (g true), N (w false), N (w true), e false, e true])
    (fun i => by fin_cases i <;> simp [D, hδ]) ?_).trans ?_
  · filter_upwards [c.coeFn_op J hin, ae_norm_opFun_gluedSection_le P hT hN hR₀ hP hL hJ hc hin g hg,
      ae_all_iff.2 hwx, ae_all_iff.2 hex, (Lp.memLp (g false)).norm.coeFn_toLp,
      (Lp.memLp (g true)).norm.coeFn_toLp, (Lp.memLp (w false)).norm.coeFn_toLp,
      (Lp.memLp (w true)).norm.coeFn_toLp] with x he hx hwk hek n₁ n₂ n₃ n₄
    simp only [Fin.sum_univ_six, Matrix.cons_val, he, N, n₁, n₂, n₃, n₄, norm_norm]
    have he₀ := norm_nonneg (e false x)
    have he₁ := norm_nonneg (e true x)
    have hg₀ := norm_nonneg (g false x)
    have hg₁ := norm_nonneg (g true x)
    have hw₀ := norm_nonneg (w false x)
    have hw₁ := norm_nonneg (w true x)
    have hD₀ : 0 ≤ D := abs_nonneg _
    rcases hx with hx | ⟨k, hk, hx⟩
    · refine hx.trans ?_
      have := mul_le_mul_of_nonneg_right (le_abs_self (2 + B * (4 + 2 * L))) (add_nonneg hg₀ hg₁)
      nlinarith
    · refine hx.trans ((mul_le_mul_of_nonneg_left (add_le_add (hwk k hk) (hek k hk))
        (by positivity)).trans ?_)
      cases k <;> nlinarith
  · simp only [Fin.sum_univ_six, Matrix.cons_val, hN']
    have h₀ : 0 ≤ D := abs_nonneg _
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add (hgn false) (hgn true)) h₀
    have h₂ := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hw false) (he false)) (add_le_add (hw true) (he true))) hδ
    have hM : 0 ≤ M := by positivity
    nlinarith [mul_nonneg h₀ hδ, mul_nonneg hM hε.le]

end FloerAnalysis.Punctured
