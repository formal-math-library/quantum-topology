import Canon.Lemmas.BMW.MarkovModel.DiagramWeights

/-!
# The walk graph of the symplectic series

For `q = exp (π i / l)` with `l` even and `r = -q ^ (2 k + 1)`, the diagrams with at most `k` rows
and `2 (λ₁ + k) < l` form a walk graph.  In the shifted rows `L i = 2 (λ i + k - i)` the weights
are Weyl products of type C.

## Main definitions

* `BMW.Symplectic.rule`: the diagrams and steps.
* `BMW.Symplectic.weight`: the weights.
* `BMW.Symplectic.walkGraph`: the walk graph.
* `BMW.Symplectic.isPositive_walkGraph`: its positivity.
-/

open Filter Topology Finset

namespace BMW

namespace Symplectic

open Residues DiagramRule

/-- The diagrams with at most `k` rows in the alcove at `l`. -/
def Allowed (k l : ℕ) (f : Fin k → ℕ) : Prop :=
  Antitone f ∧ ∀ i, 2 * (f i + k) < l

/-- The rule of the symplectic series: all steps by one box between allowed diagrams. -/
def rule (k l : ℕ) (hl : 2 * k < l) : DiagramRule k l where
  P := Allowed k l
  E _ _ := True
  antitone h := h.1
  P_zero := ⟨fun _ _ _ => le_rfl, fun _ => by simpa using hl⟩
  exists_lower {g} hg h0 := by
    obtain ⟨i, hi, hlast⟩ := exists_last_row h0
    refine ⟨removeBox g i, i, ⟨antitone_removeBox hg.1 fun v hv => by rw [hlast v hv]; exact hi,
      fun j => ?_⟩, (addBox_removeBox hi).symm, trivial⟩
    have := hg.2 j
    unfold removeBox
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; omega
    · rwa [Function.update_of_ne hj]
  inj_bound {f i j} _ hi _ hj _ _ := by
    have h1 := hi.2 i
    have h2 := hj.2 j
    rw [addBox_same] at h1 h2
    have := i.2
    have := j.2
    rw [abs_lt]
    omega
  step_bound {f i j} _ hi _ hj _ := by
    have h1 := hi.2 i
    have h2 := hj.2 j
    rw [addBox_same] at h1 h2
    have := i.2
    have := j.2
    rw [abs_lt]
    omega
  swap {f i j} hf _ _ hj _ hij hanti _ := by
    refine ⟨⟨hanti, fun u => ?_⟩, trivial, trivial⟩
    rcases eq_or_ne u j with rfl | hu
    · have := hj.2 u
      rwa [addBox_same, addBox_of_ne f hij.symm, ← addBox_same f u] at this
    · rw [addBox_of_ne f hu]
      exact hf.2 u
  diamond {f i j} hf hi hj _ _ _ hlt := by
    have h1 := hi.2 i
    rw [addBox_same] at h1
    refine ⟨⟨hf, fun u => ?_⟩, trivial, trivial, ?_⟩
    · have := hi.2 u
      rcases eq_or_ne u i with rfl | hu
      · rw [addBox_same] at this; omega
      · rwa [addBox_of_ne f hu] at this
    · have := i.2
      have := j.2
      omega

variable {k l : ℕ}

/-- The shifted rows of a diagram. -/
noncomputable def rows (f : Fin k → ℕ) (i : Fin k) : ℝ :=
  2 * ((f i : ℝ) + k - (i : ℕ))

/-- The root factor of type C. -/
noncomputable def rootFactor (l : ℕ) (x : ℝ) : ℝ :=
  Real.sin (Real.pi / l * x)

/-- The weight of a diagram: its Weyl product over that of the empty diagram. -/
noncomputable def weight (l : ℕ) (f : Fin k → ℕ) : ℝ :=
  weylProd (Real.pi / l) (rootFactor l) (rows f) /
    weylProd (Real.pi / l) (rootFactor l) (rows (0 : Fin k → ℕ))

/-- One more box adds two to its shifted row. -/
theorem rows_addBox (f : Fin k → ℕ) (i : Fin k) :
    rows (addBox f i) = Function.update (rows f) i (rows f i + 2) := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self, rows, rows, addBox_same]
    push_cast
    ring
  · rw [Function.update_of_ne hj, rows, rows, addBox_of_ne f hj]

/-- One box less subtracts two from its shifted row. -/
theorem rows_removeBox {f : Fin k → ℕ} {i : Fin k} (h : 0 < f i) :
    rows (removeBox f i) = Function.update (rows f) i (rows f i - 2) := by
  conv_rhs => rw [← addBox_removeBox h, rows_addBox, Function.update_idem, Function.update_self,
    add_sub_cancel_right, Function.update_eq_self]

/-- The shifted rows lie strictly inside `(0, l)` and decrease. -/
theorem rows_mem {f : Fin k → ℕ} (hf : Allowed k l f) (i : Fin k) :
    0 < rows f i ∧ rows f i < l := by
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have h2 : 2 * ((f i : ℝ) + k) < l := by exact_mod_cast hf.2 i
  have h3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ (f i : ℝ) := Nat.cast_nonneg _
  unfold rows
  constructor <;> linarith

/-- The shifted rows decrease. -/
theorem rows_lt {f : Fin k → ℕ} (hf : Allowed k l f) {i j : Fin k} (h : i < j) :
    rows f j < rows f i := by
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
  have h2 : (f j : ℝ) ≤ f i := by exact_mod_cast hf.1 h.le
  unfold rows
  linarith

/-- The angle of a shifted row lies strictly inside `(0, π)`. -/
theorem angle_mem {f : Fin k → ℕ} (hf : Allowed k l f) (i : Fin k) :
    0 < Real.pi / l * rows f i ∧ Real.pi / l * rows f i < Real.pi := by
  obtain ⟨h1, h2⟩ := rows_mem hf i
  have hl : (0 : ℝ) < l := h1.trans h2
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hl]
  exact mul_lt_mul_of_pos_left h2 Real.pi_pos

/-- The cosines of the shifted rows increase. -/
theorem cos_lt {f : Fin k → ℕ} (hf : Allowed k l f) {i j : Fin k} (h : i < j) :
    Real.cos (Real.pi / l * rows f i) < Real.cos (Real.pi / l * rows f j) := by
  have hl : (0 : ℝ) < l := (rows_mem hf i).1.trans (rows_mem hf i).2
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (angle_mem hf j).1.le (angle_mem hf i).2.le
    (mul_lt_mul_of_pos_left (rows_lt hf h) (by positivity))

/-- The cosines of the shifted rows are distinct. -/
theorem cos_ne {f : Fin k → ℕ} (hf : Allowed k l f) {i j : Fin k} (h : i ≠ j) :
    Real.cos (Real.pi / l * rows f i) ≠ Real.cos (Real.pi / l * rows f j) :=
  (lt_or_gt_of_ne h).elim (fun h => (cos_lt hf h).ne) fun h => (cos_lt hf h).ne'

/-- The root factor is positive on the shifted rows. -/
theorem rootFactor_pos {f : Fin k → ℕ} (hf : Allowed k l f) (i : Fin k) :
    0 < rootFactor l (rows f i) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_mem hf i).1 (angle_mem hf i).2

/-- The root factor does not vanish at the shifted rows and their opposites. -/
theorem rootFactor_ne {f : Fin k → ℕ} (hf : Allowed k l f) (i : Fin k) :
    rootFactor l (rows f i) ≠ 0 ∧ rootFactor l (-rows f i) ≠ 0 := by
  refine ⟨(rootFactor_pos hf i).ne', ?_⟩
  rw [rootFactor, mul_neg, Real.sin_neg, neg_ne_zero]
  exact (rootFactor_pos hf i).ne'

/-- The weights of allowed diagrams are positive. -/
theorem weight_pos (hl : 2 * k < l) {f : Fin k → ℕ} (hf : Allowed k l f) : 0 < weight l f :=
  div_pos (weylProd_pos _ _ (rootFactor_pos hf) fun _ _ => cos_lt hf)
    (weylProd_pos _ _ (rootFactor_pos (rule k l hl).P_zero) fun _ _ => cos_lt (rule k l hl).P_zero)

/-- A step up multiplies the weight by the ratio; where there is no step, the ratio vanishes. -/
theorem weight_addBox (hl : Even l) {f : Fin k → ℕ} (hf : Allowed k l f) (i : Fin k) :
    (Allowed k l (addBox f i) →
      weight l (addBox f i) =
        weight l f * weylRatio (Real.pi / l) (rootFactor l) (rows f) i (rows f i)) ∧
    (¬Allowed k l (addBox f i) →
      weylRatio (Real.pi / l) (rootFactor l) (rows f) i (rows f i) = 0) := by
  refine ⟨fun _ => ?_, fun hno => ?_⟩
  · rw [weight, weight, rows_addBox, weylProd_update _ _ _ _ _ (rows f i)
      (fun j hj => cos_ne hf hj.symm) rfl rfl (rootFactor_ne hf i).1]
    ring
  · by_cases htop : ∀ u, u < i → f i < f u
    · have hanti := antitone_addBox hf.1 htop
      have hbig : l ≤ 2 * (f i + 1 + k) := by
        by_contra hlt
        refine hno ⟨hanti, fun u => ?_⟩
        rcases eq_or_ne u i with rfl | hu
        · rw [addBox_same]; omega
        · rw [addBox_of_ne f hu]; exact hf.2 u
      have hi0 : (i : ℕ) = 0 := by
        by_contra hne
        have := htop ⟨0, by have := i.2; omega⟩ (Nat.pos_of_ne_zero hne)
        have := hf.2 ⟨0, by have := i.2; omega⟩
        omega
      have := hf.2 i
      obtain ⟨l', rfl⟩ := hl
      have heq : f i + 1 + k = l' := by omega
      have hl' : (0 : ℝ) < l' := by exact_mod_cast (by omega : 0 < l')
      refine mul_eq_zero_of_left (div_eq_zero_iff.2 (Or.inl ?_)) _
      rw [rootFactor, rows, hi0]
      have : Real.pi / ((l' + l' : ℕ) : ℝ) * (2 * ((f i : ℝ) + k - (0 : ℕ)) + 2) = Real.pi := by
        rw [← heq]
        push_cast
        field_simp
        ring
      rw [this, Real.sin_pi]
    · simp only [not_forall, not_lt] at htop
      obtain ⟨u, hui, hle⟩ := htop
      have hu : (u : ℕ) < i := hui
      let w : Fin k := ⟨(i : ℕ) - 1, by have := i.2; omega⟩
      have hwi : w < i := show (i : ℕ) - 1 < i by omega
      have hfw : f w = f i := le_antisymm
        ((hf.1 (show u ≤ w from (by omega : (u : ℕ) ≤ (i : ℕ) - 1))).trans hle) (hf.1 hwi.le)
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨hwi.ne, mem_univ w⟩) ?_)
      have hw : rows f w = rows f i + 2 := by
        rw [rows, rows, hfw, show ((w : ℕ) : ℝ) = ((i : ℕ) : ℝ) - 1 by
          rw [show (w : ℕ) = (i : ℕ) - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]]
        ring
      rw [hw, sub_self, zero_div]

/-- A step down multiplies the weight by the ratio; where there is no step, the ratio
vanishes. -/
theorem weight_removeBox {f : Fin k → ℕ} (hf : Allowed k l f) (i : Fin k) :
    (0 < f i ∧ Allowed k l (removeBox f i) →
      weight l (removeBox f i) =
        weight l f * weylRatio (Real.pi / l) (rootFactor l) (rows f) i (-rows f i)) ∧
    (¬(0 < f i ∧ Allowed k l (removeBox f i)) →
      weylRatio (Real.pi / l) (rootFactor l) (rows f) i (-rows f i) = 0) := by
  refine ⟨fun h => ?_, fun hno => ?_⟩
  · rw [weight, weight, rows_removeBox h.1, weylProd_update _ _ _ _ _ (-rows f i)
      (fun j hj => cos_ne hf hj.symm) ?_ ?_ (rootFactor_ne hf i).1]
    · ring
    · rw [rootFactor, rootFactor, rootFactor, rootFactor,
        show Real.pi / (l : ℝ) * (-rows f i + 2) = -(Real.pi / (l : ℝ) * (rows f i - 2)) by ring,
        mul_neg, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]
    · rw [show Real.pi / (l : ℝ) * (-rows f i + 2) = -(Real.pi / (l : ℝ) * (rows f i - 2)) by ring,
        Real.cos_neg]
  · have hbelow : (∃ v, i < v ∧ f i ≤ f v) ∨ (f i = 0 ∧ (i : ℕ) + 1 = k) := by
      by_contra hcon
      simp only [not_or, not_exists, not_and, not_le] at hcon
      refine hno ⟨?_, antitone_removeBox hf.1 hcon.1, fun u => ?_⟩
      · by_contra h0
        have hk : (i : ℕ) + 1 < k := by
          have := hcon.2 (by omega)
          have := i.2
          omega
        have := hcon.1 ⟨(i : ℕ) + 1, hk⟩ (Nat.lt_succ_self (i : ℕ))
        omega
      · have := hf.2 u
        unfold removeBox
        rcases eq_or_ne u i with rfl | hu
        · rw [Function.update_self]; omega
        · rwa [Function.update_of_ne hu]
    rcases hbelow with ⟨v, hiv, hle⟩ | ⟨h0, hlast⟩
    · have hv : (i : ℕ) < v := hiv
      let w : Fin k := ⟨(i : ℕ) + 1, by have := v.2; omega⟩
      have hwi : i < w := show (i : ℕ) < (i : ℕ) + 1 by omega
      have hfw : f w = f i := le_antisymm (hf.1 hwi.le)
        (hle.trans (hf.1 (show w ≤ v from (by omega : (i : ℕ) + 1 ≤ (v : ℕ)))))
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.2 ⟨hwi.ne', mem_univ w⟩) ?_)
      have hw : -rows f i + 2 = -rows f w := by
        rw [rows, rows, hfw, show ((w : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 by
          rw [show (w : ℕ) = (i : ℕ) + 1 from rfl, Nat.cast_add, Nat.cast_one]]
        ring
      rw [hw, mul_neg, Real.cos_neg, sub_self, zero_div]
    · refine mul_eq_zero_of_left (div_eq_zero_iff.2 (Or.inl ?_)) _
      have : -rows f i + 2 = 0 := by
        have hlast' : (k : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast hlast.symm
        rw [rows, h0, Nat.cast_zero, hlast']
        ring
      rw [rootFactor, this, mul_zero, Real.sin_zero]

variable {r q : ℂˣ}

/-- The eigenvalues of the steps in shifted rows. -/
theorem val_eq (hl : 2 * k < l) (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) (a : (rule k l hl).Vertex) :
    (∀ (b : (rule k l hl).Vertex) i, b.1 = addBox a.1 i → (rule k l hl).val r q a b =
      phase (Real.pi / l) (-(2 * k)) * phase (Real.pi / l) (rows a.1 i)) ∧
    (∀ (b : (rule k l hl).Vertex) i, 0 < a.1 i → b.1 = removeBox a.1 i →
      (rule k l hl).val r q a b =
        phase (Real.pi / l) (-(2 * k)) * phase (Real.pi / l) (-rows a.1 i)) := by
  refine ⟨fun b i hb => ?_, fun b i hpos hb => ?_⟩
  · rw [val_of_up _ r q hb, zpow_eq_phase hq, ← phase_add]
    congr 1
    unfold rows
    push_cast
    ring
  · have hr2 : ((r : ℂ) ^ 2)⁻¹ = (q : ℂ) ^ (-(4 * (k : ℤ) + 2)) := by
      rw [hr, neg_sq, ← pow_mul, zpow_neg, ← zpow_natCast]
      congr 2
      push_cast
      ring
    rw [val_of_down _ r q (a := a) (b := b) (i := i) (by rw [hb, addBox_removeBox hpos]), hr2,
      ← zpow_add₀ q.ne_zero, zpow_eq_phase hq, ← phase_add]
    congr 1
    rw [hb, removeBox, Function.update_self, Nat.cast_sub hpos]
    unfold rows
    push_cast
    ring

/-- A weighted sum over the neighbours as a sum over the rows. -/
theorem sum_weight (hl : 2 * k < l) (heven : Even l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) (a : (rule k l hl).Vertex) (ψ : ℂ → ℂ) :
    ∑ b ∈ (rule k l hl).nbr a, (weight l b.1 : ℂ) * ψ ((rule k l hl).val r q a b) =
      (weight l a.1 : ℂ) * ∑ i,
        ((weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (rows a.1 i) : ℂ) *
            ψ (phase (Real.pi / l) (-(2 * k)) * phase (Real.pi / l) (rows a.1 i)) +
          (weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (-rows a.1 i) : ℂ) *
            ψ (phase (Real.pi / l) (-(2 * k)) * phase (Real.pi / l) (-rows a.1 i))) := by
  classical
  let φ : (Fin k → ℕ) → ℂ := fun g => if h : Allowed k l g then
    (weight l g : ℂ) * ψ ((rule k l hl).val r q a ⟨g, h⟩) else 0
  have hφ : ∀ b ∈ (rule k l hl).nbr a,
      (weight l b.1 : ℂ) * ψ ((rule k l hl).val r q a b) = φ b.1 := fun b _ => by
    simp only [φ]
    rw [dif_pos (show Allowed k l b.1 from b.2)]
  rw [sum_congr rfl hφ, (rule k l hl).sum_nbr a φ, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add]
  congr 1
  · by_cases h : Allowed k l (addBox a.1 i)
    · rw [if_pos ⟨h, trivial⟩, show φ (addBox a.1 i) = _ from dif_pos h,
        (val_eq hl hq hr a).1 ⟨_, h⟩ i rfl, (weight_addBox heven a.2 i).1 h, Complex.ofReal_mul,
        mul_assoc]
    · rw [if_neg (fun h' => h h'.1), (weight_addBox heven a.2 i).2 h]
      simp
  · by_cases h : 0 < a.1 i ∧ Allowed k l (removeBox a.1 i)
    · rw [if_pos ⟨h.1, h.2, trivial⟩, show φ (removeBox a.1 i) = _ from dif_pos h.2,
        (val_eq hl hq hr a).2 ⟨_, h.2⟩ i h.1 rfl, (weight_removeBox a.2 i).1 h,
        Complex.ofReal_mul, mul_assoc]
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), (weight_removeBox a.2 i).2 h]
      simp

/-- The quadratic factor of type C and its root factor. -/
theorem root_identity (θ x : ℝ) (hx : phase θ x ^ 2 ≠ 1) :
    (phase θ x ^ 2 + 0 * phase θ x + -phase θ (-2) ^ 2) * (1 - phase θ (-2)) /
        (phase θ x ^ 2 - 1) =
      phase θ (-2) * (1 - phase θ (-2)) *
        ((Real.sin (θ * (x + 2)) / Real.sin (θ * x) : ℝ) : ℂ) := by
  have h0 := phase_sub_phase_neg θ x
  have h2 := phase_sub_phase_neg θ (x + 2)
  rw [phase_neg] at h0 h2
  rw [phase_add θ x 2] at h2
  rw [phase_neg θ 2]
  have ht := phase_ne_zero θ x
  have hp := phase_ne_zero θ 2
  have hd : phase θ x ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hx
  set t := phase θ x
  set w := phase θ 2
  have hs : (2 * Complex.I * (Real.sin (θ * x) : ℂ)) = (t ^ 2 - 1) / t := by
    rw [← h0]; field_simp
  rw [Complex.ofReal_div, ← mul_div_mul_left ((Real.sin (θ * (x + 2)) : ℝ) : ℂ)
    (Real.sin (θ * x) : ℂ) (mul_ne_zero two_ne_zero Complex.I_ne_zero), hs, ← h2]
  field_simp
  ring

/-- The residue sum at a diagram: the sum of the ratios in both directions of every row. -/
noncomputable def ratioSum (l : ℕ) (f : Fin k → ℕ) : ℝ :=
  ∑ i, (weylRatio (Real.pi / l) (rootFactor l) (rows f) i (rows f i) +
    weylRatio (Real.pi / l) (rootFactor l) (rows f) i (-rows f i))

/-- `q ^ (-2)` is not one. -/
theorem one_sub_inv_sq_ne_zero (hl : 2 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) :
    (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ ≠ 0 := by
  rw [← phase_neg_two hq, ← phase_zero (Real.pi / (l : ℝ)), sub_ne_zero]
  intro e
  have h := sin_eq_zero_of_phase_eq e
  have h2l : (2 : ℝ) ≤ l := by exact_mod_cast hl
  rw [show Real.pi / (l : ℝ) * (0 - -2) / 2 = Real.pi / l by ring] at h
  refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' h
  rw [div_lt_iff₀ (by positivity)]
  exact lt_mul_of_one_lt_right Real.pi_pos (by linarith)

/-- The constants of the partial fraction decomposition at `r = -q ^ (2 k + 1)`. -/
theorem constants (hk : 1 ≤ k) (hp1 : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ ≠ 0)
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) :
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        (((q : ℂ) ^ 2)⁻¹ * (1 - ((q : ℂ) ^ 2)⁻¹) * ((q : ℂ) ^ 2)⁻¹ ^ (k - 1)) = -1 ∧
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        (- -(((q : ℂ) ^ 2)⁻¹ ^ 2) / ((q : ℂ) ^ 2)⁻¹ * ((q : ℂ) ^ 2)⁻¹ ^ (2 * k)) =
      (r : ℂ)⁻¹ / ((q : ℂ) - (q : ℂ)⁻¹) ∧
    (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        ((((q : ℂ) ^ 2)⁻¹ + -(((q : ℂ) ^ 2)⁻¹ ^ 2)) / (2 * ((q : ℂ) ^ 2)⁻¹) *
          ((q : ℂ) ^ 2)⁻¹ ^ k) = -1 / 2 := by
  have hq0 := q.ne_zero
  have e1 : ((q : ℂ) ^ 2)⁻¹ ^ k = ((q : ℂ) ^ (2 * k))⁻¹ := by rw [inv_pow, ← pow_mul]
  have e2 : (q : ℂ) - (q : ℂ)⁻¹ = (q : ℂ) * (1 - ((q : ℂ) ^ 2)⁻¹) := by field_simp
  have hA : (q : ℂ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hq0
  have hr' : (r : ℂ) = -((q : ℂ) ^ (2 * k) * (q : ℂ)) := by rw [hr, pow_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_right_comm (((q : ℂ) ^ 2)⁻¹), ← pow_succ', Nat.sub_add_cancel hk, e1, hr', e2]
    generalize hP : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ = P at hp1 ⊢
    field_simp
  · rw [mul_comm 2 k, pow_mul, e1, hr', e2]
    generalize (q : ℂ) ^ (2 * k) = A at hA ⊢
    generalize hP : (1 : ℂ) - ((q : ℂ) ^ 2)⁻¹ = P at hp1 ⊢
    field_simp
  · rw [e1, hr', e2]
    generalize (q : ℂ) ^ (2 * k) = A at hA ⊢
    generalize hP : ((q : ℂ) ^ 2)⁻¹ = P at hp1 ⊢
    have hP0 : P ≠ 0 := hP ▸ inv_ne_zero (pow_ne_zero 2 hq0)
    field_simp
    ring

/-- The ratios at every diagram sum to minus the loop value. -/
theorem ratioSum_eq (hk : 1 ≤ k) (hl : 2 * k < l) (hl2 : 2 ≤ l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) (a : (rule k l hl).Vertex) :
    BWMAlgebra.loopValue (r : ℂ) q = -(ratioSum l a.1 : ℂ) := by
  have hp1 := one_sub_inv_sq_ne_zero hl2 hq
  obtain ⟨h1, h2, h3⟩ := constants hk hp1 hr
  have hθ : Real.pi / (l : ℝ) ≠ 0 :=
    div_ne_zero Real.pi_ne_zero (by exact_mod_cast (by omega : l ≠ 0))
  have hcont : Continuous (rootFactor l) := by unfold rootFactor; fun_prop
  have h := sum_weylRatio hθ hcont (fun i j h => cos_ne a.2 h)
    (fun x hx _ => root_identity (Real.pi / l) x hx) (rootFactor_ne a.2)
  simp only [phase_neg_two hq, zero_mul, add_zero, sub_zero] at h
  have hS : (ratioSum l a.1 : ℂ) = ∑ i,
      ((weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (rows a.1 i) : ℂ) +
        (weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (-rows a.1 i) : ℂ)) := by
    rw [ratioSum, Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_add _ _
  rw [← hS] at h
  rw [BWMAlgebra.loopValue, sub_div, ← h2]
  linear_combination (-(r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹)) * h + (ratioSum l a.1 : ℂ) * h1 + 2 * h3

/-- The loop value is negative and the weights are an eigenvector for its modulus. -/
theorem loopValue_facts (hk : 1 ≤ k) (hkl : 2 * k + 4 ≤ l) (heven : Even l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) (hl : 2 * k < l) (a : (rule k l hl).Vertex) :
    ∑ b ∈ (rule k l hl).nbr a, weight l b.1 =
        ‖BWMAlgebra.loopValue (r : ℂ) q‖ * weight l a.1 ∧
      BWMAlgebra.loopValue (r : ℂ) q = -(‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ∧
      0 < ‖BWMAlgebra.loopValue (r : ℂ) q‖ := by
  have hT := ratioSum_eq hk hl (by omega) hq hr a
  have hs : ∑ b ∈ (rule k l hl).nbr a, weight l b.1 = weight l a.1 * ratioSum l a.1 := by
    have h1 := sum_weight hl heven hq hr a fun _ => 1
    simp only [mul_one] at h1
    rw [ratioSum]
    exact_mod_cast h1
  have hne : ((rule k l hl).nbr a).Nonempty := by
    rcases eq_or_ne a.1 0 with h0 | h0
    · have hP : Allowed k l (addBox a.1 ⟨0, hk⟩) := by
        refine ⟨antitone_addBox a.2.1 fun u hu => absurd hu (Nat.not_lt_zero _), fun u => ?_⟩
        rcases eq_or_ne u ⟨0, hk⟩ with rfl | hu
        · rw [addBox_same, h0, Pi.zero_apply]; omega
        · rw [addBox_of_ne _ hu, h0, Pi.zero_apply]; omega
      exact ⟨⟨_, hP⟩, (rule k l hl).mem_nbr.2 (Or.inl ⟨_, rfl, trivial⟩)⟩
    · obtain ⟨f, i, hf, hg, hE⟩ := (rule k l hl).exists_lower a.2 h0
      exact ⟨⟨f, hf⟩, (rule k l hl).mem_nbr.2 (Or.inr ⟨i, hg, hE⟩)⟩
  have hTpos : 0 < ratioSum l a.1 :=
    (mul_pos_iff_of_pos_left (weight_pos hl a.2)).1
      (hs ▸ sum_pos (fun b _ => weight_pos hl b.2) hne)
  have hn : ‖BWMAlgebra.loopValue (r : ℂ) q‖ = ratioSum l a.1 := by
    rw [hT, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTpos]
  exact ⟨by rw [hn, hs, mul_comm], by rw [hn]; exact hT, hn ▸ hTpos⟩

/-- The scale `v = q ^ (-2 k)` of the eigenvalues satisfies `r² v² = q²`. -/
theorem scale_sq (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) :
    (r : ℂ) ^ 2 * phase (Real.pi / l) (-(2 * k)) ^ 2 = (q : ℂ) ^ 2 := by
  have hv : phase (Real.pi / l) (-(2 * k)) = ((q : ℂ) ^ (2 * k))⁻¹ := by
    rw [← zpow_natCast, ← zpow_neg, zpow_eq_phase hq]
    push_cast
    ring_nf
  have := pow_ne_zero (2 * k) q.ne_zero
  rw [hv, hr, neg_sq, pow_succ (q : ℂ)]
  generalize (q : ℂ) ^ (2 * k) = A at this ⊢
  field_simp

/-- The generating function at a diagram plus the shift is a fixed function times the product of
the row factors. -/
theorem gen_eq (hk : 1 ≤ k) (hkl : 2 * k + 4 ≤ l) (heven : Even l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) (hl : 2 * k < l) (a : (rule k l hl).Vertex) :
    ∀ᶠ u : ℂ in cofinite,
      BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * weight l a.1) *
          (∑ c ∈ (rule k l hl).nbr a, (weight l c.1 : ℂ) / (u - (rule k l hl).val r q a c)) +
          murphyShift r q u =
        (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
          (((u / phase (Real.pi / l) (-(2 * k))) ^ 2 + -(((q : ℂ) ^ 2)⁻¹ ^ 2)) /
            ((u / phase (Real.pi / l) (-(2 * k))) *
              ((u / phase (Real.pi / l) (-(2 * k))) ^ 2 - ((q : ℂ) ^ 2)⁻¹))) /
            phase (Real.pi / l) (-(2 * k)) *
          rowsProd (Real.pi / l) (rows a.1) (u / phase (Real.pi / l) (-(2 * k))) := by
  classical
  obtain ⟨-, hxneg, hxpos⟩ := loopValue_facts hk hkl heven hq hr hl a
  obtain ⟨hCk, hC0, hC1⟩ := constants hk (one_sub_inv_sq_ne_zero (by omega) hq) hr
  have hθ : Real.pi / (l : ℝ) ≠ 0 :=
    div_ne_zero Real.pi_ne_zero (by exact_mod_cast (by omega : l ≠ 0))
  have hcont : Continuous (rootFactor l) := by unfold rootFactor; fun_prop
  have hrv := scale_sq hq hr
  set v := phase (Real.pi / (l : ℝ)) (-(2 * k)) with hvdef
  have hv0 : v ≠ 0 := phase_ne_zero _ _
  filter_upwards [eventually_div_ne v hv0
    (univ.image (node (Real.pi / (l : ℝ)) (rows a.1)))] with u hu
  obtain ⟨y, rfl⟩ : ∃ y, u = v * y := ⟨u / v, (mul_div_cancel₀ u hv0).symm⟩
  rw [mul_div_cancel_left₀ y hv0] at hu ⊢
  have hy : ∀ c, y ≠ node (Real.pi / (l : ℝ)) (rows a.1) c :=
    fun c => hu _ (mem_image_of_mem _ (mem_univ c))
  have hpf := partial_fraction hθ hcont (fun i j h => cos_ne a.2 h)
    (fun x hx _ => root_identity (Real.pi / l) x hx) (rootFactor_ne a.2) hy
  simp only [phase_neg_two hq, zero_mul, add_zero, sub_zero] at hpf
  have hs2 : phase (Real.pi / (l : ℝ)) (-1) ^ 2 = ((q : ℂ) ^ 2)⁻¹ := by
    rw [← phase_neg_two hq, sq, ← phase_add]; norm_num
  have hh := half_add_half hs2 (hy (Sum.inr 1)) (hy (Sum.inr 2))
  have hw' : (weight l a.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos hl a.2).ne'
  have hn : (‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxpos.ne'
  have hsum := sum_weight hl heven hq hr a fun w => (v * y - w)⁻¹
  simp only [← div_eq_mul_inv, ← hvdef] at hsum
  have hterm : v * (BWMAlgebra.loopValue (r : ℂ) q /
        ((‖BWMAlgebra.loopValue (r : ℂ) q‖ : ℂ) * (weight l a.1 : ℂ)) *
      ∑ c ∈ (rule k l hl).nbr a, (weight l c.1 : ℂ) / (v * y - (rule k l hl).val r q a c)) =
      -∑ i, ((weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (rows a.1 i) : ℂ) /
          (y - phase (Real.pi / l) (rows a.1 i)) +
        (weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (-rows a.1 i) : ℂ) /
          (y - phase (Real.pi / l) (-rows a.1 i))) := by
    rw [hsum]
    nth_rewrite 1 [hxneg]
    simp only [← mul_sub, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp
  apply mul_left_cancel₀ hv0
  rw [mul_add, hterm, murphyShift_mul r q hrv y]
  generalize hSdef : (∑ i, ((weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (rows a.1 i) : ℂ) /
          (y - phase (Real.pi / l) (rows a.1 i)) +
        (weylRatio (Real.pi / l) (rootFactor l) (rows a.1) i (-rows a.1 i) : ℂ) /
          (y - phase (Real.pi / l) (-rows a.1 i)))) = S at hpf ⊢
  rw [show v * ((r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
      ((y ^ 2 + -(((q : ℂ) ^ 2)⁻¹ ^ 2)) / (y * (y ^ 2 - ((q : ℂ) ^ 2)⁻¹))) / v *
        rowsProd (Real.pi / l) (rows a.1) y) =
      (r : ℂ) / ((q : ℂ) - (q : ℂ)⁻¹) *
        ((y ^ 2 + -(((q : ℂ) ^ 2)⁻¹ ^ 2)) / (y * (y ^ 2 - ((q : ℂ) ^ 2)⁻¹)) *
          rowsProd (Real.pi / l) (rows a.1) y) by field_simp, hpf, div_mul_eq_div_div (r : ℂ)⁻¹,
    ← hC0]
  linear_combination -hh + (-S) * hCk -
    (1 / (y - phase (Real.pi / (l : ℝ)) (-1)) + 1 / (y + phase (Real.pi / (l : ℝ)) (-1))) * hC1

/-- **The walk graph of the symplectic series.** -/
noncomputable def walkGraph (hk : 1 ≤ k) (hkl : 2 * k + 4 ≤ l) (heven : Even l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) : WalkGraph r q :=
  have hl : 2 * k < l := by omega
  (rule k l hl).walkGraph (r := r) (q := q) (by omega) hq
    (by rw [hr, norm_neg, norm_pow, hq, Complex.norm_exp_ofReal_mul_I, one_pow])
    (norm_pos_iff.1 (loopValue_facts hk hkl heven hq hr hl ⟨0, (rule k l hl).P_zero⟩).2.2)
    (fun a => weight l a.1) (fun a => weight_pos hl a.2)
    (div_self (weylProd_pos _ _ (rootFactor_pos (rule k l hl).P_zero)
      fun _ _ => cos_lt (rule k l hl).P_zero).ne')
    (fun a => (loopValue_facts hk hkl heven hq hr hl a).1)
    (fun {a b} hab => (rule k l hl).recursion_of_rowsProd (scale_sq hq hr) (phase_neg_two hq)
      (fun a => weight l a.1) (fun a => rows a.1) _ (gen_eq hk hkl heven hq hr hl)
      (fun {a b} h => Or.inr (by
        rcases (rule k l hl).mem_nbr.1 h with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
        · exact ⟨i, rows a.1 i, rows a.1 i + 2, by rw [hi, rows_addBox], Or.inl ⟨rfl, rfl⟩,
            (val_eq hl hq hr a).1 b i hi⟩
        · have hpos : 0 < a.1 i := by rw [hi, addBox_same]; omega
          have hb : b.1 = removeBox a.1 i := by rw [hi, removeBox_addBox]
          exact ⟨i, -rows a.1 i, rows a.1 i - 2, by rw [hb, rows_removeBox hpos],
            Or.inr ⟨rfl, by ring⟩, (val_eq hl hq hr a).2 b i hpos hb⟩)) hab)

/-- The walk graph of the symplectic series is positive. -/
theorem isPositive_walkGraph (hk : 1 ≤ k) (hkl : 2 * k + 4 ≤ l) (heven : Even l)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I))
    (hr : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1)) : (walkGraph hk hkl heven hq hr).IsPositive := by
  unfold walkGraph
  generalize_proofs
  apply DiagramRule.isPositive_walkGraph
  all_goals first | assumption | (intros; apply_assumption; assumption)

end Symplectic

end BMW
