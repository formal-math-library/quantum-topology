/-
Operators of an integer order on Fourier coefficient families.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Bootstrap
import Canon.Lemmas.Analysis.EllipticTorus.Compact

/-!
# Operators of an integer order

An operator on coefficient families has order `d` when it is linear on the families with some
finite Sobolev norm and is bounded from order `s + d` to order `s` for every `s`.  Orders add
under composition, and an operator which has every order is smoothing.  Systems of degree `d`
have order `d`, and their commutators with the powers of the weight lose one order.

## Main definitions

* `EllipticTorus.HasFiniteOrder`: some Sobolev norm of the family is finite.
* `EllipticTorus.IsOfOrder`: the operators of order `d`.
* `EllipticTorus.IsSmoothing`: the operators of every order.
* `EllipticTorus.weightMul`: multiplication by a power of the weight.

## Main results

* `EllipticTorus.IsOfOrder.comp`: orders add under composition.
* `EllipticTorus.IsOfOrder.eq_of_single`: operators are determined on single modes.
* `EllipticTorus.isOfOrder_op`: the order of a system.
* `EllipticTorus.isOfOrder_op_weightMul_sub`: the commutator with a power of the weight.
-/

open scoped ENNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A family has finite order when one of its Sobolev norms is finite. -/
def HasFiniteOrder (c : (ι → ℤ) → V) : Prop := ∃ s : ℤ, sobNorm s c ≠ ⊤

omit [NormedSpace ℂ V] in
/-- A family with a finite norm has finite order. -/
theorem hasFiniteOrder_of_ne_top {s : ℤ} {c : (ι → ℤ) → V} (h : sobNorm s c ≠ ⊤) :
    HasFiniteOrder c :=
  ⟨s, h⟩

omit [NormedSpace ℂ V] in
/-- The zero family has finite order. -/
theorem hasFiniteOrder_zero : HasFiniteOrder (0 : (ι → ℤ) → V) := ⟨0, by simp⟩

omit [NormedSpace ℂ V] in
/-- A single mode has finite order. -/
theorem hasFiniteOrder_single [DecidableEq ι] (p : ι → ℤ) (v : V) :
    HasFiniteOrder (Pi.single p v : (ι → ℤ) → V) :=
  ⟨0, sobNorm_single_ne_top 0 p v⟩

/-- The Sobolev norms are homogeneous. -/
private theorem sobNorm_const_smul (s : ℤ) (a : ℂ) (c : (ι → ℤ) → V) :
    sobNorm s (a • c) = ‖a‖ₑ * sobNorm s c := by
  rw [sobNorm, sobNorm, ← ellTwo_const_mul]
  simp only [Pi.smul_apply, enorm_smul, mul_left_comm]

omit [NormedSpace ℂ V] in
/-- A sum of families of finite order has finite order. -/
theorem HasFiniteOrder.add {c c' : (ι → ℤ) → V} (h : HasFiniteOrder c) (h' : HasFiniteOrder c') :
    HasFiniteOrder (c + c') := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ⟨min s t, ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top hs (sobNorm_mono (min_le_left _ _) _),
      ne_top_of_le_ne_top ht (sobNorm_mono (min_le_right _ _) _)⟩) (sobNorm_add_le _ _ _)⟩

omit [NormedSpace ℂ V] in
/-- The negative of a family of finite order has finite order. -/
theorem HasFiniteOrder.neg {c : (ι → ℤ) → V} (h : HasFiniteOrder c) : HasFiniteOrder (-c) :=
  h.imp fun s hs => by rwa [sobNorm_neg]

omit [NormedSpace ℂ V] in
/-- A difference of families of finite order has finite order. -/
theorem HasFiniteOrder.sub {c c' : (ι → ℤ) → V} (h : HasFiniteOrder c) (h' : HasFiniteOrder c') :
    HasFiniteOrder (c - c') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- A multiple of a family of finite order has finite order. -/
theorem HasFiniteOrder.const_smul (a : ℂ) {c : (ι → ℤ) → V} (h : HasFiniteOrder c) :
    HasFiniteOrder (a • c) :=
  h.imp fun s hs => by rw [sobNorm_const_smul]; exact ENNReal.mul_ne_top enorm_ne_top hs

omit [NormedSpace ℂ V] in
/-- A finite sum of families of finite order has finite order. -/
theorem HasFiniteOrder.sum {β : Type*} {S : Finset β} {c : β → (ι → ℤ) → V}
    (h : ∀ b ∈ S, HasFiniteOrder (c b)) : HasFiniteOrder (∑ b ∈ S, c b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasFiniteOrder_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- An operator of order `d`: linear on the families of finite order and bounded from order
`s + d` to order `s` for every `s`. -/
structure IsOfOrder (d : ℤ) (G : ((ι → ℤ) → V) → (ι → ℤ) → W) : Prop where
  /-- The operator is additive on families of finite order. -/
  map_add : ∀ c c', HasFiniteOrder c → HasFiniteOrder c' → G (c + c') = G c + G c'
  /-- The operator is homogeneous on families of finite order. -/
  map_smul : ∀ (a : ℂ) c, HasFiniteOrder c → G (a • c) = a • G c
  /-- The operator is bounded from order `s + d` to order `s`. -/
  exists_bound : ∀ s : ℤ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ c, sobNorm (s + d) c ≠ ⊤ → sobNorm s (G c) ≤ C * sobNorm (s + d) c

/-- An operator of every order. -/
def IsSmoothing (G : ((ι → ℤ) → V) → (ι → ℤ) → W) : Prop := ∀ d : ℤ, IsOfOrder d G

namespace IsOfOrder

variable {d e : ℤ} {G G' : ((ι → ℤ) → V) → (ι → ℤ) → W}

/-- The image of a family of order `s + d` has order `s`. -/
theorem sobNorm_ne_top (hG : IsOfOrder d G) {s : ℤ} {c : (ι → ℤ) → V}
    (hc : sobNorm (s + d) c ≠ ⊤) : sobNorm s (G c) ≠ ⊤ := by
  obtain ⟨C, hC, h⟩ := hG.exists_bound s
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hc) (h c hc)

/-- The image of a family of finite order has finite order. -/
theorem hasFiniteOrder (hG : IsOfOrder d G) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    HasFiniteOrder (G c) := by
  obtain ⟨s, hs⟩ := hc
  exact ⟨s - d, hG.sobNorm_ne_top (by rwa [sub_add_cancel])⟩

/-- The image of zero is zero. -/
theorem map_zero (hG : IsOfOrder d G) : G 0 = 0 := by
  simpa using hG.map_smul 0 0 hasFiniteOrder_zero

/-- The operator commutes with negation. -/
theorem map_neg (hG : IsOfOrder d G) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    G (-c) = -G c := by
  simpa using hG.map_smul (-1) c hc

/-- The operator commutes with differences. -/
theorem map_sub (hG : IsOfOrder d G) {c c' : (ι → ℤ) → V} (hc : HasFiniteOrder c)
    (hc' : HasFiniteOrder c') : G (c - c') = G c - G c' := by
  rw [sub_eq_add_neg, hG.map_add _ _ hc hc'.neg, hG.map_neg hc', ← sub_eq_add_neg]

/-- The operator commutes with finite sums. -/
theorem map_sum (hG : IsOfOrder d G) {β : Type*} {S : Finset β} {c : β → (ι → ℤ) → V}
    (h : ∀ b ∈ S, HasFiniteOrder (c b)) : G (∑ b ∈ S, c b) = ∑ b ∈ S, G (c b) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hG.map_zero
  | insert a S ha ih =>
    have h' : ∀ b ∈ S, HasFiniteOrder (c b) := fun b hb => h b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hG.map_add _ _ (h a (Finset.mem_insert_self a S)) (HasFiniteOrder.sum h'), ih h']

/-- An order may be raised. -/
theorem mono (hG : IsOfOrder d G) (hde : d ≤ e) : IsOfOrder e G where
  map_add := hG.map_add
  map_smul := hG.map_smul
  exists_bound s := by
    obtain ⟨C, hC, h⟩ := hG.exists_bound s
    refine ⟨C, hC, fun c hc => ?_⟩
    have hle : sobNorm (s + d) c ≤ sobNorm (s + e) c := sobNorm_mono (by omega) c
    exact (h c (ne_top_of_le_ne_top hc hle)).trans (mul_le_mul' le_rfl hle)

/-- The order only depends on the values on families of finite order. -/
theorem congr (hG : IsOfOrder d G) (h : ∀ c, HasFiniteOrder c → G' c = G c) : IsOfOrder d G' where
  map_add c c' hc hc' := by rw [h _ hc, h _ hc', h _ (hc.add hc'), hG.map_add c c' hc hc']
  map_smul a c hc := by rw [h _ hc, h _ (hc.const_smul a), hG.map_smul a c hc]
  exists_bound s := by
    obtain ⟨C, hC, hb⟩ := hG.exists_bound s
    exact ⟨C, hC, fun c hc => by rw [h _ ⟨_, hc⟩]; exact hb c hc⟩

/-- A sum of operators of order `d`. -/
theorem add (hG : IsOfOrder d G) (hG' : IsOfOrder d G') :
    IsOfOrder d fun c => G c + G' c where
  map_add c c' hc hc' := by
    rw [hG.map_add c c' hc hc', hG'.map_add c c' hc hc', add_add_add_comm]
  map_smul a c hc := by rw [hG.map_smul a c hc, hG'.map_smul a c hc, smul_add]
  exists_bound s := by
    obtain ⟨C, hC, h⟩ := hG.exists_bound s
    obtain ⟨C', hC', h'⟩ := hG'.exists_bound s
    refine ⟨C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun c hc => ?_⟩
    rw [add_mul]
    exact (sobNorm_add_le _ _ _).trans (add_le_add (h c hc) (h' c hc))

/-- The negative of an operator. -/
theorem neg (hG : IsOfOrder d G) : IsOfOrder d fun c => -G c where
  map_add c c' hc hc' := by rw [hG.map_add c c' hc hc', neg_add]
  map_smul a c hc := by rw [hG.map_smul a c hc, smul_neg]
  exists_bound s := by simpa only [sobNorm_neg] using hG.exists_bound s

/-- A difference of operators of order `d`. -/
theorem sub (hG : IsOfOrder d G) (hG' : IsOfOrder d G') :
    IsOfOrder d fun c => G c - G' c := by
  simpa only [sub_eq_add_neg] using hG.add hG'.neg

/-- The zero operator has every order. -/
theorem zero : IsOfOrder d fun _ : (ι → ℤ) → V => (0 : (ι → ℤ) → W) where
  map_add _ _ _ _ := (add_zero 0).symm
  map_smul a _ _ := (smul_zero a).symm
  exists_bound _ := ⟨0, ENNReal.zero_ne_top, fun _ _ => by simp⟩

/-- A finite sum of operators of order `d`. -/
theorem finsetSum {β : Type*} {S : Finset β} {F : β → ((ι → ℤ) → V) → (ι → ℤ) → W}
    (h : ∀ b ∈ S, IsOfOrder d (F b)) : IsOfOrder d fun c => ∑ b ∈ S, F b c := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (ι := ι) (V := V) (W := W) (d := d)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The identity has order zero. -/
theorem id : IsOfOrder 0 fun c : (ι → ℤ) → V => c where
  map_add _ _ _ _ := rfl
  map_smul _ _ _ := rfl
  exists_bound _ := ⟨1, ENNReal.one_ne_top, fun _ _ => by simp⟩

/-- Orders add under composition. -/
theorem comp {F : ((ι → ℤ) → W) → (ι → ℤ) → U} (hF : IsOfOrder e F) (hG : IsOfOrder d G) :
    IsOfOrder (d + e) fun c => F (G c) where
  map_add c c' hc hc' := by
    rw [hG.map_add c c' hc hc', hF.map_add _ _ (hG.hasFiniteOrder hc) (hG.hasFiniteOrder hc')]
  map_smul a c hc := by rw [hG.map_smul a c hc, hF.map_smul a _ (hG.hasFiniteOrder hc)]
  exists_bound s := by
    obtain ⟨C, hC, h⟩ := hF.exists_bound s
    obtain ⟨C', hC', h'⟩ := hG.exists_bound (s + e)
    refine ⟨C * C', ENNReal.mul_ne_top hC hC', fun c hc => ?_⟩
    have e1 : s + e + d = s + (d + e) := by ring
    have hc' : sobNorm (s + e + d) c ≠ ⊤ := by rwa [e1]
    refine (h _ (hG.sobNorm_ne_top hc')).trans ?_
    rw [mul_assoc, ← e1]
    exact mul_le_mul' le_rfl (h' c hc')

/-- An operator is determined by its values on single modes. -/
theorem eq_of_single [DecidableEq ι] (hG : IsOfOrder d G) (hG' : IsOfOrder e G')
    (h : ∀ p v, G (Pi.single p v) = G' (Pi.single p v)) {c : (ι → ℤ) → V}
    (hc : HasFiniteOrder c) : G c = G' c := by
  have hG₀ := hG.mono (le_max_left d e)
  have hG₁ := hG'.mono (le_max_right d e)
  obtain ⟨s, hs⟩ := hc
  obtain ⟨C, hC, hb⟩ := (hG₀.sub hG₁).exists_bound (s - max d e)
  rw [sub_add_cancel] at hb
  exact sub_eq_zero.1 (eq_zero_of_single hC
    (fun a b ha hb' => (hG₀.sub hG₁).map_add a b ⟨s, ha⟩ ⟨s, hb'⟩) hb
    (fun p v => sub_eq_zero.2 (h p v)) hs)

end IsOfOrder

namespace IsSmoothing

variable {d : ℤ} {G G' : ((ι → ℤ) → V) → (ι → ℤ) → W}

/-- A sum of smoothing operators is smoothing. -/
theorem add (hG : IsSmoothing G) (hG' : IsSmoothing G') : IsSmoothing fun c => G c + G' c :=
  fun e => (hG e).add (hG' e)

/-- The negative of a smoothing operator is smoothing. -/
theorem neg (hG : IsSmoothing G) : IsSmoothing fun c => -G c := fun e => (hG e).neg

/-- An operator of some order after a smoothing one is smoothing. -/
theorem of_comp_left {F : ((ι → ℤ) → W) → (ι → ℤ) → U} (hF : IsOfOrder d F)
    (hG : IsSmoothing G) : IsSmoothing fun c => F (G c) :=
  fun e => by simpa using hF.comp (hG (e - d))

/-- A smoothing operator after an operator of some order is smoothing. -/
theorem of_comp_right {F : ((ι → ℤ) → W) → (ι → ℤ) → U} (hF : IsSmoothing F)
    (hG : IsOfOrder d G) : IsSmoothing fun c => F (G c) :=
  fun e => by simpa using (hF (e - d)).comp hG

/-- An operator that agrees with a smoothing one on families of finite order is smoothing. -/
theorem congr (hG : IsSmoothing G) (h : ∀ c, HasFiniteOrder c → G' c = G c) : IsSmoothing G' :=
  fun e => (hG e).congr h

/-- A difference of smoothing operators is smoothing. -/
theorem sub (hG : IsSmoothing G) (hG' : IsSmoothing G') : IsSmoothing fun c => G c - G' c :=
  fun e => (hG e).sub (hG' e)

/-- The zero operator is smoothing. -/
theorem zero : IsSmoothing fun _ : (ι → ℤ) → V => (0 : (ι → ℤ) → W) := fun _ => IsOfOrder.zero

/-- A smoothing operator has all norms of its image finite. -/
theorem sobNorm_ne_top (hG : IsSmoothing G) (s : ℤ) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    sobNorm s (G c) ≠ ⊤ := by
  obtain ⟨t, ht⟩ := hc
  exact (hG (t - s)).sobNorm_ne_top (by rwa [add_sub_cancel])

end IsSmoothing

/-- The multiplication by the power `j` of the weight. -/
def weightMul (j : ℤ) (c : (ι → ℤ) → V) : (ι → ℤ) → V :=
  fun n => ((weight n ^ j : ℝ) : ℂ) • c n

/-- The power `j` of the weight has order `j`. -/
theorem isOfOrder_weightMul (j : ℤ) :
    IsOfOrder j (weightMul (ι := ι) (V := V) j) where
  map_add _ _ _ _ := funext fun _ => smul_add _ _ _
  map_smul _ _ _ := funext fun _ => smul_comm _ _ _
  exists_bound s := ⟨1, ENNReal.one_ne_top, fun c _ => by
    rw [one_mul]; exact (sobNorm_weight_smul s j c).le⟩

/-- The powers of the weight compose. -/
theorem weightMul_weightMul (i j : ℤ) (c : (ι → ℤ) → V) :
    weightMul i (weightMul j c) = weightMul (i + j) c := by
  funext n
  simp only [weightMul, smul_smul, ← Complex.ofReal_mul, ← zpow_add₀ (weight_pos n).ne']

/-- The power zero of the weight. -/
@[simp]
theorem weightMul_zero (c : (ι → ℤ) → V) : weightMul 0 c = c := by
  funext n; simp [weightMul]

/-- An operator acting on finitely many modes and vanishing on the others is smoothing. -/
theorem isSmoothing_of_finite (F : Finset (ι → ℤ)) (T : (ι → ℤ) → V →L[ℂ] W)
    (hT : ∀ n ∉ F, T n = 0) :
    IsSmoothing fun (c : (ι → ℤ) → V) (n : ι → ℤ) => T n (c n) := fun d =>
  { map_add := fun c c' _ _ => funext fun n => (T n).map_add _ _
    map_smul := fun a c _ => funext fun n => (T n).map_smul a _
    exists_bound := fun s => by
      classical
      refine ⟨∑ n ∈ F, ENNReal.ofReal (weight n ^ s / weight n ^ (s + d)) * ‖T n‖ₑ,
        ENNReal.sum_ne_top.2 fun n _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top,
        fun c _ => ?_⟩
      have hw : ∀ n : ι → ℤ, 0 < weight n ^ (s + d) := fun n : ι → ℤ => zpow_pos (weight_pos n) _
      refine sobNorm_le_of_le _ fun n => ?_
      by_cases hn : n ∈ F
      · refine le_trans ?_ (mul_le_mul' (Finset.single_le_sum (f := fun n =>
          ENNReal.ofReal (weight n ^ s / weight n ^ (s + d)) * ‖T n‖ₑ) (fun _ _ => zero_le)
          hn) le_rfl)
        calc ENNReal.ofReal (weight n ^ s) * ‖T n (c n)‖ₑ
            ≤ ENNReal.ofReal (weight n ^ s / weight n ^ (s + d) * weight n ^ (s + d)) *
                (‖T n‖ₑ * ‖c n‖ₑ) := by
              rw [div_mul_cancel₀ _ (hw n).ne']
              exact mul_le_mul' le_rfl ((T n).le_opENorm _)
          _ = _ := by
              rw [ENNReal.ofReal_mul (div_nonneg (zpow_pos (weight_pos n) _).le (hw n).le)]
              ring
      · simp [hT n hn] }

/-- A derivative of degree at most `d` has order `d`. -/
theorem isOfOrder_deriv {d : ℕ} {α : ι → ℕ} (hα : degree α ≤ d) :
    IsOfOrder (d : ℤ) (deriv (V := V) α) where
  map_add c c' _ _ := deriv_add α c c'
  map_smul a _ _ := funext fun _ => smul_comm _ a _
  exists_bound s := ⟨_, ENNReal.ofReal_ne_top, fun c _ => sobNorm_deriv_le s hα c⟩

/-- A derivative commutes with the powers of the weight. -/
theorem deriv_weightMul (α : ι → ℕ) (j : ℤ) (c : (ι → ℤ) → V) :
    deriv α (weightMul j c) = weightMul j (deriv α c) :=
  funext fun _ => smul_comm _ _ _

variable [CompleteSpace W]

/-- The multiplication by a smooth coefficient has order zero. -/
theorem isOfOrder_conv {b : (ι → ℤ) → V →L[ℂ] W} (hb : ∀ r, kerNorm r b ≠ ⊤) :
    IsOfOrder 0 (conv b) where
  map_add c c' hc hc' := by
    obtain ⟨s, hs⟩ := hc
    obtain ⟨t, ht⟩ := hc'
    exact conv_add (hb _) (ne_top_of_le_ne_top hs (sobNorm_mono (min_le_left s t) _))
      (ne_top_of_le_ne_top ht (sobNorm_mono (min_le_right s t) _))
  map_smul a c _ := funext fun n => by
    simp only [conv, Pi.smul_apply, ContinuousLinearMap.map_smul, tsum_const_smul'']
  exists_bound s := ⟨_, hb s.natAbs, fun c _ => by rw [add_zero]; exact sobNorm_conv_le s b c⟩

/-- A system of degree `d` has order `d`. -/
theorem isOfOrder_op {d : ℕ} {S : Finset (ι → ℕ)} (hS : ∀ α ∈ S, degree α ≤ d)
    {b : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W} (hb : ∀ α ∈ S, ∀ r, kerNorm r (b α) ≠ ⊤) :
    IsOfOrder (d : ℤ) (op S b) := by
  have := IsOfOrder.finsetSum fun α hα =>
    (isOfOrder_conv (hb α hα)).comp (isOfOrder_deriv (hS α hα))
  refine (this.congr fun c _ => ?_).mono (le_of_eq (add_zero _))
  rfl

/-- The commutator of a smooth coefficient with a power of the weight loses one order. -/
theorem isOfOrder_conv_weightMul_sub (j : ℤ) {b : (ι → ℤ) → V →L[ℂ] W}
    (hb : ∀ r, kerNorm r b ≠ ⊤) :
    IsOfOrder (j - 1) fun c => weightMul j (conv b c) - conv b (weightMul j c) where
  map_add := (((isOfOrder_weightMul j).comp (isOfOrder_conv hb)).mono (le_of_eq (zero_add j))).sub
    (((isOfOrder_conv hb).comp (isOfOrder_weightMul j)).mono (le_of_eq (add_zero j))) |>.map_add
  map_smul := (((isOfOrder_weightMul j).comp (isOfOrder_conv hb)).mono (le_of_eq (zero_add j))).sub
    (((isOfOrder_conv hb).comp (isOfOrder_weightMul j)).mono (le_of_eq (add_zero j))) |>.map_smul
  exists_bound s := by
    refine ⟨ENNReal.ofReal j.natAbs * kerNorm (s.natAbs + 2 * j.natAbs) b,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hb _), fun c hc => ?_⟩
    have hq : sobNorm (s + (j - 1) - j) (weightMul j c) ≠ ⊤ :=
      (isOfOrder_weightMul j).sobNorm_ne_top (by rwa [sub_add_cancel])
    rw [show weightMul j (conv b c) = _ from
      conv_smul (fun n => ((weight n ^ j : ℝ) : ℂ)) (hb _) hc (hb _) hq]
    unfold weightMul
    rw [add_sub_cancel_left]
    refine sobNorm_commutator_le (Nat.cast_nonneg _) _ (fun n m => ?_) b c
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, zpow_add₀ (weight_pos m).ne']
    calc weight m ^ s * |weight n ^ j - weight m ^ j|
        ≤ weight m ^ s * (j.natAbs * weight (n - m) ^ (2 * j.natAbs) * weight m ^ (j - 1)) :=
          mul_le_mul_of_nonneg_left (abs_weight_zpow_sub_le j n m)
            (zpow_nonneg (weight_pos m).le _)
      _ = _ := by ring

/-- The commutator of a system with a power of the weight loses one order. -/
theorem isOfOrder_op_weightMul_sub (j : ℤ) {d : ℕ} {S : Finset (ι → ℕ)}
    (hS : ∀ α ∈ S, degree α ≤ d) {b : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W}
    (hb : ∀ α ∈ S, ∀ r, kerNorm r (b α) ≠ ⊤) :
    IsOfOrder (d + (j - 1)) fun c => weightMul j (op S b c) - op S b (weightMul j c) := by
  refine (IsOfOrder.finsetSum fun α hα =>
    (isOfOrder_conv_weightMul_sub j (hb α hα)).comp (isOfOrder_deriv (hS α hα))).congr
      fun c _ => ?_
  funext n
  simp only [weightMul, op, Finset.sum_apply, Pi.sub_apply, Finset.smul_sum,
    Finset.sum_sub_distrib]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun α _ =>
    congrFun (congrArg (conv (b α)) (deriv_weightMul α j c)) n)

end EllipticTorus
