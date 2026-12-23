/-
Sobolev estimates for differential operators on orbifold forms.
-/
import Canon.Lemmas.InstantonFloer.SobolevIndependence

/-!
# Sobolev estimates for differential operators

An operator of order `m` on orbifold forms, given in the charts by smooth coefficients and the
`m`-th covariant derivative, is bounded from `Ľ²_{m + k}` to `Ľ²_k`.

## Main results

* `InstantonFloer.iterCovDeriv_add_smul`: iterated covariant derivatives are linear.
* `InstantonFloer.ConeBundle.exists_sobolevNormSq_le`: the bound.
-/

open Matrix Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace InstantonFloer

/-- A map of real vector spaces that respects the combinations `a + c • b` is linear. -/
def linearMapOfAddSMul {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V → W) (h : ∀ (c : ℝ) (a b : V), f (a + c • b) = f a + c • f b) : V →ₗ[ℝ] W where
  toFun := f
  map_add' a b := by simpa using h 1 a b
  map_smul' c a := by
    have h0 : f 0 = 0 := by simpa using h 1 0 0
    simpa [h0] using h c 0 a

variable {p p' m : ℕ} {D : Set Coord} {G : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A : Coord → Fin 4 → Fin 3 → ℝ}

/-- The determinant of a smooth matrix is smooth. -/
theorem contDiffOn_det (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) :
    ContDiffOn ℝ ∞ (fun x => (G x).det) D := by
  simp only [det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hG _ _)

/-- Covariant derivatives of fields that agree near a point agree there. -/
theorem covDeriv_congr {a b : TensorField p} {x : Coord} (h : a =ᶠ[𝓝 x] b) :
    covDeriv G A a x = covDeriv G A b x := by
  funext idx
  have e : (fun y => a y (Fin.tail idx)) =ᶠ[𝓝 x] fun y => b y (Fin.tail idx) :=
    h.mono fun y hy => congrFun hy _
  simp only [covDeriv, partialDeriv, e.fderiv_eq, h.self_of_nhds]

/-- Fields that agree on an open set have the same iterated covariant derivatives there. -/
theorem iterCovDeriv_congr (hD : IsOpen D) {a b : TensorField p} (h : ∀ x ∈ D, a x = b x)
    (l : ℕ) : ∀ x ∈ D, iterCovDeriv G A a l x = iterCovDeriv G A b l x := by
  induction l with
  | zero => exact h
  | succ l ih => exact fun x hx => covDeriv_congr (eventually_of_mem (hD.mem_nhds hx) ih)

/-- The covariant derivative is linear. -/
theorem covDeriv_add_smul {a b : TensorField p} {x : Coord} (c : ℝ)
    (ha : ∀ idx, DifferentiableAt ℝ (fun y => a y idx) x)
    (hb : ∀ idx, DifferentiableAt ℝ (fun y => b y idx) x) :
    covDeriv G A (a + c • b) x = covDeriv G A a x + c • covDeriv G A b x := by
  funext idx
  have hd : ∀ μ, partialDeriv μ (fun y => a y (Fin.tail idx) + c • b y (Fin.tail idx)) x =
      partialDeriv μ (fun y => a y (Fin.tail idx)) x +
        c • partialDeriv μ (fun y => b y (Fin.tail idx)) x := fun μ => by
    rw [partialDeriv, fderiv_fun_add (ha _) ((hb _).fun_const_smul c), fderiv_fun_const_smul (hb _)]
    rfl
  simp only [covDeriv, Pi.add_apply, Pi.smul_apply, hd, map_add, map_smul, smul_add,
    Finset.sum_add_distrib, smul_sub, Finset.smul_sum, smul_comm c]
  abel

/-- Iterated covariant derivatives are linear on the smooth fields. -/
theorem iterCovDeriv_add_smul (hD : IsOpen D) (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D)
    (hpos : ∀ x ∈ D, (G x).PosDef) (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D)
    {a b : TensorField p} (c : ℝ) (ha : ∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D)
    (hb : ∀ idx, ContDiffOn ℝ ∞ (fun x => b x idx) D) (l : ℕ) : ∀ x ∈ D,
      iterCovDeriv G A (a + c • b) l x = iterCovDeriv G A a l x + c • iterCovDeriv G A b l x := by
  induction l with
  | zero => exact fun _ _ => rfl
  | succ l ih =>
    exact fun x hx => (covDeriv_congr (eventually_of_mem (hD.mem_nhds hx) ih)).trans
      (covDeriv_add_smul c
        (fun idx => differentiableAt_of_contDiffOn hD
          (contDiffOn_iterCovDeriv hD hG hpos hA ha l idx) hx)
        fun idx => differentiableAt_of_contDiffOn hD
          (contDiffOn_iterCovDeriv hD hG hpos hA hb l idx) hx)

/-- Iterated covariant derivatives add up: they have the same length. -/
theorem tensorLengthSq_iterCovDeriv_iterCovDeriv (a : TensorField p) (m j : ℕ)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (x : Coord) :
    tensorLengthSq g (iterCovDeriv G A (iterCovDeriv G A a m) j x) =
      tensorLengthSq g (iterCovDeriv G A a (m + j) x) := by
  have h1 : HEq (iterCovDeriv G A (iterCovDeriv G A a m) j) (iterCovDeriv G A a (m + j)) := by
    have key : ∀ {q q' : ℕ} {w : TensorField q} {w' : TensorField q'}, q = q' → HEq w w' →
        HEq (covDeriv G A w) (covDeriv G A w') := by
      rintro q _ w w' rfl h
      rw [eq_of_heq h]
    induction j with
    | zero => exact HEq.rfl
    | succ j ih => exact key (add_assoc _ _ _) ih
  have h2 : ∀ {q q' : ℕ} {w : TensorField q} {w' : TensorField q'}, q = q' → HEq w w' →
      tensorLengthSq g (w x) = tensorLengthSq g (w' x) := by
    rintro q _ w w' rfl h
    rw [eq_of_heq h]
  exact h2 (add_assoc _ _ _) h1

/-- On a compact set the squared length of `∇^l (T (∇^m a))` is at most a constant times the sum of
the squared lengths of `∇^j a`, `j ≤ m + l`. -/
theorem exists_tensorLengthSq_operator_le (hD : IsOpen D)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun x => G x a b) D) (hpos : ∀ x ∈ D, (G x).PosDef)
    (hA : ∀ μ s, ContDiffOn ℝ ∞ (fun x => A x μ s) D) {T : TensorField (p + m) → TensorField p'}
    (hT : IsSmoothOperator D T) {K : Set Coord} (hK : IsCompact K) (hKD : K ⊆ D) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : TensorField p, (∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D) →
      ∀ r ∈ K, tensorLengthSq (G r) (iterCovDeriv G A (T (iterCovDeriv G A a m)) l r) ≤
        C * ∑ j ∈ Finset.range (m + l + 1), tensorLengthSq (G r) (iterCovDeriv G A a j r) := by
  obtain ⟨C, hC, h⟩ := exists_tensorLengthSq_iterCovDeriv_le hD hG hpos hA hG hpos hA hT hK hKD l
  refine ⟨C, hC, fun a ha r hr =>
    (h _ (contDiffOn_iterCovDeriv hD hG hpos hA ha m) r hr).trans
      (mul_le_mul_of_nonneg_left ?_ hC)⟩
  simp only [tensorLengthSq_iterCovDeriv_iterCovDeriv]
  rw [add_assoc m l 1, Finset.sum_range_add _ m (l + 1)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    tensorLengthSq_nonneg (hpos r (hKD hr)) _)

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

/-- An operator of order `m` with smooth coefficients is bounded in the Sobolev norms. -/
theorem exists_sobolevNormSq_le (k : ℕ) {T : B.Index → TensorField (p + m) → TensorField p'}
    (hT : ∀ i, IsSmoothOperator (B.coverDomain i) (T i)) :
    ∃ C : ℝ≥0, ∀ a ∈ B.forms p, ∀ b ∈ B.forms p',
      (∀ i, ∀ x ∈ B.coverDomain i,
        b i x = T i (iterCovDeriv (B.metric i) (B.connection i) (a i) m) x) →
      B.sobolevNormSq k b ≤ C * B.sobolevNormSq (m + k) a := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨F, i, K, hK, hcover⟩ := B.exists_finite_compact_cover
  choose C hC0 hC using fun (t : F) (l : ℕ) =>
    exists_tensorLengthSq_operator_le (B.isOpen_coverDomain (i t)) (B.contDiffOn_metric _)
      (B.posDef_metric _) (B.contDiffOn_connection _) (hT (i t)) (hK t t.2).1 (hK t t.2).2 l
  let M : ℝ := p.factorial * ∑ t : F, ∑ l ∈ Finset.range (k + 1), C t l
  have hM : ∀ (t : F) (l), l ≤ k → p.factorial * C t l ≤ M := fun t l hl =>
    mul_le_mul_of_nonneg_left ((Finset.single_le_sum (fun l _ => hC0 t l)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (Finset.single_le_sum
        (f := fun t : F => ∑ l ∈ Finset.range (k + 1), C t l)
        (fun t _ => Finset.sum_nonneg fun l _ => hC0 t l) (Finset.mem_univ t))) (Nat.cast_nonneg _)
  refine ⟨(k + 1) * M.toNNReal, fun a ha b hb hab => ?_⟩
  have key : ∀ l ≤ k, B.energyDensity l b ≤ᵐ[B.volume.restrict Sᶜ]
      fun x => (M.toNNReal : ℝ≥0∞) * ∑ j ∈ Finset.range (m + k + 1), B.energyDensity j a x := by
    intro l hl
    filter_upwards [ae_restrict_mem B.isClosed_surface.measurableSet.compl] with x hx
    obtain ⟨t, ht, r, hr, rfl⟩ := hcover x
    have hrD := (hK t ht).2 hr
    have hn : ∀ {q j : ℕ} (c : B.Index → TensorField q), 0 ≤ B.chartEnergy j c (i t) r :=
      fun c => div_nonneg (tensorLengthSq_nonneg (B.posDef_metric _ r hrD) _) (Nat.cast_nonneg _)
    rw [energyDensity_eq hb l hrD hx, Finset.sum_congr rfl fun j _ => energyDensity_eq ha j hrD hx,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ => hn a, ← ENNReal.ofReal,
      ← ENNReal.ofReal_mul' (Finset.sum_nonneg fun j _ => hn a)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : B.chartEnergy l b (i t) r ≤ tensorLengthSq (B.metric (i t) r)
        (iterCovDeriv (B.metric (i t)) (B.connection (i t)) (b (i t)) l r) :=
      div_le_self (tensorLengthSq_nonneg (B.posDef_metric _ r hrD) _)
        (Nat.one_le_cast.2 (Nat.factorial_pos _))
    refine h1.trans ?_
    rw [iterCovDeriv_congr (B.isOpen_coverDomain _) (hab (i t)) l r hrD]
    refine (hC ⟨t, ht⟩ l (a (i t)) (contDiffOn_form ha _) r hr).trans ?_
    have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
    have e : ∀ j, tensorLengthSq (B.metric (i t) r) (iterCovDeriv (B.metric (i t))
        (B.connection (i t)) (a (i t)) j r) = p.factorial * B.chartEnergy j a (i t) r := fun j => by
      rw [chartEnergy, mul_div_cancel₀ _ hp]
    simp only [e, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (C _ _)]
    refine mul_le_mul (hM _ l hl) ?_ (Finset.sum_nonneg fun j _ => hn a) ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun j _ _ => hn a
    · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun t _ =>
        Finset.sum_nonneg fun l _ => hC0 t l)
  calc B.sobolevNormSq k b
      ≤ ∑ _l ∈ Finset.range (k + 1), (M.toNNReal : ℝ≥0∞) * B.sobolevNormSq (m + k) a := by
        refine Finset.sum_le_sum fun l hl => (lintegral_mono_ae (key l (Nat.le_of_lt_succ
          (Finset.mem_range.1 hl)))).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_finsetSum' _ fun j _ => aemeasurable_energyDensity ha j]
        rfl
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end ConeBundle

end InstantonFloer
