import Canon.AlgebraicGeometry.FarguesFontaine.Basic.Sanity
import Canon.AlgebraicGeometry.FarguesFontaine.Construction
import Canon.AlgebraicGeometry.FarguesFontaine.PhiModule
import Canon.Lemmas.FarguesFontaine.UnramifiedWitt
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Padics.PadicIntegers

universe u

open TensorProduct WittVector

namespace FarguesFontaine.ConstructionSanity

/-- `|ab| ≠ 0` forces `|a| ≠ 0` and `|b| ≠ 0`. -/
theorem not_vle_zero_of_mul {R : Type*} [CommRing R] (v : ValuativeRel R) {a b : R}
    (h : ¬ v.vle (a * b) 0) : ¬ v.vle a 0 ∧ ¬ v.vle b 0 := by
  let _ : ValuativeRel R := v
  refine ⟨fun ha => h ?_, fun hb => h ?_⟩
  · simpa only [zero_mul] using v.mul_vle_mul_left ha b
  · simpa only [mul_zero] using ValuativeRel.mul_vle_mul_right hb a

/-- `|a| ≠ 0` and `|b| ≠ 0` force `|ab| ≠ 0`. -/
theorem not_vle_zero_mul {R : Type*} [CommRing R] (v : ValuativeRel R) {a b : R}
    (ha : ¬ v.vle a 0) (hb : ¬ v.vle b 0) : ¬ v.vle (a * b) 0 :=
  fun h => ha (v.vle_mul_cancel hb (by rwa [zero_mul]))

/-- `|0| ≤ |0|`. -/
theorem vle_zero_zero {R : Type*} [CommRing R] (v : ValuativeRel R) : v.vle 0 0 :=
  (v.vle_total 0 0).elim id id

/-- The integers with the indiscrete topology (helper space). -/
def CoarseInt : Type := ℤ

instance : TopologicalSpace CoarseInt := ⊤

/-- Translation by `1` on the discrete space `ℤ`. -/
def intShift : ℤ ≃ₜ ℤ where
  toEquiv := Equiv.addRight 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Translation by `1` on the indiscrete integers. -/
def coarseShift : CoarseInt ≃ₜ CoarseInt where
  toEquiv := (Equiv.addRight (1 : ℤ) : ℤ ≃ ℤ)
  continuous_toFun := continuous_top
  continuous_invFun := continuous_top

/-- `γⁿ(y) = y + n` for the translation `γ` by `1`. -/
theorem intShift_zpow_apply (n y : ℤ) : (intShift.toEquiv ^ n) y = y + n := by
  change (Equiv.addRight (1 : ℤ) ^ n) y = y + n
  simp

/-- Elements of `O_C` have norm at most `1`. -/
theorem norm_coe_le_one {C : Type u} [NormedField C] [IsUltrametricDist C]
    (a : (NormedField.valuation (K := C)).valuationSubring) :
    ‖(a : C)‖ ≤ 1 := by
  have : NormedField.valuation (K := C) (a : C) ≤ 1 := a.2
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at this
  exact this

/-- `∑ ‖aₙ cⁿ‖` converges for `aₙ ∈ O_C`, `‖c‖ < 1`. -/
theorem summable_norm_coeff_mul_pow {C : Type u} [NormedField C] [IsUltrametricDist C] (c : C)
    (hc : ‖c‖ < 1)
    (f : PowerSeries (NormedField.valuation (K := C)).valuationSubring) :
    Summable fun n => ‖((PowerSeries.coeff n f : _) : C) * c ^ n‖ :=
  (summable_geometric_of_lt_one (norm_nonneg c) hc).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg c) n) (norm_coe_le_one _)

/-- Evaluation `t ↦ c` of `O_C⟦t⟧` in `C` (`‖c‖ < 1`): `f ↦ ∑ aₙ cⁿ`. -/
noncomputable def evalAt {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1) :
    PowerSeries (NormedField.valuation (K := C)).valuationSubring →+* C where
  toFun f := ∑' n, ((PowerSeries.coeff n f : _) : C) * c ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn => by
      rw [PowerSeries.coeff_one, if_neg hn]; simp]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_coeff_mul_pow c hc f) (summable_norm_coeff_mul_pow c hc g)]
    refine tsum_congr fun n => ?_
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (summable_norm_coeff_mul_pow c hc f).of_norm.tsum_add
      (summable_norm_coeff_mul_pow c hc g).of_norm]
    refine tsum_congr fun n => ?_
    rw [map_add]
    push_cast
    rw [add_mul]

/-- `‖f(c)‖ ≤ 1` for `f ∈ O_C⟦t⟧`. -/
theorem norm_evalAt_le_one {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1)
    (f : PowerSeries (NormedField.valuation (K := C)).valuationSubring) :
    ‖evalAt c hc f‖ ≤ 1 := by
  have hs := (summable_norm_coeff_mul_pow c hc f).of_norm.hasSum.tendsto_sum_nat
  refine le_of_tendsto' (continuous_norm.tendsto _ |>.comp hs) fun N => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coe_le_one _) (pow_nonneg (norm_nonneg c) n)
    (pow_le_one₀ (norm_nonneg c) hc.le)

/-- Constants evaluate to themselves. -/
theorem evalAt_C {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1)
    (a : (NormedField.valuation (K := C)).valuationSubring) :
    evalAt c hc (PowerSeries.C a) = a := by
  change ∑' n, _ = _
  rw [tsum_eq_single 0 fun n hn => by rw [PowerSeries.coeff_C, if_neg hn]; simp]
  simp

/-- `t ↦ c`. -/
theorem evalAt_X {C : Type u} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
    (c : C) (hc : ‖c‖ < 1) :
    evalAt c hc PowerSeries.X = c := by
  change ∑' n, _ = _
  rw [tsum_eq_single 1 fun n hn => by rw [PowerSeries.coeff_X, if_neg hn]; simp]
  simp

/-- The pullback of the norm along `g` is continuous for the `I`-adic topology when
`g` is bounded by `1` and `‖g y‖ ≤ ρ < 1` on `I`. -/
theorem isContinuous_comap_of_le {A K : Type*} [CommRing A] [NormedField K]
    [IsUltrametricDist K]
    (g : A →+* K) (hg : ∀ a, ‖g a‖ ≤ 1) (I : Ideal A) (ρ : ℝ) (hρ : ρ < 1)
    (hI : ∀ y ∈ I, ‖g y‖ ≤ ρ) :
    @ValuativeRel.IsContinuous _ _ I.adicTopology
      ((ValuativeRel.ofValuation (NormedField.valuation (K := K))).comap g) := by
  let _ := I.adicTopology
  have hpow : ∀ n : ℕ, ∀ y ∈ I ^ n, ‖g y‖ ≤ ρ ^ n := by
    have h0 : 0 ≤ ρ ^ 0 := zero_le_one
    intro n
    induction n with
    | zero => intro y _; rw [pow_zero]; exact hg y
    | succ n ih =>
      intro y hy
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · rw [map_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih a ha) (hI b hb) (norm_nonneg _)
          ((norm_nonneg _).trans (ih a ha))
      · rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  intro b
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have ha' : ‖g a‖ < ‖g b‖ := by
    have : ¬ (‖g b‖₊ ≤ ‖g a‖₊) := ha
    rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm] at this
    exact this
  have hρ0 : 0 ≤ ρ := by
    have := hI 0 I.zero_mem
    rw [map_zero, norm_zero] at this
    exact this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt ha') hρ
  rw [(Ideal.hasBasis_nhds_adic _ a).mem_iff]
  refine ⟨n, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change ¬ (‖g b‖₊ ≤ ‖g (a + y)‖₊)
  rw [not_le, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha' ((hpow n y hy).trans_lt hn))

/-- On the ideal `(t, ϖ)` evaluation at `c` has norm at most `max ‖c‖ ‖ϖ‖`. -/
theorem norm_evalAt_of_mem_span {C : Type u} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (c : C) (hc : ‖c‖ < 1)
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (_hϖ : ‖(ϖ : C)‖ < 1) :
    ∀ y ∈ Ideal.span {PowerSeries.X, PowerSeries.C ϖ}, ‖evalAt c hc y‖ ≤ max ‖c‖ ‖(ϖ : C)‖ := by
  let J : Ideal (PowerSeries (NormedField.valuation (K := C)).valuationSubring) :=
    { carrier := {y | ‖evalAt c hc y‖ ≤ max ‖c‖ ‖(ϖ : C)‖}
      add_mem' := fun {a b} ha hb => by
        change ‖evalAt c hc (a + b)‖ ≤ _
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
      zero_mem' := by
        change ‖evalAt c hc 0‖ ≤ _
        rw [map_zero, norm_zero]
        exact (norm_nonneg c).trans (le_max_left _ _)
      smul_mem' := fun a b hb => by
        change ‖evalAt c hc (a * b)‖ ≤ _
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_evalAt_le_one c hc a)).trans hb }
  have : Ideal.span {PowerSeries.X, PowerSeries.C ϖ} ≤ J := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · change ‖evalAt c hc PowerSeries.X‖ ≤ _
      rw [evalAt_X]; exact le_max_left _ _
    · change ‖evalAt c hc (PowerSeries.C ϖ)‖ ≤ _
      rw [evalAt_C]; exact le_max_right _ _
  exact fun y hy => this hy

/-- The powers of a homeomorphism are continuous. -/
theorem continuous_zpow {Y : Type*} [TopologicalSpace Y] (γ : Y ≃ₜ Y) (n : ℤ) :
    Continuous fun y : Y => (γ.toEquiv ^ n) y := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; exact continuous_id
  | succ k ih => rw [zpow_add_one]; exact ih.comp γ.continuous
  | pred k ih => rw [zpow_sub_one]; exact ih.comp γ.symm.continuous

/-- The action map `(y, n) ↦ (y, γⁿ(y))` is continuous. -/
theorem continuous_actionMap {Y : Type*} [TopologicalSpace Y] (γ : Y ≃ₜ Y) :
    Continuous fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1) := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun q => ?_)
  have ho : IsOpen ({q' : Y × ℤ | q'.2 = q.2}) :=
    isOpen_discrete {q.2} |>.preimage continuous_snd
  refine ContinuousAt.congr (f := fun q' : Y × ℤ => (γ.toEquiv ^ q.2) q'.1)
    ((continuous_zpow γ q.2).comp continuous_fst).continuousAt ?_
  filter_upwards [ho.mem_nhds rfl] with q' hq'
  change q'.2 = q.2 at hq'
  simp only [hq']

/-- A free and totally discontinuous action is free. -/
theorem eq_zero_of_isFreeTotallyDiscontinuous {Y : Type*} [TopologicalSpace Y] {γ : Y ≃ₜ Y}
    (h : γ.IsFreeTotallyDiscontinuous) {n : ℤ} {y : Y} (hn : (γ.toEquiv ^ n) y = y) : n = 0 := by
  obtain ⟨U, hU, V, hV, hs⟩ := h y y
  exact hs ⟨y, ⟨y, mem_of_mem_nhds hU, hn⟩, mem_of_mem_nhds hV⟩
    ⟨y, ⟨y, mem_of_mem_nhds hU, by rw [zpow_zero, Equiv.Perm.one_apply]⟩, mem_of_mem_nhds hV⟩

/-- Every point has an open neighbourhood whose translates are pairwise disjoint, as in the source's
proof. -/
theorem exists_isOpen_pairwise_disjoint_zpow {Y : Type*} [TopologicalSpace Y] {γ : Y ≃ₜ Y}
    (h : γ.IsFreeTotallyDiscontinuous) (y : Y) : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      Pairwise (Function.onFun Disjoint fun n : ℤ => (γ.toEquiv ^ n) '' V) := by
  obtain ⟨U, hU, V, hV, hs⟩ := h y y
  obtain ⟨W, hW, hWo, hy⟩ := mem_nhds_iff.1 (Filter.inter_mem hU hV)
  refine ⟨W, hWo, hy, fun n m hnm => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  refine hnm (sub_eq_zero.1 (@hs (n - m) ⟨b, ⟨a, (hW ha).1, ?_⟩, (hW hb).2⟩ 0
    ⟨y, ⟨y, (hW hy).1, by rw [zpow_zero, Equiv.Perm.one_apply]⟩, (hW hy).2⟩))
  rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← hab, ← Equiv.Perm.mul_apply, ← zpow_add,
    neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- The source's words: on a Hausdorff space the action is free and totally discontinuous exactly if
the action map `(y, n) ↦ (y, γⁿ(y))` is a closed embedding. -/
theorem isFreeTotallyDiscontinuous_iff_isClosedEmbedding {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (γ : Y ≃ₜ Y) : γ.IsFreeTotallyDiscontinuous ↔
      Topology.IsClosedEmbedding fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1) := by
  constructor
  · intro h
    refine .of_continuous_injective_isClosedMap (continuous_actionMap γ) ?_ fun C hC => ?_
    · rintro ⟨y, n⟩ ⟨y', m⟩ hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      obtain ⟨U, hU, V, hV, hs⟩ := h y ((γ.toEquiv ^ n) y)
      rw [hs ⟨_, ⟨y, mem_of_mem_nhds hU, rfl⟩, mem_of_mem_nhds hV⟩
        ⟨_, ⟨y, mem_of_mem_nhds hU, hq.symm⟩, mem_of_mem_nhds hV⟩]
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨y, z⟩ hyz
      obtain ⟨U, hU, V, hV, hs⟩ := h y z
      have key : ∀ n : ℤ, ∃ W ∈ nhds (y, z), ∀ u : Y, (u, n) ∈ C → (u, (γ.toEquiv ^ n) u) ∉ W := by
        intro n
        by_cases hn : (γ.toEquiv ^ n) y = z
        · have hC' : (y, n) ∉ C := fun hc => hyz ⟨(y, n), hc, by simp only [hn]⟩
          refine ⟨{w | (w.1, n) ∉ C}, (hC.isOpen_compl.preimage
            (continuous_fst.prodMk continuous_const)).mem_nhds hC', fun u hu hu' => hu' hu⟩
        · refine ⟨{w | (γ.toEquiv ^ n) w.1 ≠ w.2}, (isOpen_ne_fun
            ((continuous_zpow γ n).comp continuous_fst) continuous_snd).mem_nhds hn,
            fun u _ hu' => hu' rfl⟩
      rcases hs.eq_empty_or_singleton with h0 | ⟨m, hm⟩
      · filter_upwards [prod_mem_nhds hU hV]
        rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨⟨u, n⟩, -, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (Set.ext_iff.1 h0 n).1 ⟨_, ⟨u, ha, rfl⟩, hb⟩
      · obtain ⟨W, hW, hW'⟩ := key m
        filter_upwards [prod_mem_nhds hU hV, hW]
        rintro ⟨a, b⟩ ⟨ha, hb⟩ hw ⟨⟨u, n⟩, hu, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain rfl : n = m := (Set.ext_iff.1 hm n).1 ⟨_, ⟨u, ha, rfl⟩, hb⟩
        exact hW' u hu hw
  · intro h y z
    by_cases hz : ∃ m : ℤ, (γ.toEquiv ^ m) y = z
    · obtain ⟨m, rfl⟩ := hz
      have ho : IsOpen {q : Y × ℤ | q.2 = m} := (isOpen_discrete {m}).preimage continuous_snd
      obtain ⟨W, hW, hWo⟩ := h.isInducing.isOpen_iff.1 ho
      have hy : (y, (γ.toEquiv ^ m) y) ∈ W := by
        have : (y, m) ∈ (fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1)) ⁻¹' W := by
          rw [hWo]; rfl
        exact this
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hy)
      have hn : ∀ n ∈ {n : ℤ | ((γ.toEquiv ^ n) '' U ∩ V).Nonempty}, n = m := by
        rintro n ⟨_, ⟨u, hu, rfl⟩, hv⟩
        have : (u, n) ∈ (fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1)) ⁻¹' W := hUV ⟨hu, hv⟩
        rw [hWo] at this
        exact this
      exact ⟨U, hU, V, hV, fun a ha b hb => (hn a ha).trans (hn b hb).symm⟩
    · have hyz : (y, z) ∈ (Set.range fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1))ᶜ := by
        rintro ⟨⟨u, n⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, he⟩ := he
        exact hz ⟨n, he⟩
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
        (h.isClosed_range.isOpen_compl.mem_nhds hyz)
      refine ⟨U, hU, V, hV, ?_⟩
      rintro n ⟨_, ⟨u, hu, rfl⟩, hv⟩
      exact absurd ⟨(u, n), rfl⟩ (hUV (Set.mk_mem_prod hu hv))

/-- If `γ` multiplies a positive continuous function by a constant greater than `1`, its action is
free and totally discontinuous: the source's argument for the Frobenius of `Y_S`, whose radius
function `φ` multiplies by `q`. -/
theorem isFreeTotallyDiscontinuous_of_scaling {Y : Type*} [TopologicalSpace Y] (γ : Y ≃ₜ Y)
    (r : Y → ℝ) (hr : Continuous r) (h0 : ∀ y, 0 < r y) (c : ℝ) (hc : 1 < c)
    (h : ∀ (n : ℤ) (y : Y), r ((γ.toEquiv ^ n) y) = c ^ n * r y) :
    γ.IsFreeTotallyDiscontinuous := by
  intro y z
  have hl : 0 < Real.log c := Real.log_pos hc
  have hlog : Continuous fun y => Real.log (r y) := hr.log fun y => (h0 y).ne'
  have hU : ∀ x : Y, {w | |Real.log (r w) - Real.log (r x)| < Real.log c / 4} ∈ nhds x := fun x =>
    (isOpen_lt (hlog.sub continuous_const).abs continuous_const).mem_nhds (by
      simpa using hl)
  refine ⟨_, hU y, _, hU z, ?_⟩
  have key : ∀ n ∈ {n : ℤ | ((γ.toEquiv ^ n) ''
      {w | |Real.log (r w) - Real.log (r y)| < Real.log c / 4} ∩
        {w | |Real.log (r w) - Real.log (r z)| < Real.log c / 4}).Nonempty},
      |n * Real.log c - (Real.log (r z) - Real.log (r y))| < Real.log c / 2 := by
    rintro n ⟨_, ⟨u, hu, rfl⟩, hv⟩
    simp only [Set.mem_ofPred_eq] at hu hv
    rw [h, Real.log_mul (zpow_pos (by linarith) n).ne' (h0 u).ne', Real.log_zpow] at hv
    rw [abs_lt] at hu hv ⊢
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  intro n hn m hm
  have hn := key n hn
  have hm := key m hm
  rw [abs_lt] at hn hm
  have h1 : ((n - m : ℤ) : ℝ) * Real.log c < 1 * Real.log c := by push_cast; linarith [hn.2, hm.1]
  have h2 : ((m - n : ℤ) : ℝ) * Real.log c < 1 * Real.log c := by push_cast; linarith [hm.2, hn.1]
  have h1' : n - m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hl.le
  have h2' : m - n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hl.le
  omega

/-- A space that is not Hausdorff: the shift of `ℤ × S` for the Sierpiński space `S`, with a generic
and a special point in each copy, is free and totally discontinuous. Catches the action map read as
a closed embedding of underlying spaces. -/
theorem isFreeTotallyDiscontinuous_sierpinskiShift :
    ((Homeomorph.addRight (1 : ℤ)).prodCongr (Homeomorph.refl Prop)).IsFreeTotallyDiscontinuous := by
  have hz : ∀ (n : ℤ) (w : ℤ × Prop),
      ((((Homeomorph.addRight (1 : ℤ)).prodCongr (Homeomorph.refl Prop)).toEquiv ^ n) w).1 =
        w.1 + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w; rw [zpow_zero, Equiv.Perm.one_apply, add_zero]
    | succ k ih =>
      intro w; rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; change w.1 + 1 + k = _; ring
    | pred k ih =>
      intro w; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]; change w.1 + -1 + -k = _; ring
  have hU : ∀ y : ℤ × Prop, {w : ℤ × Prop | w.1 = y.1} ∈ nhds y := fun y =>
    ((isOpen_discrete {y.1}).preimage continuous_fst).mem_nhds rfl
  refine fun y z => ⟨_, hU y, _, hU z, ?_⟩
  have key : ∀ n ∈ {n : ℤ | ((((Homeomorph.addRight (1 : ℤ)).prodCongr
      (Homeomorph.refl Prop)).toEquiv ^ n) '' {w | w.1 = y.1} ∩ {w | w.1 = z.1}).Nonempty},
      y.1 + n = z.1 := by
    rintro n ⟨_, ⟨u, hu, rfl⟩, hv⟩
    rw [← (show u.1 = y.1 from hu), ← hz]
    exact hv
  intro n hn m hm
  have hn := key n hn
  have hm := key m hm
  omega

/-- `ℤ` acting on itself by translation is free and totally discontinuous. -/
theorem isFreeTotallyDiscontinuous_intShift : intShift.IsFreeTotallyDiscontinuous := by
  refine fun y z => ⟨{y}, mem_nhds_discrete.2 rfl, {z}, mem_nhds_discrete.2 rfl, ?_⟩
  have key : ∀ n ∈ {n : ℤ | ((intShift.toEquiv ^ n) '' {y} ∩ {z}).Nonempty}, y + n = z := by
    rintro n ⟨_, ⟨u, rfl, rfl⟩, hv⟩
    rw [← intShift_zpow_apply]
    exact hv
  intro n hn m hm
  have hn := key n hn
  have hm := key m hm
  omega

/-- The identity of a point is not free: `0` and `1` act in the same way. -/
theorem not_isFreeTotallyDiscontinuous_refl :
    ¬ (Homeomorph.refl Unit).IsFreeTotallyDiscontinuous := fun h =>
  one_ne_zero (eq_zero_of_isFreeTotallyDiscontinuous h (n := 1) (y := ()) rfl)

/-- A free action need not be totally discontinuous: translation on the indiscrete `ℤ` is free, but
the only neighbourhood of a point meets all its translates. -/
theorem not_isFreeTotallyDiscontinuous_coarseShift :
    ¬ coarseShift.IsFreeTotallyDiscontinuous := fun h => by
  obtain ⟨U, hU, V, hV, hs⟩ := h (0 : ℤ) (0 : ℤ)
  have huniv : ∀ W ∈ nhds (show CoarseInt from (0 : ℤ)), W = Set.univ := fun W hW => by
    obtain ⟨W', hW', ho, h0⟩ := mem_nhds_iff.1 hW
    rcases (TopologicalSpace.isOpen_top_iff _).1 ho with rfl | rfl
    · exact h0.elim
    · exact Set.univ_subset_iff.1 hW'
  have hU := huniv U hU
  have hV := huniv V hV
  subst hU hV
  exact one_ne_zero (@hs 1 ⟨(1 : ℤ), ⟨(0 : ℤ), trivial, rfl⟩, trivial⟩ 0
    ⟨(0 : ℤ), ⟨(0 : ℤ), trivial, rfl⟩, trivial⟩)

/-- Agreement with Mathlib's Bourbaki-proper action: on a Hausdorff space
`IsFreeTotallyDiscontinuous` is exactly properness of the action map `(n, y) ↦ (γⁿ y, y)` (the map of
`ProperVAdd`, with `n +ᵥ y = γⁿ y`; Mathlib.Topology.Algebra.ProperAction.Basic) together with
freeness. -/
theorem isFreeTotallyDiscontinuous_iff_isProperMap {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (γ : Y ≃ₜ Y) : γ.IsFreeTotallyDiscontinuous ↔
      IsProperMap (fun q : ℤ × Y => ((γ.toEquiv ^ q.1) q.2, q.2)) ∧
        ∀ (n : ℤ) (y : Y), (γ.toEquiv ^ n) y = y → n = 0 := by
  let e : ℤ × Y ≃ₜ Y × ℤ := Homeomorph.prodComm ℤ Y
  let s : Y × Y ≃ₜ Y × Y := Homeomorph.prodComm Y Y
  have hfg : (fun q : ℤ × Y => ((γ.toEquiv ^ q.1) q.2, q.2)) =
      s ∘ (fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1)) ∘ e := rfl
  have hinj : Function.Injective (fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1)) ↔
      ∀ (n : ℤ) (y : Y), (γ.toEquiv ^ n) y = y → n = 0 := by
    constructor
    · intro h n y hy
      have := h (a₁ := (y, n)) (a₂ := (y, 0)) (by simp [hy])
      simpa using congrArg Prod.snd this
    · rintro h ⟨y, n⟩ ⟨y', m⟩ hq
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, hq⟩ := hq
      have : (γ.toEquiv ^ (n - m)) ((γ.toEquiv ^ m) y) = (γ.toEquiv ^ m) y := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel, hq]
      rw [Prod.mk.injEq]
      exact ⟨rfl, sub_eq_zero.1 (h _ _ this)⟩
  rw [hfg, ← hinj, isFreeTotallyDiscontinuous_iff_isClosedEmbedding]
  constructor
  · intro h
    exact ⟨(s.isClosedEmbedding.comp (h.comp e.isClosedEmbedding)).isProperMap, h.injective⟩
  · rintro ⟨hp, hi⟩
    have hp' : IsProperMap (fun q : Y × ℤ => (q.1, (γ.toEquiv ^ q.2) q.1)) := by
      have := s.symm.isClosedEmbedding.isProperMap.comp
        (hp.comp e.symm.isClosedEmbedding.isProperMap)
      convert this using 1
      ext q <;> simp [e, s]
    exact .of_continuous_injective_isClosedMap (continuous_actionMap γ) hi hp'.isClosedMap

/-- The source's example: the Frobenius of `Y_(0,∞) = Spa W(O) ∖ V(p[ϖ])` (`E = ℚ_p`) acts freely and
totally discontinuously, since it multiplies the radius by `p`. -/
theorem isFreeTotallyDiscontinuous_frobeniusHomeomorph (p : ℕ) [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (ϖ : O) :
    (Y.frobeniusHomeomorph : Y p ϖ ≃ₜ Y p ϖ).IsFreeTotallyDiscontinuous := by
  have hz : ∀ (n : ℤ) (y : Y p ϖ), ((Y.frobeniusHomeomorph : Y p ϖ ≃ₜ Y p ϖ).toEquiv ^ n) y =
      (Y.frobeniusHomeomorph ^ n : Y p ϖ ≃ₜ Y p ϖ) y := by
    intro n
    induction n using Int.induction_on with
    | zero => intro y; rw [zpow_zero, zpow_zero]; rfl
    | succ k ih => intro y; rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
    | pred k ih => intro y; rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, ih]; rfl
  exact isFreeTotallyDiscontinuous_of_scaling _ Y.radius Y.continuous_radius Y.radius_pos p
    (by exact_mod_cast (Fact.out : p.Prime).one_lt) fun n y => by
      rw [hz, Y.radius_zpow_frobeniusHomeomorph]

/-- The locus `|0| ≠ 0` is empty. -/
theorem isEmpty_spaLocus_zero {A : Type u} [CommRing A] (I : Ideal A) :
    IsEmpty (SpaLocus I (0 : A)) :=
  ⟨fun x => x.2.2.2 (vle_zero_zero x.1)⟩

/-- The space `Spa(K, K)` of a discrete field `K` has at most one point, the trivial valuation:
`|a| ≤ 1` and `|a⁻¹| ≤ 1` leave `|a| = 1` for every `a ≠ 0`. Catches valuations that are not bounded
by `1` on the ring, such as the `2`-adic one on `ℚ`. -/
theorem subsingleton_spaLocus_field (K : Type) [Field K] :
    Subsingleton (SpaLocus (⊥ : Ideal K) 1) := by
  have key : ∀ (x : SpaLocus (⊥ : Ideal K) 1) (a b : K), x.1.vle a b ↔ (b = 0 → a = 0) := by
    intro x a b
    let _ : ValuativeRel K := x.1
    have h0 : ∀ c : K, c ≤ᵥ 0 → c = 0 := fun c hc => by
      by_contra hne
      refine x.2.2.2 ?_
      have := ValuativeRel.mul_vle_mul_right hc c⁻¹
      rwa [inv_mul_cancel₀ hne, mul_zero] at this
    constructor
    · rintro h rfl
      exact h0 a h
    · intro h
      by_cases hb : b = 0
      · rw [h hb, hb]
        exact (x.1.vle_total 0 0).elim id id
      · have := ValuativeRel.mul_vle_mul_right (x.2.2.1 (a * b⁻¹)) b
        rwa [mul_one, mul_comm, inv_mul_cancel_right₀ hb] at this
  exact ⟨fun x y => Subtype.ext (ValuativeRel.ext (funext₂ fun a b =>
    propext ((key x a b).trans (key y a b).symm)))⟩

/-- The existing `Y_(0,∞) = Spa W(O) ∖ V(p[ϖ])` (`E = ℚ_p`) is the locus `|p[ϖ]| ≠ 0`. -/
theorem y_eq_spaLocus (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O) :
    Y p ϖ = SpaLocus (idealOfDefinition p ϖ) ((p : WittVector p O) * teichmuller p ϖ) :=
  rfl

/-- The existing `Y_[0,∞) = Spa W(O) ∖ V([ϖ])` is the locus `|[ϖ]| ≠ 0`. -/
theorem yIci_eq_spaLocus (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] (ϖ : O) :
    YIci p ϖ = SpaLocus (idealOfDefinition p ϖ) (teichmuller p ϖ) :=
  rfl

/-- On `D*_{Spa(R,R⁺)}` both `t` and `ϖ` are invertible: `|t| ≠ 0` and `|ϖ| ≠ 0`. -/
theorem puncturedDisc_units {O : Type u} [CommRing O] {ϖ : O} (x : SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.X * PowerSeries.C ϖ)) :
    ¬ x.1.vle PowerSeries.X 0 ∧ ¬ x.1.vle (PowerSeries.C ϖ) 0 :=
  not_vle_zero_of_mul x.1 x.2.2.2

/-- Without a pseudouniformizer (`ϖ = 0`) the punctured disc is empty. -/
theorem isEmpty_puncturedDisc_zero (O : Type u) [CommRing O] : IsEmpty (SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (0 : O)}) (PowerSeries.X * PowerSeries.C (0 : O))) :=
  ⟨fun x => (puncturedDisc_units x).2
    ((congrArg (x.1.vle · 0) (map_zero PowerSeries.C)).mpr (vle_zero_zero x.1))⟩

/-- The `I`-adic topology is a ring topology. -/
theorem isTopologicalRing_adicTopology {A : Type u} [CommRing A] (I : Ideal A) :
    @IsTopologicalRing A I.adicTopology _ :=
  (Ideal.nonarchimedean I).toIsTopologicalRing

/-- The subspace topology on `⊤ ⊆ A` (`A` `I`-adic) is adic for the image of `I` under
`A ≃+* ⊤`. -/
theorem isAdic_top_adicTopology {A : Type u} [CommRing A] (I : Ideal A) :
    @IsAdic (⊤ : Subring A) _ (@instTopologicalSpaceSubtype _ _ I.adicTopology)
      (I.map ((Subring.topEquiv.symm : A ≃+* (⊤ : Subring A)) : A →+* (⊤ : Subring A))) := by
  let _ := I.adicTopology
  have := isTopologicalRing_adicTopology I
  have hpow : ∀ n, (((I.map ((Subring.topEquiv.symm : A ≃+* (⊤ : Subring A)) :
      A →+* (⊤ : Subring A))) ^ n : Ideal (⊤ : Subring A)) : Set (⊤ : Subring A)) =
        Subtype.val ⁻¹' ((I ^ n : Ideal A) : Set A) := by
    intro n
    rw [← Ideal.map_pow, Ideal.map_comap_of_equiv]
    rfl
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hpow]
    exact continuous_subtype_val.isOpen_preimage _ (I.openAddSubgroup n).isOpen'
  · rw [nhds_induced, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.1 ht
    exact ⟨n, by rw [hpow]; exact fun x hx => hts (hn hx)⟩

/-- Every element of an `I`-adic ring is power-bounded: `Iⁿ · {xᵏ} ⊆ Iⁿ`. -/
theorem isPowerBounded_adicTopology {A : Type u} [CommRing A] (I : Ideal A) (x : A) :
    @IsPowerBounded A _ I.adicTopology x := by
  intro U hU
  obtain ⟨n, -, hn⟩ := I.hasBasis_nhds_zero_adic.mem_iff.1 hU
  exact ⟨_, I.hasBasis_nhds_zero_adic.mem_of_mem trivial, fun v hv s _ =>
    hn (Ideal.mul_mem_right _ _ hv)⟩

/-- `A` itself is a ring of definition of the `I`-adic ring `A`, for `I` finitely generated. -/
theorem isRingOfDefinition_top_adicTopology {A : Type u} [CommRing A] (I : Ideal A)
    (hI : I.FG) : @Subring.IsRingOfDefinition A _ I.adicTopology ⊤ := by
  let _ := I.adicTopology
  refine ⟨?_, I.map ((Subring.topEquiv.symm : A ≃+* (⊤ : Subring A)) : A →+* (⊤ : Subring A)),
    Ideal.FG.map hI _, ?_⟩
  · rw [Subring.coe_top]; exact isOpen_univ
  · exact isAdic_top_adicTopology I

/-- An `I`-adic ring with `I` finitely generated is a Huber ring. -/
theorem isHuberRing_adicTopology {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG) :
    @IsHuberRing A _ I.adicTopology := by
  let _ := I.adicTopology
  have := isTopologicalRing_adicTopology I
  exact ⟨⟨⊤, isRingOfDefinition_top_adicTopology I hI⟩⟩

/-- `A⁺ = A` is a ring of integral elements of the `I`-adic ring `A`: open, integrally closed in
`A`, power-bounded. -/
theorem isRingOfIntegralElements_top_adicTopology {A : Type u} [CommRing A] (I : Ideal A) :
    @Subring.IsRingOfIntegralElements A _ I.adicTopology ⊤ :=
  ⟨by rw [Subring.coe_top]; exact @isOpen_univ _ I.adicTopology,
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩,
    fun x _ => isPowerBounded_adicTopology I x⟩

/-- The Huber pair `(A, A)` of `A` with the `I`-adic topology, `I` finitely generated: `A` is its
own ring of definition with ideal of definition `I`, and `A⁺ = A`. -/
def huberPairAdic {A : Type u} [CommRing A] [τ : TopologicalSpace A] (I : Ideal A)
    (hτ : τ = I.adicTopology) (hI : I.FG) : HuberPair A where
  isHuberRing := hτ ▸ isHuberRing_adicTopology I hI
  plus := ⊤
  isRingOfIntegralElements := hτ ▸ isRingOfIntegralElements_top_adicTopology I

/-- `SpaLocus I f` is the open locus `{|f| ≠ 0}` of the library's `Spa(A, A⁺)` for any Huber
pair on the `I`-adic topology with `A⁺ = A`: the same points and the same topology. -/
def spaLocusHomeomorphSpa {A : Type u} [CommRing A] (I : Ideal A) (f : A)
    [τ : TopologicalSpace A] (hτ : τ = I.adicTopology) (P : HuberPair A) (hP : P.plus = ⊤) :
    SpaLocus I f ≃ₜ {x : Spa P // ¬ x.1.vle f 0} := by
  subst hτ
  exact
  { toFun := fun x => ⟨⟨x.1, x.2.1, fun a _ => x.2.2.1 a⟩, x.2.2.2⟩
    invFun := fun y => ⟨y.1.1, y.1.2.1, fun a => y.1.2.2 a (hP ▸ Subring.mem_top a), y.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by
      refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
      rintro _ ⟨q, rfl⟩
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, rfl⟩
    continuous_invFun := by
      refine continuous_generateFrom_iff.2 ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, rfl⟩, rfl⟩ }

/-- The Huber pair `(R⁺⟦t⟧, R⁺⟦t⟧)` with the `(t, ϖ)`-adic topology, ambient to `D*_{Spa(R,R⁺)}`. -/
noncomputable def puncturedDiscHuberPair (O : Type u) [CommRing O] (ϖ : O) :
    @HuberPair (PowerSeries O) _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology :=
  @huberPairAdic _ _ (_ : Ideal (PowerSeries O)).adicTopology _ rfl
    (Submodule.fg_span (Set.toFinite _))

/-- `D*_{Spa(R,R⁺)}` is the open locus `{|tϖ| ≠ 0}` of the library's `Spa(R⁺⟦t⟧, R⁺⟦t⟧)`. -/
noncomputable def puncturedDiscHomeomorphSpa (O : Type u) [CommRing O] (ϖ : O) :
    SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.X * PowerSeries.C ϖ) ≃ₜ {x : @Spa _ _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries O)).adicTopology
      (puncturedDiscHuberPair O ϖ) // ¬ x.1.vle (PowerSeries.X * PowerSeries.C ϖ) 0} :=
  @spaLocusHomeomorphSpa _ _ _ _ (_ : Ideal (PowerSeries O)).adicTopology rfl _ rfl

section Ramified

variable (p : ℕ) [Fact p.Prime] (k₀ : Type) [Field k₀] (O : Type) [CommRing O]
  [Algebra (WittVector p k₀) O] (π : O) (R : Type) [CommRing R] [Algebra k₀ R] (ϖ : R)

attribute [local instance] WittVector.algebraOfAlgebra

/-- `[0] = 0` in `W_{O_E}(R)`. -/
theorem ramifiedTeichmuller_zero : RamifiedWittVector.teichmuller p k₀ O π R 0 = 0 := by
  simp [RamifiedWittVector.teichmuller, WittVector.teichmuller_zero]

/-- `Y_S` over `E` is exactly the locus `|π| ≠ 0` of `Y_S` over `O_E`. -/
theorem yOverE_iff_yOverOE (v : ValuativeRel (RamifiedWittVector p k₀ O π R)) :
    (∃ x : YOverE p k₀ O π R ϖ, x.1 = v) ↔
      (∃ y : YOverOE p k₀ O π R ϖ, y.1 = v) ∧
        ¬ v.vle (algebraMap (O ⊗[WittVector p k₀] WittVector p R)
          (RamifiedWittVector p k₀ O π R) (π ⊗ₜ 1)) 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    have h := not_vle_zero_of_mul x.1 x.2.2.2
    exact ⟨⟨⟨x.1, x.2.1, x.2.2.1, h.2⟩, rfl⟩, h.1⟩
  · rintro ⟨⟨y, rfl⟩, hπ⟩
    exact ⟨⟨y.1, y.2.1, y.2.2.1, not_vle_zero_mul y.1 hπ y.2.2.2⟩, rfl⟩

/-- On `Y_S` over `E` both `π` and `[ϖ]` are invertible. -/
theorem yOverE_units (x : YOverE p k₀ O π R ϖ) :
    ¬ x.1.vle (algebraMap (O ⊗[WittVector p k₀] WittVector p R)
        (RamifiedWittVector p k₀ O π R) (π ⊗ₜ 1)) 0 ∧
      ¬ x.1.vle (RamifiedWittVector.teichmuller p k₀ O π R ϖ) 0 :=
  not_vle_zero_of_mul x.1 x.2.2.2

/-- `Y_S` over `O_E` is empty for `ϖ = 0`. -/
theorem isEmpty_yOverOE_zero : IsEmpty (YOverOE p k₀ O π R 0) := by
  rw [YOverOE, ramifiedTeichmuller_zero]
  exact isEmpty_spaLocus_zero _

/-- `Y_S` over `E` is empty for `ϖ = 0`. -/
theorem isEmpty_yOverE_zero : IsEmpty (YOverE p k₀ O π R 0) := by
  rw [YOverE, ramifiedTeichmuller_zero, mul_zero]
  exact isEmpty_spaLocus_zero _

/-- The Huber pair `(W_{O_E}(R), W_{O_E}(R))` with the `(π, [ϖ])`-adic topology, ambient to
`Y_S` over `E`. -/
noncomputable def yOverEHuberPair :
    @HuberPair (RamifiedWittVector p k₀ O π R) _
      (Ideal.span {algebraMap (O ⊗[WittVector p k₀] WittVector p R)
        (RamifiedWittVector p k₀ O π R) (π ⊗ₜ 1),
          RamifiedWittVector.teichmuller p k₀ O π R ϖ}).adicTopology :=
  @huberPairAdic _ _ (_ : Ideal (RamifiedWittVector p k₀ O π R)).adicTopology _ rfl
    (Submodule.fg_span (Set.toFinite _))

/-- `Y_S` over `E` is the open locus `{|π[ϖ]| ≠ 0}` of the library's
`Spa(W_{O_E}(R), W_{O_E}(R))`. -/
noncomputable def yOverEHomeomorphSpa :
    YOverE p k₀ O π R ϖ ≃ₜ {x : @Spa _ _
      (Ideal.span {algebraMap (O ⊗[WittVector p k₀] WittVector p R)
        (RamifiedWittVector p k₀ O π R) (π ⊗ₜ 1),
          RamifiedWittVector.teichmuller p k₀ O π R ϖ}).adicTopology
      (yOverEHuberPair p k₀ O π R ϖ) // ¬ x.1.vle
        (algebraMap (O ⊗[WittVector p k₀] WittVector p R) (RamifiedWittVector p k₀ O π R)
          (π ⊗ₜ 1) * RamifiedWittVector.teichmuller p k₀ O π R ϖ) 0} :=
  @spaLocusHomeomorphSpa _ _ _ _ (_ : Ideal (RamifiedWittVector p k₀ O π R)).adicTopology rfl
    _ rfl

section Frobenius

variable [Fintype k₀] [CharP k₀ p] [PerfectRing R p]

/-- `φ` is the `π`-adic completion of `1 ⊗ W(x ↦ x^q)`: on the image of `O ⊗_{W(k₀)} W(R)` it is
`Algebra.TensorProduct.map id (WittVector.frobeniusAlgHom p)`. -/
theorem ramifiedFrobenius_algebraMap (s : O ⊗[WittVector p k₀] WittVector p R) :
    RamifiedWittVector.frobenius p k₀ O π R (algebraMap _ _ s) = algebraMap _ _
      (Algebra.TensorProduct.map (AlgHom.id (WittVector p k₀) O)
        (WittVector.frobeniusAlgHom p (k₀ := k₀) (R := R)) s) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  simp only [RamifiedWittVector.frobenius, RingEquiv.ofRingHom_apply]
  erw [AdicCompletion.evalₐ_liftRingHom]

/-- `φ([x]) = [x^q]` (`q = #k₀`). Catches the identity, and the `p`-th power for `q ≠ p`. -/
theorem ramifiedFrobenius_teichmuller (x : R) :
    RamifiedWittVector.frobenius p k₀ O π R (RamifiedWittVector.teichmuller p k₀ O π R x) =
      RamifiedWittVector.teichmuller p k₀ O π R (x ^ Fintype.card k₀) := by
  show RamifiedWittVector.frobenius p k₀ O π R
      (algebraMap _ _ ((1 : O) ⊗ₜ[WittVector p k₀] WittVector.teichmuller p x)) =
    algebraMap _ _ ((1 : O) ⊗ₜ[WittVector p k₀] WittVector.teichmuller p (x ^ Fintype.card k₀))
  rw [ramifiedFrobenius_algebraMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  congr 2
  exact WittVector.map_teichmuller p _ x

/-- `φ` fixes `π` (it is `O_E`-linear). -/
theorem ramifiedFrobenius_pi :
    RamifiedWittVector.frobenius p k₀ O π R
        (algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (π ⊗ₜ 1)) =
      algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (π ⊗ₜ 1) := by
  rw [ramifiedFrobenius_algebraMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- At `φ(x)`, `|[a]| ≤ |[b]|` iff `|[a^q]| ≤ |[b^q]|` at `x`. -/
theorem yOverE_frobenius_teichmuller_vle_iff (x : YOverE p k₀ O π R ϖ) (a b : R) :
    (YOverE.frobenius p k₀ O π R ϖ x).1.vle (RamifiedWittVector.teichmuller p k₀ O π R a)
        (RamifiedWittVector.teichmuller p k₀ O π R b) ↔
      x.1.vle (RamifiedWittVector.teichmuller p k₀ O π R (a ^ Fintype.card k₀))
        (RamifiedWittVector.teichmuller p k₀ O π R (b ^ Fintype.card k₀)) := by
  show x.1.vle (RamifiedWittVector.frobenius p k₀ O π R _)
    (RamifiedWittVector.frobenius p k₀ O π R _) ↔ _
  rw [ramifiedFrobenius_teichmuller, ramifiedFrobenius_teichmuller]

/-- `φ` preserves `|π|`: `|π(φ x)| = |π(x)|` (`φ` lies over `Spa E`). Catches `φ⁻¹` in place of `φ`:
`|[ϖ]|` is compared with `|π|` after `[ϖ] ↦ [ϖ^q]`, not after `[ϖ] ↦ [ϖ^{1/q}]`. -/
theorem yOverE_frobenius_vle_pi_iff (x : YOverE p k₀ O π R ϖ) (a : RamifiedWittVector p k₀ O π R) :
    (YOverE.frobenius p k₀ O π R ϖ x).1.vle a
        (algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (π ⊗ₜ 1)) ↔
      x.1.vle (RamifiedWittVector.frobenius p k₀ O π R a)
        (algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (π ⊗ₜ 1)) := by
  show x.1.vle _ (RamifiedWittVector.frobenius p k₀ O π R _) ↔ _
  rw [ramifiedFrobenius_pi]
  exact Iff.rfl

/-- The clause on the Frobenius can be stated for general `E`; at the degenerate parameter `ϖ = 0`
(`Y_S` empty) it holds. -/
theorem isFreeTotallyDiscontinuous_yOverE_frobenius_zero :
    (YOverE.frobenius p k₀ O π R (0 : R)).IsFreeTotallyDiscontinuous := fun y =>
  (isEmpty_yOverE_zero p k₀ O π R).elim y

/-- `φ` is `O_E`-linear: it fixes the image of `a ⊗ 1` for every `a` in `O_E`. -/
theorem ramifiedFrobenius_tmul_one (a : O) :
    RamifiedWittVector.frobenius p k₀ O π R
        (algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (a ⊗ₜ 1)) =
      algebraMap (O ⊗[WittVector p k₀] WittVector p R) _ (a ⊗ₜ 1) := by
  rw [ramifiedFrobenius_algebraMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- `φ⁻¹([x^q]) = [x]`: the inverse of `φ` extracts `q`-th roots of Teichmüller elements. -/
theorem ramifiedFrobenius_symm_teichmuller (x : R) :
    (RamifiedWittVector.frobenius p k₀ O π R).symm
        (RamifiedWittVector.teichmuller p k₀ O π R (x ^ Fintype.card k₀)) =
      RamifiedWittVector.teichmuller p k₀ O π R x :=
  (RingEquiv.symm_apply_eq _).2 (ramifiedFrobenius_teichmuller p k₀ O π R x).symm

/-- `φ` is computed modulo `π^n` from a representative modulo `π^n`: if `y ≡ s` modulo `π^n` with
`s` in `O ⊗_{W(k₀)} W(R)`, then `φ(y) ≡ (1 ⊗ W(x ↦ x^q))(s)` modulo `π^n`. -/
theorem evalₐ_ramifiedFrobenius (n : ℕ) (y : RamifiedWittVector p k₀ O π R)
    (s : O ⊗[WittVector p k₀] WittVector p R)
    (h : AdicCompletion.evalₐ (Ideal.span {π ⊗ₜ[WittVector p k₀] (1 : WittVector p R)}) n y =
      Ideal.Quotient.mk _ s) :
    AdicCompletion.evalₐ (Ideal.span {π ⊗ₜ[WittVector p k₀] (1 : WittVector p R)}) n
        (RamifiedWittVector.frobenius p k₀ O π R y) =
      Ideal.Quotient.mk _ (Algebra.TensorProduct.map (AlgHom.id (WittVector p k₀) O)
        (WittVector.frobeniusAlgHom p (k₀ := k₀) (R := R)) s) := by
  simp only [RamifiedWittVector.frobenius, RingEquiv.ofRingHom_apply]
  erw [AdicCompletion.evalₐ_liftRingHom]
  rw [RingHom.comp_apply]
  erw [h]
  rfl

end Frobenius

/-! ### The unramified case

`E` unramified over `ℚ_p` with residue field `k₀`: `O_E = W(k₀)` with uniformizer `p`, and `R` a
perfect `k₀`-algebra. Then `W_{O_E}(R) = W(R)`. -/

section Unramified

variable [Fintype k₀] [CharP k₀ p] [CharP R p] [PerfectRing R p]

/-- For `O_E = W(k₀)` and `π = p`, the Frobenius `φ` reduces modulo `p` to `x ↦ x^q` on `R`. -/
theorem reduction_ramifiedFrobenius
    (y : RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R) :
    RamifiedWittVector.reduction p k₀ R
        (RamifiedWittVector.frobenius p k₀ (WittVector p k₀) (p : WittVector p k₀) R y) =
      RamifiedWittVector.reduction p k₀ R y ^ Fintype.card k₀ := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RamifiedWittVector.unramifiedIdeal p k₀ R) 1 y)
  rw [RamifiedWittVector.reduction_eq_of_evalₐ p k₀ R hs.symm,
    RamifiedWittVector.reduction_eq_of_evalₐ p k₀ R
      (evalₐ_ramifiedFrobenius p k₀ (WittVector p k₀) (p : WittVector p k₀) R 1 y s hs.symm),
    RamifiedWittVector.unramifiedLid_map_frobeniusAlgHom, WittVector.coeff_frobeniusAlgHom]

/-- For `O_E = W(k₀)` and `π = p`, under `W_{O_E}(R) ≃ W(R)` the Frobenius `φ` is
`W(x ↦ x^q)`. -/
theorem unramifiedEquiv_ramifiedFrobenius
    (y : RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R) :
    RamifiedWittVector.unramifiedEquiv p k₀ R
        (RamifiedWittVector.frobenius p k₀ (WittVector p k₀) (p : WittVector p k₀) R y) =
      WittVector.frobeniusAlgHom p (k₀ := k₀) (R := R)
        (RamifiedWittVector.unramifiedEquiv p k₀ R y) := by
  obtain ⟨s, rfl⟩ := RamifiedWittVector.exists_algebraMap_eq p k₀ R y
  rw [ramifiedFrobenius_algebraMap, RamifiedWittVector.unramifiedEquiv_algebraMap,
    RamifiedWittVector.unramifiedEquiv_algebraMap,
    RamifiedWittVector.unramifiedLid_map_frobeniusAlgHom]

/-- For `O_E = W(k₀)` and `π = p`, under `W_{O_E}(R) ≃ W(R)` the Frobenius `φ` raises every Witt
coefficient to the power `q`. -/
theorem coeff_unramifiedEquiv_ramifiedFrobenius
    (y : RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) R) (n : ℕ) :
    (RamifiedWittVector.unramifiedEquiv p k₀ R
        (RamifiedWittVector.frobenius p k₀ (WittVector p k₀) (p : WittVector p k₀) R y)).coeff n =
      (RamifiedWittVector.unramifiedEquiv p k₀ R y).coeff n ^ Fintype.card k₀ := by
  rw [unramifiedEquiv_ramifiedFrobenius, WittVector.coeff_frobeniusAlgHom]

end Unramified

section ResidueField

variable [Fintype k₀] [CharP k₀ p]

/-- For `O_E = W(k₀)`, `π = p` and `R = k₀`, the Frobenius `φ` of `W_{O_E}(k₀)` is the identity:
`x^q = x` on `k₀`. -/
theorem ramifiedFrobenius_residueField
    (y : RamifiedWittVector p k₀ (WittVector p k₀) (p : WittVector p k₀) k₀) :
    RamifiedWittVector.frobenius p k₀ (WittVector p k₀) (p : WittVector p k₀) k₀ y = y := by
  refine (RamifiedWittVector.unramifiedEquiv p k₀ k₀).injective (WittVector.ext fun n => ?_)
  rw [coeff_unramifiedEquiv_ramifiedFrobenius, FiniteField.pow_card]

end ResidueField

section Qp

variable [CharP R p] [Algebra (ZMod p) R] [PerfectRing R p]

/-- For `E = ℚ_p` (`O_E = W(𝔽_p) = ℤ_p`, `π = p`), under `W_{O_E}(R) ≃ W(R)` the Frobenius `φ`
is the Frobenius of the Witt vectors of `R`. -/
theorem unramifiedEquiv_ramifiedFrobenius_zmod
    (y : RamifiedWittVector p (ZMod p) (WittVector p (ZMod p)) (p : WittVector p (ZMod p)) R) :
    RamifiedWittVector.unramifiedEquiv p (ZMod p) R
        (RamifiedWittVector.frobenius p (ZMod p) (WittVector p (ZMod p))
          (p : WittVector p (ZMod p)) R y) =
      WittVector.frobenius (RamifiedWittVector.unramifiedEquiv p (ZMod p) R y) := by
  ext n
  rw [coeff_unramifiedEquiv_ramifiedFrobenius, WittVector.coeff_frobenius_charP, ZMod.card]

end Qp

section FieldOfFourElements

/-- The field of four elements has an element that squaring does not fix. -/
theorem exists_sq_ne_galoisField : ∃ x : GaloisField 2 2, x ^ 2 ≠ x := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  by_contra h
  push Not at h
  have hc : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 two_ne_zero
  have hle : Fintype.card (GaloisField 2 2) ≤ 2 :=
    calc Fintype.card (GaloisField 2 2) = (Finset.univ : Finset (GaloisField 2 2)).card := rfl
      _ ≤ ({0, 1} : Finset (GaloisField 2 2)).card := Finset.card_le_card fun x _ => by
          have hx : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, h x, sub_self]
          rcases mul_eq_zero.1 hx with h0 | h1
          · simp [h0]
          · simp [sub_eq_zero.1 h1]
      _ ≤ 2 := Finset.card_le_two
  rw [Nat.card_eq_fintype_card] at hc
  omega

/-- For `E = ℚ_2` and `R = 𝔽_4`, the Frobenius `φ` of `W_{ℤ_2}(𝔽_4)` is not the identity. -/
theorem exists_ramifiedFrobenius_ne_galoisField :
    ∃ y : RamifiedWittVector 2 (ZMod 2) (WittVector 2 (ZMod 2))
        ((2 : ℕ) : WittVector 2 (ZMod 2)) (GaloisField 2 2),
      RamifiedWittVector.frobenius 2 (ZMod 2) (WittVector 2 (ZMod 2))
        ((2 : ℕ) : WittVector 2 (ZMod 2)) (GaloisField 2 2) y ≠ y := by
  obtain ⟨x, hx⟩ := exists_sq_ne_galoisField
  refine ⟨RamifiedWittVector.teichmuller 2 (ZMod 2) (WittVector 2 (ZMod 2)) _ (GaloisField 2 2) x,
    fun h => hx ?_⟩
  rw [ramifiedFrobenius_teichmuller, ZMod.card] at h
  exact RamifiedWittVector.teichmuller_injective 2 (ZMod 2) (GaloisField 2 2) h

/-- For `E = ℚ_2` and `R = 𝔽_4`, the square of the Frobenius `φ` of `W_{ℤ_2}(𝔽_4)` fixes the
Teichmüller elements: `x^4 = x` on `𝔽_4`. -/
theorem ramifiedFrobenius_ramifiedFrobenius_teichmuller_galoisField (x : GaloisField 2 2) :
    RamifiedWittVector.frobenius 2 (ZMod 2) (WittVector 2 (ZMod 2))
        ((2 : ℕ) : WittVector 2 (ZMod 2)) (GaloisField 2 2)
        (RamifiedWittVector.frobenius 2 (ZMod 2) (WittVector 2 (ZMod 2))
          ((2 : ℕ) : WittVector 2 (ZMod 2)) (GaloisField 2 2)
          (RamifiedWittVector.teichmuller 2 (ZMod 2) (WittVector 2 (ZMod 2)) _
            (GaloisField 2 2) x)) =
      RamifiedWittVector.teichmuller 2 (ZMod 2) (WittVector 2 (ZMod 2)) _ (GaloisField 2 2) x := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  rw [ramifiedFrobenius_teichmuller, ramifiedFrobenius_teichmuller, ZMod.card, ← pow_mul]
  congr 1
  have hc : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 two_ne_zero
  have hx := FiniteField.pow_card x
  rw [← Nat.card_eq_fintype_card, hc] at hx
  exact hx

/-- For `O_E = W(𝔽_4)`, `π = 2` and `R = 𝔽_4` (`q = 4`, `p = 2`), the Frobenius `φ` is not the
lift of `x ↦ x^p`: some `φ([x])` is not `[x^2]`. -/
theorem exists_ramifiedFrobenius_teichmuller_ne_sq_galoisField [Fintype (GaloisField 2 2)] :
    ∃ x : GaloisField 2 2,
      RamifiedWittVector.frobenius 2 (GaloisField 2 2) (WittVector 2 (GaloisField 2 2))
          ((2 : ℕ) : WittVector 2 (GaloisField 2 2)) (GaloisField 2 2)
          (RamifiedWittVector.teichmuller 2 (GaloisField 2 2) (WittVector 2 (GaloisField 2 2)) _
            (GaloisField 2 2) x) ≠
        RamifiedWittVector.teichmuller 2 (GaloisField 2 2) (WittVector 2 (GaloisField 2 2)) _
          (GaloisField 2 2) (x ^ 2) := by
  obtain ⟨x, hx⟩ := exists_sq_ne_galoisField
  refine ⟨x, fun h => hx ?_⟩
  rw [ramifiedFrobenius_residueField] at h
  exact (RamifiedWittVector.teichmuller_injective 2 (GaloisField 2 2) (GaloisField 2 2) h).symm

end FieldOfFourElements

end Ramified

section QpPoint

attribute [local instance] WittVector.algebraOfAlgebra

variable (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring)]
  [IsAdicComplete (Ideal.span {(p : (NormedField.valuation (K := C)).valuationSubring)})
    (NormedField.valuation (K := C)).valuationSubring]

/-- `PreTilt O_C p` is an `𝔽_p`-algebra (it has characteristic `p`). -/
noncomputable abbrev preTiltZModAlgebra :
    Algebra (ZMod p) (PreTilt (NormedField.valuation (K := C)).valuationSubring p) :=
  ZMod.algebra _ p

attribute [local instance] preTiltZModAlgebra

/-- The maps `Â → S/Jⁿ` induced by `θ : A → S` with `θ(Iⁿ) ⊆ Jⁿ` are compatible. -/
theorem quotientMap_evalₐ_compat {A S : Type*} [CommRing A] [CommRing S] (I : Ideal A)
    (J : Ideal S) (θ : A →+* S) (h : ∀ n, I ^ n ≤ (J ^ n).comap θ) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp
        ((Ideal.quotientMap (J ^ n) θ (h n)).comp (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (J ^ m) θ (h m)).comp (AdicCompletion.evalₐ I m).toRingHom :=
  RingHom.ext fun x => by
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I _ x
    have h' := AdicCompletion.Ideal.mk_eq_mk I hmn s
    rw [Ideal.Quotient.eq] at h'
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    change Ideal.Quotient.factor _ _ = _
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact h m h'

/-- The extension `Â → S` of `θ : A → S` with `θ(Iⁿ) ⊆ Jⁿ` to the `I`-adic completion, `S` being
`J`-adically complete. -/
noncomputable def adicCompletionLift {A S : Type*} [CommRing A] [CommRing S] (I : Ideal A)
    (J : Ideal S) [IsAdicComplete J S] (θ : A →+* S) (h : ∀ n, I ^ n ≤ (J ^ n).comap θ) :
    AdicCompletion I A →+* S :=
  IsAdicComplete.liftRingHom J
    (fun n => (Ideal.quotientMap (J ^ n) θ (h n)).comp (AdicCompletion.evalₐ I n).toRingHom)
    (quotientMap_evalₐ_compat I J θ h)

/-- `adicCompletionLift` extends `θ`. -/
theorem adicCompletionLift_algebraMap {A S : Type*} [CommRing A] [CommRing S] (I : Ideal A)
    (J : Ideal S) [IsAdicComplete J S] (θ : A →+* S) (h : ∀ n, I ^ n ≤ (J ^ n).comap θ) (a : A) :
    adicCompletionLift I J θ h (algebraMap A _ a) = θ a := by
  rw [IsHausdorff.eq_iff_smodEq (I := J)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  refine (IsAdicComplete.mk_liftRingHom J _ (quotientMap_evalₐ_compat I J θ h) n _).trans ?_
  simp [AdicCompletion.algebraMap_apply]

/-- Fontaine's `θ` on `W_{O_E}(O_C♭)` for `E = ℚ_p` (`O_E = W(𝔽_p)`, `π = p`): `θ ∘ lid`
extended to the `p`-adic completion (`O_C` is `p`-adically complete). -/
noncomputable def completedTheta :
    RamifiedWittVector p (ZMod p) (WittVector p (ZMod p)) (p : WittVector p (ZMod p))
        (PreTilt (NormedField.valuation (K := C)).valuationSubring p) →+*
      (NormedField.valuation (K := C)).valuationSubring :=
  adicCompletionLift _ (Ideal.span {(p : (NormedField.valuation (K := C)).valuationSubring)})
    ((WittVector.fontaineTheta (NormedField.valuation (K := C)).valuationSubring p).comp
      (Algebra.TensorProduct.lid (WittVector p (ZMod p))
        (WittVector p (PreTilt (NormedField.valuation (K := C)).valuationSubring p))).toRingHom)
    fun n => by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
      refine le_of_eq (congrArg (· ^ n) (congrArg (fun y => Ideal.span {y}) ?_))
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.lid_tmul,
        Algebra.smul_def, mul_one, map_natCast]

/-- The completed `θ` sends `π = p` to `p`. -/
theorem completedTheta_pi :
    completedTheta p C (algebraMap _ _ ((p : WittVector p (ZMod p)) ⊗ₜ[WittVector p (ZMod p)]
      (1 : WittVector p (PreTilt (NormedField.valuation (K := C)).valuationSubring p)))) = p := by
  rw [completedTheta, adicCompletionLift_algebraMap]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one, map_natCast]

/-- The completed `θ` sends `[x]` to `x♯`. -/
theorem completedTheta_teichmuller
    (x : PreTilt (NormedField.valuation (K := C)).valuationSubring p) :
    completedTheta p C (RamifiedWittVector.teichmuller _ _ _ _ _ x) = PreTilt.untilt x := by
  show completedTheta p C (algebraMap _ _ ((1 : WittVector p (ZMod p)) ⊗ₜ[WittVector p (ZMod p)]
    WittVector.teichmuller p x)) = _
  rw [completedTheta, adicCompletionLift_algebraMap]
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.lid_tmul, one_smul,
    WittVector.fontaineTheta_teichmuller]

variable [CharZero C]

/-- The point `∞` of `Y_{C♭}` over `E = ℚ_p` (`k₀ = 𝔽_p`, `O_E = W(𝔽_p)`, `π = p`,
`R = O_{C♭} = PreTilt O_C p`): `a ↦ |θ̂(a)|_C` for the completed `θ`, when `0 < |ϖ♯| < 1`. -/
noncomputable def yOverEInfinity (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1) :
    YOverE p (ZMod p) (WittVector p (ZMod p)) (p : WittVector p (ZMod p))
      (PreTilt (NormedField.valuation (K := C)).valuationSubring p) ϖ :=
  let G := (NormedField.valuation (K := C)).valuationSubring.subtype.comp (completedTheta p C)
  have hG : ∀ a, ‖G a‖ ≤ 1 := fun a => norm_coe_le_one _
  have hπ : G (algebraMap (WittVector p (ZMod p) ⊗[WittVector p (ZMod p)]
      WittVector p (PreTilt (NormedField.valuation (K := C)).valuationSubring p)) _
        ((p : WittVector p (ZMod p)) ⊗ₜ 1)) = p := by
    simp [G, completedTheta_pi]
  have ht : G (RamifiedWittVector.teichmuller _ _ _ _ _ ϖ) = PreTilt.untilt ϖ := by
    simp [G, completedTheta_teichmuller]
  have hp : ‖(p : C)‖ < 1 := by
    have := (Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one.not.1
      (Fact.out : ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring))
    have := lt_of_le_of_ne ((Valuation.valuationSubring.integers _).map_le_one _) this
    simpa only [map_natCast, NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm,
      NNReal.coe_one] using this
  ⟨(ValuativeRel.ofValuation (NormedField.valuation (K := C))).comap G,
    isContinuous_comap_of_le G hG _ _ (max_lt hp h1) fun y hy => by
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hy
      rw [map_add, map_mul, map_mul, hπ, ht]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hG a)).trans (le_max_left _ _)
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hG b)).trans (le_max_right _ _),
    fun a => by
      change ‖G a‖₊ ≤ ‖G 1‖₊
      rw [map_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact hG a,
    by
      change ¬ (‖G _‖₊ ≤ ‖G 0‖₊)
      rw [map_zero, nnnorm_zero, nonpos_iff_eq_zero, nnnorm_eq_zero, map_mul, hπ, ht]
      exact mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        (norm_pos_iff.1 h0)⟩

/-- At `∞`, `|[a]| ≤ |[b]|` iff `|a♯|_C ≤ |b♯|_C` (the tilt's absolute value). -/
theorem yOverEInfinity_teichmuller_vle_iff
    (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1)
    (a b : PreTilt (NormedField.valuation (K := C)).valuationSubring p) :
    (yOverEInfinity p C ϖ h0 h1).1.vle (RamifiedWittVector.teichmuller _ _ _ _ _ a)
        (RamifiedWittVector.teichmuller _ _ _ _ _ b) ↔
      ‖((PreTilt.untilt a : (NormedField.valuation (K := C)).valuationSubring) : C)‖ ≤
        ‖((PreTilt.untilt b : (NormedField.valuation (K := C)).valuationSubring) : C)‖ := by
  change ‖((completedTheta p C _ : _) : C)‖₊ ≤ ‖((completedTheta p C _ : _) : C)‖₊ ↔ _
  rw [completedTheta_teichmuller, completedTheta_teichmuller, ← NNReal.coe_le_coe, coe_nnnorm,
    coe_nnnorm]

/-- `Y_S` over `E = ℚ_p` is nonempty at `R = O_{C♭}` (`0 < |ϖ♯| < 1`). -/
theorem nonempty_yOverE_Qp
    (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1) :
    Nonempty (YOverE p (ZMod p) (WittVector p (ZMod p)) (p : WittVector p (ZMod p))
      (PreTilt (NormedField.valuation (K := C)).valuationSubring p) ϖ) :=
  ⟨yOverEInfinity p C ϖ h0 h1⟩

end QpPoint

/-- The point `∞` of `Y_{C♭}` given by `θ : W(O_{C♭}) ↠ O_C` (the untilt `C` itself) is
classical, for `C` complete with Frobenius surjective on `O_C/p`. -/
theorem isClassical_infinity (p : ℕ) [Fact p.Prime] (C : Type u) [NormedField C]
    [IsUltrametricDist C] [CompleteSpace C] [CharZero C]
    [Fact ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring)]
    [IsAdicComplete (Ideal.span {(p : (NormedField.valuation (K := C)).valuationSubring)})
      (NormedField.valuation (K := C)).valuationSubring]
    (hF : Function.Surjective
      (frobenius (ModP (NormedField.valuation (K := C)).valuationSubring p) p))
    (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1) :
    (Y.infinity p C ϖ h0 h1).1.IsClassical := by
  refine ⟨C, inferInstance, inferInstance, inferInstance,
    (NormedField.valuation (K := C)).valuationSubring.subtype.comp (fontaineTheta _ p), ?_, rfl⟩
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    have := NNReal.coe_le_coe.2 (fontaineTheta _ p a).2
    simpa only [NormedField.valuation_apply, coe_nnnorm, NNReal.coe_one, RingHom.coe_comp,
      ValuationSubring.coe_subtype, Function.comp_apply, Set.mem_ofPred_eq] using this
  · intro hc
    have hmem : c ∈ (NormedField.valuation (K := C)).valuationSubring :=
      NNReal.coe_le_coe.1 (by
        rw [NormedField.valuation_apply, coe_nnnorm, NNReal.coe_one]; exact hc)
    obtain ⟨a, ha⟩ := surjective_fontaineTheta hF ⟨c, hmem⟩
    exact ⟨a, by rw [RingHom.comp_apply, ha]; rfl⟩

/-- At a classical point `x` the residue ring `A / supp(x)` is a valuation ring: for all `a, b`
one of them divides the other modulo the support `{|·(x)| = 0}`. -/
theorem SpaLocus.IsClassical.exists_dvd {A : Type u} [CommRing A] {I : Ideal A} {f : A}
    {x : SpaLocus I f} (hx : x.IsClassical) (a b : A) :
    ∃ c : A, x.1.vle (a - c * b) 0 ∨ x.1.vle (b - c * a) 0 := by
  obtain ⟨K, _, _, _, g, hg, hx⟩ := hx
  rw [hx]
  have key : ∀ u v : A, g v ≠ 0 → ‖g u‖ ≤ ‖g v‖ → ∃ c, g (u - c * v) = 0 := by
    intro u v hv huv
    have : g u / g v ∈ Set.range g := by
      rw [hg]
      show ‖g u / g v‖ ≤ 1
      rw [norm_div]
      exact div_le_one_of_le₀ huv (norm_nonneg _)
    obtain ⟨c, hc⟩ := this
    exact ⟨c, by rw [map_sub, map_mul, hc, div_mul_cancel₀ _ hv, sub_self]⟩
  have hz : ∀ u : A, g u = 0 →
      ((ValuativeRel.ofValuation (NormedField.valuation (K := K))).comap g).vle u 0 := by
    intro u hu
    show NormedField.valuation (g u) ≤ NormedField.valuation (g 0)
    simp [hu]
  rcases le_total ‖g a‖ ‖g b‖ with hab | hba
  · by_cases hb : g b = 0
    · exact ⟨0, Or.inr (hz _ (by rw [zero_mul, sub_zero, hb]))⟩
    · obtain ⟨c, hc⟩ := key a b hb hab
      exact ⟨c, Or.inl (hz _ hc)⟩
  · by_cases ha : g a = 0
    · exact ⟨0, Or.inl (hz _ (by rw [zero_mul, sub_zero, ha]))⟩
    · obtain ⟨c, hc⟩ := key b a ha hba
      exact ⟨c, Or.inr (hz _ hc)⟩

/-- Classical valuative relations are stable under ring automorphisms: if `v` is classical, so
is `|F(·)|_v` for a ring automorphism `F`. -/
theorem ValuativeRel.IsClassical.comap_ringEquiv {A : Type u} [CommRing A] {v : ValuativeRel A}
    (F : A ≃+* A) (hv : v.IsClassical) : (v.comap (F : A →+* A)).IsClassical := by
  obtain ⟨K, _, _, _, g, hg, hv⟩ := hv
  refine ⟨K, inferInstance, inferInstance, inferInstance, g.comp F, ?_, ?_⟩
  · rw [RingHom.coe_comp, Function.Surjective.range_comp (f := (F : A →+* A)) F.surjective]
    exact hg
  · rw [hv]
    rfl

/-- Classical points are stable under ring automorphisms: if `|·(y)| = |F(·)(x)|` for a ring
automorphism `F` and `x` is classical, so is `y`. -/
theorem SpaLocus.IsClassical.of_comap {A : Type u} [CommRing A] {I I' : Ideal A} {f f' : A}
    {x : SpaLocus I f} {y : SpaLocus I' f'} (F : A ≃+* A) (hy : y.1 = x.1.comap (F : A →+* A))
    (hx : x.IsClassical) : y.IsClassical := by
  change y.1.IsClassical
  rw [hy]
  exact ValuativeRel.IsClassical.comap_ringEquiv F hx

/-- The point `t ↦ c` of `D*_C ⊆ Spa O_C⟦t⟧` (`0 < ‖c‖ < 1`, `ϖ` a pseudouniformizer of a
complete nonarchimedean `C`): the pullback `f ↦ ‖f(c)‖` of the norm along evaluation at `c`. -/
noncomputable def puncturedDiscEvalPoint {C : Type u} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (c : C) (h0 : 0 < ‖c‖) (hc : ‖c‖ < 1)
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (hϖ0 : 0 < ‖(ϖ : C)‖)
    (hϖ : ‖(ϖ : C)‖ < 1) : SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C ϖ}) (PowerSeries.X * PowerSeries.C ϖ) :=
  ⟨(ValuativeRel.ofValuation (NormedField.valuation (K := C))).comap (evalAt c hc),
    isContinuous_comap_of_le _ (norm_evalAt_le_one c hc) _ _ (max_lt hc hϖ)
      (norm_evalAt_of_mem_span c hc ϖ hϖ),
    fun a => by
      change ‖evalAt c hc a‖₊ ≤ ‖evalAt c hc 1‖₊
      rw [map_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact norm_evalAt_le_one c hc a,
    by
      change ¬ (‖evalAt c hc _‖₊ ≤ ‖evalAt c hc 0‖₊)
      rw [map_zero, nnnorm_zero, nonpos_iff_eq_zero, nnnorm_eq_zero, map_mul, evalAt_X, evalAt_C]
      exact mul_ne_zero (norm_pos_iff.1 h0) (norm_pos_iff.1 hϖ0)⟩

/-- Equal-characteristic example (Example II.1.6, the `⊇` half of `|Y_C|^cl = {0 < |x| < 1}`):
the point `t ↦ c` of `D*_C` is classical (`O_C⟦t⟧ ↠ O_C`, `f ↦ f(c)`). It is a point of `D*_C`, so
the punctured disc is nonempty. -/
theorem puncturedDiscEvalPoint_isClassical {C : Type u} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (c : C) (h0 : 0 < ‖c‖) (hc : ‖c‖ < 1)
    (ϖ : (NormedField.valuation (K := C)).valuationSubring) (hϖ0 : 0 < ‖(ϖ : C)‖)
    (hϖ : ‖(ϖ : C)‖ < 1) : (puncturedDiscEvalPoint c h0 hc ϖ hϖ0 hϖ).IsClassical := by
  refine ⟨C, inferInstance, inferInstance, inferInstance, evalAt c hc, ?_, rfl⟩
  ext z
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨f, rfl⟩
    exact norm_evalAt_le_one c hc f
  · have hmem : z ∈ (NormedField.valuation (K := C)).valuationSubring :=
      NNReal.coe_le_coe.1 (by
        rw [NormedField.valuation_apply, coe_nnnorm, NNReal.coe_one]; exact hz)
    exact ⟨PowerSeries.C ⟨z, hmem⟩, evalAt_C c hc _⟩

/-- The agreement `puncturedDiscHomeomorphSpa` is not vacuous: for `C` complete nonarchimedean and
`0 < ‖ϖ‖ < 1`, the locus `{|tϖ| ≠ 0}` of the library's `Spa(O_C⟦t⟧, O_C⟦t⟧)` (Huber pair
`puncturedDiscHuberPair`) has a point, the image of `t ↦ ϖ`. -/
theorem nonempty_spa_puncturedDisc {C : Type u} [NormedField C] [IsUltrametricDist C]
    [CompleteSpace C] (ϖ : (NormedField.valuation (K := C)).valuationSubring)
    (hϖ0 : 0 < ‖(ϖ : C)‖) (hϖ : ‖(ϖ : C)‖ < 1) :
    Nonempty {x : @Spa _ _
      (Ideal.span {PowerSeries.X, PowerSeries.C ϖ} : Ideal (PowerSeries _)).adicTopology
      (puncturedDiscHuberPair _ ϖ) // ¬ x.1.vle (PowerSeries.X * PowerSeries.C ϖ) 0} :=
  ⟨puncturedDiscHomeomorphSpa _ ϖ (puncturedDiscEvalPoint (ϖ : C) hϖ0 hϖ ϖ hϖ0 hϖ)⟩

/-- The `2`-adic valuation on `ℤ` (with the `2`-adic topology), a point of
`Spa ℤ = Spa ℤ ∖ V(1)`. -/
noncomputable def zTwoAdicPoint : SpaLocus (Ideal.span {(2 : ℤ)}) 1 :=
  ⟨(ValuativeRel.ofValuation (NormedField.valuation (K := ℚ_[2]))).comap (Int.castRingHom ℚ_[2]),
    isContinuous_comap_of_le _ (fun a => Padic.norm_int_le_one a) _ ‖((2 : ℤ) : ℚ_[2])‖
      (Padic.norm_intCast_lt_one_iff.2 (by norm_num)) fun y hy => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
        rw [map_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one c),
    fun a => by
      change ‖(a : ℚ_[2])‖₊ ≤ ‖((1 : ℤ) : ℚ_[2])‖₊
      rw [Int.cast_one, nnnorm_one, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact Padic.norm_int_le_one a,
    by
      change ¬ (‖((1 : ℤ) : ℚ_[2])‖₊ ≤ ‖((0 : ℤ) : ℚ_[2])‖₊)
      simp⟩

/-- Non-instance: the `2`-adic valuation on the (non-complete) ring `ℤ` is not classical: no
complete `K` with `ℤ ↠ O_K` induces it (`2/3 ∈ O_K` would be the image of an integer `m` with
`2 - 3m` of valuation `0`, i.e. `2 = 3m`). -/
theorem zTwoAdicPoint_not_isClassical : ¬ zTwoAdicPoint.IsClassical := by
  rintro ⟨K, _, _, _, g, hrange, heq⟩
  have hN : ∀ a b : ℤ, ‖(a : ℚ_[2])‖₊ ≤ ‖(b : ℚ_[2])‖₊ ↔ ‖g a‖₊ ≤ ‖g b‖₊ := by
    intro a b
    exact Iff.of_eq (congrArg (fun w : ValuativeRel ℤ => w.vle a b) heq)
  have n1 : ‖((1 : ℤ) : ℚ_[2])‖₊ = 1 := by simp
  have n3 : ‖((3 : ℤ) : ℚ_[2])‖₊ = 1 := by
    have h1 := Padic.norm_int_le_one (p := 2) 3
    have h2 : ¬ ‖((3 : ℤ) : ℚ_[2])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; norm_num
    ext
    rw [coe_nnnorm, NNReal.coe_one]
    linarith [not_lt.1 h2]
  have n2 : ‖((2 : ℤ) : ℚ_[2])‖₊ < 1 := by
    have := (Padic.norm_intCast_lt_one_iff (p := 2) (k := 2)).2 (by norm_num)
    rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact this
  have g1 : ‖g 1‖₊ = 1 := by rw [map_one, nnnorm_one]
  have g3 : ‖g 3‖₊ = 1 := by
    have a := (hN 3 1).1 (by rw [n3, n1])
    have b := (hN 1 3).1 (by rw [n3, n1])
    rw [g1] at a b
    exact le_antisymm a b
  have g2 : ‖g 2‖₊ < 1 := by
    have a : ¬ ‖g 1‖₊ ≤ ‖g 2‖₊ := fun h => (not_le.2 (n1 ▸ n2)) ((hN 1 2).2 h)
    rw [g1] at a
    exact not_le.1 a
  have g3ne : g 3 ≠ 0 := by
    intro h
    rw [h, nnnorm_zero] at g3
    exact zero_ne_one g3
  have r3 : ‖g 3‖ = 1 := by rw [← coe_nnnorm, g3, NNReal.coe_one]
  have r2 : ‖g 2‖ < 1 := by rw [← coe_nnnorm]; exact_mod_cast g2
  obtain ⟨m, hm⟩ : g 2 / g 3 ∈ Set.range g := by
    rw [hrange]
    change ‖g 2 / g 3‖ ≤ 1
    rw [norm_div, r3, div_one]
    exact r2.le
  have hz : g (2 - 3 * m) = 0 := by
    rw [map_sub, map_mul, hm, mul_div_cancel₀ _ g3ne, sub_self]
  have h0 := (hN (2 - 3 * m) 0).2 (by rw [hz, map_zero])
  rw [Int.cast_zero, nnnorm_zero, nonpos_iff_eq_zero, nnnorm_eq_zero, Int.cast_eq_zero] at h0
  omega

section Curve

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {ϖ : O}

local notation "φY" =>
  (Homeomorph.toEquiv (Y.frobeniusHomeomorph : Y p ϖ ≃ₜ Y p ϖ) : Equiv.Perm (Y p ϖ))

/-- Classical points of `Y_C` are stable under every power `φⁿ`, `n ∈ ℤ`, of Frobenius. -/
theorem isClassical_frobenius_zpow (n : ℤ) (z : Y p ϖ) (hz : z.1.IsClassical) :
    ((φY ^ n) z).1.IsClassical := by
  revert z
  refine Int.induction_on n (fun z hz => by simpa using hz) (fun k ih z hz => ?_)
    (fun k ih z hz => ?_)
  · rw [zpow_add_one, Equiv.Perm.mul_apply]
    exact ih _ (ValuativeRel.IsClassical.comap_ringEquiv (WittVector.frobeniusEquiv p O) hz)
  · rw [zpow_sub_one, Equiv.Perm.mul_apply]
    exact ih _ (ValuativeRel.IsClassical.comap_ringEquiv (WittVector.frobeniusEquiv p O).symm hz)

end Curve

open AlgebraicGeometry in
/-- Mathlib's `Proj 𝒜` is glued from the `Spec (A_f)₀`, `f` homogeneous of positive degree: each
`Proj.awayι` is an open immersion onto `D₊(f)`; and `Proj 𝒜 → Spec 𝒜₀` is separated. -/
theorem proj_awayι_basicOpen_isSeparated {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ} (f_deg : f ∈ 𝒜 m)
    (hm : 0 < m) :
    IsOpenImmersion (Proj.awayι 𝒜 f f_deg hm) ∧
      (Proj.awayι 𝒜 f f_deg hm).opensRange = Proj.basicOpen 𝒜 f ∧
        IsSeparated (Proj.toSpecZero 𝒜) :=
  ⟨inferInstance, Proj.opensRange_awayι 𝒜 f f_deg hm, inferInstance⟩

end FarguesFontaine.ConstructionSanity

