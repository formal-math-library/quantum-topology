/-
The space of square-integrable sections of the theta line bundle has infinite dimension.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Square-integrable sections of the theta line bundle

The torus of flat bundles is covered by translates of a fundamental domain, on which every bounded
measurable function gives a section of the theta line bundle.

## Main results

* `ComplementaryLemmas.ChernSimons.thetaMultiplier_add`: the cocycle law of the theta line bundle.
-/

noncomputable section

universe w

open ChernSimons TwistedSkyscraper MeasureTheory Module

namespace ComplementaryLemmas.ChernSimons

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  (τ : Twisting L) {g : ℕ}

/-- The multipliers of the theta line bundle satisfy the cocycle law. -/
theorem thetaMultiplier_add {l l' : Fin g × Fin 2 → V} (hl : ∀ i, l i ∈ L) (hl' : ∀ i, l' i ∈ L)
    (v : Fin g × Fin 2 → V) :
    thetaMultiplier τ (l + l') v = thetaMultiplier τ l' (v + l) * thetaMultiplier τ l v := by
  have hn : ∀ i : Fin g, ∃ n : ℤ, τ.form (l' (i, 1)) (l (i, 0)) = n := fun i =>
    τ.integral _ (hl' _) _ (hl _)
  choose n hn using hn
  have hn' : ∀ i : Fin g, τ.form (l (i, 0)) (l' (i, 1)) = n i := fun i => by
    rw [← hn]
    exact τ.isSymm.eq _ _
  rw [thetaMultiplier, thetaMultiplier, thetaMultiplier, ← Circle.coe_mul, ← Circle.exp_add]
  refine congrArg _ (Circle.exp_eq_exp.2 ⟨∑ i, n i, ?_⟩)
  rw [← mul_add, ← Finset.sum_add_distrib, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, map_add, LinearMap.add_apply, hn, hn']
  ring

section UnitSection

variable {κ : Type*} [Fintype κ] (b : Basis κ ℝ V)

/-- The part in the lattice of a family of periods. -/
def latticePart (v : Fin g × Fin 2 → V) : Fin g × Fin 2 → V :=
  fun i => ZSpan.floor b (v i)

/-- The section of the theta line bundle that is `1` on the fundamental domain of a basis. -/
def unitSection (v : Fin g × Fin 2 → V) : ℂ :=
  thetaMultiplier τ (latticePart b v) (v - latticePart b v)

theorem norm_unitSection (v : Fin g × Fin 2 → V) : ‖unitSection τ b v‖ = 1 :=
  Circle.norm_coe _

theorem measurable_latticePart (i : Fin g × Fin 2) :
    Measurable fun v : Fin g × Fin 2 → V => latticePart b v i := by
  have h : ∀ v : V, (ZSpan.floor b v : V) = ∑ j, (⌊b.repr v j⌋ : ℝ) • b j := fun v => by
    rw [ZSpan.floor, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Basis.restrictScalars_apply, Int.cast_smul_eq_zsmul]
  have h' : Measurable fun v : V => (ZSpan.floor b v : V) := by
    simp only [h]
    refine Finset.measurable_sum _ fun j _ => Measurable.smul_const ?_ _
    exact (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp
      (b.coord j).continuous_of_finiteDimensional.measurable)
  exact h'.comp (measurable_pi_apply i)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem measurable_form {Ω : Type*} [MeasurableSpace Ω] {p q : Ω → V} (hp : Measurable p)
    (hq : Measurable q) : Measurable fun ω => τ.form (p ω) (q ω) :=
  (LinearMap.toContinuousBilinearMap τ.form).continuous₂.measurable.comp (hp.prodMk hq)

theorem measurable_unitSection : Measurable (unitSection (g := g) τ b) := by
  have h := measurable_latticePart (g := g) b
  refine (continuous_subtype_val.comp Circle.exp.continuous).measurable.comp
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_))
  exact ((measurable_form τ (h _) ((measurable_pi_apply _).sub (h _))).sub
    (measurable_form τ (h _) ((measurable_pi_apply _).sub (h _)))).add
      (measurable_form τ (h _) (h _))

variable {b} (hb : Submodule.span ℤ (Set.range b) = L)

include hb

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L]
  [IsZLattice ℝ L] in
theorem latticePart_mem (v : Fin g × Fin 2 → V) (i : Fin g × Fin 2) : latticePart b v i ∈ L :=
  hb ▸ (ZSpan.floor b (v i)).2

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L]
  [IsZLattice ℝ L] in
theorem latticePart_add (v : Fin g × Fin 2 → V) {l : Fin g × Fin 2 → V} (hl : ∀ i, l i ∈ L) :
    latticePart b (v + l) = latticePart b v + l := by
  funext i
  have h := ZSpan.fract_add_ZSpan b (v i) (hb.symm ▸ hl i : l i ∈ _)
  rw [ZSpan.fract_apply, ZSpan.fract_apply, sub_eq_sub_iff_add_eq_add] at h
  have h' : v i + ((ZSpan.floor b (v i) : V) + l i) = v i + ZSpan.floor b (v i + l i) := by
    rw [← h]
    abel
  exact (add_left_cancel h').symm

theorem unitSection_add (v : Fin g × Fin 2 → V) {l : Fin g × Fin 2 → V} (hl : ∀ i, l i ∈ L) :
    unitSection τ b (v + l) = thetaMultiplier τ l v * unitSection τ b v := by
  rw [unitSection, latticePart_add hb v hl, add_sub_add_right_eq_sub,
    thetaMultiplier_add τ (latticePart_mem hb v) hl, sub_add_cancel, unitSection]

end UnitSection

section Strips

variable {κ : Type*} [Fintype κ] (b : Basis κ ℝ V) (i₀ : Fin g × Fin 2) (j₀ : κ)

/-- The number of the strip in which a family of periods lies, counted by the inverse of the
fractional part of one coordinate. -/
def stripIndex (v : Fin g × Fin 2 → V) : ℤ :=
  ⌊(Int.fract (b.repr (v i₀) j₀))⁻¹⌋

omit [Fintype κ] in
theorem measurable_stripIndex : Measurable (stripIndex b i₀ j₀) :=
  Int.measurable_floor.comp (measurable_fract.comp
    ((b.coord j₀).continuous_of_finiteDimensional.measurable.comp (measurable_pi_apply i₀))).inv

omit [BorelSpace V] [Fintype κ] in
/-- Every strip has positive measure. -/
theorem measure_strip_ne_zero (μ : Measure (Fin g × Fin 2 → V)) [μ.IsAddHaarMeasure] (n : ℕ) :
    μ {v | stripIndex b i₀ j₀ v = n + 1} ≠ 0 := by
  let c : (Fin g × Fin 2 → V) →ₗ[ℝ] ℝ := b.coord j₀ ∘ₗ LinearMap.proj i₀
  have hc : Continuous c := c.continuous_of_finiteDimensional
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hsub : c ⁻¹' Set.Ioo ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹) ⊆
      {v | stripIndex b i₀ j₀ v = n + 1} := by
    intro v hv
    have h0 : 0 < c v := (by positivity : (0 : ℝ) < (n + 2 : ℝ)⁻¹).trans hv.1
    have h1 : c v < 1 :=
      hv.2.trans_le (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
    have hf : Int.fract (b.repr (v i₀) j₀) = c v := Int.fract_eq_self.2 ⟨h0.le, h1⟩
    change ⌊(Int.fract (b.repr (v i₀) j₀))⁻¹⌋ = (n : ℤ) + 1
    rw [hf, Int.floor_eq_iff]
    push_cast
    exact ⟨((lt_inv_comm₀ h0 hn).1 hv.2).le, by
      have := (inv_lt_comm₀ (by positivity) h0).1 hv.1
      linarith⟩
  have hne : (c ⁻¹' Set.Ioo ((n + 2 : ℝ)⁻¹) ((n + 1 : ℝ)⁻¹)).Nonempty := by
    obtain ⟨t, ht⟩ := exists_between (inv_strictAnti₀ hn (by linarith : (n + 1 : ℝ) < n + 2))
    refine ⟨Pi.single i₀ (t • b j₀), ?_⟩
    have hct : c (Pi.single i₀ (t • b j₀)) = t := by
      change b.repr ((Pi.single i₀ (t • b j₀) : Fin g × Fin 2 → V) i₀) j₀ = t
      rw [Pi.single_eq_same, map_smul, b.repr_self, Finsupp.smul_single, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    rw [Set.mem_preimage, hct]
    exact ht
  exact fun h => (isOpen_Ioo.preimage hc).measure_ne_zero μ hne (measure_mono_null hsub h)

variable {b} (hb : Submodule.span ℤ (Set.range b) = L)

include hb

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [DiscreteTopology L]
  [IsZLattice ℝ L] [Fintype κ] in
theorem stripIndex_add (v : Fin g × Fin 2 → V) {l : Fin g × Fin 2 → V} (hl : ∀ i, l i ∈ L) :
    stripIndex b i₀ j₀ (v + l) = stripIndex b i₀ j₀ v := by
  obtain ⟨m, hm⟩ := (b.mem_span_iff_repr_mem ℤ (l i₀)).1 (hb.symm ▸ hl i₀) j₀
  have hm' : b.repr (l i₀) j₀ = m := hm.symm
  rw [stripIndex, stripIndex, Pi.add_apply, map_add, Finsupp.add_apply, hm', Int.fract_add_intCast]

variable (μ : Measure (Fin g × Fin 2 → V)) [μ.IsAddHaarMeasure]

open Classical in
/-- The section of the theta line bundle that is of absolute value one on a strip and zero outside
it. -/
def stripSection (n : ℕ) : thetaSections τ μ :=
  ⟨fun v => if stripIndex b i₀ j₀ v = n + 1 then unitSection τ b v else 0, fun l hl v => by
      dsimp only
      rw [stripIndex_add i₀ j₀ hb v hl, unitSection_add τ hb v hl]
      split_ifs
      · rfl
      · rw [mul_zero],
    fun K hK => by
      have _ : IsFiniteMeasure (μ.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
      refine MemLp.of_bound (Measurable.ite (measurable_stripIndex b i₀ j₀
        (measurableSet_singleton _)) (measurable_unitSection τ b)
          measurable_const).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun v => ?_)
      split_ifs
      · exact (norm_unitSection τ b v).le
      · rw [norm_zero]
        exact zero_le_one⟩

open Classical in
theorem stripSection_apply (n : ℕ) (v : Fin g × Fin 2 → V) :
    (stripSection τ i₀ j₀ hb μ n : (Fin g × Fin 2 → V) → ℂ) v =
      if stripIndex b i₀ j₀ v = n + 1 then unitSection τ b v else 0 :=
  rfl

theorem linearIndependent_stripSection :
    LinearIndependent ℂ fun n => (nullSections τ μ).mkQ (stripSection τ i₀ j₀ hb μ n) := by
  classical
  rw [linearIndependent_iff']
  intro s a h n hn
  simp only [← map_smul, ← map_sum] at h
  have h' := (Submodule.Quotient.mk_eq_zero (nullSections τ μ)).1 h
  obtain ⟨v, hv, hv'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_strip_ne_zero b i₀ j₀ μ n) (ae_restrict_of_ae h')
  have h1 : stripIndex b i₀ j₀ v = n + 1 := hv
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single n] at hv'
  · rw [Submodule.coe_smul, Pi.smul_apply, stripSection_apply, if_pos h1, Pi.zero_apply,
      smul_eq_mul] at hv'
    refine (mul_eq_zero.1 hv').resolve_right fun h0 => ?_
    have := norm_unitSection τ b v
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  · intro m _ hm
    rw [Submodule.coe_smul, Pi.smul_apply, stripSection_apply, if_neg, smul_zero]
    intro hm'
    rw [h1] at hm'
    exact hm (by exact_mod_cast (add_right_cancel hm').symm)
  · exact fun h => absurd hn h

end Strips

end ComplementaryLemmas.ChernSimons
