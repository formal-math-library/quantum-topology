/-
Almost complex structures that follow a deformation of a reference structure.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Following a deformation of the reference structure

Let `I₀` be a path of almost complex structures, `J₀` another one for which `J₀ + I₀` is
invertible, and `I` a deformation of `I₀`.  With `N = J₀ - I₀ + 2 I` the structure `N I N⁻¹` is
an almost complex structure that is `J₀` for `I = I₀` and is `I` wherever `J₀ = I₀`.  So a nearly
symmetric path for one complex structure of a surface gives one for every nearby complex
structure.

## Main results

* `FloerAnalysis.deformPath`: the path.
* `FloerAnalysis.isAlmostComplexPath_deformPath`, `FloerAnalysis.tendsto_deformPath`: it is a
  smooth path and tends to `J₀` when the deformation tends to the reference structure.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients Set Filter

namespace FloerAnalysis

section Algebra

variable {R : Type*} [Ring R]

/-- `N I N⁻¹` with `N = J₀ - I₀ + 2 I`, or `0` when `N` is not invertible. -/
noncomputable def deformStructure (J₀ I₀ I : R) : R :=
  (J₀ - I₀ + (I + I)) * I * Ring.inverse (J₀ - I₀ + (I + I))

/-- The deformed structure squares to `-1`. -/
theorem deformStructure_mul_self {J₀ I₀ I : R} (hI : I * I = -1)
    (hN : IsUnit (J₀ - I₀ + (I + I))) :
    deformStructure J₀ I₀ I * deformStructure J₀ I₀ I = -1 := by
  unfold deformStructure
  set N := J₀ - I₀ + (I + I)
  have h1 : Ring.inverse N * N = 1 := Ring.inverse_mul_cancel N hN
  have h2 : N * Ring.inverse N = 1 := Ring.mul_inverse_cancel N hN
  calc N * I * Ring.inverse N * (N * I * Ring.inverse N)
      = N * I * (Ring.inverse N * N) * I * Ring.inverse N := by noncomm_ring
    _ = N * (I * I) * Ring.inverse N := by rw [h1]; noncomm_ring
    _ = -1 := by rw [hI, mul_neg, mul_one, neg_mul, h2]

/-- Without deformation the structure is `J₀`. -/
theorem deformStructure_self {J₀ I₀ : R} (hJ : J₀ * J₀ = -1) (hI : I₀ * I₀ = -1)
    (hN : IsUnit (J₀ + I₀)) : deformStructure J₀ I₀ I₀ = J₀ := by
  have e : J₀ - I₀ + (I₀ + I₀) = J₀ + I₀ := by noncomm_ring
  have hcomm : (J₀ + I₀) * I₀ = J₀ * (J₀ + I₀) := by rw [add_mul, mul_add, hJ, hI]; abel
  rw [deformStructure, e, hcomm, Ring.mul_inverse_cancel_right _ _ hN]

/-- Where `J₀` is the reference structure, the deformed structure is the deformation. -/
theorem deformStructure_of_eq {J₀ I₀ I : R} (h : J₀ = I₀)
    (hN : IsUnit (J₀ - I₀ + (I + I))) : deformStructure J₀ I₀ I = I := by
  subst h
  rw [sub_self, zero_add] at hN
  rw [deformStructure, sub_self, zero_add]
  have : (I + I) * I = I * (I + I) := by rw [add_mul, mul_add]
  rw [this, Ring.mul_inverse_cancel_right _ _ hN]

/-- Deformation commutes with conjugation. -/
theorem deformStructure_conj (u : Rˣ) (J₀ I₀ I : R) :
    deformStructure ((u : R) * J₀ * ↑u⁻¹) (↑u * I₀ * ↑u⁻¹) (↑u * I * ↑u⁻¹) =
      ↑u * deformStructure J₀ I₀ I * ↑u⁻¹ := by
  unfold deformStructure
  have e : ↑u * J₀ * ↑u⁻¹ - ↑u * I₀ * ↑u⁻¹ + (↑u * I * ↑u⁻¹ + ↑u * I * ↑u⁻¹) =
      (u : R) * (J₀ - I₀ + (I + I)) * ↑u⁻¹ := by noncomm_ring
  rw [e, Ring.inverse_mul (Or.inr (Units.isUnit _)), Ring.inverse_mul (Or.inl (Units.isUnit _)),
    Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

end Algebra

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The endomorphism `J_s` at `x`, as an endomorphism of the model space. -/
noncomputable abbrev endAt (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (s : ℝ) (x : X) : E →L[ℝ] E :=
  J s x

omit [FiniteDimensional ℝ E] in
/-- At a point of a chart the coefficients of every family are its values conjugated by one
invertible endomorphism. -/
theorem exists_units_coefficients_eq (x₀ : X) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ∃ u : (E →L[ℝ] E)ˣ, ∀ (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (s : ℝ), coefficients J x₀ (s, y) =
        ↑u * endAt J s ((extChartAt 𝓘(ℝ, E) x₀).symm y) * ↑u⁻¹ := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hA := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
  have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hA hB
  exact ⟨⟨(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
      ((extChartAt 𝓘(ℝ, E) x₀).symm y) : E →L[ℝ] E),
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y : E →L[ℝ] E), hA, hB⟩,
    fun J s => rfl⟩

/-- The deformation of the path `J₀` that follows the family `I` of paths, with reference `I₀`. -/
noncomputable def deformPath (J₀ I₀ : EndomorphismPath 𝓘(ℝ, E) X)
    (I : P → EndomorphismPath 𝓘(ℝ, E) X) (a : P) : EndomorphismPath 𝓘(ℝ, E) X :=
  fun s x => (deformStructure (endAt J₀ s x) (endAt I₀ s x) (endAt (I a) s x) : E →L[ℝ] E)

/-- The endomorphism `J₀ - I₀ + 2 I` that has to be invertible. -/
noncomputable def deformDenominator (J₀ I₀ : EndomorphismPath 𝓘(ℝ, E) X)
    (I : P → EndomorphismPath 𝓘(ℝ, E) X) (a : P) (s : ℝ) (x : X) : E →L[ℝ] E :=
  endAt J₀ s x - endAt I₀ s x + (endAt (I a) s x + endAt (I a) s x)

variable {J₀ I₀ : EndomorphismPath 𝓘(ℝ, E) X} {I : P → EndomorphismPath 𝓘(ℝ, E) X} {U : Set P}

omit [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The coefficients of a deformed path are the deformation of the coefficients. -/
theorem coefficients_deformPath (a : P) (x₀ : X) {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    coefficients (deformPath J₀ I₀ I a) x₀ p =
      deformStructure (coefficients J₀ x₀ p) (coefficients I₀ x₀ p) (coefficients (I a) x₀ p) := by
  obtain ⟨r, y⟩ := p
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hp
  rw [hu (deformPath J₀ I₀ I a) r, hu J₀ r, hu I₀ r, hu (I a) r, deformStructure_conj]
  rfl

omit [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The denominator, read in a chart, is invertible where the denominator is. -/
theorem isUnit_coefficients_iff (a : P) (x₀ : X) {p : ℝ × E}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    IsUnit (coefficients J₀ x₀ p - coefficients I₀ x₀ p +
        (coefficients (I a) x₀ p + coefficients (I a) x₀ p)) ↔
      IsUnit (deformDenominator J₀ I₀ I a p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm p.2)) := by
  obtain ⟨r, y⟩ := p
  obtain ⟨u, hu⟩ := exists_units_coefficients_eq (X := X) x₀ (y := y) hp
  rw [hu J₀ r, hu I₀ r, hu (I a) r, ← sub_mul, ← mul_sub, ← add_mul, ← mul_add, ← add_mul,
    ← mul_add, Units.isUnit_mul_units, Units.isUnit_units_mul]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- The denominator, read in a chart, is smooth in the parameter and the point. -/
theorem contDiffOn_denominator (hJ₀ : ∀ x₀ : X, ContDiffOn ℝ ∞ (coefficients J₀ x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hI₀ : ∀ x₀ : X, ContDiffOn ℝ ∞ (coefficients I₀ x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hI : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) (x₀ : X) :
    ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients J₀ x₀ b.2 - coefficients I₀ x₀ b.2 +
        (coefficients (I b.1) x₀ b.2 + coefficients (I b.1) x₀ b.2))
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :=
  (((hJ₀ x₀).comp contDiff_snd.contDiffOn fun _ hb => hb.2).sub
    ((hI₀ x₀).comp contDiff_snd.contDiffOn fun _ hb => hb.2)).add ((hI x₀).add (hI x₀))

/-- Near a parameter at which the denominator is invertible everywhere, it is invertible
everywhere. -/
theorem eventually_isUnit_deformDenominator [CompactSpace X] (hU : IsOpen U) {a₀ : P}
    (ha₀ : a₀ ∈ U)
    (hJ₀ : ∀ x₀ : X, ContDiffOn ℝ ∞ (coefficients J₀ x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hI₀ : ∀ x₀ : X, ContDiffOn ℝ ∞ (coefficients I₀ x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hI : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a₀ s x)) :
    ∀ᶠ a in 𝓝 a₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a s x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have key : ∀ᶠ a in 𝓝 a₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set X),
      IsUnit (deformDenominator J₀ I₀ I a q.1 q.2) := by
    refine (isCompact_Icc.prod isCompact_univ).induction_on
      (p := fun A => ∀ᶠ a in 𝓝 a₀, ∀ q ∈ A, IsUnit (deformDenominator J₀ I₀ I a q.1 q.2))
      (Eventually.of_forall fun a q hq => hq.elim)
      (fun A B hAB hB => hB.mono fun a ha q hq => ha q (hAB hq))
      (fun A B hA hB => (hA.and hB).mono fun a ha q hq => hq.elim (ha.1 q) (ha.2 q))
      fun q₀ hq₀ => ?_
    set x₀ := q₀.2
    set y₀ := extChartAt 𝓘(ℝ, E) x₀ x₀
    have hy₀ : y₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_extChartAt_target x₀
    have hleft : (extChartAt 𝓘(ℝ, E) x₀).symm y₀ = x₀ :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀)
    have hmem : (a₀, (q₀.1, y₀)) ∈
        U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := ⟨ha₀, hq₀.1, hy₀⟩
    have hunit : IsUnit (coefficients J₀ x₀ (q₀.1, y₀) - coefficients I₀ x₀ (q₀.1, y₀) +
        (coefficients (I a₀) x₀ (q₀.1, y₀) + coefficients (I a₀) x₀ (q₀.1, y₀))) :=
      (isUnit_coefficients_iff a₀ x₀ hy₀).2 (by rw [hleft]; exact h _ hq₀.1 _)
    have hev := ((contDiffOn_denominator hJ₀ hI₀ hI x₀).continuousOn _ hmem).preimage_mem_nhdsWithin
      (Units.isOpen.mem_nhds hunit)
    rw [nhdsWithin_prod_eq, hU.nhdsWithin_eq ha₀, mem_prod_iff] at hev
    obtain ⟨A, hA, B, hB, hAB⟩ := hev
    rw [nhdsWithin_prod_eq,
      (isOpen_extChartAt_target x₀).nhdsWithin_eq hy₀, mem_prod_iff] at hB
    obtain ⟨C, hC, D, hD, hCD⟩ := hB
    refine ⟨(C ∩ Icc 0 1) ×ˢ ((extChartAt 𝓘(ℝ, E) x₀).source ∩
      extChartAt 𝓘(ℝ, E) x₀ ⁻¹' D), ?_, ?_⟩
    · rw [show q₀ = (q₀.1, x₀) from rfl, nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod (inter_mem hC self_mem_nhdsWithin)
        (inter_mem (extChartAt_source_mem_nhds x₀)
          ((continuousAt_extChartAt x₀).preimage_mem_nhds hD))
    · filter_upwards [hA] with a ha q hq
      obtain ⟨⟨hqC, -⟩, hqs, hqD⟩ := hq
      have hmem' : (a, (q.1, extChartAt 𝓘(ℝ, E) x₀ q.2)) ∈ A ×ˢ B := ⟨ha, hCD ⟨hqC, hqD⟩⟩
      have hu' := hAB hmem'
      simp only [mem_preimage, mem_ofPred_eq] at hu'
      have hu := (isUnit_coefficients_iff a x₀ (p := (q.1, extChartAt 𝓘(ℝ, E) x₀ q.2))
        ((extChartAt 𝓘(ℝ, E) x₀).map_source hqs)).1 hu'
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hqs] at hu
  exact key.mono fun a ha s hs x => ha (s, x) ⟨hs, mem_univ x⟩

/-- Where the denominator is invertible the deformed family is smooth. -/
theorem contDiffOn_coefficients_deformPath {U' : Set P} (hU' : U' ⊆ U)
    (hJ₀ : ∀ x₀ : X, ContDiffOn ℝ ∞ (coefficients J₀ x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hI₀ : ∀ x₀ : X, ContDiffOn ℝ ∞ (coefficients I₀ x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hI : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)))
    (h : ∀ a ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a s x)) (x₀ : X) :
    ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (deformPath J₀ I₀ I b.1) x₀ b.2)
      (U' ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsub : U' ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) ⊆
      U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := prod_mono hU' Subset.rfl
  have hden := (contDiffOn_denominator hJ₀ hI₀ hI x₀).mono hsub
  have hinv : ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => Ring.inverse
      (coefficients J₀ x₀ b.2 - coefficients I₀ x₀ b.2 +
        (coefficients (I b.1) x₀ b.2 + coefficients (I b.1) x₀ b.2)))
      (U' ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := by
    intro b hb
    obtain ⟨u, hu⟩ := (isUnit_coefficients_iff b.1 x₀ hb.2.2).2 (h _ hb.1 _ hb.2.1 _)
    have hr := u.contDiffAt_ringInverse (n := (∞ : ℕ∞ω))
    rw [hu] at hr
    exact hr.comp_contDiffWithinAt b (hden b hb)
  exact ((hden.clm_comp ((hI x₀).mono hsub)).clm_comp hinv).congr fun b hb =>
    coefficients_deformPath b.1 x₀ hb.2.2

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [NormedAddCommGroup P]
  [NormedSpace ℝ P] in
/-- The deformed path squares to `-1`. -/
theorem deformPath_sq {a : P} {s : ℝ} {x : X}
    (hI : ∀ v : TangentSpace 𝓘(ℝ, E) x, I a s x (I a s x v) = -v)
    (h : IsUnit (deformDenominator J₀ I₀ I a s x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    deformPath J₀ I₀ I a s x (deformPath J₀ I₀ I a s x v) = -v :=
  ContinuousLinearMap.ext_iff.1
    (deformStructure_mul_self (I := endAt (I a) s x) (ContinuousLinearMap.ext hI) h) v

/-- The deformed path is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_deformPath {U' : Set P} (hU' : U' ⊆ U)
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀) (hI₀ : IsAlmostComplexPath 𝓘(ℝ, E) I₀)
    (hI : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)))
    (hIsq : ∀ a ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      I a s x (I a s x v) = -v)
    (h : ∀ a ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a s x))
    {a : P} (ha : a ∈ U') :
    IsAlmostComplexPath 𝓘(ℝ, E) (deformPath J₀ I₀ I a) :=
  isAlmostComplexPath_of_contDiffOn_coefficients
    (fun s hs x v => deformPath_sq (hIsq a ha s hs x) (h a ha s hs x) v) fun x₀ =>
    (contDiffOn_coefficients_deformPath hU' (contDiffOn_coefficients hJ₀.2)
      (contDiffOn_coefficients hI₀.2) hI h x₀).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hq => ⟨ha, hq⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Paths that agree for the parameters in `[0, 1]` have the same neighbourhoods. -/
theorem nhds_eq_of_eqOn_Icc {A B : EndomorphismPath 𝓘(ℝ, E) X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, A s = B s) : 𝓝 A = 𝓝 B := by
  simp only [nhds_iInf, nhds_induced]
  refine iInf_congr fun x₀ => iInf_congr fun k => ?_
  have heq : EqOn (pathInChart 𝓘(ℝ, E) A x₀) (pathInChart 𝓘(ℝ, E) B x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := fun p hp => by
    unfold pathInChart
    rw [h p.1 hp.1]
  congr 1
  refine Inseparable.nhds_eq ?_
  refine (inseparable_iff_specializes_and.2 ⟨?_, ?_⟩) <;>
  · rw [specializes_iff_pure]
    refine (UniformOnFun.tendsto_iff_tendstoUniformlyOn (p := pure _) (F := id)).2 fun K hK => ?_
    intro u hu
    filter_upwards [show {_} ∈ pure _ from mem_pure.2 rfl] with F hF q hq
    rw [mem_singleton_iff] at hF
    subst hF
    simp only [Function.comp_apply, id_eq, UniformOnFun.toFun_ofFun]
    rw [iteratedFDerivWithin_congr heq (hK.2 hq)]
    exact mem_uniformity_of_eq hu rfl

/-- When the deformation tends to the reference structure, the deformed path tends to `J₀`. -/
theorem tendsto_deformPath {U' : Set P} (hU'o : IsOpen U') (hU' : U' ⊆ U) {a₀ : P}
    (ha₀ : a₀ ∈ U') (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀)
    (hI₀ : IsAlmostComplexPath 𝓘(ℝ, E) I₀)
    (hI : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun b : P × (ℝ × E) => coefficients (I b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)))
    (h : ∀ a ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a s x))
    (heq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, I a₀ s x = I₀ s x) :
    Tendsto (deformPath J₀ I₀ I) (𝓝 a₀) (𝓝 J₀) := by
  have hc := (continuousOn_smoothFamily hU'o (contDiffOn_coefficients_deformPath hU'
    (contDiffOn_coefficients hJ₀.2) (contDiffOn_coefficients hI₀.2) hI h)).continuousAt
      (hU'o.mem_nhds ha₀)
  rwa [ContinuousAt, nhds_eq_of_eqOn_Icc (B := J₀) fun s hs => funext fun x => ?_] at hc
  have hu := h a₀ ha₀ s hs x
  have heq' : endAt (I a₀) s x = endAt I₀ s x := heq s hs x
  simp only [deformDenominator, heq'] at hu
  simp only [deformPath, heq']
  refine deformStructure_self (ContinuousLinearMap.ext (hJ₀.1 s hs x))
    (ContinuousLinearMap.ext (hI₀.1 s hs x)) ?_
  rwa [sub_add_add_cancel] at hu

end FloerAnalysis
