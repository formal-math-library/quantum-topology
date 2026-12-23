/-
The laws of the product of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Unique

/-!
# Laws of products of observables

A product of observables is an observable that is the product of series at small scales.  The laws
of the product of series pass to it: it commutes with the multiples by series in `ħ`, is graded
commutative and associative, and the unit, an observable on every set, is neutral.  The
hypotheses are that propagator differences exist and are contraction kernels and that there are
parametrices in every neighbourhood of the diagonal.

## Main results

* `BVTheory.QuantisationOf.isObservable_one`: the unit.
* `BVTheory.QuantisationOf.IsSmallScaleProduct.eq_negOnePow_smul`: commutativity.
* `BVTheory.QuantisationOf.IsSmallScaleProduct.assoc`: associativity.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace BVTheory.QuantisationOf

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {S₀ : Jet T.bundle} {I : QuantisationOf G S₀} {U U' V W W' S : Set M}
  {p q r s t : ℤ} {A A' B B' C AB BC O O' O'' : QuantumSeries G}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The unit in one scale. -/
theorem family_one (Ψ : Parametrix G) :
    (QuantumSeries.one G).family Ψ = Pi.single 0 (observableOne T.bundle) := by
  funext i k
  rcases i with _ | i
  · rcases k with _ | k <;> rfl
  · rcases k with _ | k <;> rfl

/-- The coefficients of the unit are observables. -/
theorem isClassicalObservable_family_one (Ψ : Parametrix G) (i : ℕ) :
    IsClassicalObservable (∅ : Set M) 0 ((QuantumSeries.one G).family Ψ i) := by
  rw [family_one]
  rcases i with _ | i
  · rw [Pi.single_eq_same]
    exact observableOne_mem ∅
  · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero i)]
    exact isClassicalObservable_of_coeff fun m => Submodule.zero_mem _

/-- **The unit is an observable of degree zero on every open set.** -/
theorem isObservable_one {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {U : Set M} (hU : IsOpen U) :
    I.IsObservable U 0 (QuantumSeries.one G).family := by
  have hone := isClassicalObservable_family_one (G := G)
  refine ⟨hU, fun Φ i => (hone Φ i).isDistribution, fun Φ i => (hone Φ i).isSymmetric,
    fun Φ i => (hone Φ i).isOfDegree,
    fun Φ i k => ((hone Φ i).hasCompactSupportIn k).mono (Set.empty_subset _),
    fun Φ Ψ P hP => ?_, fun i k => ?_⟩
  · obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := I.isRGFlow Φ Ψ P hP
    have hpos : ∀ j, 0 < j → observableOne T.bundle j = 0 := fun j hj => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rfl
    refine ⟨γ, fun _ => (QuantumSeries.one G).family Φ, hγ0, hγ, fun _ _ _ _ => rfl,
      (by rw [family_one, family_one]), fun _ i k => ⟨(hone Φ i).isDistribution k,
        (hone Φ i).isSymmetric k, ((hone Φ i).hasCompactSupportIn k).mono (Set.empty_subset _)⟩,
      hdγ, fun i m w _ t => ?_⟩
    have hs : hbarShift (fun _ => contract P) ((QuantumSeries.one G).family Φ) i m w = 0 := by
      rcases i with _ | i
      · rfl
      · rw [family_one]
        simp only [hbarShift, contract]
        rcases i with _ | i
        · rw [Pi.single_eq_same, hpos (2 + m) (by omega)]
          exact mul_zero _
        · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero i)]
          exact mul_zero _
    have hc : seriesCross P (γ t) ((QuantumSeries.one G).family Φ) i m w = 0 := by
      rw [family_one]
      simp only [seriesCross, jetCross, Finset.sum_apply]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have h0 : (Pi.single 0 (observableOne T.bundle) : Series T.bundle) a.2 (1 + b.1.2) = 0 := by
        rcases Nat.eq_zero_or_pos a.2 with ha | ha
        · rw [ha, Pi.single_eq_same, hpos _ (by omega)]
        · rw [Pi.single_eq_of_ne ha.ne']
          rfl
      rw [h0, crossContract_zero_right P ((hγ t).isDistribution _ _)]
      rfl
    rw [hs, hc, add_zero]
    exact hasDerivAt_const t _
  · refine ⟨∅, Set.empty_subset U, isCompact_empty, Set.univ, ⟨isOpen_univ, fun _ => trivial⟩,
      fun Φ _ => ?_⟩
    obtain ⟨C, hC, -, hs⟩ := (hone Φ i).hasCompactSupportIn k
    exact hs.trans (Set.pi_mono fun _ _ => hC)

variable (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
  (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
include hex hwithin

/-- Observables that agree at small scales in each order and degree are equal. -/
theorem eq_of_forall_exists_scale (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable V q O'.family)
    (h : ∀ a : ℕ × ℕ, ∃ Z, IsDiagonalNhd Z ∧ ∀ Ψ : Parametrix G, Ψ.IsWithin Z →
      O.family Ψ a.1 a.2 = O'.family Ψ a.1 a.2) : O = O' := by
  have e := IsObservable.ext_of_scales hex hwithin hO hO' fun i m =>
    let ⟨Z, hZ, hEq⟩ := h (i, m)
    ⟨Z, hZ, fun Ψ hΨ w _ => congrFun (hEq Ψ hΨ) w⟩
  exact funext fun a => funext fun Φ => congrFun (congrFun (congrFun e Φ) a.1) a.2

/-- **The unit is neutral.** -/
theorem IsSmallScaleProduct.eq_of_one (hA : I.IsObservable U p A.family)
    (hO : I.IsObservable W r O.family)
    (h : I.IsSmallScaleProduct (QuantumSeries.one G).family A.family O.family) : O = A := by
  refine eq_of_forall_exists_scale hex hwithin hO hA fun a => ?_
  obtain ⟨Z, hZ, hEq⟩ := h.exists_eq_mul (I.isObservable_one hA.isOpen) hA hO {a}
  refine ⟨Z, hZ, fun Ψ hΨ => ?_⟩
  rw [hEq Ψ hΨ a (mem_singleton_self a), family_one,
    seriesObservableMul_single fun j => hA.isClassicalObservable Ψ j]

/-- **The product is associative.** -/
theorem IsSmallScaleProduct.assoc (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family)
    (hC : I.IsObservable W r C.family) (hAB : I.IsObservable U' s AB.family)
    (hBC : I.IsObservable W' t BC.family)
    {s' t' : ℤ} (hO : I.IsObservable S s' O.family) (hO' : I.IsObservable S t' O'.family)
    (h₁ : I.IsSmallScaleProduct A.family B.family AB.family)
    (h₂ : I.IsSmallScaleProduct AB.family C.family O.family)
    (h₃ : I.IsSmallScaleProduct B.family C.family BC.family)
    (h₄ : I.IsSmallScaleProduct A.family BC.family O'.family) : O = O' := by
  refine eq_of_forall_exists_scale hex hwithin hO hO' fun a => ?_
  obtain ⟨Z₁, hZ₁, e₁⟩ := h₁.exists_eq_mul hA hB hAB (range (a.1 + 1) ×ˢ range (a.2 + 1))
  obtain ⟨Z₂, hZ₂, e₂⟩ := h₂.exists_eq_mul hAB hC hO {a}
  obtain ⟨Z₃, hZ₃, e₃⟩ := h₃.exists_eq_mul hB hC hBC (range (a.1 + 1) ×ˢ range (a.2 + 1))
  obtain ⟨Z₄, hZ₄, e₄⟩ := h₄.exists_eq_mul hA hBC hO' {a}
  refine ⟨Z₁ ∩ Z₂ ∩ (Z₃ ∩ Z₄), (hZ₁.inter hZ₂).inter (hZ₃.inter hZ₄), fun Ψ hΨ => ?_⟩
  have hmem : ∀ j ≤ a.1, ∀ l ≤ a.2, (j, l) ∈ range (a.1 + 1) ×ˢ range (a.2 + 1) := fun j hj l hl =>
    mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩
  rw [e₂ Ψ (fun x hx => (hΨ hx).1.2) a (mem_singleton_self a),
    e₄ Ψ (fun x hx => (hΨ hx).2.2) a (mem_singleton_self a),
    seriesObservableMul_congr (B' := C.family Ψ)
      (fun j hj l hl => e₁ Ψ (fun x hx => (hΨ hx).1.1) (j, l) (hmem j hj l hl))
      fun _ _ _ _ => rfl,
    seriesObservableMul_congr (A := A.family Ψ) (A' := A.family Ψ) (fun _ _ _ _ => rfl)
      (fun j hj l hl => e₃ Ψ (fun x hx => (hΨ hx).2.1) (j, l) (hmem j hj l hl)),
    seriesObservableMul_assoc (fun j => hA.isClassicalObservable Ψ j)
      (fun j => hB.isClassicalObservable Ψ j) fun j => hC.isClassicalObservable Ψ j]

variable (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
  IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
include hP

/-- The product is additive in the first factor. -/
theorem IsSmallScaleProduct.eq_add_left (hA : I.IsObservable U p A.family)
    (hA' : I.IsObservable U p A'.family)
    (hB : I.IsObservable V q B.family) (hO : I.IsObservable W r O.family)
    (hO' : I.IsObservable W r O'.family)
    (hO'' : I.IsObservable W r O''.family) (h : I.IsSmallScaleProduct A.family B.family O.family)
    (h' : I.IsSmallScaleProduct A'.family B.family O'.family)
    (h'' : I.IsSmallScaleProduct (A + A').family B.family O''.family) : O'' = O + O' := by
  refine eq_of_forall_exists_scale hex hwithin hO'' (I.isObservable_add hP hO hO') fun a => ?_
  obtain ⟨Z, hZ, e⟩ := h.exists_eq_mul hA hB hO {a}
  obtain ⟨Z', hZ', e'⟩ := h'.exists_eq_mul hA' hB hO' {a}
  obtain ⟨Z'', hZ'', e''⟩ := h''.exists_eq_mul (I.isObservable_add hP hA hA') hB hO'' {a}
  refine ⟨Z ∩ Z' ∩ Z'', (hZ.inter hZ').inter hZ'', fun Ψ hΨ => ?_⟩
  rw [e'' Ψ (fun x hx => (hΨ hx).2) a (mem_singleton_self a)]
  show seriesObservableMul (A.family Ψ + A'.family Ψ) _ _ _ =
    O.family Ψ a.1 a.2 + O'.family Ψ a.1 a.2
  rw [e Ψ (fun x hx => (hΨ hx).1.1) a (mem_singleton_self a),
    e' Ψ (fun x hx => (hΨ hx).1.2) a (mem_singleton_self a), seriesObservableMul_add_left]
  rfl

/-- The product commutes with formal series in `ħ` in the first factor. -/
theorem IsSmallScaleProduct.eq_smul_left (c : PowerSeries ℝ) (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) (hO : I.IsObservable W r O.family)
    (hO' : I.IsObservable W r O'.family)
    (h : I.IsSmallScaleProduct A.family B.family O.family)
    (h' : I.IsSmallScaleProduct (c • A).family B.family O'.family) : O' = c • O := by
  refine eq_of_forall_exists_scale hex hwithin hO' (I.isObservable_powerSeries_smul hP c hO)
    fun a => ?_
  obtain ⟨Z, hZ, e⟩ := h.exists_eq_mul hA hB hO (range (a.1 + 1) ×ˢ range (a.2 + 1))
  obtain ⟨Z', hZ', e'⟩ := h'.exists_eq_mul (I.isObservable_powerSeries_smul hP c hA) hB hO' {a}
  refine ⟨Z ∩ Z', hZ.inter hZ', fun Ψ hΨ => ?_⟩
  rw [e' Ψ (fun x hx => (hΨ hx).2) a (mem_singleton_self a)]
  show seriesObservableMul (seriesSMul c (A.family Ψ)) _ _ _ = seriesSMul c (O.family Ψ) a.1 a.2
  rw [seriesObservableMul_seriesSMul_left]
  simp only [seriesSMul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [mem_antidiagonal] at hb
  exact congrArg (PowerSeries.coeff b.1 c • ·) (e Ψ (fun x hx => (hΨ hx).1) (b.2, a.2)
    (mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩)).symm

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] hex hwithin hP in
/-- A signed multiple is a real multiple. -/
theorem intUnits_smul_eq (u : ℤˣ) (O : QuantumSeries G) : u • O = (((u : ℤ) : ℝ)) • O := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

/-- **The product is graded commutative.** -/
theorem IsSmallScaleProduct.eq_negOnePow_smul (hA : I.IsObservable U p A.family)
    (hB : I.IsObservable V q B.family) (hO : I.IsObservable W r O.family)
    (hO' : I.IsObservable W' r O'.family)
    (h : I.IsSmallScaleProduct A.family B.family O.family)
    (h' : I.IsSmallScaleProduct B.family A.family O'.family) : O = (p * q).negOnePow • O' := by
  have hmem : I.IsObservable W' r ((p * q).negOnePow • O').family := by
    rw [intUnits_smul_eq]
    exact I.isObservable_smul hP _ hO'
  refine eq_of_forall_exists_scale hex hwithin hO hmem fun a => ?_
  obtain ⟨Z, hZ, e⟩ := h.exists_eq_mul hA hB hO {a}
  obtain ⟨Z', hZ', e'⟩ := h'.exists_eq_mul hB hA hO' {a}
  refine ⟨Z ∩ Z', hZ.inter hZ', fun Ψ hΨ => ?_⟩
  rw [e Ψ (fun x hx => (hΨ hx).1) a (mem_singleton_self a),
    seriesObservableMul_comm (fun j => hA.isClassicalObservable Ψ j)
      (fun j => hB.isClassicalObservable Ψ j)]
  show (p * q).negOnePow • seriesObservableMul (B.family Ψ) (A.family Ψ) a.1 a.2 = _
  rw [← e' Ψ (fun x hx => (hΨ hx).2) a (mem_singleton_self a)]
  rfl

end BVTheory.QuantisationOf

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {I : Quantisation G} {U U' V W W' S : Set M} {p q r s t : ℤ}
  {A B C AB BC O O' : QuantumSeries G}

/-- **The unit is an observable of degree zero on every open set.** -/
theorem isObservable_one (I : Quantisation G) {U : Set M} (hU : IsOpen U) :
    I.IsObservable U 0 (QuantumSeries.one G).family := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isObservable_one hU

/-- **The product is associative.** -/
theorem IsSmallScaleProduct.assoc (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hA : I.IsObservable U p A.family) (hB : I.IsObservable V q B.family)
    (hC : I.IsObservable W r C.family) (hAB : I.IsObservable U' s AB.family)
    (hBC : I.IsObservable W' t BC.family) {s' t' : ℤ} (hO : I.IsObservable S s' O.family)
    (hO' : I.IsObservable S t' O'.family) (h₁ : I.IsSmallScaleProduct A.family B.family AB.family)
    (h₂ : I.IsSmallScaleProduct AB.family C.family O.family)
    (h₃ : I.IsSmallScaleProduct B.family C.family BC.family)
    (h₄ : I.IsSmallScaleProduct A.family BC.family O'.family) : O = O' := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsSmallScaleProduct.assoc hex hwithin hA hB hC hAB hBC hO hO' h₁ h₂ h₃ h₄

end BVTheory.Quantisation
