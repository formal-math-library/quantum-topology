import Canon.FieldTheory.BV.QuantumObservables
import Canon.FieldTheory.BV.QuantumObservables.Witnesses.PointAlgebra
import Canon.FieldTheory.BV.Parametrix.Sanity
import Canon.Lemmas.FieldTheory.BV.FreePoint
import Canon.Lemmas.FieldTheory.BV.PairPropagator
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Dual
import Canon.Lemmas.FieldTheory.BV.Quantum.FlatComplete
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.SymplecticLine
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Scalars
import Canon.Lemmas.Supplements.FieldTheory.ObservablesSeriesModule
import Canon.Lemmas.FurtherNotions.CompletedDescent.QuantumDescent
import Canon.Lemmas.FurtherNotions.ConvenientAllForms
import Canon.Lemmas.FurtherNotions.RestrictedScalars
import Canon.Lemmas.FurtherNotions.SequenceAlgebra
import Canon.Lemmas.StatementNotions.QuantumObservables.Existence

/-!
# Tests for quantum observables

The free theory without differential on a point: the product of the field and the antifield is an
observable of degree `-1` whose differential is `ħ`, by the BV Laplacian alone.  On two points: the
product of the values of the field at the points is carried by the flow to every scale.
-/

namespace BVTheory.QuantumObservablesTests

open scoped Manifold ContDiff Topology
open MeasureTheory Finset Filter PointModel FreePoint
open FurtherTheory.QuantumObservables (scalars degreeZero mem_degreeZero)
open FurtherNotions FurtherNotions.PrefactorizationAlgebra

noncomputable section

/-- The coefficients of the product of the field and the antifield. -/
def mixedCoeff (a : ℕ × ℕ) (α : Fin a.2 → Fin 2) : ℝ :=
  if a = (0, 2) ∧ ∑ i, (α i : ℕ) = 1 then 1 else 0

/-- The product of the field and the antifield, at every scale. -/
def mixed : QuantumSeries gauge :=
  fun a _ => ofCoeff (mixedCoeff a)

/-- Its value on the constant array one. -/
theorem mixed_value : mixed (0, 2) zeroParametrix (fun _ _ => 1) = 2 := by
  change ∑ α : Fin 2 → Fin 2, mixedCoeff (0, 2) α * (1 : ℝ) = 2
  simp only [mixedCoeff, mul_one, true_and, Finset.sum_boole]
  rw [show (Finset.univ.filter fun α : Fin 2 → Fin 2 => ∑ i, (α i : ℕ) = 1).card = 2 by decide]
  norm_num

/-- Multiplication by `ħ` raises the order by one. -/
theorem X_smul_mixed (Φ : Parametrix gauge) (k : ℕ) (s : Kernel fields.bundle k) :
    ((PowerSeries.X : PowerSeries ℝ) • mixed) (0, k) Φ s = 0 ∧
      ∀ i, ((PowerSeries.X : PowerSeries ℝ) • mixed) (i + 1, k) Φ s = mixed (i, k) Φ s := by
  refine ⟨?_, fun i => ?_⟩ <;> rw [QuantumSeries.smul_apply] <;> simp

theorem seriesCross_zero_left (K : Kernel fields.bundle 2) {B : Series fields.bundle}
    (i m : ℕ) (w : Kernel fields.bundle m) : seriesCross K 0 B i m w = 0 := by
  simp [seriesCross, jetCross, castFunctional, crossContract, tensor]

theorem zero_isInteraction : IsInteraction (0 : Series fields.bundle) :=
  quantisation.isInteraction zeroParametrix

/-- A family that is the same at all scales is compatible with the flow. -/
theorem isObservableFlow_const {A : Series fields.bundle} (hd : ∀ i k, IsDistribution (A i k))
    (hs : ∀ i k, IsSymmetric (A i k)) {Φ Ψ : Parametrix gauge} {P : Kernel fields.bundle 2}
    (hP : IsPropagatorDifference Φ Ψ P) :
    IsObservableFlow P (0 : Series fields.bundle) A A := by
  have hz : ∀ i k, A i k 0 = 0 := fun i k => by
    simpa using (hd i k).map_smul 0 0 (isAdmissible _ _)
  refine ⟨fun _ => 0, fun _ => A, rfl, fun _ => zero_isInteraction, fun _ _ _ _ => rfl, rfl,
    fun _ i k => ⟨hd i k, hs i k, hasCompactSupportIn_univ _⟩, fun i m _ w _ t => ?_,
    fun i m w _ t => ?_⟩
  all_goals rw [propagatorDifference_eq_zero hP]
  · rcases i with _ | i <;>
      simpa [hbarShift, contract, seriesCross_zero] using hasDerivAt_const t (0 : ℝ)
  · have hc : insertKernel (E := fields.bundle) 0 w = 0 := by
      funext x α
      simp [insertKernel]
    rcases i with _ | i <;>
      simpa [hbarShift, contract, hc, hz, seriesCross_zero_left] using
        hasDerivAt_const t (A _ m w)

theorem isSymmetric_mixed (a : ℕ × ℕ) :
    IsSymmetric (ofCoeff (deg := ![0, 1]) (mixedCoeff a)) := by
  intro π s _
  simp only [ofCoeff, reindex]
  have hsum : ∀ α : Fin a.2 → Fin 2, ∑ i, ((α ∘ π) i : ℕ) = ∑ i, (α i : ℕ) := fun α =>
    Equiv.sum_comp π fun i => (α i : ℕ)
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun α => ?_
  have e : (Equiv.arrowCongr π.symm (Equiv.refl (Fin 2))) α = α ∘ π := by
    funext i
    simp [Equiv.arrowCongr]
  rw [e, Subsingleton.elim (origin a.2 ∘ π) (origin a.2)]
  simp only [mixedCoeff, hsum]
  split_ifs with h
  · rw [one_mul, one_mul]
    have hk : koszulSign (E := fields.bundle) π α = 1 := by
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
      split_ifs with hij
      · have hne : π i ≠ π j := hij.2.ne'
        have hle : (α (π i) : ℕ) + (α (π j) : ℕ) ≤ 1 := by
          rw [← h.2, ← Finset.sum_pair (f := fun l => (α l : ℕ)) hne]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have : (![0, 1] : Fin 2 → ℤ) (α (π i)) * (![0, 1] : Fin 2 → ℤ) (α (π j)) = 0 := by
          generalize α (π i) = a at hle ⊢
          generalize α (π j) = b at hle ⊢
          fin_cases a <;> fin_cases b <;> simp at hle ⊢
        simp [this]
      · rfl
    rw [hk, one_mul]
  · simp

theorem isOfDegree_mixed (a : ℕ × ℕ) :
    IsOfDegree (ofCoeff (deg := ![0, 1]) (mixedCoeff a)) (-1) := by
  intro s _ hs
  refine Finset.sum_eq_zero fun α _ => ?_
  unfold mixedCoeff
  split_ifs with h
  · refine mul_eq_zero_of_right _ (hs _ _ ?_)
    have e : ∀ b : Fin 2, (![0, 1] : Fin 2 → ℤ) b = ((b : ℕ) : ℤ) := fun b => by
      fin_cases b <;> rfl
    simp only [FieldBundle.wordDegree, e, ← Nat.cast_sum, h.2]
    rfl
  · exact zero_mul _

theorem mem_distSupport_mixed : origin 2 ∈ distSupport (mixed (0, 2) zeroParametrix) :=
  fun W _ hW => ⟨fun _ _ => 1, isTestKernel _, fun x _ => by rwa [Subsingleton.elim x (origin 2)],
    by rw [mixed_value]; norm_num⟩

/-- It is an observable of degree `-1` on the point and not on the empty set or in degree `0`. -/
theorem isObservable_mixed :
    quantisation.IsObservable Set.univ (-1) mixed.family ∧
      ¬quantisation.IsObservable ∅ (-1) mixed.family ∧
        ¬quantisation.IsObservable Set.univ 0 mixed.family := by
  refine ⟨⟨isOpen_univ, fun _ i k => isDistribution_ofCoeff _,
    fun _ i k => isSymmetric_mixed (i, k), fun _ i k => isOfDegree_mixed (i, k),
    fun _ _ _ => hasCompactSupportIn_univ _,
    fun Φ Ψ P hP => isObservableFlow_const (fun i k => isDistribution_ofCoeff _)
      (fun i k => isSymmetric_mixed (i, k)) hP,
    fun i k => ⟨Set.univ, subset_rfl, (Set.toFinite _).isCompact, Set.univ,
      ⟨isOpen_univ, fun _ => trivial⟩, fun _ _ _ _ _ _ => trivial⟩⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨C, hC, -, W, -, hW⟩ := h.support 0 2
    have := hW zeroParametrix (by simp [Parametrix.IsWithin, zeroParametrix, distSupport_zero])
    exact hC (this mem_distSupport_mixed 0 trivial)
  · have hv : mixed (0, 2) zeroParametrix
        (fun _ α => if ∑ i, (α i : ℕ) = 1 then 1 else 0) = 0 := by
      refine h.isOfDegree zeroParametrix 0 2 _ (isTestKernel _) fun x α hα => if_neg fun hh => ?_
      have e : ∀ b : Fin 2, (![0, 1] : Fin 2 → ℤ) b = ((b : ℕ) : ℤ) := fun b => by
        fin_cases b <;> rfl
      simp only [FieldBundle.wordDegree, e, ← Nat.cast_sum, hh] at hα
      simp at hα
    change ∑ α : Fin 2 → Fin 2, mixedCoeff (0, 2) α *
      (if ∑ i, (α i : ℕ) = 1 then (1 : ℝ) else 0) = 0 at hv
    have h2 : ∑ α : Fin 2 → Fin 2, mixedCoeff (0, 2) α * (1 : ℝ) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun α _ => ?_) hv
      by_cases hh : ∑ i, (α i : ℕ) = 1
      · rw [if_pos hh]
      · rw [if_neg hh, mixedCoeff, if_neg fun h => hh h.2, zero_mul, zero_mul]
    have h3 := mixed_value
    change ∑ α : Fin 2 → Fin 2, mixedCoeff (0, 2) α * (1 : ℝ) = 2 at h3
    linarith

theorem one_eq_ofCoeff (Φ : Parametrix gauge) (i k : ℕ) :
    QuantumSeries.one gauge (i, k) Φ =
      ofCoeff (deg := ![0, 1]) (fun _ => if (i, k) = (0, 0) then 1 else 0) := by
  rcases i with _ | i <;> rcases k with _ | k <;> funext s <;>
    simp [QuantumSeries.one, ofCoeff, constantOne]
  exact congr_arg₂ s (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The unit is an observable of degree `0` on the empty set. -/
theorem isObservable_one : quantisation.IsObservable ∅ 0 (QuantumSeries.one gauge).family := by
  have hd : ∀ Φ i k, IsDistribution ((QuantumSeries.one gauge).family Φ i k) := fun Φ i k => by
    rw [show (QuantumSeries.one gauge).family Φ i k = _ from one_eq_ofCoeff Φ i k]
    exact isDistribution_ofCoeff _
  have hs : ∀ Φ i k, IsSymmetric ((QuantumSeries.one gauge).family Φ i k) := fun Φ i k π s _ => by
    rw [show (QuantumSeries.one gauge).family Φ i k = _ from one_eq_ofCoeff Φ i k]
    rcases k with _ | k
    · rw [Subsingleton.elim π 1]
      simp [ofCoeff, reindex, koszulSign]
    · simp [ofCoeff]
  refine ⟨isOpen_empty, hd, hs, fun Φ i k s _ h => ?_, fun _ _ _ => hasCompactSupportIn_univ _,
    fun Φ Ψ P hP => ?_, fun i k => ⟨∅, subset_rfl, isCompact_empty, Set.univ,
      ⟨isOpen_univ, fun _ => trivial⟩, fun Φ _ x hx => ?_⟩⟩
  · rw [show (QuantumSeries.one gauge).family Φ i k = _ from one_eq_ofCoeff Φ i k]
    rcases k with _ | k
    · refine Finset.sum_eq_zero fun α _ => mul_eq_zero_of_right _ (h _ _ ?_)
      simp [FieldBundle.wordDegree]
    · simp [ofCoeff]
  · have e : (QuantumSeries.one gauge).family Ψ = (QuantumSeries.one gauge).family Φ := by
      funext i k
      exact (one_eq_ofCoeff Ψ i k).trans (one_eq_ofCoeff Φ i k).symm
    rw [e]
    exact isObservableFlow_const (hd Φ) (hs Φ) hP
  · rcases k with _ | k
    · exact fun j => j.elim0
    · obtain ⟨s, -, -, hne⟩ := hx Set.univ isOpen_univ trivial
      rw [show (QuantumSeries.one gauge).family Φ i (k + 1) = _ from
        one_eq_ofCoeff Φ i (k + 1)] at hne
      simp [ofCoeff] at hne

/-- The differential of `φ ψ` is `ħ`. -/
theorem isObservableDifferential_mixed :
    quantisation.IsObservableDifferential mixed.family
        ((PowerSeries.X : PowerSeries ℝ) • QuantumSeries.one gauge).family ∧
      ¬quantisation.IsObservableDifferential mixed.family 0 := by
  have key : ∀ (Φ : Parametrix gauge) (i m : ℕ) (w : Kernel fields.bundle m),
      opDerivation theory.differential (mixed.family Φ i m) w +
          regularisedBracket idKernel 0 (mixed.family Φ) i m w +
            hbarShift (fun _ => bvLaplacian idKernel) (mixed.family Φ) i m w =
        ((PowerSeries.X : PowerSeries ℝ) • QuantumSeries.one gauge).family Φ i m w := by
    intro Φ i m w
    have hQ : opDerivation theory.differential (mixed.family Φ i m) w = 0 := by
      simp [opDerivation, mixed, QuantumSeries.family, ofCoeff, applyAt, matOp]
    have hB : regularisedBracket idKernel 0 (mixed.family Φ) i m w = 0 := by
      simp [regularisedBracket, seriesCross_zero_left]
    rw [hQ, hB]
    simp only [QuantumSeries.family, zero_add]
    rw [QuantumSeries.smul_apply]
    rcases i with _ | i
    · simp [hbarShift]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, one_eq_ofCoeff]
      by_cases h : i = 0 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h
        change -((1 / 2 : ℝ) * ∑ α : Fin 2 → Fin 2, mixedCoeff (0, 2) α *
          insertKernel idKernel (parity w) (origin 2) α) = ∑ α, _
        rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _
          (fun p : Fin 2 × Fin 2 => mixedCoeff (0, 2) ![p.1, p.2] *
            insertKernel idKernel (parity w) (origin 2) ![p.1, p.2])
          (fun α => by congr 2 <;> funext i <;> fin_cases i <;> rfl), Fintype.sum_prod_type]
        simp [mixedCoeff, Fin.sum_univ_two, insertKernel, idKernel, parity, FieldBundle.wordDegree]
        simp only [show ∀ x β, w x β = w (origin 0) default from fun x β =>
          congr_arg₂ w (Subsingleton.elim _ _) (Subsingleton.elim _ _)]
        ring
      · have h' : ¬(i, 2 + m) = ((0, 2) : ℕ × ℕ) := by simpa using h
        have h'' : ¬(i, m) = ((0, 0) : ℕ × ℕ) := by simpa using h
        simp [hbarShift, bvLaplacian, contract, QuantumSeries.family, mixed, ofCoeff, mixedCoeff,
          h', h'']
  refine ⟨fun Φ K hK i m w _ => ?_, fun h => ?_⟩
  · rw [(isRegularisedKernel_iff Φ K).mp hK]
    exact (key Φ i m w).symm
  · have h1 := h zeroParametrix idKernel ((isRegularisedKernel_iff _ _).mpr rfl) 1 0
      (fun _ _ => 1) (isTestKernel _)
    have h2 := key zeroParametrix 1 0 (fun _ _ => 1)
    rw [show quantisation.interaction zeroParametrix = 0 from rfl, h2] at h1
    simp only [QuantumSeries.family, QuantumSeries.smul_apply] at h1
    simp [PowerSeries.coeff_succ_X_mul, one_eq_ofCoeff, ofCoeff] at h1

/-- In an algebra of observables the unit is closed. -/
theorem d_one {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge}
    {mul : QuantumSeries gauge → QuantumSeries gauge → QuantumSeries gauge}
    {d : QuantumSeries gauge → QuantumSeries gauge}
    (h : quantisation.IsObservablesAlgebra F e mul d) : d (QuantumSeries.one gauge) = 0 := by
  rw [← h.map_one, ← h.map_d]
  simp [F.d_one]

/-- The zero map does not identify any algebra with the observables. -/
theorem not_isObservablesAlgebra_zero (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt)
    (mul : QuantumSeries gauge → QuantumSeries gauge → QuantumSeries gauge)
    (d : QuantumSeries gauge → QuantumSeries gauge) :
    ¬quantisation.IsObservablesAlgebra F (fun _ _ => 0) mul d := by
  intro h
  have := congrFun (congrFun (congrFun h.map_one (0, 0)) zeroParametrix) (fun _ _ => 1)
  simp [QuantumSeries.one, constantOne] at this
  exact zero_ne_one this

/-- The differential of `φ ψ` in an algebra of observables is not zero. -/
theorem d_mixed {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge}
    {mul : QuantumSeries gauge → QuantumSeries gauge → QuantumSeries gauge}
    {d : QuantumSeries gauge → QuantumSeries gauge}
    (h : quantisation.IsObservablesAlgebra F e mul d) : d mixed ≠ 0 := by
  intro h0
  have := h.isObservableOperations.1 ⊤ (-1) mixed (by simpa using isObservable_mixed.1)
  rw [h0] at this
  exact isObservableDifferential_mixed.2 this

/-- The constant observable has value `1` on the constant array one. -/
theorem one_value :
    QuantumSeries.one gauge (0, 0) zeroParametrix (fun _ _ => 1) = 1 := rfl

/-- The family has the coefficient of order `i` and degree `k` at each scale. -/
theorem family_X_smul_mixed :
    ((PowerSeries.X : PowerSeries ℝ) • mixed).family zeroParametrix 1 2 (fun _ _ => 1) = 2 ∧
      ((PowerSeries.X : PowerSeries ℝ) • mixed).family zeroParametrix 0 2 (fun _ _ => 1) = 0 :=
  ⟨((X_smul_mixed zeroParametrix 2 fun _ _ => 1).2 0).trans mixed_value,
    (X_smul_mixed zeroParametrix 2 fun _ _ => 1).1⟩

/-- The multiples of `φ ψ` by series in `ħ` are observables on the point. -/
theorem smul_mixed_mem (c : PowerSeries ℝ) :
    quantisation.IsObservable Set.univ (-1) (c • mixed).family :=
  (obs ⊤ (-1)).smul_mem c (by
    show quantisation.IsObservable ((⊤ : TopologicalSpace.Opens Pt) : Set Pt) (-1) mixed.family
    simpa using isObservable_mixed.1)

/-- In an algebra of observables the product of a series in `ħ` and `φ ψ` is their scalar
multiple, of degree `-1` on the whole. -/
theorem mul_scalar_mixed {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge}
    {mul : QuantumSeries gauge → QuantumSeries gauge → QuantumSeries gauge}
    {d : QuantumSeries gauge → QuantumSeries gauge}
    (h : quantisation.IsObservablesAlgebra F e mul d) (c : PowerSeries ℝ) :
    mul (c • QuantumSeries.one gauge) mixed = c • mixed := by
  obtain ⟨b, hb⟩ : mixed ∈ Set.range (e ⊤ (-1)) := by
    rw [h.range_eq]
    simpa using isObservable_mixed.1
  rw [← h.map_one, ← map_smul, ← hb,
    ← h.map_mul (W := ⊤) bot_le le_rfl disjoint_bot_left (zero_add (-1)), map_smul,
    LinearMap.smul_apply, map_smul, F.one_mul, h.map_extend]

/-- **Example.** An algebra of observables exists, and in it the differential of `φ ψ` is not
zero. -/
theorem exists_observablesAlgebra_d_mixed :
    ∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge)
      (mul : QuantumSeries gauge → QuantumSeries gauge → QuantumSeries gauge)
      (d : QuantumSeries gauge → QuantumSeries gauge),
      quantisation.IsObservablesAlgebra F e mul d ∧ d mixed ≠ 0 := by
  obtain ⟨F, e, mul, d, h⟩ := exists_isObservablesAlgebra
  exact ⟨F, e, mul, d, h, d_mixed h⟩

/-- The value of the field at one of two points. -/
def pairField (x : FreePair.Pair) : QuantumSeries FreePair.lowering :=
  fun a _ => FreePair.coordinate x a.1 a.2

/-- **The product of observables on disjoint opens.** In an algebra of observables on two points the
product of the values of the field at the points is `φ(x) φ(y) + ħ c` at the scale with propagator
`c` between them. -/
theorem mul_pairField {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) FreePair.Pair}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries FreePair.lowering}
    {mul : QuantumSeries FreePair.lowering → QuantumSeries FreePair.lowering →
      QuantumSeries FreePair.lowering}
    {d : QuantumSeries FreePair.lowering → QuantumSeries FreePair.lowering}
    (h : FreePair.quantisation.IsObservablesAlgebra F e mul d) (c : ℝ) :
    (mul (pairField .left) (pairField .right)).family (FreePair.scale c) =
      FreePair.corrected c := by
  let U (x : FreePair.Pair) : TopologicalSpace.Opens FreePair.Pair := ⟨{x}, isOpen_discrete _⟩
  have hm (x : FreePair.Pair) : FreePair.quantisation.IsObservable (U x) 0 (pairField x).family :=
    FreePair.isObservable_coordinate x
  have hU : Disjoint (U .left) (U .right) := by
    rw [disjoint_iff, TopologicalSpace.Opens.ext_iff]
    simp [U]
  have hp := h.isObservableOperations.2 _ _ hU 0 0 _ (hm .left) _ (hm .right)
  exact FreePair.observableProduct_coordinate (O := (mul _ _).family) hp c

/-- **Example.** There is an algebra of observables on two points, and in it this product has the
constant `ħ` at the scale with propagator one. -/
theorem exists_observablesAlgebra_pair :
    ∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) FreePair.Pair)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries FreePair.lowering)
      (mul : QuantumSeries FreePair.lowering → QuantumSeries FreePair.lowering →
        QuantumSeries FreePair.lowering)
      (d : QuantumSeries FreePair.lowering → QuantumSeries FreePair.lowering),
      FreePair.quantisation.IsObservablesAlgebra F e mul d ∧
        mul (pairField .left) (pairField .right) (1, 0) (FreePair.scale 1) (fun _ _ => 1) = 1 := by
  obtain ⟨F, e, -, h, -⟩ :=
    StatementNotions.QuantumObservables.exists_quantumObservablesAlgebra FreePair.quantisation
  refine ⟨F, e, _, _, h, ?_⟩
  have := congrFun (congrFun (congrFun (mul_pairField h 1) 1) 0) fun _ _ => 1
  rw [FreePair.corrected_apply, mul_one] at this
  exact this

/-- One observable is a bounded set. -/
theorem isBoundedObservables_mixed :
    IsBoundedObservables Set.univ ({mixed} : Set (QuantumSeries gauge)) :=
  ⟨fun a Φ w _ => ⟨|mixed a Φ w|, by rintro O rfl; exact le_rfl⟩,
    fun _ => ⟨Set.univ, subset_rfl, (Set.toFinite _).isCompact, Set.univ, Set.univ,
      ⟨isOpen_univ, fun _ => trivial⟩, (Set.toFinite _).isCompact,
      fun _ _ _ _ _ _ _ _ => trivial⟩⟩

/-- It is not bounded on the empty open: its support is a point. -/
theorem not_isBoundedObservables_empty :
    ¬IsBoundedObservables ∅ ({mixed} : Set (QuantumSeries gauge)) := fun h => by
  obtain ⟨C, hC, -, W, K, hW, -, hs⟩ := h.2 (0, 2)
  exact hC (hs mixed rfl zeroParametrix (by simp [zeroParametrix, distSupport_zero])
    mem_distSupport_mixed 0 trivial)

/-- Its real multiples are not a bounded set. -/
theorem not_isBoundedObservables_multiples :
    ¬IsBoundedObservables Set.univ (Set.range fun c : ℝ => c • mixed) := fun h => by
  obtain ⟨c, hc⟩ := h.1 (0, 2) zeroParametrix (fun _ _ => 1) (isTestKernel _)
  have h1 := hc _ ⟨|c| + 1, rfl⟩
  change |(|c| + 1) * mixed (0, 2) zeroParametrix (fun _ _ => 1)| ≤ c at h1
  rw [mixed_value, abs_of_nonneg (by positivity)] at h1
  linarith [le_abs_self c, abs_nonneg c]

/-- **Example.** The coefficient on a test kernel is a bounded linear form on the observables,
with value `2` on the product of the field and the antifield. -/
theorem coefficient_mem_observablesDual :
    (fun O : QuantumSeries gauge => O (0, 2) zeroParametrix fun _ _ => 1) ∈
        quantisation.observablesDual Set.univ (-1) ∧
      mixed (0, 2) zeroParametrix (fun _ _ => 1) = 2 :=
  ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hB => hB.1 _ _ _ (isTestKernel _)⟩,
    mixed_value⟩

/-- A constant that is not zero is no such form. -/
theorem const_notMem_observablesDual :
    (fun _ : QuantumSeries gauge => (1 : ℝ)) ∉ quantisation.observablesDual Set.univ (-1) :=
  fun h => by
    have := h.1 mixed isObservable_mixed.1 mixed isObservable_mixed.1
    norm_num at this

/-- A linear form need not be bounded: some linear form takes the values `0, 1, 2, …` on the
bounded set of the `ħ ^ i φ ψ`. -/
theorem exists_linear_notMem_observablesDual :
    ∃ f : QuantumSeries gauge →ₗ[ℝ] ℝ, ⇑f ∉ quantisation.observablesDual Set.univ (-1) := by
  classical
  let v : ℕ → QuantumSeries gauge := fun i => (PowerSeries.X : PowerSeries ℝ) ^ i • mixed
  have hv : ∀ i j, v i (j, 2) zeroParametrix (fun _ _ => 1) = if i = j then 2 else 0 := by
    intro i j
    simp only [v, QuantumSeries.smul_apply, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h.le, if_neg h.ne]
      simp [mixed, ofCoeff, mixedCoeff, Nat.sub_eq_zero_iff_le, not_le.2 h]
    · rw [if_pos le_rfl, if_pos rfl, Nat.sub_self, mixed_value]
    · rw [if_neg (not_le.2 h), if_neg h.ne']
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have h := congrFun (congrFun (congrFun hc (j, 2)) zeroParametrix) fun _ _ => 1
    let ev : QuantumSeries gauge →+ ℝ :=
      AddMonoidHom.mk' (fun O => O (j, 2) zeroParametrix fun _ _ => 1) fun _ _ => rfl
    change ev (∑ i ∈ s, c i • v i) = 0 at h
    rw [map_sum] at h
    change ∑ i ∈ s, c i * v i (j, 2) zeroParametrix (fun _ _ => 1) = 0 at h
    simp only [hv, mul_ite, mul_zero, Finset.sum_ite_eq', hj, if_true] at h
    linarith
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ fun i : ℕ => (i : ℝ)).comp hli.repr)
  refine ⟨f, fun h => ?_⟩
  have hfv : ∀ i, f (v i) = i := fun i => by
    have h1 := LinearMap.congr_fun hf ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    simpa [hli.repr_eq_single i ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ rfl] using h1
  obtain ⟨c, hc⟩ := h.2.2 (Set.range v)
    (by rintro _ ⟨i, rfl⟩; exact smul_mixed_mem _)
    ⟨fun a Φ w _ => ⟨|mixed (0, a.2) Φ w|, by
      rintro _ ⟨i, rfl⟩
      simp only [v, QuantumSeries.smul_apply, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
      split_ifs with h
      · rcases Nat.eq_zero_or_pos (a.1 - i) with h0 | h0
        · rw [h0]
        · simp [mixed, ofCoeff, mixedCoeff, h0.ne']
      · simp⟩,
      fun _ => ⟨Set.univ, subset_rfl, (Set.toFinite _).isCompact, Set.univ, Set.univ,
        ⟨isOpen_univ, fun _ => trivial⟩, (Set.toFinite _).isCompact,
        fun _ _ _ _ _ _ _ _ => trivial⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_gt c
  have := hc _ ⟨m, rfl⟩
  rw [hfv, Nat.abs_cast] at this
  linarith

/-- The dual gives back the bornology, and with it the observables of every quantisation form a
convenient vector space. -/
theorem isScalarlyBounded_observablesDual_iff_and_isConvenientOn {n : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]
    [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
    (U : TopologicalSpace.Opens M) (p : ℤ) :
    (∀ B ⊆ {O | I.IsObservable U p O.family},
      (IsScalarlyBounded (fun φ : I.observablesDual (U : Set M) p => φ.1) B ↔
        IsBoundedObservables (U : Set M) B)) ∧
      IsConvenientOn (fun φ : I.observablesDual (U : Set M) p => φ.1)
        {O | I.IsObservable U p O.family} := by
  have hw : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W :=
    fun W hW => G.exists_isWithin hW
  exact ⟨fun B hB => I.isScalarlyBounded_observablesDual_iff_isBoundedObservables
      exists_isPropagatorDifference hw U.isOpen hB,
    I.isConvenientOn_observablesDual exists_isPropagatorDifference hw U.isOpen⟩

/-- Only the values on the observables count: a form that agrees on them with a bounded linear one
is one, whatever it does on other series. -/
theorem mem_observablesDual_congr {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} (I : Quantisation G) (U : TopologicalSpace.Opens M) (p : ℤ)
    {φ ψ : QuantumSeries G → ℝ} (h : ∀ O, I.IsObservable (U : Set M) p O.family → φ O = ψ O) :
    φ ∈ I.observablesDual (U : Set M) p ↔ ψ ∈ I.observablesDual (U : Set M) p := by
  have hC := (isScalarlyBounded_observablesDual_iff_and_isConvenientOn I U p).2
  have key : ∀ {φ ψ : QuantumSeries G → ℝ},
      (∀ O, I.IsObservable (U : Set M) p O.family → φ O = ψ O) →
        φ ∈ I.observablesDual (U : Set M) p → ψ ∈ I.observablesDual (U : Set M) p :=
    fun h hφ => ⟨fun O hO O' hO' => by
        rw [← h _ (hC.add_mem O hO O' hO'), ← h O hO, ← h O' hO', hφ.1 O hO O' hO'],
      fun c O hO => by rw [← h _ (hC.smul_mem c O hO), ← h O hO, hφ.2.1 c O hO],
      fun B hB hb => (hφ.2.2 B hB hb).imp fun c hc O hO => h O (hB hO) ▸ hc O hO⟩
  exact ⟨key h, key fun O hO => (h O hO).symm⟩

/-- On the line the coordinate is an isometry. -/
theorem line_norm_sub (x y : Models.Line) : ‖x - y‖ = ‖Models.coord x - Models.coord y‖ := by
  simp [EuclideanSpace.norm_eq, Models.coord, Real.sqrt_sq_eq_abs]

/-- The evaluation of the field at the point `x` of the line. -/
def pointEvaluation (x : Models.Line) : QuantumSeries ParametrixTests.lineGaugeFixing :=
  fun a _ s => if a = (0, 1) then s (fun _ => x) (fun _ => 0) else 0

/-- Evaluations at points of the line that go to infinity are bounded on each test kernel, but
their supports lie in no common compact: they are not a bounded set. -/
theorem not_isBoundedObservables_escaping :
    ¬IsBoundedObservables Set.univ (Set.range fun m : ℕ => pointEvaluation (Models.linePoint m)) := by
  intro h
  obtain ⟨C, -, hC, W, K, hW, hK, hs⟩ := h.2 (0, 1)
  obtain ⟨δ, hδ, hδW⟩ := exists_dist_subset_diagonalNhd hW hK
  obtain ⟨R, hR⟩ := (hC.image Models.contDiff_coord.continuous).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt R
  obtain ⟨Φ, hΦ⟩ := ParametrixTests.exists_isWithin_strip hδ
  have hsmall : distSupport Φ.1 ∩ {x | x 0 ∈ K} ⊆ W := fun y hy => hδW y hy.2 (by
    have h1 : |Models.coord (y 0) - Models.coord (y 1)| < δ := hΦ hy.1
    rwa [← Real.norm_eq_abs, ← line_norm_sub, ← dist_eq_norm] at h1)
  have hx : (fun _ => Models.linePoint m) ∈
      distSupport (pointEvaluation (Models.linePoint m) (0, 1) Φ) := fun W' hW' hxW' => by
    obtain ⟨f, hfW, hfc, hfs, -, hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hW'.mem_nhds hxW')
    refine ⟨fun y _ => f y, ⟨(Models.isSmoothKernel_iff _).2 (contDiff_pi.2 fun _ => hfs),
      hfc.comp_left (g := fun r => fun _ => r) rfl⟩,
      (tsupport_comp_subset (g := fun r : ℝ => fun _ : Fin 1 → Fin 2 => r) rfl f).trans hfW, ?_⟩
    change (if ((0, 1) : ℕ × ℕ) = (0, 1) then f fun _ => Models.linePoint m else 0) ≠ 0
    rw [if_pos rfl, hf1]
    exact one_ne_zero
  have h2 := hR ⟨_, hs _ ⟨m, rfl⟩ Φ hsmall hx 0 trivial, rfl⟩
  rw [Models.coord_linePoint] at h2
  linarith

/-- The gauge fixing of two scalar fields on the line by an operator of order one. -/
def symplecticGauge : GaugeFixing SymplecticLine.theory :=
  ⟨_, SymplecticLine.isFieldOperator_gauge, fun _ hu => SymplecticLine.gauge_gauge hu.contDiff,
    fun p _ _ hu huc hv _ => SymplecticLine.pairingIntegral_gauge p hu.contDiff huc hv.contDiff,
    SymplecticLine.isGeneralisedLaplacian_laplacian⟩

/-- The series `∑ ħ ^ i φ(i)` of the values of a field at the natural numbers of the line. -/
def spreading : QuantumSeries symplecticGauge :=
  fun a _ s => if a.2 = 1 then s (fun _ => (a.1 : ℝ) • SymplecticLine.unit) (fun _ => 0) else 0

/-- The compact set that holds the supports may grow with the order in `ħ`: this series is a
bounded set. -/
theorem isBoundedObservables_spreading :
    IsBoundedObservables Set.univ ({spreading} : Set (QuantumSeries symplecticGauge)) := by
  refine ⟨fun a Φ w _ => ⟨|spreading a Φ w|, by rintro O rfl; exact le_rfl⟩, fun a =>
    ⟨{(a.1 : ℝ) • SymplecticLine.unit}, Set.subset_univ _, isCompact_singleton, Set.univ, ∅,
      ⟨isOpen_univ, fun _ => trivial⟩, isCompact_empty, ?_⟩⟩
  rintro _ rfl Φ - y hy
  by_contra hn
  obtain ⟨s, -, hs, hne⟩ := hy {fun _ => (a.1 : ℝ) • SymplecticLine.unit}ᶜ
    isClosed_singleton.isOpen_compl fun h => hn (Set.mem_singleton_iff.1 h ▸ fun _ _ => rfl)
  refine hne ?_
  simp only [spreading]
  split_ifs
  · rw [image_eq_zero_of_notMem_tsupport fun h => hs h rfl]
    rfl
  · rfl

/-- The value of the field at one of two points at the scales that do not join the points, and its
value at the other point at those that do. -/
def wandering : QuantumSeries FreePair.lowering := fun a Φ =>
  open Classical in
  FreePair.coordinate (if Φ.IsWithin {x | x 0 = x 1} then .left else .right) a.1 a.2

/-- **Small scales.** Supports are asked to stay in a compact set at small scales only: this series
is a bounded set on the first point. -/
theorem isBoundedObservables_wandering :
    IsBoundedObservables {FreePair.Pair.left}
      ({wandering} : Set (QuantumSeries FreePair.lowering)) := by
  refine ⟨fun a Φ w _ => ⟨|wandering a Φ w|, by rintro O rfl; exact le_rfl⟩, fun a => ?_⟩
  obtain ⟨C, hC, hC', W, hW, hs⟩ := (FreePair.isObservable_coordinate .left).support a.1 a.2
  refine ⟨C, hC, hC', W ∩ {x | x 0 = x 1}, Set.univ, ⟨hW.1.inter (isOpen_discrete _), fun x =>
    ⟨hW.2 x, rfl⟩⟩, (Set.toFinite _).isCompact, ?_⟩
  rintro _ rfl Φ hΦ
  have h : Φ.IsWithin (W ∩ {x | x 0 = x 1}) := fun x hx => hΦ ⟨hx, trivial⟩
  have h' : Φ.IsWithin {x | x 0 = x 1} := h.trans Set.inter_subset_right
  rw [wandering, if_pos h']
  exact hs Φ (h.trans Set.inter_subset_left)

section Series

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T}

/-- A series is nothing but a family over the parametrices of series in `ħ` of functionals, and
every such family is one. -/
theorem family_bijective :
    Function.Bijective (QuantumSeries.family : QuantumSeries G → _) :=
  ⟨fun _ _ h => funext fun a => funext fun Φ => congrFun (congrFun (congrFun h Φ) a.1) a.2,
    fun f => ⟨fun a Φ => f Φ a.1 a.2, rfl⟩⟩

/-- For each parametrix, degree and array the coefficients form one power series, and the action
of `ℝ[[ħ]]` is the product of power series there. -/
theorem mk_smul (c : PowerSeries ℝ) (O : QuantumSeries G) (Φ : Parametrix G) (k : ℕ)
    (s : Kernel T.bundle k) :
    (PowerSeries.mk fun i => (c • O) (i, k) Φ s) =
      c * PowerSeries.mk fun i => O (i, k) Φ s := by
  ext i
  rw [PowerSeries.coeff_mk, QuantumSeries.smul_apply]

/-- The series satisfy the laws of a module over `ℝ[[ħ]]`. -/
theorem module_laws (c c' : PowerSeries ℝ) (O O' : QuantumSeries G) :
    (1 : PowerSeries ℝ) • O = O ∧ (c * c') • O = c • c' • O ∧ (c + c') • O = c • O + c' • O ∧
      c • (O + O') = c • O + c • O' ∧ (0 : PowerSeries ℝ) • O = 0 ∧
      c • (0 : QuantumSeries G) = 0 :=
  ⟨one_smul _ _, mul_smul _ _ _, add_smul _ _ _, smul_add _ _ _, zero_smul _ _, smul_zero _⟩

/-- A constant acts as the real number that it is, so the real and the formal actions agree. -/
theorem C_smul (r : ℝ) (O : QuantumSeries G) : PowerSeries.C r • O = r • O :=
  funext fun a => funext fun Φ => funext fun s => by
    rw [QuantumSeries.smul_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl

/-- Multiplication by `ħ` is injective, the module of series is flat over `ℝ[[ħ]]`, and it is
complete for powers of `ħ`. -/
theorem X_smul_injective_flat_isAdicComplete :
    Function.Injective (fun O : QuantumSeries G => (PowerSeries.X : PowerSeries ℝ) • O) ∧
      Module.Flat (PowerSeries ℝ) (QuantumSeries G) ∧
      IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) (QuantumSeries G) :=
  ⟨fun O O' h => funext fun a => funext fun Φ => funext fun s => by
      have h' := congrFun (congrFun (congrFun h (a.1 + 1, a.2)) Φ) s
      simpa [QuantumSeries.smul_apply, PowerSeries.coeff_succ_X_mul] using h',
    QuantumSeries.flat_of_injective (e := LinearMap.id) Function.injective_id,
    QuantumSeries.isAdicComplete_of_injective (e := LinearMap.id) Function.injective_id
      (fun O _ => ⟨O, rfl⟩) fun f _ _ => ⟨_, rfl⟩⟩

end Series

/-- The product of the field and the antifield is a second parametrix on the point. -/
theorem isParametrix_mixed : IsParametrix gauge (ofCoeff (deg := ![0, 1]) (mixedCoeff (0, 2))) where
  isDistribution := isDistribution_ofCoeff _
  isSymmetric := isSymmetric_mixed (0, 2)
  isOfDegree := isOfDegree_mixed (0, 2)
  hasProperSupport := hasProperSupport_ofCoeff _
  closed t _ := by
    simp [applyAt, transpose_zero, ofCoeff]
  exists_smooth := ⟨-idKernel, (isTestKernel _).1, fun t _ => by
    rw [diagonalIntegral_eq, kernelIntegral_apply, kernelIntegral_apply]
    simp [show (gauge.laplacian : FieldOp fields.bundle) = matOp 0 by
      funext u x; simp [GaugeFixing.laplacian, matOp], applyAt, transpose_zero, ofCoeff]⟩

/-- A series is free to differ from scale to scale: some series on the point has different values
at two parametrices. -/
theorem exists_family_ne :
    ∃ (O : QuantumSeries gauge) (Φ Ψ : Parametrix gauge), O.family Φ ≠ O.family Ψ := by
  classical
  let Φ : Parametrix gauge := ⟨_, isParametrix_mixed⟩
  have h : zeroParametrix ≠ Φ := fun e => by
    have h1 := congrFun (congrArg Subtype.val e) fun _ _ => 1
    change (0 : ℝ) = mixed (0, 2) zeroParametrix (fun _ _ => 1) at h1
    rw [mixed_value] at h1
    norm_num at h1
  obtain ⟨O, hO⟩ := family_bijective.2 fun Θ _ _ _ => if Θ = Φ then (1 : ℝ) else 0
  refine ⟨O, Φ, zeroParametrix, fun e => ?_⟩
  rw [hO] at e
  simpa [h] using congrFun (congrFun (congrFun e 0) 0) fun _ _ => 0

section Algebra

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G}

/-- Every algebra of observables satisfies descent for Weiss covers, with direct sums completed for
the order of the terms, and deforms the classical observables flatly. -/
theorem satisfiesCompletedWeissDescent_and_exists_isFlatDeformation
    (h : I.IsObservablesAlgebra F e mul d) :
    SatisfiesCompletedWeissDescent F
        (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) ∧
      ∃ π, I.IsFlatDeformation F e π :=
  ⟨h.satisfiesCompletedWeissDescent, h.exists_isFlatDeformation⟩

/-- The observables of every quantisation, on the open sets and in all degrees, are the values of
a factorization algebra that deforms the classical observables flatly. -/
theorem exists_range_eq_observables (I : Quantisation G) :
    ∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) M)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
      (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
      (d : QuantumSeries G → QuantumSeries G),
      (∀ U p, Set.range (e U p) = {O | I.IsObservable U p O.family}) ∧
        I.IsObservablesAlgebra F e mul d ∧
        SatisfiesCompletedWeissDescent F
          (fun k U p => {x | ∀ a : ℕ × ℕ, 2 * a.1 + a.2 < k → e U p x a = 0}) ∧
        ∃ π, I.IsFlatDeformation F e π := by
  obtain ⟨F, e, -, h, -⟩ := StatementNotions.QuantumObservables.exists_quantumObservablesAlgebra I
  exact ⟨F, e, _, _, h.range_eq, h,
    satisfiesCompletedWeissDescent_and_exists_isFlatDeformation h⟩

/-- **Every algebra of observables is one in differentiable complexes** over `ℝ[[ħ]]`, for the
linear forms that are bounded on the bounded sets of observables. -/
theorem isDifferentiable (h : I.IsObservablesAlgebra F e mul d) :
    IsDifferentiable F fun U p =>
      {φ | ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} :=
  h.isDifferentiable

/-- These forms have the bounded sets of observables for their bounded sets. -/
theorem isScalarlyBounded_iff_isBoundedObservables (h : I.IsObservablesAlgebra F e mul d)
    (U : TopologicalSpace.Opens M) (p : ℤ) (A : Set ((F.obj U).X p)) :
    IsScalarlyBounded (fun φ : {φ : (F.obj U).X p → ℝ |
        ∃ ψ ∈ I.observablesDual (U : Set M) p, φ = fun a => ψ (e U p a)} => φ.1) A ↔
      IsBoundedObservables (U : Set M) (e U p '' A) := by
  rw [← (isScalarlyBounded_observablesDual_iff_and_isConvenientOn I U p).1 _ (by
    rintro _ ⟨a, -, rfl⟩
    exact (h.range_eq U p).subset ⟨a, rfl⟩)]
  refine ⟨fun hA ψ => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hA ⟨_, ψ.1, ψ.2, rfl⟩
    exact ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact hC a ha⟩
  · rintro hA ⟨_, ψ, hψ, rfl⟩
    obtain ⟨C, hC⟩ := hA ⟨ψ, hψ⟩
    exact ⟨C, fun a ha => hC _ ⟨a, ha, rfl⟩⟩

/-- So the smooth operations keep the bounded sets of observables, those with bounded coefficients
and with supports over a common compact. -/
theorem isBoundedObservables_operations (h : I.IsObservablesAlgebra F e mul d)
    {U V W : TopologicalSpace.Opens M} (hU : U ≤ W) (hV : V ≤ W) (hUV : Disjoint U V) {p q : ℤ}
    {B B' : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family})
    (hB' : B' ⊆ {O | I.IsObservable V q O.family})
    (hb : IsBoundedObservables (U : Set M) B) (hb' : IsBoundedObservables (V : Set M) B') :
    IsBoundedObservables (U : Set M) (d '' B) ∧ IsBoundedObservables (W : Set M) B ∧
      IsBoundedObservables (W : Set M) (Set.image2 mul B B') := by
  rw [← h.range_eq] at hB hB'
  obtain ⟨A, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 hB
  obtain ⟨A', rfl⟩ := Set.subset_range_iff_exists_image_eq.1 hB'
  rw [← isScalarlyBounded_iff_isBoundedObservables h] at hb hb'
  have hd := isDifferentiable h
  refine ⟨?_, ?_, ?_⟩
  · convert (isScalarlyBounded_iff_isBoundedObservables h U (p + 1) _).1
      (hd.isScalarlyBoundedMap_d U p A (Set.subset_univ _) hb) using 1
    simp only [Set.image_image, h.map_d]
  · convert (isScalarlyBounded_iff_isBoundedObservables h W p _).1
      (hd.isScalarlyBoundedMap_extend hU p A (Set.subset_univ _) hb) using 1
    simp only [Set.image_image, h.map_extend]
  · convert (isScalarlyBounded_iff_isBoundedObservables h W (p + q) _).1
      (hd.isScalarlyBounded_mul hU hV hUV rfl A A' hb hb') using 1
    simp only [Set.image_image2, Set.image2_image_left, Set.image2_image_right, h.map_mul]

end Algebra

/-- **Example.** The observables on the point deform the classical ones flatly. -/
theorem exists_isFlatDeformation :
    ∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge)
      (π : ∀ U p, (F.obj U).X p →+ Jet fields.bundle),
      quantisation.IsFlatDeformation F e π := by
  obtain ⟨F, e, mul, d, h⟩ := exists_isObservablesAlgebra
  obtain ⟨π, hπ⟩ := (satisfiesCompletedWeissDescent_and_exists_isFlatDeformation h).2
  exact ⟨F, e, π, hπ⟩

/-- **Completeness.** In a flat deformation of the classical observables every series
`∑ ħ ^ i a_i` converges. -/
theorem exists_series {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] [SecondCountableTopology M]
    {T : ClassicalTheory n M} {G : GaugeFixing T} {I : Quantisation G}
    {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle} (h : I.IsFlatDeformation F e π)
    {U : TopologicalSpace.Opens M} {p : ℤ} (f : ℕ → (F.obj U).X p) :
    ∃ a, ∀ m, ∃ b, a = ∑ i ∈ range m, (PowerSeries.X : PowerSeries ℝ) ^ i • f i +
      (PowerSeries.X : PowerSeries ℝ) ^ m • b := by
  have hmem (m : ℕ) (x : (F.obj U).X p) :
      x ∈ Ideal.span {(PowerSeries.X : PowerSeries ℝ)} ^ m • (⊤ : Submodule (PowerSeries ℝ) _) ↔
        ∃ b, (PowerSeries.X : PowerSeries ℝ) ^ m • b = x := by
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  obtain ⟨a, ha⟩ := (h.isAdicComplete U p).toIsPrecomplete.prec
    (f := fun m => ∑ i ∈ range m, (PowerSeries.X : PowerSeries ℝ) ^ i • f i) fun {m k} hmk => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmk
      refine SModEq.symm (SModEq.sub_mem.2 ((hmem m _).2
        ⟨∑ i ∈ range k, (PowerSeries.X : PowerSeries ℝ) ^ i • f (m + i), ?_⟩))
      rw [Finset.sum_range_add, add_sub_cancel_left, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add, mul_smul]
  refine ⟨a, fun m => ?_⟩
  obtain ⟨b, hb⟩ := (hmem m _).1 (SModEq.sub_mem.1 (ha m).symm)
  exact ⟨b, by rw [hb]; abel⟩

/-- **The classical limit.** The quantum observables that an algebra identifies with its values have
one reduction modulo `ħ`. -/
theorem reduction_unique {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} {I : Quantisation G} {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {π π' : ∀ U p, (F.obj U).X p →+ Jet T.bundle} (h : I.IsReductionModHbar F e π)
    (h' : I.IsReductionModHbar F e π') : π = π' :=
  funext fun U => funext fun p => AddMonoidHom.ext fun a =>
    (I.limitOf_eq ((h.range_eq U p).subset ⟨a, rfl⟩) (h.isClassicalLimit U p a)).symm.trans
      (I.limitOf_eq ((h'.range_eq U p).subset ⟨a, rfl⟩) (h'.isClassicalLimit U p a))

/-- The power of order `i` of the field on the point. -/
def power (i : ℕ) : Jet fields.bundle :=
  fun k => ofCoeff fun α => if k = i ∧ α = 0 then 1 else 0

theorem power_apply (i k : ℕ) (s : Kernel fields.bundle k) :
    power i k s = if k = i then s (origin k) 0 else 0 := by
  by_cases h : k = i <;> simp [power, ofCoeff, h]

theorem isClassicalObservable_power (i : ℕ) :
    IsClassicalObservable ((⊤ : TopologicalSpace.Opens Pt) : Set Pt) 0 (power i) := by
  refine ⟨fun k => isDistribution_ofCoeff _, fun k π s _ => ?_, fun k s _ h => ?_,
    fun k => by simpa using hasCompactSupportIn_univ _⟩ <;> rw [power_apply]
  · rw [power_apply, reindex, Subsingleton.elim (origin k ∘ π) (origin k)]
    simp [koszulSign, show (0 : Fin k → Fin 2) ∘ π = 0 from rfl]
  · rw [h _ _ (by simp [FieldBundle.wordDegree]), ite_self]

/-- **Bounded lifts.** In a reduction modulo `ħ` of observables on the point the powers of the field
lie under a bounded set of observables. -/
theorem exists_bounded_powers {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge}
    {π : ∀ U p, (F.obj U).X p →+ Jet fields.bundle}
    (h : quantisation.IsReductionModHbar F e π) :
    ∃ a : ℕ → (F.obj ⊤).X 0, (∀ i, π ⊤ 0 (a i) = power i) ∧
      IsBoundedObservables Set.univ (Set.range fun i => e ⊤ 0 (a i)) := by
  obtain ⟨A, hA, hπ⟩ := h.exists_bounded_lift ⊤ 0 (Set.range power)
    (by rintro _ ⟨i, rfl⟩; exact (h.range_eq ⊤ 0).symm.subset (isClassicalObservable_power i))
    fun s => ⟨|s.kernel (origin _) 0|, by
      rintro _ ⟨i, rfl⟩
      refine (congrArg abs ((observableValue_smooth isOpen_univ (isClassicalObservable_power i)
        (isTestKernel s.kernel).1).trans (power_apply i _ _))).trans_le ?_
      split_ifs <;> simp⟩
  choose a ha using fun i => hπ.symm.subset ⟨i, rfl⟩
  refine ⟨a, fun i => (ha i).2, fun b Φ w hw => ?_, fun b => ?_⟩
  · obtain ⟨c, hc⟩ := hA.1 b Φ w hw
    exact ⟨c, by rintro _ ⟨i, rfl⟩; exact hc _ ⟨_, (ha i).1, rfl⟩⟩
  · obtain ⟨C, hC, hC', W, K, hW, hK, hs⟩ := hA.2 b
    exact ⟨C, by simp, hC', W, K, hW, hK, by rintro _ ⟨i, rfl⟩; exact hs _ ⟨_, (ha i).1, rfl⟩⟩

/-- In a reduction modulo `ħ` the values modulo `ħ` are the classical observables: two elements
have the same image exactly when they differ by a multiple of `ħ`, and each classical observable
is an image. -/
theorem reduction_quotient {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [MeasurableSpace M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} {I : Quantisation G} {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) M}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
    {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle}
    (h : I.IsReductionModHbar F e π) (U : TopologicalSpace.Opens M) (p : ℤ) :
    Nonempty ((F.obj U).X p ⧸ ((DistribSMul.toAddMonoidHom ((F.obj U).X p)
        (PowerSeries.X : PowerSeries ℝ)).range) ≃
      {O : Jet T.bundle // IsClassicalObservable (U : Set M) p O}) := by
  have hk : (DistribSMul.toAddMonoidHom ((F.obj U).X p) (PowerSeries.X : PowerSeries ℝ)).range =
      (π U p).ker := AddSubgroup.ext fun a =>
    ⟨fun ⟨b, hb⟩ => (h.eq_zero_iff U p a).2 ⟨b, hb.symm⟩,
      fun ha => ((h.eq_zero_iff U p a).1 ha).imp fun _ hb => hb.symm⟩
  rw [hk]
  exact ⟨(QuotientAddGroup.quotientKerEquivRange (π U p)).toEquiv.trans
    (Equiv.setCongr ((AddMonoidHom.coe_range _).trans (h.range_eq U p)))⟩

/-- **A free theory without `Q`.** In a reduction modulo `ħ` of observables on the point, where the
classical differential is zero, the differential takes its values in the multiples of `ħ`. -/
theorem exists_d_eq_X_smul {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge}
    {π : ∀ U p, (F.obj U).X p →+ Jet fields.bundle}
    (h : quantisation.IsReductionModHbar F e π) {U : TopologicalSpace.Opens Pt} {p : ℤ}
    (a : (F.obj U).X p) :
    ∃ b, (F.obj U).d p (p + 1) a = (PowerSeries.X : PowerSeries ℝ) • b := by
  refine (h.eq_zero_iff U (p + 1) _).1 (funext fun m => funext fun w => ?_)
  have hO : IsClassicalObservable (U : Set Pt) p (π U p a) := (h.range_eq U p).subset ⟨a, rfl⟩
  have hQ (i) : applyAt (E := fields.bundle) 1 theory.differential i (parity w) = 0 := by
    funext x α
    simp [applyAt, matOp]
  rw [h.map_d U p a m w (isTestKernel w), opDerivation, bracketId, Pi.neg_apply, Finset.sum_apply]
  refine (congrArg₂ _ (Finset.sum_eq_zero fun i _ => ?_)
    (neg_eq_zero.2 (Finset.sum_eq_zero fun q _ => ?_))).trans (add_zero 0)
  · rw [hQ, (hO.isDistribution m).map_zero]
  · exact congrFun (crossId_zero_left theory.isSmoothPositiveDensity _ (hO.isDistribution _)) _

/-- In order zero the product of the values of the field at two points is `φ(x) φ(y)`. -/
theorem observableMul_coordinate :
    observableMul (FreePair.coordinate .left 0) (FreePair.coordinate .right 0) =
      FreePair.corrected 0 0 := by
  funext m w
  rw [observableMul, onSmooth, if_pos (FreePair.isTestKernel w).1, ← FreePair.seriesMul_coordinate]
  simp [seriesMul]

/-- **Products reduce to products.** In a reduction modulo `ħ` of observables on two points the
product of elements over the values of the field at the points lies over `φ(x) φ(y)`, with value `2`
on the constant array one. -/
theorem reduction_mul_coordinate
    {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) FreePair.Pair}
    {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries FreePair.lowering}
    {π : ∀ U p, (F.obj U).X p →+ Jet FreePair.fields}
    (h : FreePair.quantisation.IsReductionModHbar F e π)
    {U V : TopologicalSpace.Opens FreePair.Pair} (hUV : Disjoint U V) {a : (F.obj U).X 0}
    {b : (F.obj V).X 0} (ha : π U 0 a = FreePair.coordinate .left 0)
    (hb : π V 0 b = FreePair.coordinate .right 0) :
    π ⊤ 0 (F.mul le_top le_top hUV (add_zero 0) a b) 2 (fun _ _ => 1) = 2 := by
  rw [h.map_mul, ha, hb, observableMul_coordinate]
  exact (FreePair.apart_apply _).trans one_add_one_eq_two

/-- The prefactorization algebra of zero modules. -/
def zeroAlgebra : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt where
  obj _ := { X := fun _ => ModuleCat.of _ PUnit, d := fun _ _ => 0 }
  extend _ := { f := fun _ => ModuleCat.ofHom 0 }
  extend_refl _ := by ext
  extend_trans _ _ := by ext
  mul _ _ _ _ _ _ _ := 0
  one := PUnit.unit
  d_mul _ _ _ _ _ _ _ _ _ := rfl
  extend_mul _ _ _ _ _ _ _ _ _ _ := rfl
  mul_extend _ _ _ _ _ _ _ _ _ _ _ := rfl
  mul_comm _ _ _ _ _ _ _ _ _ := rfl
  mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  one_mul _ _ _ := rfl

/-- The algebra of zero modules is not a flat deformation of the classical observables. -/
theorem not_isFlatDeformation_zeroAlgebra
    (π : ∀ U p, (zeroAlgebra.obj U).X p →+ Jet fields.bundle) :
    ¬quantisation.IsFlatDeformation zeroAlgebra (fun _ _ => 0) π := fun h => by
  have h1 := congrFun (congrFun h.isReductionModHbar.map_one 0) fun _ _ => 1
  rw [show zeroAlgebra.one = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-- The classical product of the field and the antifield. -/
theorem isClassicalObservable_mixedJet :
    IsClassicalObservable Set.univ (-1)
      (fun k => ofCoeff (deg := ![0, 1]) (mixedCoeff (0, k)) : Jet fields.bundle) :=
  ⟨fun _ => isDistribution_ofCoeff _, fun k => isSymmetric_mixed (0, k),
    fun k => isOfDegree_mixed (0, k), fun _ => hasCompactSupportIn_univ _⟩

/-- The scalars reduce to no more than the multiples of the unit, so they are no reduction of
observables modulo `ħ` to the classical observables, by whatever maps. -/
theorem not_isReductionModHbar_scalars
    (e : ∀ U p, ((scalars (PowerSeries ℝ) Pt).obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge)
    (π : ∀ U p, ((scalars (PowerSeries ℝ) Pt).obj U).X p →+ Jet fields.bundle) :
    ¬quantisation.IsReductionModHbar (scalars (PowerSeries ℝ) Pt) e π := fun h => by
  obtain ⟨a, ha⟩ := (h.range_eq ⊤ (-1)).symm.subset (by simpa using isClassicalObservable_mixedJet)
  have h0 : a = 0 := Subtype.ext ((mem_degreeZero.1 a.2).resolve_left (by decide))
  rw [h0, map_zero] at ha
  have h2 := congrFun (congrFun ha 2) fun _ _ => 1
  have h3 := mixed_value
  change (0 : ℝ) = mixed (0, 2) zeroParametrix (fun _ _ => 1) at h2
  linarith

/-- **Example.** The series in `ħ`, with their coefficients, are a differentiable module over
themselves. -/
theorem isDifferentiableSeriesModule_powerSeries :
    IsDifferentiableSeriesModule (fun (i : ℕ) (c : PowerSeries ℝ) => PowerSeries.coeff i c)
      Set.univ where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add i x _ y _ := map_add _ x y
  map_smul i c x _ := by simp
  eq_zero x _ h := PowerSeries.ext fun i => by simpa using h i
  exists_tendsto x t B _ _ hB ht hx := by
    have hlim : ∀ i, ∃ a, Tendsto (fun j => PowerSeries.coeff i (x j)) atTop (𝓝 a) := fun i => by
      obtain ⟨C, hC⟩ := hB i
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / (|C| + 1)) (by positivity)
      refine ⟨max N.1 N.2, fun j hj k hk => ?_⟩
      obtain ⟨b, hb, hjk⟩ := hx j k
      have htjk : |t j k| < ε / (|C| + 1) := by
        simpa [Real.dist_eq] using
          hN (j, k) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hk⟩
      rw [Real.dist_eq, ← map_sub, hjk, PowerSeries.coeff_smul, smul_eq_mul, abs_mul]
      calc |t j k| * |PowerSeries.coeff i b| ≤ |t j k| * (|C| + 1) :=
            mul_le_mul_of_nonneg_left ((hC b hb).trans (by linarith [le_abs_self C]))
              (abs_nonneg _)
        _ < ε / (|C| + 1) * (|C| + 1) := mul_lt_mul_of_pos_right htjk (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    choose a ha using hlim
    exact ⟨PowerSeries.mk a, trivial, fun i => by simpa using ha i⟩
  series_smul_mem _ _ _ := trivial
  C_smul r x _ := by ext i; simp [PowerSeries.coeff_C_mul]
  isScalarlyBounded_smul A hA B _ hB i := by
    choose a ha using hA
    choose b hb using hB
    refine ⟨∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, |a q.1| * |b q.2|, ?_⟩
    rintro _ ⟨c, hc, x, hx, rfl⟩
    show |PowerSeries.coeff i (c * x)| ≤ _
    rw [PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul]
    exact mul_le_mul ((ha q.1 c hc).trans (le_abs_self _)) ((hb q.2 x hx).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)

/-- **Example.** The quantum observables of one degree on an open set are a differentiable module
over the series, for the linear forms that are bounded on their bounded sets. -/
theorem isDifferentiableSeriesModule_observables {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {T : ClassicalTheory n M}
    {G : GaugeFixing T} (I : Quantisation G) (U : TopologicalSpace.Opens M) (p : ℤ) :
    IsDifferentiableSeriesModule (fun φ : I.observablesDual (U : Set M) p => φ.1)
      {O | I.IsObservable U p O.family} :=
  Supplements.isDifferentiableSeriesModule_observables I U.isOpen

/-- In the free theory on a point it holds the products of the series in `ħ` with `φ ψ`, which are
distinct. -/
theorem smul_mixed_mem_injective :
    (∀ c : PowerSeries ℝ, c • mixed ∈
      {O : QuantumSeries gauge | quantisation.IsObservable Set.univ (-1) O.family}) ∧
      Function.Injective fun c : PowerSeries ℝ => c • mixed := by
  refine ⟨smul_mixed_mem, fun c c' h => PowerSeries.ext fun i => ?_⟩
  have hv (a : PowerSeries ℝ) :
      (a • mixed) (i, 2) zeroParametrix (fun _ _ => 1) = PowerSeries.coeff i a * 2 := by
    rw [QuantumSeries.smul_apply, PowerSeries.coeff_mul, Finset.sum_eq_single (i, 0)]
    · rw [PowerSeries.coeff_mk, mixed_value]
    · rintro ⟨j, k⟩ hjk hne
      have hk : k ≠ 0 := by
        rintro rfl
        exact hne (by simpa using hjk)
      simp [mixed, ofCoeff, mixedCoeff, hk]
    · simp
  have := congrFun (congrFun (congrFun h (i, 2)) zeroParametrix) fun _ _ => 1
  simpa [hv] using this

/-- The constants are no differentiable module over the series: `ħ` does not act on them. -/
theorem not_isDifferentiableSeriesModule_constants :
    ¬IsDifferentiableSeriesModule (fun (i : ℕ) (c : PowerSeries ℝ) => PowerSeries.coeff i c)
      (Set.range (PowerSeries.C (R := ℝ))) := fun h => by
  obtain ⟨r, hr⟩ := h.series_smul_mem PowerSeries.X _ ⟨1, rfl⟩
  simpa [PowerSeries.coeff_C] using congrArg (PowerSeries.coeff 1) hr

/-- **Completeness.** The sequences of series in `ħ` that end in zeros, with the coefficients of
their terms, are closed under series, but they are no differentiable module: the sequences
`1, …, 1, 0, 0, …` are Mackey Cauchy and have no limit that ends in zeros. -/
theorem not_isDifferentiableSeriesModule_finite :
    ¬IsDifferentiableSeriesModule
      (fun (q : ℕ × ℕ) (x : ℕ → PowerSeries ℝ) => PowerSeries.coeff q.2 (x q.1))
      {x | ∃ N, ∀ m ≥ N, x m = 0} := fun h => by
  let x : ℕ → ℕ → PowerSeries ℝ := fun j m => if m < j then 1 else 0
  let t : ℕ → ℕ → ℝ := fun j k => 1 / ((min j k : ℕ) + 1)
  have ht : Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b, b), fun p hp => le_min hp.1 hp.2⟩)
  have hB (j k m i : ℕ) : |PowerSeries.coeff i (((t j k)⁻¹ • (x j - x k)) m)| ≤ m + 1 := by
    have h1 (hm : min j k ≤ m) : |(min j k : ℝ) + 1| ≤ m + 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_succ hm
    have h2 (hm : min j k ≤ m) : |-1 + -(min j k : ℝ)| ≤ m + 1 := by
      rw [← neg_add, abs_neg, add_comm]
      exact h1 hm
    by_cases hj : m < j <;> by_cases hk : m < k <;> by_cases hi : i = 0 <;>
      simp [x, t, hj, hk, hi, PowerSeries.coeff_one]
    all_goals first | positivity | exact h1 (by omega) | exact h2 (by omega)
  have hz (j k m : ℕ) (hm : max j k ≤ m) : ((t j k)⁻¹ • (x j - x k)) m = 0 := by
    simp [x, ((le_max_left j k).trans hm).not_gt, ((le_max_right j k).trans hm).not_gt]
  obtain ⟨a, ⟨N, hN⟩, ha⟩ := h.exists_tendsto x t
    {b | (∃ N, ∀ m ≥ N, b m = 0) ∧ ∀ m i, |PowerSeries.coeff i (b m)| ≤ m + 1}
    (fun j => ⟨j, fun m hm => if_neg (not_lt.2 hm)⟩) (fun b hb => hb.1)
    (fun q => ⟨q.1 + 1, fun b hb => hb.2 q.1 q.2⟩) ht fun j k =>
      ⟨(t j k)⁻¹ • (x j - x k), ⟨⟨max j k, hz j k⟩, hB j k⟩,
        (smul_inv_smul₀ (by positivity) _).symm⟩
  have h1 := ha (N, 0)
  simp only [hN N le_rfl, map_zero] at h1
  refine one_ne_zero (tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds (x := (1 : ℝ))) h1 ?_)
  filter_upwards [eventually_gt_atTop N] with j hj
  simp [x, hj]

/-- The action of series on the sequences of real numbers in which `ħ` is a linear map of square
zero that is not bounded. -/
def wildAction : PowerSeries ℝ →+* Module.End ℝ SequenceAlgebra.Seq where
  toFun c := PowerSeries.coeff 0 c • 1 + PowerSeries.coeff 1 c • SequenceAlgebra.wild
  map_zero' := by simp
  map_one' := by simp [PowerSeries.coeff_one]
  map_add' c c' := by simp only [map_add]; module
  map_mul' c c' := LinearMap.ext fun v => by
    simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, SequenceAlgebra.wild_apply,
      SequenceAlgebra.total_step]
    module

/-- **Bounded sets of elements.** The multiples of one such sequence by a bounded set of series are
bounded, but the sequences are no differentiable module: the multiples `ħ n eₙ` are not. -/
theorem not_isDifferentiableSeriesModule_wild :
    letI := Module.compHom SequenceAlgebra.Seq wildAction
    ¬IsDifferentiableSeriesModule (fun (i : ℕ) (v : SequenceAlgebra.Seq) => v i) Set.univ := by
  let := Module.compHom SequenceAlgebra.Seq wildAction
  intro h
  obtain ⟨C, hC⟩ := h.isScalarlyBounded_smul {PowerSeries.X}
    (fun i => ⟨_, by rintro _ rfl; exact le_rfl⟩) (Set.range fun n : ℕ => (n : ℝ) • Pi.single n 1)
    (Set.subset_univ _) (fun i => ⟨i, by
      rintro _ ⟨n, rfl⟩
      rcases eq_or_ne i n with rfl | hi <;> simp [*]⟩) 0
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 := hC _ ⟨_, rfl, _, ⟨n, rfl⟩, rfl⟩
  change |wildAction PowerSeries.X ((n : ℝ) • Pi.single n 1) 0| ≤ C at h1
  simp [wildAction, SequenceAlgebra.wild_apply, SequenceAlgebra.total_single,
    SequenceAlgebra.step] at h1
  linarith

/-- The powers of `ħ` are linearly independent. -/
theorem linearIndependent_X_pow :
    LinearIndependent ℝ fun i : ℕ => (PowerSeries.X : PowerSeries ℝ) ^ i :=
  linearIndependent_iff'.2 fun s c hc j hj => by
    simpa [PowerSeries.coeff_X_pow, hj] using congrArg (PowerSeries.coeff j) hc

/-- The powers of `ħ` have bounded coefficients. -/
theorem isScalarlyBounded_X_pow :
    IsScalarlyBounded (fun i c => PowerSeries.coeff i c)
      (Set.range fun j => (PowerSeries.X : PowerSeries ℝ) ^ j) := fun i => ⟨1, by
  rintro _ ⟨j, rfl⟩
  simp only [PowerSeries.coeff_X_pow]
  split_ifs <;> simp⟩

/-- The series in `ħ` with all their linear forms are a convenient space on which each series
acts boundedly, but they are no differentiable module: the action is not bounded in the two
variables together. -/
theorem not_isDifferentiableSeriesModule_allForms :
    IsConvenientOn (fun (f : PowerSeries ℝ →ₗ[ℝ] ℝ) (c : PowerSeries ℝ) => f c) Set.univ ∧
      ¬IsDifferentiableSeriesModule
        (fun (f : PowerSeries ℝ →ₗ[ℝ] ℝ) (c : PowerSeries ℝ) => f c) Set.univ := by
  refine ⟨ConvenientAllForms.isConvenientOn_univ, fun h =>
    ConvenientAllForms.not_isScalarlyBounded_range linearIndependent_X_pow fun f => ?_⟩
  obtain ⟨C, hC⟩ := h.isScalarlyBounded_smul _ isScalarlyBounded_X_pow {1} (Set.subset_univ _)
    (fun g => ⟨|g 1|, by rintro _ rfl; exact le_rfl⟩) f
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact hC _ ⟨_, ⟨j, rfl⟩, 1, rfl, mul_one _⟩

/-- The coefficients of the scalars of a degree. -/
def coefficients (p : ℤ) : Set (degreeZero (PowerSeries ℝ) p → ℝ) :=
  Set.range fun i a => PowerSeries.coeff i a.1

/-- **Example.** The scalars with their coefficients. -/
theorem isDifferentiable_scalars :
    IsDifferentiable (scalars (PowerSeries ℝ) Pt) fun _ => coefficients := by
  have hb : ∀ {p : ℤ} {A : Set (degreeZero (PowerSeries ℝ) p)},
      IsScalarlyBounded (fun φ : coefficients p => φ.1) A ↔
        IsScalarlyBounded (fun (i : ℕ) (c : PowerSeries ℝ) => PowerSeries.coeff i c)
          (Subtype.val '' A) := fun {p A} => by
    refine ⟨fun h i => ?_, ?_⟩
    · obtain ⟨C, hC⟩ := h ⟨_, i, rfl⟩
      exact ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact hC a ha⟩
    · rintro h ⟨_, i, rfl⟩
      obtain ⟨C, hC⟩ := h i
      exact ⟨C, fun a ha => hC _ ⟨a, ha, rfl⟩⟩
  have hR := isDifferentiableSeriesModule_powerSeries
  refine ⟨fun U p => ?_, fun U p B _ hB => ?_, fun {U W} h p B _ hB => ?_,
    fun {U V W} hU hV h {p q r} hr A B hA hB => ?_⟩
  · let := Module.compHom (((scalars (PowerSeries ℝ) Pt).obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
    refine ⟨⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, fun a _ ha => ?_,
      fun x t B _ _ hB ht hx => ?_⟩, fun _ _ _ => trivial, fun r a _ => rfl,
      fun A hA B _ hB => hb.2 fun i => ?_⟩
    · rintro ⟨_, i, rfl⟩ a _ b _
      exact map_add (PowerSeries.coeff i) a.1 b.1
    · rintro ⟨_, i, rfl⟩ c a _
      exact PowerSeries.coeff_C_mul i a.1 c
    · exact Subtype.ext (PowerSeries.ext fun i => (ha ⟨_, i, rfl⟩).trans (map_zero _).symm)
    · obtain ⟨a, -, ha⟩ := hR.exists_tendsto (fun j => (x j).1) t (Subtype.val '' B)
        (fun _ => trivial) (Set.subset_univ _) (hb.1 hB) ht fun j k => by
          obtain ⟨b, hb, e⟩ := hx j k
          refine ⟨b.1, ⟨b, hb, rfl⟩, (congrArg Subtype.val e).trans ?_⟩
          exact (PowerSeries.smul_eq_C_mul b.1 (t j k)).symm
      refine ⟨⟨a, mem_degreeZero.2 ?_⟩, trivial, ?_⟩
      · refine or_iff_not_imp_left.2 fun hp => PowerSeries.ext fun i => ?_
        refine tendsto_nhds_unique (ha i) (tendsto_const_nhds.congr fun j => ?_)
        rw [(mem_degreeZero.1 (x j).2).resolve_left hp]
      · rintro ⟨_, i, rfl⟩
        exact ha i
    · obtain ⟨C, hC⟩ := hR.isScalarlyBounded_smul A hA _ (Set.subset_univ _) (hb.1 hB) i
      refine ⟨C, ?_⟩
      rintro _ ⟨_, ⟨c, hc, b, hb, rfl⟩, rfl⟩
      exact hC _ ⟨c, hc, b.1, ⟨b, hb, rfl⟩, rfl⟩
  · refine hb.2 fun i => ⟨0, ?_⟩
    rintro _ ⟨_, ⟨b, -, rfl⟩, rfl⟩
    exact abs_nonpos_iff.2 (map_zero (PowerSeries.coeff i))
  · exact (Set.image_id B).symm ▸ hB
  · refine hb.2 fun i => ?_
    obtain ⟨C, hC⟩ := hR.isScalarlyBounded_smul _ (hb.1 hA) _ (Set.subset_univ _) (hb.1 hB) i
    refine ⟨C, ?_⟩
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact hC _ ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, rfl⟩

/-- The linear forms on the scalars of a degree. -/
def linearForms (p : ℤ) : Set (degreeZero (PowerSeries ℝ) p → ℝ) :=
  Set.range fun (f : PowerSeries ℝ →ₗ[ℝ] ℝ) a => f a.1

/-- **Series act smoothly.** The scalars with all their linear forms are no such algebra: the powers
of `ħ` are a bounded set of series, and their products with `1` are not bounded. -/
theorem not_isDifferentiable_scalars_linearForms :
    ¬IsDifferentiable (scalars (PowerSeries ℝ) Pt) fun _ => linearForms := fun h => by
  let := Module.compHom (((scalars (PowerSeries ℝ) Pt).obj ⊥).X 0) (algebraMap ℝ (PowerSeries ℝ))
  refine ConvenientAllForms.not_isScalarlyBounded_range linearIndependent_X_pow fun f => ?_
  obtain ⟨C, hC⟩ := (h.isDifferentiableSeriesModule ⊥ 0).isScalarlyBounded_smul _ isScalarlyBounded_X_pow
    {(scalars (PowerSeries ℝ) Pt).one} (Set.subset_univ _)
    (fun φ => ⟨_, by rintro _ rfl; exact le_rfl⟩) ⟨_, f, rfl⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨j, rfl⟩
  convert hC _ ⟨_, ⟨j, rfl⟩, _, rfl, rfl⟩ using 3
  exact (mul_one _).symm

/-- The forms separate the elements of the values: without forms the scalars are no such algebra. -/
theorem not_isDifferentiable_scalars_noForms :
    ¬IsDifferentiable (scalars (PowerSeries ℝ) Pt) fun _ _ => ∅ := fun h => by
  let := Module.compHom (((scalars (PowerSeries ℝ) Pt).obj ⊥).X 0) (algebraMap ℝ (PowerSeries ℝ))
  exact one_ne_zero (congrArg Subtype.val ((h.isDifferentiableSeriesModule ⊥ 0).eq_zero
    (scalars (PowerSeries ℝ) Pt).one trivial fun φ => φ.2.elim))

/-- Where `ħ` acts as zero these are the prefactorization algebras in complexes of convenient vector
spaces, with bounded differentials and products. -/
theorem isDifferentiable_restrictScalars_iff {X : Type} [TopologicalSpace X]
    (F : PrefactorizationAlgebra.{0} ℝ X)
    (P : ∀ (U : TopologicalSpace.Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) :
    IsDifferentiable (restrictScalars PowerSeries.constantCoeff F) P ↔
      (∀ U p, IsConvenientOn (fun φ : P U p => φ.1) Set.univ) ∧
      (∀ U p, IsScalarlyBoundedMap (fun φ : P U p => φ.1) (fun φ : P U (p + 1) => φ.1) Set.univ
        ((F.obj U).d p (p + 1))) ∧
      ∀ {U V W : TopologicalSpace.Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
        (hr : p + q = r) (A : Set ((F.obj U).X p)) (B : Set ((F.obj V).X q)),
        IsScalarlyBounded (fun φ : P U p => φ.1) A → IsScalarlyBounded (fun φ : P V q => φ.1) B →
          IsScalarlyBounded (fun φ : P W r => φ.1)
            (Set.image2 (fun a b => F.mul hU hV h hr a b) A B) := by
  have hm (U : TopologicalSpace.Opens X) (p : ℤ) : @Eq (Module ℝ ((F.obj U).X p))
      (Module.compHom (((restrictScalars (PowerSeries.constantCoeff (R := ℝ)) F).obj U).X p)
        (algebraMap ℝ (PowerSeries ℝ))) ((F.obj U).X p).isModule :=
    Module.ext' _ _ fun r (x : (F.obj U).X p) =>
      congrArg (fun c : ℝ => c • x) (PowerSeries.constantCoeff_C r)
  refine ⟨fun h => ⟨fun U p => ?_, h.isScalarlyBoundedMap_d, h.isScalarlyBounded_mul⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun U p => ?_, h2, fun {U W} h p B _ hB => ?_, h3⟩⟩
  · rw [← hm]
    exact @IsDifferentiableSeriesModule.toIsConvenientOn _ _ _ (_) (_) _ _
      (h.isDifferentiableSeriesModule U p)
  · have h4 := h1 U p
    rw [← hm] at h4
    refine @IsDifferentiableSeriesModule.mk _ _ _ (_) _ _ _ h4 (fun _ _ _ => trivial)
      (fun _ _ _ => rfl) fun A hA B _ hB φ => ?_
    obtain ⟨C, hC⟩ := hA 0
    obtain ⟨D, hD⟩ := hB φ
    refine ⟨C * D, ?_⟩
    rintro _ ⟨c, hc, b, hb, rfl⟩
    have e : φ.1 (PowerSeries.constantCoeff c • (show (F.obj U).X p from b)) =
      PowerSeries.constantCoeff c * φ.1 b := (h1 U p).map_smul φ _ b trivial
    refine (congrArg abs e).trans_le ?_
    rw [abs_mul]
    exact mul_le_mul (by simpa using hC c hc) (hD b hb) (abs_nonneg _)
      ((abs_nonneg _).trans (hC c hc))
  · have := h3 (U := ⊥) bot_le h disjoint_bot_left (zero_add p) {F.one} B
      (fun φ => ⟨|φ.1 F.one|, by simp⟩) hB
    rintro φ
    obtain ⟨C, hC⟩ := this φ
    refine ⟨C, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hC _ ⟨_, rfl, b, hb, F.one_mul h b⟩

/-- **Smooth differentials and products.** Real sequences with their coordinates, on which `ħ` acts
as zero, are one of these algebras with the zero differential and the product of the square zero
extension, and they are none when an unbounded map is added to the differential or the product. -/
theorem isDifferentiable_sequences_iff (α β : ℝ) :
    IsDifferentiable (restrictScalars PowerSeries.constantCoeff (SequenceAlgebra.algebra Pt α β))
      (fun _ => SequenceAlgebra.coordinates) ↔ α = 0 ∧ β = 0 := by
  refine (isDifferentiable_restrictScalars_iff (SequenceAlgebra.algebra Pt α β)
    fun _ => SequenceAlgebra.coordinates).trans ?_
  have hzero : ∀ {γ : ℝ}, (∃ C, ∀ n : ℕ, |γ * n| ≤ C) → γ = 0 := by
    rintro γ ⟨C, hC⟩
    by_contra h
    obtain ⟨m, hm⟩ := exists_nat_gt (C / |γ|)
    have := hC m
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ (abs_pos.2 h)] at hm
    linarith
  refine ⟨fun ⟨_, h2, h3⟩ => ⟨hzero ?_, hzero ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := (SequenceAlgebra.isScalarlyBounded_iff.1
      (h2 ⊥ 0 _ (Set.subset_univ _) SequenceAlgebra.isScalarlyBounded_peak)).2 0
    refine ⟨C, fun n => le_of_eq_of_le (congrArg abs ?_) (hC _ ⟨_, ⟨n, rfl⟩, rfl⟩).2⟩
    refine Eq.trans ?_ (congrArg (fun z : SequenceAlgebra.Ambient => z.2.2 0)
      (SequenceAlgebra.complex_d α 0 (SequenceAlgebra.peak n))).symm
    change _ = α * (SequenceAlgebra.total (SequenceAlgebra.peak n).1.2.1 * SequenceAlgebra.step 0)
    rw [SequenceAlgebra.total_peak, SequenceAlgebra.step_zero, mul_one]
  · obtain ⟨C, hC⟩ := (SequenceAlgebra.isScalarlyBounded_iff.1
      (h3 (U := ⊥) (V := ⊥) (W := ⊥) le_rfl le_rfl disjoint_bot_left (add_zero 0) _ _
        SequenceAlgebra.isScalarlyBounded_peak SequenceAlgebra.isScalarlyBounded_peak)).2 0
    refine ⟨C, fun n => le_of_eq_of_le (congrArg abs ?_) (hC _ ⟨_, ⟨n, rfl⟩, _, ⟨1, rfl⟩, rfl⟩).1⟩
    change _ = (SequenceAlgebra.product β (SequenceAlgebra.peak n).1 (SequenceAlgebra.peak 1).1).2.1 0
    rw [SequenceAlgebra.product_apply, SequenceAlgebra.total_peak, SequenceAlgebra.total_peak]
    simp [SequenceAlgebra.step_zero, SequenceAlgebra.peak_fst]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun U p => SequenceAlgebra.isConvenientOn_coordinates p, fun U p B _ hB => ?_,
      fun {U V W} hU hV h {p q r} hr A B hA hB => ?_⟩
    · have h0 : ∀ b : SequenceAlgebra.values p, Subtype.val (show SequenceAlgebra.values (p + 1) from
          (SequenceAlgebra.complex 0).d p (p + 1) b) = 0 := fun b =>
        (SequenceAlgebra.complex_d 0 p b).trans (by simp [SequenceAlgebra.differential])
      refine SequenceAlgebra.isScalarlyBounded_iff.2 ⟨⟨0, ?_⟩, fun i => ⟨0, ?_⟩⟩
      · rintro _ ⟨b, -, rfl⟩
        exact (congrArg (fun z : SequenceAlgebra.Ambient => |z.1|) (h0 b)).le.trans (by simp)
      · rintro _ ⟨b, -, rfl⟩
        exact ⟨(congrArg (fun z : SequenceAlgebra.Ambient => |z.2.1 i|) (h0 b)).le.trans (by simp),
          (congrArg (fun z : SequenceAlgebra.Ambient => |z.2.2 i|) (h0 b)).le.trans (by simp)⟩
    · obtain ⟨⟨C, hC⟩, hC'⟩ := SequenceAlgebra.isScalarlyBounded_iff.1 hA
      obtain ⟨⟨D, hD⟩, hD'⟩ := SequenceAlgebra.isScalarlyBounded_iff.1 hB
      refine SequenceAlgebra.isScalarlyBounded_iff.2 ⟨⟨C * D, ?_⟩, fun i => ?_⟩
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        change |a.1.1 * b.1.1| ≤ C * D
        rw [abs_mul]
        exact mul_le_mul (hC a ha) (hD b hb) (abs_nonneg _) ((abs_nonneg _).trans (hC a ha))
      · obtain ⟨C', hC'⟩ := hC' i
        obtain ⟨D', hD'⟩ := hD' i
        have key : ∀ x y z w : ℝ, |x| ≤ C → |y| ≤ D' → |z| ≤ D → |w| ≤ C' →
            |x * y + z * w| ≤ C * D' + D * C' := fun x y z w hx hy hz hw => by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
          · exact mul_le_mul hz hw (abs_nonneg _) ((abs_nonneg _).trans hz)
        refine ⟨C * D' + D * C', ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨?_, key _ _ _ _ (hC a ha) (hD' b hb).2 (hD b hb) (hC' a ha).2⟩
        convert key _ _ _ _ (hC a ha) (hD' b hb).1 (hD b hb) (hC' a ha).1 using 2
        change a.1.1 * b.1.2.1 i + b.1.1 * a.1.2.1 i + (0 * _ * _) * _ = _
        ring

end

end BVTheory.QuantumObservablesTests
