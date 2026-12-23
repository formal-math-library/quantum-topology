/-
An algebra of quantum observables: the free theory on a point.
-/
import Canon.FieldTheory.BV.Observables
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.FreePoint
import Canon.Lemmas.FieldTheory.BV.Koszul
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.Deformation
import Canon.Models.FieldTheory.SubmodulePrefactorization

/-!
# An algebra of quantum observables on a point

For the doublet on a point with zero interactions the observables of an open are the series in the
field, the antifield and `ħ` that do not depend on the scale.  With `ħ` times the BV Laplacian
they form a prefactorization algebra that is an algebra of quantum observables.

## Main results

* `BVTheory.FreePoint.isObservable_iff`: the observables.
* `BVTheory.FreePoint.observables_empty`: on the empty set only the series in `ħ` are left.
* `BVTheory.FreePoint.exists_isObservablesAlgebra`: an algebra of quantum observables.
-/

open scoped Manifold ContDiff Matrix Topology
open MeasureTheory Filter TopologicalSpace

noncomputable section

namespace BVTheory.FreePoint

open PointModel

/-- A linear functional vanishes at zero. -/
theorem apply_zero_of_isDistribution {k : ℕ} {F : Functional fields.bundle k} (hF : IsDistribution F) : F 0 = 0 := by
  simpa using hF.map_smul 0 0 (isAdmissible _ _)

/-- The zero kernel inserts nothing. -/
theorem insertKernel_zero {m : ℕ} (w : Kernel fields.bundle m) :
    insertKernel (0 : Kernel fields.bundle 2) w = 0 := by
  funext x α
  exact zero_mul _

/-- Without propagator there are no cross terms. -/
theorem seriesCross_zero_kernel {A B : Series fields.bundle} (hA : ∀ i k, IsDistribution (A i k))
    (hB : ∀ i k, IsDistribution (B i k)) : seriesCross (0 : Kernel fields.bundle 2) A B = 0 := by
  funext i m w
  simp only [seriesCross, Finset.sum_apply, jetCross, Pi.zero_apply]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
  simp only [castFunctional, crossContract, insertKernel_zero]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun π _ => ?_)
  simp only [tensor]
  refine (congrArg (A q.1 (1 + p.1.1)) (funext fun x => funext fun α => ?_)).trans
    (apply_zero_of_isDistribution (hA _ _))
  refine (congrArg (B q.2 (1 + p.1.2)) (funext fun y => funext fun β => ?_)).trans
    (apply_zero_of_isDistribution (hB _ _))
  simp [reindex, castKernel]

/-- Without propagator nothing is contracted. -/
theorem contract_zero_kernel {m : ℕ} {F : Functional fields.bundle (2 + m)} (hF : IsDistribution F) :
    contract (0 : Kernel fields.bundle 2) F = 0 := by
  funext w
  simp [contract, insertKernel_zero, apply_zero_of_isDistribution hF]

/-- Along the zero interaction and without propagator nothing flows. -/
theorem observableFlow_eq {O R : Series fields.bundle}
    (h : IsObservableFlow (0 : Kernel fields.bundle 2) (0 : Series fields.bundle) O R) : R = O := by
  obtain ⟨γ, η, h0, hint, hη0, hη1, hterms, hγ, hη⟩ := h
  have hd : ∀ i m (w : Kernel fields.bundle m) (t : ℝ), HasDerivAt (fun t => η t i m w) 0 t := by
    intro i m w t
    refine (hη i m w (isTestKernel _) t).congr_deriv ?_
    rw [seriesCross_zero_kernel (fun i k => (hint t).isDistribution i k)
      (fun i k => (hterms t i k).1)]
    cases i <;> simp [hbarShift, contract_zero_kernel (hterms t _ _).1]
  funext i m w
  rw [← hη1, ← hη0 i m w (isTestKernel _)]
  exact is_const_of_deriv_eq_zero (fun s => (hd i m w s).differentiableAt)
    (fun s => (hd i m w s).deriv) 1 0

/-- A cross term with the zero series vanishes. -/
theorem seriesCross_zero_series (K : Kernel fields.bundle 2) (A : Series fields.bundle) :
    seriesCross K (0 : Series fields.bundle) A = 0 := by
  funext i m w
  simp [seriesCross, jetCross, castFunctional, crossContract, tensor]

/-- A series of coefficients of observables flows to itself. -/
theorem isObservableFlow_self {O : Series fields.bundle}
    (h : ∀ i k, IsDistribution (O i k) ∧ IsSymmetric (O i k) ∧
      HasCompactSupportIn (O i k) Set.univ) :
    IsObservableFlow (0 : Kernel fields.bundle 2) (0 : Series fields.bundle) O O := by
  refine ⟨fun _ => 0, fun _ => O, rfl, fun t => quantisation.isInteraction zeroParametrix,
    fun _ _ _ _ => rfl, rfl, fun _ => h, fun i m _ w _ t => ?_, fun i m w _ t => ?_⟩
  · refine (hasDerivAt_const t _).congr_deriv ?_
    rw [seriesCross_zero_series]
    cases i <;> simp [hbarShift, contract]
  · refine (hasDerivAt_const t _).congr_deriv ?_
    rw [seriesCross_zero_series]
    cases i <;> simp [hbarShift, contract_zero_kernel (h _ _).1]

/-- The zero kernel joins any two scales. -/
theorem isPropagatorDifference_zero (Φ Ψ : Parametrix gauge) : IsPropagatorDifference Φ Ψ 0 :=
  ⟨(isTestKernel _).1, fun t _ => by simp [propagator_eq_zero, kernelIntegral_apply]⟩

/-- On the point every set of tuples lies in every neighbourhood of the diagonal. -/
theorem subset_diagonalNhd {k : ℕ} {W : Set (Fin k → Pt)} (hW : IsDiagonalNhd W)
    (S : Set (Fin k → Pt)) : S ⊆ W := fun x _ => by
  rw [show x = fun _ => 0 from Subsingleton.elim _ _]
  exact hW.2 0

/-- The observables: families that do not depend on the scale and whose coefficients are
symmetric functionals of the degree with compact support in the set. -/
theorem isObservable_iff {U : Set Pt} {d : ℤ} {O : quantisation.Family} :
    quantisation.IsObservable U d O ↔
      (∀ Φ, O Φ = O zeroParametrix) ∧ ∀ i k, O zeroParametrix i k ∈ observableTerms fields.bundle k U d := by
  constructor
  · intro h
    have hc : ∀ Φ, O Φ = O zeroParametrix := fun Φ =>
      observableFlow_eq (h.isObservableFlow zeroParametrix Φ 0 (isPropagatorDifference_zero _ _))
    refine ⟨hc, fun i k => ⟨h.isDistribution _ i k, ?_, h.isSymmetric _ i k, h.isOfDegree _ i k⟩⟩
    obtain ⟨C, hCU, hC, W, hW, hs⟩ := h.support i k
    exact ⟨C, hCU, hC, hs zeroParametrix (subset_diagonalNhd hW _)⟩
  · rintro ⟨hc, ht⟩
    refine ⟨isOpen_discrete _, fun Φ i k => ?_, fun Φ i k => ?_, fun Φ i k => ?_, fun Φ i k => ?_,
      fun Φ Ψ P hP => ?_, fun i k => ?_⟩
    · rw [hc Φ]; exact (ht i k).1
    · rw [hc Φ]; exact (ht i k).2.2.1
    · rw [hc Φ]; exact (ht i k).2.2.2
    · exact hasCompactSupportIn_univ _
    · obtain rfl := propagatorDifference_eq_zero hP
      rw [hc Φ, hc Ψ]
      exact isObservableFlow_self fun i k =>
        ⟨(ht i k).1, (ht i k).2.2.1, hasCompactSupportIn_univ _⟩
    · obtain ⟨C, hCU, hC, hs⟩ := (ht i k).2.1
      exact ⟨C, hCU, hC, Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, fun Φ _ => hc Φ ▸ hs⟩

/-- The differential at every scale is the BV Laplacian of the odd pairing times `ħ`. -/
theorem isObservableDifferential_iff {O O' : quantisation.Family}
    (hO : ∀ Φ i k, IsDistribution (O Φ i k)) :
    quantisation.IsObservableDifferential O O' ↔
      ∀ Φ, O' Φ = hbarShift (fun _ => bvLaplacian idKernel) (O Φ) := by
  have key : ∀ Φ i m (w : Kernel fields.bundle m),
      opDerivation theory.differential (O Φ i m) w +
        regularisedBracket idKernel (quantisation.interaction Φ) (O Φ) i m w +
          hbarShift (fun _ => bvLaplacian idKernel) (O Φ) i m w =
      hbarShift (fun _ => bvLaplacian idKernel) (O Φ) i m w := by
    intro Φ i m w
    have h1 : opDerivation (matOp (deg := ![0, 1]) 0) (O Φ i m) w = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [show applyAt 1 (matOp (deg := ![0, 1]) 0) j (parity w) = 0 by
          funext x α; simp [applyAt, matOp]]
        exact apply_zero_of_isDistribution (hO Φ i m)
    have h2 : regularisedBracket idKernel (0 : Series fields.bundle) (O Φ) i m w = 0 := by
      simp [regularisedBracket, seriesCross_zero_series]
    show opDerivation (matOp (deg := ![0, 1]) 0) (O Φ i m) w +
      regularisedBracket _ (0 : Series fields.bundle) _ i m w + _ = _
    rw [h1, h2, add_zero, zero_add]
  constructor
  · intro h Φ
    funext i m w
    exact (h Φ _ (((isRegularisedKernel_iff Φ _).2 rfl)) i m w (isTestKernel _)).trans (key Φ i m w)
  · intro h Φ K hK i m w _
    rw [(isRegularisedKernel_iff Φ K).1 hK, h Φ]
    exact (key Φ i m w).symm

/-- The array of the word `α`. -/
def word {k : ℕ} (α : Fin k → Fin 2) : Kernel fields.bundle k := fun _ β => if β = α then 1 else 0

/-- A linear functional on the point is given by its values on the words. -/
theorem eq_ofCoeff {k : ℕ} {F : Functional fields.bundle k}
    (hadd : ∀ s t, F (s + t) = F s + F t) (hsmul : ∀ (c : ℝ) s, F (c • s) = c * F s) :
    F = ofCoeff fun α => F (word α) := by
  let L : Kernel fields.bundle k →ₗ[ℝ] ℝ :=
    { toFun := F, map_add' := hadd, map_smul' := fun c s => hsmul c s }
  funext s
  have hs : s = ∑ α : Fin k → Fin 2, s (origin k) α • word α := by
    funext x β
    obtain rfl := Subsingleton.elim x (origin k)
    simp [Finset.sum_apply, word]
  show L s = ∑ α, L (word α) * s (origin k) α
  conv_lhs => rw [hs]
  simp [mul_comm]

/-- A distribution on the point is given by its values on the words. -/
theorem distribution_eq {k : ℕ} {F : Functional fields.bundle k} (hF : IsDistribution F) :
    F = ofCoeff fun α => F (word α) :=
  eq_ofCoeff (fun s t => hF.map_add s t (isAdmissible _ s) (isAdmissible _ t))
    fun c s => hF.map_smul c s (isAdmissible _ s)

/-- The degree of a word counts the antifields. -/
theorem wordDegree_eq {k : ℕ} (α : Fin k → Fin 2) :
    fields.bundle.wordDegree α = ((Finset.univ.filter fun i => α i = 1).card : ℤ) := by
  simp only [FieldBundle.wordDegree, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize α i = a
  fin_cases a <;> simp

/-- A symmetric functional is blind to words with two antifields. -/
theorem apply_word_eq_zero {k : ℕ} {F : Functional fields.bundle k} (hF : IsDistribution F)
    (hs : IsSymmetric F) {α : Fin k → Fin 2} {i j : Fin k} (hij : i < j) (hi : α i = 1)
    (hj : α j = 1) : F (word α) = 0 := by
  have hk : 2 ≤ k := by have := j.2; simp only [Fin.lt_def] at hij; omega
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  obtain ⟨π, hπa, hπb⟩ : ∃ π : Equiv.Perm (Fin k), π a = i ∧ π b = j := by
    have hne : j ≠ i := ne_of_gt hij
    refine ⟨Equiv.swap i j * Equiv.swap i (Equiv.swap a j b) * Equiv.swap a j, ?_, ?_⟩
    · have h1 : Equiv.swap a j b ≠ j := fun h => by
        have := (Equiv.swap a j).injective (h.trans (Equiv.swap_apply_left a j).symm)
        simp [a, b] at this
      simp [Equiv.swap_apply_of_ne_of_ne hne (Ne.symm h1)]
    · simp
  set β := α ∘ π with hβ
  have hαβ : β ∘ Equiv.swap a b = β := by
    funext l
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h h' <;> simp [*]
  have hsign : koszulSign (E := fields.bundle) (Equiv.swap a b) β = -1 := by
    rw [koszulSign, Finset.prod_eq_single a, Finset.prod_eq_single b]
    · simp [hβ, hπa, hπb, hi, hj, a, b, Fin.lt_def]
    · intro l _ hl
      refine if_neg fun h => hl ?_
      rcases eq_or_ne l a with rfl | hla
      · exact absurd h.1 (lt_irrefl _)
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hla hl] at h
        simp [a, b, Fin.lt_def, Fin.ext_iff] at h hla hl ⊢
        omega
    · simp
    · intro l _ hl
      refine Finset.prod_eq_one fun m _ => if_neg fun h => ?_
      obtain ⟨h1, h2⟩ := h
      rcases eq_or_ne l b with rfl | hlb
      · rw [Equiv.swap_apply_right] at h2
        simp [a, Fin.lt_def] at h2
      rw [Equiv.swap_apply_of_ne_of_ne hl hlb] at h2
      rcases eq_or_ne m a with rfl | hma
      · simp [a, Fin.lt_def] at h1
      rcases eq_or_ne m b with rfl | hmb
      · simp [a, b, Fin.lt_def, Fin.ext_iff] at h1 hl
        omega
      · rw [Equiv.swap_apply_of_ne_of_ne hma hmb] at h2
        exact lt_asymm h1 h2
    · simp
  have hz : F (word β) = 0 := by
    have hr : reindex (Equiv.swap a b) (word β) = (-1 : ℝ) • word β := by
      funext x γ
      simp only [reindex, word, Pi.smul_apply, smul_eq_mul]
      by_cases h : γ = β
      · subst h; simp [hαβ, hsign]
      · rw [if_neg fun h' => h ?_, if_neg h, mul_zero, mul_zero]
        have := congrArg (· ∘ Equiv.swap a b) h'
        simpa [Function.comp_assoc, hαβ, Function.comp_def] using this
    have := hs (Equiv.swap a b) (word β) (isTestKernel _)
    rw [hr, hF.map_smul _ _ (isAdmissible _ _)] at this
    linarith
  have hr : reindex π (word β) = koszulSign (E := fields.bundle) π α • word α := by
    funext x γ
    simp only [reindex, word, Pi.smul_apply, smul_eq_mul]
    by_cases h : γ = α
    · subst h; simp [hβ]
    · rw [if_neg fun h' => h (by
        have := congrArg (· ∘ π.symm) h'
        simpa [hβ, Function.comp_def] using this), if_neg h, mul_zero, mul_zero]
  have := hs π (word β) (isTestKernel _)
  rw [hr, hF.map_smul _ _ (isAdmissible _ _), hz, mul_eq_zero] at this
  refine this.resolve_left (Finset.prod_ne_zero_iff.2 fun l _ => Finset.prod_ne_zero_iff.2 fun m _ => ?_)
  split_ifs <;> simp [zpow_ne_zero]

/-- There are coefficients only in the degrees `0` and `-1`. -/
theorem term_eq_zero {k : ℕ} {U : Set Pt} {p : ℤ} (hp : 0 < p ∨ p < -1) {F : Functional fields.bundle k}
    (h : F ∈ observableTerms fields.bundle k U p) : F = 0 := by
  obtain ⟨hF, -, hs, hd⟩ := h
  funext s
  rw [distribution_eq hF]
  refine Finset.sum_eq_zero fun α _ => mul_eq_zero_of_left ?_ _
  by_cases hα : fields.bundle.wordDegree α + p = 0
  · rw [wordDegree_eq] at hα
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1
      (show 1 < (Finset.univ.filter fun l => α l = 1).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact apply_word_eq_zero hF hs h hi hj
    · exact apply_word_eq_zero hF hs h hj hi
  · exact hd _ (isTestKernel _) fun x β hβ => if_neg fun h => hα (by rw [← h]; exact hβ)

/-- On the empty set a coefficient of positive polynomial degree vanishes. -/
theorem term_eq_zero_of_empty {k : ℕ} (hk : 0 < k) {p : ℤ} {F : Functional fields.bundle k}
    (h : F ∈ observableTerms fields.bundle k (∅ : Set Pt) p) : F = 0 := by
  obtain ⟨hF, ⟨C, hC, -, hs⟩, -, -⟩ := h
  funext s
  refine hF.apply_of_disjoint s (isAdmissible _ _) (Set.disjoint_right.2 fun x hx => ?_)
  exact absurd (hC (hs hx ⟨0, hk⟩ trivial)) (Set.notMem_empty _)

/-- The constant `1` is a coefficient on every set. -/
theorem constantOne_mem (U : Set Pt) :
    constantOne (T := theory) ∈ observableTerms fields.bundle 0 U 0 := by
  refine ⟨?_, ⟨∅, Set.empty_subset _, isCompact_empty, fun _ _ i => i.elim0⟩, fun π s _ => ?_,
    fun s _ h => h _ _ (by simp [FieldBundle.wordDegree])⟩
  · have h : constantOne (T := theory) = ofCoeff fun _ => 1 := by
      funext s
      simp only [constantOne, ofCoeff, Fintype.sum_unique, one_mul]
      exact congrArg₂ s (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact h ▸ isDistribution_ofCoeff _
  · rw [Subsingleton.elim π 1, reindex_one]

/-! ### The observables as submodules -/

/-- The unit is an observable of degree zero on every set. -/
theorem isObservable_one (U : Set Pt) :
    quantisation.IsObservable U 0 (QuantumSeries.one gauge).family := by
  refine isObservable_iff.2 ⟨fun Φ => ?_, fun i k => ?_⟩
  · funext i k
    rcases i with _ | i <;> rcases k with _ | k <;> rfl
  · rcases i with _ | i <;> rcases k with _ | k
    · exact constantOne_mem U
    all_goals exact zero_mem _

/-- The observables of an open in a degree as a submodule over `ℝ[[ħ]]`. -/
def obs (U : Opens Pt) (p : ℤ) : Submodule (PowerSeries ℝ) (QuantumSeries gauge) where
  carrier := {O | quantisation.IsObservable U p O.family}
  zero_mem' := isObservable_iff.2 ⟨fun _ => rfl, fun _ _ => zero_mem _⟩
  add_mem' {O O'} h h' := by
    obtain ⟨hc, ht⟩ := isObservable_iff.1 h
    obtain ⟨hc', ht'⟩ := isObservable_iff.1 h'
    exact isObservable_iff.2 ⟨fun Φ => funext fun i => funext fun k =>
      congrArg₂ (· + ·) (congrFun (congrFun (hc Φ) i) k) (congrFun (congrFun (hc' Φ) i) k),
      fun i k => add_mem (ht i k) (ht' i k)⟩
  smul_mem' c O h := by
    obtain ⟨hc, ht⟩ := isObservable_iff.1 h
    refine isObservable_iff.2 ⟨fun Φ => ?_, fun i k => ?_⟩
    · show seriesSMul c (O.family Φ) = seriesSMul c (O.family zeroParametrix)
      rw [hc Φ]
    · show (seriesSMul c (O.family zeroParametrix)) i k ∈ _
      simp only [seriesSMul, Finset.sum_apply, Pi.smul_apply]
      exact sum_mem fun q _ => Submodule.smul_mem _ _ (ht q.2 k)

/-- The value on the constant: the series in `ħ` of an observable on the empty set. -/
def eps : QuantumSeries gauge →ₗ[PowerSeries ℝ] PowerSeries ℝ where
  toFun O := PowerSeries.mk fun i => O (i, 0) zeroParametrix fun _ _ => 1
  map_add' O O' := by ext i; simp; rfl
  map_smul' c O := by
    ext i
    simp [QuantumSeries.smul_apply]

/-- The unit has value `1`. -/
theorem eps_one : eps (QuantumSeries.one gauge) = 1 := by
  ext i
  rcases i with _ | i <;> simp [eps, QuantumSeries.one, constantOne]

/-- On the empty set there are only multiples of the unit, in degree zero. -/
theorem eq_scalar {p : ℤ} {O : QuantumSeries gauge}
    (h : quantisation.IsObservable ∅ p O.family) :
    O = eps O • QuantumSeries.one gauge ∧ (p ≠ 0 → O = 0) := by
  obtain ⟨hc, ht⟩ := isObservable_iff.1 h
  have hval : ∀ i (Φ : Parametrix gauge) (s : Kernel fields.bundle 0),
      O (i, 0) Φ s = s (origin 0) Fin.elim0 * O (i, 0) zeroParametrix fun _ _ => 1 := by
    intro i Φ s
    have hs : s = s (origin 0) Fin.elim0 • ((fun _ _ => 1) : Kernel fields.bundle 0) := by
      funext x α
      rw [Subsingleton.elim x (origin 0), Subsingleton.elim α Fin.elim0]
      simp
    rw [show O (i, 0) Φ = O (i, 0) zeroParametrix from congrFun (congrFun (hc Φ) i) 0]
    conv_lhs => rw [hs]
    exact (ht i 0).1.map_smul _ _ (isAdmissible _ _)
  have hz : ∀ i k (Φ : Parametrix gauge), O (i, k + 1) Φ = 0 := fun i k Φ => by
    rw [show O (i, k + 1) Φ = O (i, k + 1) zeroParametrix from congrFun (congrFun (hc Φ) i) (k + 1)]
    exact term_eq_zero_of_empty k.succ_pos (ht i (k + 1))
  refine ⟨?_, fun hp => ?_⟩
  · funext a Φ s
    obtain ⟨i, k⟩ := a
    rw [QuantumSeries.smul_apply]
    rcases k with _ | k
    · have : (PowerSeries.mk fun j => QuantumSeries.one gauge (j, 0) Φ s) =
          PowerSeries.C (s (origin 0) Fin.elim0) := by
        ext j
        rcases j with _ | j
        · simp [QuantumSeries.one, constantOne]
          exact congrFun (congrArg s (Subsingleton.elim _ _)) _
        · simp [QuantumSeries.one]
      rw [this, PowerSeries.coeff_mul_C, hval]
      simp [eps, mul_comm]
    · have : (PowerSeries.mk fun j => QuantumSeries.one gauge (j, k + 1) Φ s) = 0 := by
        ext j
        rcases j with _ | j <;> simp [QuantumSeries.one]
      simp [this, hz]
  · funext a Φ s
    obtain ⟨i, k⟩ := a
    rcases k with _ | k
    · rw [hval]
      exact mul_eq_zero_of_right _ ((ht i 0).2.2.2 (fun _ _ => 1) (isTestKernel _) fun x α hα =>
        absurd (by simpa [FieldBundle.wordDegree] using hα) hp)
    · rw [hz]
      rfl

/-- On the empty set the observables are exactly the series in `ħ`. -/
theorem observables_empty :
    {O : QuantumSeries gauge | quantisation.IsObservable ∅ 0 O.family} =
      Set.range fun c : PowerSeries ℝ => c • QuantumSeries.one gauge := by
  ext O
  refine ⟨fun h => ⟨eps O, (eq_scalar h).1.symm⟩, ?_⟩
  rintro ⟨c, rfl⟩
  exact (obs ⊥ 0).smul_mem c (isObservable_one _)

/-! ### The differential and the product -/

/-- The value of `ħ` times the BV Laplacian. -/
theorem hbarShift_family (O : QuantumSeries gauge) (i k : ℕ) (Φ : Parametrix gauge)
    (s : Kernel fields.bundle k) :
    hbarShift (fun _ => bvLaplacian idKernel) (O.family Φ) i k s =
      PowerSeries.coeff i (PowerSeries.X * (PowerSeries.C (-(1 / 2 : ℝ)) *
        PowerSeries.mk fun j => O (j, 2 + k) Φ (insertKernel idKernel (parity s)))) := by
  rcases i with _ | i
  · simp [hbarShift]
  · simp [hbarShift, bvLaplacian, contract, QuantumSeries.family]

/-- `ħ` times the BV Laplacian at every scale. -/
def laplaceSeries (O : QuantumSeries gauge) : QuantumSeries gauge :=
  fun a Φ => hbarShift (fun _ => bvLaplacian idKernel) (O.family Φ) a.1 a.2

/-- `ħ` times the BV Laplacian. -/
def laplacian : QuantumSeries gauge →ₗ[PowerSeries ℝ] QuantumSeries gauge where
  toFun := laplaceSeries
  map_add' O O' := by
    funext a Φ s
    show hbarShift _ ((O + O').family Φ) a.1 a.2 s =
      hbarShift _ (O.family Φ) a.1 a.2 s + hbarShift _ (O'.family Φ) a.1 a.2 s
    simp only [hbarShift_family]
    rw [← map_add, ← mul_add, ← mul_add]
    rfl
  map_smul' c O := by
    funext a Φ s
    rw [RingHom.id_apply, QuantumSeries.smul_apply]
    simp only [laplaceSeries, hbarShift_family, QuantumSeries.smul_apply]
    congr 1
    rw [show (PowerSeries.mk fun j => PowerSeries.coeff j (c * PowerSeries.mk fun i =>
      O (i, 2 + a.2) Φ (insertKernel idKernel (parity s)))) = c * PowerSeries.mk fun i =>
      O (i, 2 + a.2) Φ (insertKernel idKernel (parity s)) by ext; simp]
    rw [show (PowerSeries.mk fun j => PowerSeries.coeff j (PowerSeries.X *
      (PowerSeries.C (-(1 / 2 : ℝ)) * PowerSeries.mk fun i =>
        O (i, 2 + a.2) Φ (insertKernel idKernel (parity s))))) = PowerSeries.X *
      (PowerSeries.C (-(1 / 2 : ℝ)) * PowerSeries.mk fun i =>
        O (i, 2 + a.2) Φ (insertKernel idKernel (parity s))) by ext; simp]
    ring

/-- The unit has one coefficient. -/
theorem one_apply_ne {a : ℕ × ℕ} (ha : a ≠ (0, 0)) (Φ : Parametrix gauge)
    (s : Kernel fields.bundle a.2) : QuantumSeries.one gauge a Φ s = 0 := by
  obtain ⟨_ | i, _ | k⟩ := a <;> first | rfl | exact absurd rfl ha

/-- The Laplacian kills the unit. -/
theorem laplacian_one : laplacian (QuantumSeries.one gauge) = 0 := by
  funext a Φ s
  show hbarShift _ _ a.1 a.2 s = 0
  rw [hbarShift_family, show (PowerSeries.mk fun j =>
    QuantumSeries.one gauge (j, 2 + a.2) Φ (insertKernel idKernel (parity s))) = 0 by
      ext j
      rw [PowerSeries.coeff_mk, map_zero]
      exact one_apply_ne (a := (j, 2 + a.2)) (by simp) Φ _]
  simp

/-- The odd pairing lives on the two mixed words. -/
theorem idKernel_eq_zero {a : Fin 2 → Fin 2} (ha : ¬(a = ![0, 1] ∨ a = ![1, 0]))
    (x : Fin 2 → Pt) : idKernel x a = 0 := by
  obtain ⟨a₀, a₁, rfl⟩ : ∃ a₀ a₁, a = ![a₀, a₁] :=
    ⟨a 0, a 1, by funext i; fin_cases i <;> rfl⟩
  fin_cases a₀ <;> fin_cases a₁ <;> simp [idKernel] at ha ⊢

/-- The BV Laplacian of a coefficient of degree `p` has degree `p + 1`. -/
theorem bvLaplacian_mem {k : ℕ} {U : Opens Pt} {p : ℤ} {F : Functional fields.bundle (2 + k)}
    (h : F ∈ observableTerms fields.bundle (2 + k) (U : Set Pt) p) :
    bvLaplacian idKernel F ∈ observableTerms fields.bundle k (U : Set Pt) (p + 1) := by
  obtain ⟨hF, hU, hs, hd⟩ := h
  refine ⟨?_, ?_, fun π w _ => ?_, fun w _ hw => ?_⟩
  · rw [eq_ofCoeff (F := bvLaplacian idKernel F) (fun s t => ?_) fun c s => ?_]
    · exact isDistribution_ofCoeff _
    · simp only [bvLaplacian, contract]
      rw [show insertKernel idKernel (parity (s + t)) =
        insertKernel idKernel (parity s) + insertKernel idKernel (parity t) by
          funext x α; simp [insertKernel, parity]; ring,
        hF.map_add _ _ (isAdmissible _ _) (isAdmissible _ _)]
      ring
    · simp only [bvLaplacian, contract]
      rw [show insertKernel idKernel (parity (c • s)) = c • insertKernel idKernel (parity s) by
          funext x α; simp [insertKernel, parity]; ring,
        hF.map_smul _ _ (isAdmissible _ _)]
      ring
  · rcases em ((0 : Pt) ∈ U) with h0 | h0
    · exact ⟨U, subset_rfl, (Set.toFinite _).isCompact,
        fun x _ i _ => by rwa [Subsingleton.elim (x i) 0]⟩
    · obtain ⟨C, hC, hCc, hsupp⟩ := hU
      refine ⟨∅, Set.empty_subset _, isCompact_empty, fun x hx => ?_⟩
      obtain ⟨t, -, -, ht⟩ := hx Set.univ isOpen_univ trivial
      refine absurd ?_ ht
      simp only [bvLaplacian, contract, neg_eq_zero]
      refine mul_eq_zero_of_right _ (hF.apply_of_disjoint _ (isAdmissible _ _)
        (Set.disjoint_right.2 fun y hy => ?_))
      exact absurd (Subsingleton.elim (y ⟨0, by omega⟩) 0 ▸ hC (hsupp hy ⟨0, by omega⟩ trivial)) h0
  · simp only [bvLaplacian, contract]
    rw [show insertKernel idKernel (parity (reindex π w)) =
      reindex (blockPerm 1 π) (insertKernel idKernel (parity w)) by
        funext x α
        obtain ⟨a, b, rfl⟩ : ∃ a b, α = Fin.append a b :=
          ⟨_, _, (Fin.append_castAdd_natAdd (f := α)).symm⟩
        obtain ⟨y, z, rfl⟩ : ∃ y z, x = Fin.append y z :=
          ⟨_, _, (Fin.append_castAdd_natAdd (f := x)).symm⟩
        have hL : ∀ {A : Type} (a : Fin 2 → A) (b : Fin k → A),
            Fin.append a b ∘ Fin.castAdd k = a := fun a b => funext fun i => Fin.append_left a b i
        have hR : ∀ {A : Type} (a : Fin 2 → A) (b : Fin k → A),
            Fin.append a b ∘ Fin.natAdd 2 = b := fun a b => funext fun i => Fin.append_right a b i
        simp only [insertKernel, parity, reindex, append_comp_blockPerm, hL, hR,
          Equiv.Perm.coe_one, Function.comp_id]
        rw [show fields.bundle.wordDegree (b ∘ π) = fields.bundle.wordDegree b from wordDegree_comp_perm b π,
          show koszulSign (E := fields.bundle) (blockPerm 1 π) (Fin.append a b) = koszulSign π b from
            (koszulSign_blockPerm 1 π a b).trans (by rw [koszulSign_one, one_mul])]
        ring,
      hs _ _ (isTestKernel _)]
  · simp only [bvLaplacian, contract]
    rw [hd _ (isTestKernel _) fun x α hα => ?_]
    · simp
    obtain ⟨a, b, rfl⟩ : ∃ a b, α = Fin.append a b :=
      ⟨_, _, (Fin.append_castAdd_natAdd (f := α)).symm⟩
    rw [wordDegree_append] at hα
    by_cases ha : a = ![0, 1] ∨ a = ![1, 0]
    · have hb : fields.bundle.wordDegree b + (p + 1) = 0 := by
        rcases ha with rfl | rfl <;>
          simp [FieldBundle.wordDegree, Fin.sum_univ_two] at hα ⊢ <;> omega
      simp [insertKernel, parity, Function.comp_def, hw _ b hb]
    · simp [insertKernel, Function.comp_def, idKernel_eq_zero ha]

/-- The Laplacian raises the degree by one. -/
theorem laplacian_mem {U : Opens Pt} {p : ℤ} {O : QuantumSeries gauge} (h : O ∈ obs U p) :
    laplacian O ∈ obs U (p + 1) := by
  obtain ⟨hc, ht⟩ := isObservable_iff.1 h
  refine isObservable_iff.2 ⟨fun Φ => funext fun i => funext fun k => ?_, fun i k => ?_⟩
  · show hbarShift _ (O.family Φ) i k = hbarShift _ (O.family zeroParametrix) i k
    rw [hc Φ]
  · rcases i with _ | i
    · exact zero_mem _
    · exact bvLaplacian_mem (ht i (2 + k))

/-- Nothing lives in the other degrees. -/
theorem obs_eq_zero {U : Opens Pt} {p : ℤ} (hp : 0 < p ∨ p < -1) {O : QuantumSeries gauge}
    (h : O ∈ obs U p) : O = 0 := by
  obtain ⟨hc, ht⟩ := isObservable_iff.1 h
  funext a Φ
  exact (congrFun (congrFun (hc Φ) a.1) a.2).trans (term_eq_zero hp (ht a.1 a.2))

/-- An open of the point is empty or the whole. -/
theorem eq_bot_or_eq_top (U : Opens Pt) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : (0 : Pt) ∈ U
  · exact Or.inr (eq_top_iff.2 fun x _ => by rwa [Subsingleton.elim x 0])
  · exact Or.inl (eq_bot_iff.2 fun x hx => absurd (Subsingleton.elim x 0 ▸ hx) h)

/-- Of two disjoint opens of the point one is empty. -/
theorem bot_of_disjoint {U V : Opens Pt} (h : Disjoint U V) : U = ⊥ ∨ V = ⊥ :=
  (eq_bot_or_eq_top U).imp_right fun hU => by simpa [hU] using h

/-- The Laplacian kills the series in `ħ`. -/
theorem laplacian_scalar (c : PowerSeries ℝ) : laplacian (c • QuantumSeries.one gauge) = 0 := by
  rw [map_smul, laplacian_one, smul_zero]

/-- The product: series in `ħ` act as scalars, and what is left multiplies to zero. -/
def product :
    QuantumSeries gauge →ₗ[PowerSeries ℝ] QuantumSeries gauge →ₗ[PowerSeries ℝ]
      QuantumSeries gauge :=
  LinearMap.mk₂ _ (fun O O' => eps O • O' + eps O' • O - (eps O * eps O') • QuantumSeries.one gauge)
    (fun a a' b => by simp only [map_add, add_mul, add_smul, smul_add]; abel)
    (fun c a b => by
      simp only [map_smul, smul_eq_mul, smul_sub, smul_add, smul_smul]
      rw [mul_comm (eps b) c, mul_assoc])
    (fun a b b' => by simp only [map_add, mul_add, add_smul, smul_add]; abel)
    (fun c a b => by
      simp only [map_smul, smul_eq_mul, smul_sub, smul_add, smul_smul]
      rw [mul_comm (eps a) c, mul_left_comm (eps a) c])

theorem product_apply (O O' : QuantumSeries gauge) :
    product O O' = eps O • O' + eps O' • O - (eps O * eps O') • QuantumSeries.one gauge :=
  rfl

theorem product_comm (O O' : QuantumSeries gauge) : product O O' = product O' O := by
  rw [product_apply, product_apply, mul_comm]
  abel

theorem eps_product (O O' : QuantumSeries gauge) : eps (product O O') = eps O * eps O' := by
  simp only [product_apply, map_add, map_sub, map_smul, eps_one, smul_eq_mul, mul_one]
  ring

theorem scalar_product (c : PowerSeries ℝ) (O : QuantumSeries gauge) :
    product (c • QuantumSeries.one gauge) O = c • O := by
  simp [product_apply, eps_one]

theorem product_scalar (c : PowerSeries ℝ) (O : QuantumSeries gauge) :
    product O (c • QuantumSeries.one gauge) = c • O := by
  rw [product_comm, scalar_product]

/-- An element of the empty set is a multiple of the unit in degree zero, or zero. -/
theorem bot_cases {p : ℤ} {O : QuantumSeries gauge} (h : O ∈ obs ⊥ p) :
    ∃ c : PowerSeries ℝ, O = c • QuantumSeries.one gauge ∧ (p = 0 ∨ O = 0) := by
  have h' : quantisation.IsObservable ∅ p O.family := by rw [← Opens.coe_bot]; exact h
  exact ⟨eps O, (eq_scalar h').1, (em (p = 0)).imp_right (eq_scalar h').2⟩

theorem obs_mono {U V : Opens Pt} (h : U ≤ V) (p : ℤ) : obs U p ≤ obs V p := fun O hO => by
  obtain ⟨hc, ht⟩ := isObservable_iff.1 hO
  exact isObservable_iff.2 ⟨hc, fun i k => observableTerms_mono h (ht i k)⟩

/-- The observables of the doublet as data of a prefactorization algebra. -/
def data : PrefactorizationAlgebra.SubmoduleData (PowerSeries ℝ) Pt where
  E := QuantumSeries gauge
  S := obs
  δ := laplacian
  m := product
  one := QuantumSeries.one gauge
  mono := obs_mono
  δ_mem {U p q} hq x hx := hq ▸ laplacian_mem hx
  δ_δ {U p x} hx := by
    by_cases hp : p < -1
    · simp [obs_eq_zero (Or.inr hp) hx]
    · exact obs_eq_zero (Or.inl (by omega : (0 : ℤ) < p + 1 + 1)) (laplacian_mem (laplacian_mem hx))
  m_mem {U V W} hU hV h {p q r} hr {x y} hx hy := by
    rcases bot_of_disjoint h with rfl | rfl
    · obtain ⟨c, rfl, rfl | h0⟩ := bot_cases hx
      · rw [scalar_product]
        exact (zero_add q).symm.trans hr ▸ (obs W q).smul_mem c (obs_mono hV q hy)
      · simp [h0]
    · obtain ⟨c, rfl, rfl | h0⟩ := bot_cases hy
      · rw [product_scalar]
        exact (add_zero p).symm.trans hr ▸ (obs W p).smul_mem c (obs_mono hU p hx)
      · simp [h0]
  one_mem := isObservable_one _
  leibniz {U V} h {p q x y} hx hy := by
    rcases bot_of_disjoint h with rfl | rfl
    · obtain ⟨c, rfl, rfl | h0⟩ := bot_cases hx
      · rw [scalar_product, laplacian_scalar, map_zero, LinearMap.zero_apply, zero_add,
          Int.negOnePow_zero, one_smul, scalar_product, map_smul]
      · simp [h0]
    · obtain ⟨c, rfl, rfl | h0⟩ := bot_cases hy
      · rw [product_scalar, laplacian_scalar, (product x).map_zero, smul_zero, add_zero,
          product_scalar, map_smul]
      · simp [h0]
  comm {U V} h {p q x y} hx hy := by
    rcases bot_of_disjoint h with rfl | rfl
    · obtain ⟨c, rfl, rfl | h0⟩ := bot_cases hx
      · rw [scalar_product, product_scalar]; simp
      · simp [h0]
    · obtain ⟨c, rfl, rfl | h0⟩ := bot_cases hy
      · rw [scalar_product, product_scalar]; simp
      · simp [h0]
  assoc {U V W} _ _ _ {p q r x y z} _ _ _ := by
    rw [product_apply (product x y), product_apply x (product y z), eps_product, eps_product,
      product_apply, product_apply]
    simp only [smul_add, smul_sub, smul_smul]
    rw [mul_comm (eps z) (eps x), mul_comm (eps z) (eps y), mul_comm (eps z) (eps x * eps y),
      mul_assoc (eps x) (eps y) (eps z)]
    abel
  one_m {U p x} _ := by simpa using scalar_product 1 x

theorem shuffles_zero_left (m : ℕ) : shuffles 0 m = {1} := by
  ext π
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    have h' : StrictMono π.symm := fun i j hij => by
      have h2 := h (show (⟨i, by omega⟩ : Fin m) < ⟨j, by omega⟩ from hij)
      have hi : ∀ i : Fin (0 + m), Fin.natAdd 0 (⟨i, by omega⟩ : Fin m) = i := fun i =>
        Fin.ext (zero_add (i : ℕ))
      simp only [Function.comp_apply, hi] at h2
      exact h2
    refine Equiv.ext fun i => ?_
    have e := Subsingleton.elim (h'.orderIsoOfSurjective _ π.symm.surjective) (OrderIso.refl _)
    have := congrArg (fun f : Fin (0 + m) ≃o Fin (0 + m) => f (π i)) e
    simp at this
    exact this.symm
  · rintro rfl
    refine ⟨Subsingleton.strictMono _, fun i j hij => ?_⟩
    show (Fin.natAdd 0 i : ℕ) < Fin.natAdd 0 j
    simpa [Fin.val_natAdd] using hij

theorem shuffles_zero_right (m : ℕ) : shuffles m 0 = {1} := by
  ext π
  simp only [shuffles, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    have h' : StrictMono π.symm := fun i j hij =>
      h (show (⟨i, i.2⟩ : Fin m) < ⟨j, j.2⟩ from hij)
    have e := Subsingleton.elim (h'.orderIsoOfSurjective _ π.symm.surjective) (OrderIso.refl _)
    refine Equiv.ext fun i => ?_
    have := congrArg (fun f : Fin (m + 0) ≃o Fin (m + 0) => f (π i)) e
    simp at this
    exact this.symm
  · rintro rfl
    exact ⟨fun i j hij => hij, Subsingleton.strictMono _⟩

/-- A functional times a constant, in either order. -/
theorem shuffleProduct_constant {m : ℕ} {F : Functional fields.bundle m} (hF : IsDistribution F)
    (a : ℝ) (w : Kernel fields.bundle m) :
    castFunctional (zero_add m) (shuffleProduct (a • constantOne (T := theory)) F) w = a * F w ∧
      castFunctional (add_zero m) (shuffleProduct F (a • constantOne (T := theory))) w = a * F w := by
  constructor
  · simp only [castFunctional, shuffleProduct, shuffles_zero_left, Finset.sum_singleton,
      reindex_one, tensor, Pi.smul_apply, constantOne, smul_eq_mul]
    congr 2
    funext y β
    simp [castKernel, FieldBundle.wordDegree, Fin.elim0_append, Function.comp_def]
  · simp only [castFunctional, shuffleProduct, shuffles_zero_right, Finset.sum_singleton,
      reindex_one, tensor, Pi.smul_apply, constantOne, smul_eq_mul]
    rw [← hF.map_smul a w (isAdmissible _ _)]
    congr 1
    funext x α
    simp [castKernel, FieldBundle.wordDegree, Fin.append_elim0]

theorem shuffleProduct_zero {k l : ℕ} (F : Functional fields.bundle k) (G : Functional fields.bundle l)
    (h : F = 0 ∨ G = 0 ∧ IsDistribution F) : shuffleProduct F G = 0 := by
  funext s
  refine Finset.sum_eq_zero fun π _ => ?_
  rcases h with rfl | ⟨rfl, hF⟩
  · rfl
  · exact apply_zero_of_isDistribution hF

/-- The coefficients of a multiple of the unit. -/
theorem scalar_family (c : PowerSeries ℝ) (Φ : Parametrix gauge) (i : ℕ) :
    (c • QuantumSeries.one gauge).family Φ i 0 = PowerSeries.coeff i c • constantOne (T := theory) ∧
      ∀ k, (c • QuantumSeries.one gauge).family Φ i (k + 1) = 0 := by
  refine ⟨funext fun s => ?_, fun k => funext fun s => ?_⟩
  · show (c • QuantumSeries.one gauge) (i, 0) Φ s = _
    have : (PowerSeries.mk fun j => QuantumSeries.one gauge (j, 0) Φ s) =
        PowerSeries.C (constantOne (T := theory) s) := by
      ext j
      rcases j with _ | j <;> simp [QuantumSeries.one, PowerSeries.coeff_C]
    rw [QuantumSeries.smul_apply, this, PowerSeries.coeff_mul_C]
    rfl
  · show (c • QuantumSeries.one gauge) (i, k + 1) Φ s = 0
    have : (PowerSeries.mk fun j => QuantumSeries.one gauge (j, k + 1) Φ s) = 0 := by
      ext j
      rcases j with _ | j <;> simp [QuantumSeries.one]
    rw [QuantumSeries.smul_apply, this, mul_zero, map_zero]

/-- The product with a series in `ħ` at a scale is multiplication by it. -/
theorem seriesMul_scalar (c : PowerSeries ℝ) {O : QuantumSeries gauge} (Φ : Parametrix gauge)
    (hO : ∀ i k, IsDistribution (O.family Φ i k)) :
    seriesMul ((c • QuantumSeries.one gauge).family Φ) (O.family Φ) = (c • O).family Φ ∧
      seriesMul (O.family Φ) ((c • QuantumSeries.one gauge).family Φ) = (c • O).family Φ := by
  have hR : ∀ i m (w : Kernel fields.bundle m), (c • O).family Φ i m w =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, PowerSeries.coeff q.1 c * O.family Φ q.2 m w := fun i m w => by
    show (c • O) (i, m) Φ w = _
    simp [QuantumSeries.smul_apply, PowerSeries.coeff_mul, QuantumSeries.family]
  constructor <;> funext i m w <;>
    simp only [seriesMul, Finset.sum_apply, jetMul, hR]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single ⟨(0, m), by simp⟩]
    · rw [(scalar_family c Φ q.1).1]
      exact (shuffleProduct_constant (hO q.2 m) _ w).1
    · intro p _ hp
      obtain ⟨k, hk⟩ : ∃ k, p.1.1 = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hp <| by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
        exact Subtype.ext (Prod.ext h0 (show p.1.2 = m by omega))
      simp only [castFunctional]
      rw [shuffleProduct_zero _ _ (Or.inl (by rw [hk]; exact (scalar_family c Φ q.1).2 k))]
      rfl
    · simp
  · conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single ⟨(m, 0), by simp⟩]
    · show castFunctional _ (shuffleProduct (O.family Φ q.1 m) _) w = _
      rw [(scalar_family c Φ q.2).1]
      exact (shuffleProduct_constant (hO q.1 m) _ w).2
    · intro p _ hp
      obtain ⟨k, hk⟩ : ∃ k, p.1.2 = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hp <| by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
        exact Subtype.ext (Prod.ext (show p.1.1 = m by omega) h0)
      simp only [castFunctional]
      rw [shuffleProduct_zero _ _ (Or.inr ⟨by rw [hk]; exact (scalar_family c Φ q.2).2 k, hO _ _⟩)]
      rfl
    · simp

/-- The observables of the doublet form an algebra of observables. -/
theorem isObservablesAlgebra_data :
    quantisation.IsObservablesAlgebra data.algebra (fun U p => (obs U p).subtype)
      (fun O O' => product O O') laplacian where
  injective U p := Subtype.val_injective
  range_eq U p := Subtype.range_coe
  map_extend h p a := rfl
  map_d U p a := data.complex_d U p a
  map_mul := by intros; rfl
  map_one := rfl
  isObservableOperations := ⟨fun U p O hO =>
      (isObservableDifferential_iff fun Φ i k => hO.isDistribution Φ i k).2 fun Φ => rfl,
    fun U U' h p q O hO O' hO' Φ i m => by
      refine ⟨Set.univ, ⟨isOpen_univ, fun _ => trivial⟩, ⟨zeroParametrix, fun _ _ => trivial⟩,
        fun Ψ _ => ?_⟩
      have hc : ∀ {V : Opens Pt} {r : ℤ} {A : QuantumSeries gauge},
          quantisation.IsObservable V r A.family → A.family Ψ = A.family Φ := fun hA =>
        ((isObservable_iff.1 hA).1 Ψ).trans ((isObservable_iff.1 hA).1 Φ).symm
      obtain ⟨V, r, hR⟩ : ∃ V r, product O O' ∈ obs V r ∧
          seriesMul (O.family Ψ) (O'.family Ψ) = (product O O').family Φ := by
        rw [hc hO, hc hO']
        rcases bot_of_disjoint h with rfl | rfl
        · obtain ⟨c, rfl, -⟩ := bot_cases hO
          rw [(seriesMul_scalar c Φ fun i k => hO'.isDistribution Φ i k).1, scalar_product]
          exact ⟨U', q, (obs U' q).smul_mem c hO', rfl⟩
        · obtain ⟨c, rfl, -⟩ := bot_cases hO'
          rw [(seriesMul_scalar c Φ fun i k => hO.isDistribution Φ i k).2, product_scalar]
          exact ⟨U, p, (obs U p).smul_mem c hO, rfl⟩
      have hmem : quantisation.IsObservable V r (product O O').family := hR.1
      refine ⟨⟨0, (product O O').family Φ, isPropagatorDifference_zero _ _, hR.2.symm ▸
        isObservableFlow_self fun i k => ⟨hmem.isDistribution Φ i k, hmem.isSymmetric Φ i k,
          hasCompactSupportIn_univ _⟩⟩, fun P hP R hflow w _ => ?_⟩
      obtain rfl := propagatorDifference_eq_zero hP
      rw [observableFlow_eq hflow, hR.2]⟩

/-- The free theory on a point has an algebra of quantum observables. -/
theorem exists_isObservablesAlgebra :
    ∃ (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) Pt)
      (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries gauge)
      (mul : QuantumSeries gauge → QuantumSeries gauge → QuantumSeries gauge)
      (d : QuantumSeries gauge → QuantumSeries gauge),
      quantisation.IsObservablesAlgebra F e mul d :=
  ⟨_, _, _, _, isObservablesAlgebra_data⟩

end BVTheory.FreePoint
