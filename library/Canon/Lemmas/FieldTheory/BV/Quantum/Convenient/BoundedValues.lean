/-
Pointwise bounds for the terms of the differential.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.CrossKernel

/-!
# Pointwise bounds

A family of series with common compact supports in each coefficient that is bounded on each test
kernel is bounded on each smooth array, so cross terms with an interaction, contractions and the
derivation of a field operator are bounded on it: each is a finite sum of values at fixed arrays.

## Main results

* `BVTheory.exists_bound_smoothKernel`: bounds at smooth arrays.
* `BVTheory.exists_bound_seriesCross`: bounds for cross terms.
* `BVTheory.exists_bound_regularisedDifferential`: bounds for the differential at one scale.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k l : ℕ} {d : ℤ} {ι : Type*}
  {S : Set ι}

/-- A family bounded on test kernels with supports in one compact set is bounded at each smooth
array. -/
theorem exists_bound_smoothKernel {F : ι → Functional E k} (hF : ∀ b ∈ S, IsDistribution (F b))
    {K : Set (Fin k → M)} (hK : IsCompact K) (hFK : ∀ b ∈ S, distSupport (F b) ⊆ K)
    (hbd : ∀ w, IsTestKernel w → ∃ c : ℝ, ∀ b ∈ S, |F b w| ≤ c) {s : Kernel E k}
    (hs : IsSmoothKernel s) : ∃ c : ℝ, ∀ b ∈ S, |F b s| ≤ c := by
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ K)
  obtain ⟨c, hc⟩ := hbd _ (hs.isTestKernel_mul_fun hχ hχc)
  refine ⟨c, fun b hb => ?_⟩
  rw [← (hF b hb).apply_mul_fun (hK.of_isClosed_subset (isClosed_distSupport _) (hFK b hb)) hχ
    (fun x hx => h1 x (hFK b hb hx)) hs]
  exact hc b hb

/-- A finite sum of bounded functions is bounded. -/
theorem exists_bound_sum {κ : Type*} (t : Finset κ) {f : κ → ι → ℝ}
    (h : ∀ i ∈ t, ∃ c : ℝ, ∀ b ∈ S, |f i b| ≤ c) : ∃ c : ℝ, ∀ b ∈ S, |∑ i ∈ t, f i b| ≤ c := by
  choose! c hc using h
  exact ⟨∑ i ∈ t, c i, fun b hb =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hc i hi b hb)⟩

/-- A multiple of a bounded function is bounded. -/
theorem exists_bound_const_mul (r : ℝ) {f : ι → ℝ} (h : ∃ c : ℝ, ∀ b ∈ S, |f b| ≤ c) :
    ∃ c : ℝ, ∀ b ∈ S, |r * f b| ≤ c :=
  h.elim fun c hc => ⟨|r| * c, fun b hb => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc b hb) (abs_nonneg r)⟩

variable {K : Kernel E 2} {O : ι → Series E}
  (hO : ∀ b ∈ S, ∀ i k, O b i k ∈ observableTerms E k univ d)
  (hsupp : ∀ i k, ∃ D : Set M, IsCompact D ∧ ∀ b ∈ S, distSupport (O b i k) ⊆ univ.pi fun _ => D)
  (hbd : ∀ i k w, IsTestKernel w → ∃ c : ℝ, ∀ b ∈ S, |O b i k w| ≤ c)
include hO hsupp hbd

/-- The values at a smooth array are bounded. -/
theorem exists_bound_series (i : ℕ) {s : Kernel E k} (hs : IsSmoothKernel s) :
    ∃ c : ℝ, ∀ b ∈ S, |O b i k s| ≤ c :=
  let ⟨_, hD, hDs⟩ := hsupp i k
  exists_bound_smoothKernel (fun b hb => (hO b hb i k).1) (isCompact_univ_pi fun _ => hD) hDs
    (hbd i k) hs

/-- **Cross terms with an interaction are bounded.** -/
theorem exists_bound_seriesCross (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    {A : Series E} (hA : IsInteraction A) (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    ∃ c : ℝ, ∀ b ∈ S, |seriesCross K A (O b) i m w| ≤ c := by
  simp only [seriesCross_apply]
  refine exists_bound_sum _ fun q _ => exists_bound_sum _ fun p _ => ?_
  obtain ⟨D, hD, hDs⟩ := hsupp q.2 (1 + p.1.2)
  obtain ⟨V, hV, hVe⟩ := exists_crossContract_eq_apply (l := p.1.2) hK hKp
    (hA.isDistribution q.1 (1 + p.1.1)) (hA.hasProperSupport _ _) (hA.isSymmetric _ _)
    (hA.isOfDegree _ _) hD (hw.castKernel (Finset.mem_antidiagonal.mp p.2).symm)
  obtain ⟨c, hc⟩ := exists_bound_const_mul (S := S) (1 / 2)
    (exists_bound_sum (crossShuffles p.1.1 p.1.2)
      (f := fun π b => O b q.2 (1 + p.1.2) (V π))
      fun π _ => exists_bound_series hO hsupp hbd q.2 (hV π))
  exact ⟨c, fun b hb => (hVe _ d (hO b hb _ _) (hDs b hb)).symm ▸ hc b hb⟩

/-- **The differential at one scale is bounded** on each test kernel: the derivation of a field
operator, the bracket with an interaction and the Laplacian. -/
theorem exists_bound_regularisedDifferential (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    {A : Series E} (hA : IsInteraction A) {Q : FieldOp E} {e : ℤ} (hQ : IsFieldOperator e Q)
    (i m : ℕ) {w : Kernel E m} (hw : IsTestKernel w) :
    ∃ c : ℝ, ∀ b ∈ S, |opDerivation Q (O b i m) w + regularisedBracket K A (O b) i m w +
      hbarShift (fun _ => bvLaplacian K) (O b) i m w| ≤ c := by
  obtain ⟨c₁, h₁⟩ := exists_bound_sum (S := S) Finset.univ
    (f := fun j b => O b i m (applyAt 1 Q j (parity w)))
    fun j _ => exists_bound_series hO hsupp hbd i (hQ.isSmoothKernel_applyAt 1 j hw.1.parity)
  obtain ⟨c₂, h₂⟩ := exists_bound_seriesCross hO hsupp hbd hK hKp hA i m hw.1.parity
  obtain ⟨c₃, h₃⟩ : ∃ c : ℝ, ∀ b ∈ S, |hbarShift (fun _ => bvLaplacian K) (O b) i m w| ≤ c := by
    rcases i with _ | i
    · exact ⟨0, fun b _ => by simp [hbarShift]⟩
    · obtain ⟨c, hc⟩ := exists_bound_const_mul (-(1 / 2 : ℝ))
        (exists_bound_series hO hsupp hbd i (hK.insertKernel hw.1.parity))
      refine ⟨c, fun b hb => ?_⟩
      show |-((1 / 2 : ℝ) * O b i (2 + m) (insertKernel K (parity w)))| ≤ c
      rw [← neg_mul]
      exact hc b hb
  refine ⟨c₁ + c₂ + c₃, fun b hb => (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (h₁ b hb) ?_)) (h₃ b hb))⟩
  show |-seriesCross K A (O b) i m (parity w)| ≤ c₂
  rw [abs_neg]
  exact h₂ b hb

end BVTheory
