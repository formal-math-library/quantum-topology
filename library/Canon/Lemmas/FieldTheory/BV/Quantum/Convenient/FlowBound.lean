/-
Pointwise bounds along the flow of observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.BoundedValues
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Stable
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Pointwise bounds along the flow

Along the linearised flow a coefficient on a test kernel is a polynomial in the time, so it is its
initial value plus fixed multiples of the right hand side at finitely many integer times, and the
right hand side is a finite sum of values of coefficients of lower rank at fixed arrays.  So a set
of observables that is bounded on test kernels at one parametrix, with supports in common, is
bounded at every other.

## Main results

* `BVTheory.exists_bound_observablePath`: along paths.
* `BVTheory.QuantisationOf.exists_bound_of_scale`: for observables.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {d : ℤ} {ι : Type*} {S : Set ι}

/-- A polynomial function is its initial value plus fixed multiples of the values of its
derivative at the first integer times. -/
theorem exists_eq_add_sum_derivative (N : ℕ) (t : ℝ) : ∃ c : ℕ → ℝ, ∀ (f f' : ℝ → ℝ) (Q : ℝ[X]),
    Q.natDegree ≤ N → (∀ s, f s = Q.eval s) → (∀ s, HasDerivAt f (f' s) s) →
      f t = f 0 + ∑ r ∈ range (N + 1), c r * f' r := by
  choose L hL hLN using fun r : ℕ =>
    exists_primitive (Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r)
  refine ⟨fun r => (L r).eval t - (L r).eval 0, fun f f' Q hQ hf hd => ?_⟩
  have hQ' : ∀ s, f' s = (derivative Q).eval s := fun s =>
    (hd s).unique (by simpa [funext hf] using Q.hasDerivAt s)
  have key : ∀ s, HasDerivAt (fun s => f 0 + ∑ r ∈ range (N + 1),
      ((L r).eval s - (L r).eval 0) * f' r) (f' s) s := fun s => by
    rw [hQ' s, eval_eq_sum_basis ((natDegree_derivative_le Q).trans ((Nat.sub_le _ _).trans hQ)) s]
    simp only [← hQ']
    refine (HasDerivAt.fun_sum fun r _ => ?_).const_add (f 0)
    have := (((L r).hasDerivAt s).sub_const ((L r).eval 0)).mul_const (f' r)
    rwa [hL] at this
  exact eq_of_hasDerivAt_eq hd key (by simp) t

/-- **Bounds along the linearised flow**: with supports in common, coefficients bounded on test
kernels at time zero up to a weight are bounded at every time up to that weight. -/
theorem exists_bound_observablePath {P : Kernel E 2} (hP : IsContractionKernel P)
    {γ : ℝ → Series E} (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    {η : ι → ℝ → Series E} (hη : ∀ b ∈ S, ∀ t i k, η b t i k ∈ observableTerms E k Set.univ d)
    (hdη : ∀ b ∈ S, ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η b t i m w)
        (hbarShift (fun _ => contract P) (η b t) i m w + seriesCross P (γ t) (η b t) i m w) t)
    {N : ℕ} (hsupp : ∀ j l, 2 * j + l ≤ N → ∃ D : Set M, IsCompact D ∧
      ∀ b ∈ S, ∀ t, distSupport (η b t j l) ⊆ Set.univ.pi fun _ => D)
    (h0 : ∀ j l, 2 * j + l ≤ N → ∀ w : Kernel E l, IsTestKernel w →
      ∃ c : ℝ, ∀ b ∈ S, |η b 0 j l w| ≤ c)
    (a : ℕ × ℕ) (ha : 2 * a.1 + a.2 ≤ N) {w : Kernel E a.2} (hw : IsTestKernel w) (t : ℝ) :
    ∃ c : ℝ, ∀ b ∈ S, |η b t a.1 a.2 w| ≤ c := by
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r → 2 * a.1 + a.2 ≤ N → ∀ t : ℝ,
      ∀ w : Kernel E a.2, IsTestKernel w → ∃ c : ℝ, ∀ b ∈ S, |η b t a.1 a.2 w| ≤ c from
    this _ a rfl ha t w hw
  clear ha hw w t a
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rintro ⟨i, m⟩ hr (ha : 2 * i + m ≤ N) t w hw
  obtain ⟨N₀, hN₀⟩ := exists_natDegree_observablePath (E := E) (i, m)
  obtain ⟨c, hc⟩ := exists_eq_add_sum_derivative N₀ t
  -- at the time `s` the right hand side sees only the coefficients of lower rank
  have hrhs : ∀ s : ℝ, ∃ C : ℝ, ∀ b ∈ S,
      |hbarShift (fun _ => contract P) (η b s) i m w + seriesCross P (γ s) (η b s) i m w| ≤ C := by
    intro s
    let low : ι → Series E := fun b j l =>
      if seriesRank (j, l) < seriesRank (i, m) then η b s j l else 0
    have hlm : ∀ b ∈ S, ∀ j l, low b j l ∈ observableTerms E l Set.univ d := fun b hb j l => by
      simp only [low]
      split_ifs
      exacts [hη b hb s j l, Submodule.zero_mem _]
    have hlN : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → 2 * j + l ≤ N := fun j l h =>
      (weight_le_of_seriesRank_lt h).trans ha
    have hls : ∀ j l, ∃ D : Set M, IsCompact D ∧
        ∀ b ∈ S, distSupport (low b j l) ⊆ Set.univ.pi fun _ => D := fun j l => by
      simp only [low]
      by_cases h : seriesRank (j, l) < seriesRank (i, m)
      · obtain ⟨D, hD, hs⟩ := hsupp j l (hlN j l h)
        exact ⟨D, hD, fun b hb => by rw [if_pos h]; exact hs b hb s⟩
      · exact ⟨∅, isCompact_empty, fun b _ => by
          rw [if_neg h, distSupport_zero]; exact empty_subset _⟩
    have hlb : ∀ j l (v : Kernel E l), IsTestKernel v → ∃ C : ℝ, ∀ b ∈ S, |low b j l v| ≤ C := by
      intro j l v hv
      simp only [low]
      by_cases h : seriesRank (j, l) < seriesRank (i, m)
      · simpa only [if_pos h] using ih _ (hr ▸ h) (j, l) rfl (hlN j l h) s v hv
      · exact ⟨0, fun b _ => by simp [if_neg h]⟩
    obtain ⟨C₁, h₁⟩ : ∃ C : ℝ, ∀ b ∈ S, |hbarShift (fun _ => contract P) (low b) i m w| ≤ C := by
      rcases i with _ | i
      · exact ⟨0, fun b _ => by simp [hbarShift]⟩
      · exact exists_bound_const_mul (1 / 2 : ℝ)
          (exists_bound_series hlm hls hlb i (hP.isSmoothKernel.insertKernel hw.1))
    obtain ⟨C₂, h₂⟩ := exists_bound_seriesCross hlm hls hlb hP.isSmoothKernel hP.isProper (hγ s)
      i m hw.1
    refine ⟨C₁ + C₂, fun b hb => ?_⟩
    rw [show hbarShift (fun _ => contract P) (η b s) i m =
        hbarShift (fun _ => contract P) (low b) i m from
        hbarShift_congr fun j l h => by simp only [low, if_pos h],
      show seriesCross P (γ s) (η b s) i m = seriesCross P (γ s) (low b) i m from
        seriesCross_congr (hγ s) fun j l h => by
          simp only [low, if_pos (seriesRank_lt_of_weight_lt (a := (j, l)) (b := (i, m)) h)]]
    exact (abs_add_le _ _).trans (add_le_add (h₁ b hb) (h₂ b hb))
  obtain ⟨C₀, h₀⟩ := h0 i m ha w hw
  obtain ⟨C, hC⟩ := exists_bound_sum (S := S) (range (N₀ + 1))
    (f := fun r b => c r * (hbarShift (fun _ => contract P) (η b r) i m w +
      seriesCross P (γ r) (η b r) i m w)) fun r _ => exists_bound_const_mul (c r) (hrhs r)
  refine ⟨C₀ + C, fun b hb => ?_⟩
  obtain ⟨Q, hQ, hQe⟩ := hN₀ P γ (η b) hP hγ hdγ
    (fun t i k => ⟨(hη b hb t i k).1, (hη b hb t i k).2.1⟩) (hdη b hb) w hw
  rw [hc _ _ Q hQ hQe (hdη b hb i m w hw)]
  exact (abs_add_le _ _).trans (add_le_add (h₀ b hb) (hC b hb))

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  (I : QuantisationOf G S₀) {U : Set M} {p : ℤ}

/-- **Bounds at one parametrix give bounds at every other**, for observables with supports in
common at the first. -/
theorem QuantisationOf.exists_bound_of_scale {Ψ Φ : Parametrix G} {P : Kernel T.bundle 2}
    (hPd : IsPropagatorDifference Ψ Φ P) (hP : IsContractionKernel P)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family}) (a : ℕ × ℕ)
    (hsupp : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
      ∃ C, IsCompact C ∧ ∀ O ∈ B, distSupport (O b Ψ) ⊆ Set.univ.pi fun _ => C)
    (h0 : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → ∀ w : Kernel T.bundle b.2,
      IsTestKernel w → ∃ c : ℝ, ∀ O ∈ B, |O b Ψ w| ≤ c)
    {w : Kernel T.bundle a.2} (hw : IsTestKernel w) : ∃ c : ℝ, ∀ O ∈ B, |O a Φ w| ≤ c := by
  obtain ⟨γ, hγ0, -, hγ, hdγ⟩ := I.isRGFlow Ψ Φ P hPd
  have hex : ∀ O, ∃ η : ℝ → Series T.bundle, O ∈ B → η 0 = O.family Ψ ∧ η 1 = O.family Φ ∧
      (∀ t i m, η t i m ∈ observableTerms T.bundle m Set.univ p) ∧
      ∀ i m, ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t :=
    fun O => by
      by_cases hO : O ∈ B
      · obtain ⟨η, h⟩ := ((hB hO).isObservableFlow Ψ Φ P hPd).exists_path hP hγ0 hγ hdγ
          fun j l => ((hB hO).isClassicalObservable Ψ j).coeff l
        exact ⟨η, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hO⟩
  choose η hη using hex
  have hs : ∀ j l, 2 * j + l ≤ 2 * a.1 + a.2 → ∃ D : Set M, IsCompact D ∧
      ∀ O ∈ B, ∀ t, distSupport (η O t j l) ⊆ Set.univ.pi fun _ => D := fun j l hjl => by
    obtain ⟨s, hs⟩ := exists_finset_weight_le (2 * a.1 + a.2)
    choose C hC hCs using fun b : {b : ℕ × ℕ // b ∈ s ∧ 2 * b.1 + b.2 ≤ 2 * a.1 + a.2} =>
      hsupp b.1 b.2.2
    have : Finite {b : ℕ × ℕ // b ∈ s ∧ 2 * b.1 + b.2 ≤ 2 * a.1 + a.2} :=
      Set.Finite.to_subtype (s.finite_toSet.subset fun _ hb => hb.1)
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    obtain ⟨L, hL, hconf⟩ := exists_confined_support (E := T.bundle) hP.isProper
      (I.isInteraction Ψ).hasProperSupport (j, l) (isCompact_iUnion hC)
    refine ⟨L, hL, fun O hO => hconf P subset_rfl γ (η O) hγ0 hγ hdγ
      (fun t i k => ((hη O hO).2.2.1 t i k).1) (hη O hO).2.2.2 fun b hb => ?_⟩
    rw [(hη O hO).1]
    exact (hCs ⟨b, hs b (hb.trans hjl), hb.trans hjl⟩ O hO).trans
      (pi_mono fun _ _ => subset_iUnion C _)
  have hv : ∀ j l, 2 * j + l ≤ 2 * a.1 + a.2 → ∀ v : Kernel T.bundle l, IsTestKernel v →
      ∃ c : ℝ, ∀ O ∈ B, |η O 0 j l v| ≤ c := fun j l hjl v hv =>
    (h0 (j, l) hjl v hv).imp fun c hc O hO => by rw [(hη O hO).1]; exact hc O hO
  obtain ⟨c, hc⟩ := exists_bound_observablePath (S := B) hP hγ hdγ (fun O hO => (hη O hO).2.2.1)
    (fun O hO => (hη O hO).2.2.2) hs hv a le_rfl hw 1
  refine ⟨c, fun O hO => ?_⟩
  have := hc O hO
  rwa [(hη O hO).2.1] at this

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {d : ℤ} {ι : Type*} {S : Set ι}
variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
  {U : Set M} {p : ℤ}

/-- **Bounds at one parametrix give bounds at every other**, for observables with supports in
common at the first. -/
theorem exists_bound_of_scale {Ψ Φ : Parametrix G} {P : Kernel T.bundle 2}
    (hPd : IsPropagatorDifference Ψ Φ P) (hP : IsContractionKernel P)
    {B : Set (QuantumSeries G)} (hB : B ⊆ {O | I.IsObservable U p O.family}) (a : ℕ × ℕ)
    (hsupp : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 →
      ∃ C, IsCompact C ∧ ∀ O ∈ B, distSupport (O b Ψ) ⊆ Set.univ.pi fun _ => C)
    (h0 : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * a.1 + a.2 → ∀ w : Kernel T.bundle b.2,
      IsTestKernel w → ∃ c : ℝ, ∀ O ∈ B, |O b Ψ w| ≤ c)
    {w : Kernel T.bundle a.2} (hw : IsTestKernel w) : ∃ c : ℝ, ∀ O ∈ B, |O a Φ w| ≤ c := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_bound_of_scale hPd hP hB a hsupp h0 hw

end BVTheory.Quantisation
