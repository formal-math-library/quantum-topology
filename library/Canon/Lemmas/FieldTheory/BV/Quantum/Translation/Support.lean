/-
Supports and bounds of the derivatives of translates of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Derivative

/-!
# Derivatives of translates live on the same open set

Short translations of an observable on an open set move its supports inside the open set, at all
small parametrices.  So the derivatives of the translates are observables on the same open set, and
they depend on the observable in a bounded way.

## Main results

* `BVTheory.Quantisation.IsTranslationInvariant.isObservable_of_isAxisDeriv`
* `BVTheory.Quantisation.IsTranslationInvariant.isBoundedObservables_isAxisDeriv`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory

variable {n : ℕ}

/-- The neighbourhood of the diagonal of the arrays that short translations keep inside a given
one. -/
theorem IsDiagonalNhd.forall_translate {k : ℕ} {W : Set (Fin k → EuclideanSpace ℝ (Fin n))}
    (hW : IsDiagonalNhd W) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    IsDiagonalNhd {y : Fin k → EuclideanSpace ℝ (Fin n) | ∀ v ∈ K, (fun j => y j + -v) ∈ W} := by
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, fun x v _ => hW.2 (x + -v)⟩
  refine hK.eventually_forall_of_forall_eventually fun v hv => ?_
  exact Continuous.tendsto (f := fun q : (Fin k → EuclideanSpace ℝ (Fin n)) ×
    EuclideanSpace ℝ (Fin n) => fun j => q.1 j + -q.2) (by fun_prop) (y, v)
      (hW.1.mem_nhds (hy v hv))

variable {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}

/-- **Supports of short translates**, at small parametrices. -/
theorem exists_support_translate (hG : G.IsTranslationInvariant) {B : Set (QuantumSeries G)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {a : ℕ × ℕ}
    (h : ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧ ∀ O ∈ B, ∀ Φ : Parametrix G,
      Φ.IsWithin W → distSupport (O a Φ) ⊆ univ.pi fun _ => C) :
    ∃ ε > 0, ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧ ∀ O ∈ B, ∀ Φ : Parametrix G,
      Φ.IsWithin W → ∀ v, ‖v‖ ≤ ε →
        distSupport (QuantumSeries.translate hG v O a Φ) ⊆ univ.pi fun _ => C := by
  obtain ⟨C, hCU, hC, W, hW, h⟩ := h
  obtain ⟨ε, hε, hεU⟩ := hC.exists_cthickening_subset_open hU hCU
  refine ⟨ε, hε, _, hεU, hC.cthickening, _, hW.forall_translate (isCompact_closedBall 0 ε),
    fun O hO Φ hΦ v hv => ?_⟩
  refine (distSupport_translateFunctional v _).subset.trans fun y hy j _ => ?_
  have h1 := h O hO (hG.translate (-v) Φ) (hG.isWithin_translate.2 (hΦ.trans fun y hy =>
    hy v (by simpa using hv))) hy j trivial
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ h1 (by simpa [dist_eq_norm] using hv)

namespace Quantisation.IsTranslationInvariant

variable {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁) {p : ℤ} {O O' : QuantumSeries G}
  {i : Fin n} {U : Set (EuclideanSpace ℝ (Fin n))}

include hI hΦ

/-- The derivative along an axis at every parametrix. -/
theorem hasDerivAt_translate (hO : I.IsObservable univ p O.family)
    (hO' : I.IsObservable univ p O'.family) (h : QuantumSeries.IsAxisDeriv Φ₁ i O O') (a : ℕ × ℕ)
    (Φ : Parametrix G) {w : Kernel T.bundle a.2} (hw : IsTestKernel w) :
    HasDerivAt (fun r : ℝ => QuantumSeries.translate hG (r • EuclideanSpace.single i 1) O a Φ w)
      (O' a Φ w) 0 := by
  choose Q hQ hQd using exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) hO
  obtain rfl : Q i = O' := (I.bijOn_family Φ₁).injOn (hQ i) hO'
    (funext fun j => (hQd i j).trans (h j).symm)
  have h3 := (hasFDerivAt_translate hI hΦ hO hQ hQd a Φ hw
    ((0 : ℝ) • EuclideanSpace.single i 1)).comp_hasDerivAt (0 : ℝ) (hasDerivAt_smul_single i 0)
  refine h3.congr_deriv ?_
  simp [QuantumSeries.translate_zero]

/-- **Supports of derivatives**, at small parametrices. -/
theorem exists_support_isAxisDeriv {B : Set (QuantumSeries G)} (hU : IsOpen U) {a : ℕ × ℕ}
    (hB : ∀ O ∈ B, I.IsObservable univ p O.family)
    (h : ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧ ∀ O ∈ B, ∀ Φ : Parametrix G,
      Φ.IsWithin W → distSupport (O a Φ) ⊆ univ.pi fun _ => C) :
    ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧ ∀ O ∈ B, ∀ O' : QuantumSeries G,
      I.IsObservable univ p O'.family → QuantumSeries.IsAxisDeriv Φ₁ i O O' →
        ∀ Φ : Parametrix G, Φ.IsWithin W → distSupport (O' a Φ) ⊆ univ.pi fun _ => C := by
  obtain ⟨ε, hε, C, hCU, hC, W, hW, h⟩ := exists_support_translate hG hU h
  refine ⟨C, hCU, hC, W, hW, fun O hO O' hO' hd Φ hΦ' y hy => ?_⟩
  by_contra hyC
  obtain ⟨w, hw, hwC, h0⟩ := hy _ (isClosed_set_pi fun _ _ => hC.isClosed).isOpen_compl hyC
  refine h0 ((hasDerivAt_translate hI hΦ (hB O hO) hO' hd a Φ hw).unique ?_)
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε] with r hr
  have hs := h O hO Φ hΦ' (r • EuclideanSpace.single i 1) (by simpa [norm_smul] using hr)
  exact ((hI.isObservable_translate _ (hB O hO)).isDistribution Φ a.1 a.2).apply_eq_zero_of_disjoint
    (disjoint_left.2 fun z hz hz' => hwC hz (hs hz'))

/-- **Derivatives of observables on an open set are observables on it.** -/
theorem isObservable_of_isAxisDeriv (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable univ p O'.family) (h : QuantumSeries.IsAxisDeriv Φ₁ i O O') :
    I.IsObservable U p O'.family where
  isOpen := hO.isOpen
  isDistribution := hO'.isDistribution
  isSymmetric := hO'.isSymmetric
  isOfDegree := hO'.isOfDegree
  hasCompactSupportIn := hO'.hasCompactSupportIn
  isObservableFlow := hO'.isObservableFlow
  support j k := by
    obtain ⟨C, hCU, hC, W, hW, hs⟩ := hO.support j k
    obtain ⟨C, hCU, hC, W, hW, hs⟩ := exists_support_isAxisDeriv (B := {O}) (i := i) hI hΦ hO.isOpen
      (a := (j, k)) (fun Q hQ => hQ ▸ hO.mono isOpen_univ (subset_univ U))
      ⟨C, hCU, hC, W, hW, fun Q hQ => hQ ▸ hs⟩
    exact ⟨C, hCU, hC, W, hW, hs O rfl O' hO' h⟩

/-- **Derivatives depend on the observable in a bounded way.** -/
theorem isBoundedObservables_isAxisDeriv (hU : IsOpen U) {B : Set (QuantumSeries G)}
    (hB : ∀ O ∈ B, I.IsObservable U p O.family) (hb : IsBoundedObservables U B) :
    IsBoundedObservables U {O' | ∃ O ∈ B, I.IsObservable U p O'.family ∧
      QuantumSeries.IsAxisDeriv Φ₁ i O O'} := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  have hP := exists_difference_supported (G := G) fun Φ Ψ => (hex Φ Ψ).1
  have huniv : ∀ {Q : QuantumSeries G}, I.IsObservable U p Q.family →
      I.IsObservable univ p Q.family := fun hQ => hQ.mono isOpen_univ (subset_univ U)
  refine ⟨fun a Φ w hw => ?_, ?_⟩
  · obtain ⟨P, hP'⟩ := exists_isPropagatorDifference Φ₁ Φ
    refine I.exists_bound_of_scale hP' hP'.isContractionKernel (p := p) (U := univ) ?_ a
      (fun b _ => ?_) (fun b _ u hu => ?_) hw
    · rintro _ ⟨O, -, hO', -⟩
      exact huniv hO'
    · obtain ⟨L, hL, hs⟩ := I.exists_common_compact hP hwithin hB hb.2 b Φ₁
      refine ⟨L, hL, ?_⟩
      rintro O' ⟨O, hO, -, h⟩
      show distSupport (O'.family Φ₁ b.1 b.2) ⊆ _
      rw [h b.1]
      exact (distSupport_derivJet hG.proj_eq ((hB O hO).isClassicalObservable Φ₁ b.1) i b.2).trans
        (hs O hO)
    · obtain ⟨c, hc⟩ := hb.1 b Φ₁ (diagonalDeriv i u)
        ⟨(isLocalArrayMap_diagonalDeriv hG.proj_eq i).isSmoothKernel hu.1, hu.2.fderiv_apply ℝ _⟩
      refine ⟨c, ?_⟩
      rintro O' ⟨O, hO, -, h⟩
      show |O'.family Φ₁ b.1 b.2 u| ≤ c
      rw [h b.1, derivJet_apply i _ hu.1]
      exact hc O hO
  · refine I.hasSupportsOverCompacts_of_common hP hwithin hU (p := p) ?_ fun a => ?_
    · rintro _ ⟨O, -, hO', -⟩
      exact hO'
    · obtain ⟨C, hCU, hC, W, K, hW, -, hs⟩ := hb.2 a
      obtain ⟨C, hCU, hC, W, hW, hs⟩ := exists_support_isAxisDeriv (i := i) hI hΦ hU (a := a)
        (fun O hO => huniv (hB O hO)) ⟨C, hCU, hC, W, hW, fun O hO Φ hΦ => hs O hO Φ
          (inter_subset_left.trans hΦ)⟩
      refine ⟨C, hCU, hC, W, hW, ?_⟩
      rintro O' ⟨O, hO, hO', h⟩
      exact hs O hO O' (huniv hO') h

end Quantisation.IsTranslationInvariant

end BVTheory
