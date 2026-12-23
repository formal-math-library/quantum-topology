/-
The classical part of observables along flows with convergent kernels converges.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Observables along convergent flows

Along a convergent family of flows of interactions the linearised flows of observables with common
compact supports whose parts of order zero converge at the start have convergent parts of order
zero at every time.

## Main results

* `BVTheory.exists_weights_observablePath`: the order zero part through cross terms.
* `BVTheory.crossContract_mulFunctional_left_of_confined`: the cut-off of the interaction.
* `BVTheory.IsConvergentFlowFamily.exists_tendsto_observablePath`: the convergence.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k l : ℕ} {d : ℤ}

/-- **The part of order zero along a linearised flow**: on test kernels the initial part plus
cross terms of the parts at integer times, with weights that depend on the time and the degree
alone. -/
theorem exists_weights_observablePath (m : ℕ) :
    ∃ (N : ℕ) (c : ℝ → ℕ → ℕ → ℝ), ∀ (P : Kernel E 2) (γ η : ℝ → Series E),
      IsContractionKernel P → (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      (∀ t i l, η t i l ∈ observableTerms E l univ d) →
      (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
      ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        η t 0 m w = η 0 0 m w + ∑ r ∈ range (N + 1), ∑ r' ∈ range (N + 1),
          c t r r' * jetCross P (γ r 0) (η r' 0) m w := by
  classical
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  choose No hNo using exists_natDegree_observablePath (E := E)
  set N := (weightIndices (m + 2)).sup fun b => max (Ng b) (No b)
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  choose Q hQ _ using fun r r' => exists_primitive (L r * L r')
  refine ⟨N, fun t r r' => (Q r r').eval t - (Q r r').eval 0,
    fun P γ η hP hγ hdγ hη hd w hw t => ?_⟩
  have hη' : ∀ t i l, IsDistribution (η t i l) ∧ HasCompactSupportIn (η t i l) univ :=
    fun t i l => ⟨(hη t i l).1, (hη t i l).2.1⟩
  have hN : ∀ q l, 2 * q + l ≤ m + 2 → max (Ng (q, l)) (No (q, l)) ≤ N := fun q l h =>
    Finset.le_sup (f := fun b => max (Ng b) (No b)) (mem_weightIndices h)
  have hcross : ∀ A B : Series E, seriesCross P A B 0 m w = jetCross P (A 0) (B 0) m w :=
    fun A B => by simp [seriesCross]
  refine eq_of_hasDerivAt_eq (f' := fun t => hbarShift (fun _ => contract P) (η t) 0 m w +
      seriesCross P (γ t) (η t) 0 m w)
    (g := fun t => η 0 0 m w + ∑ r ∈ range (N + 1), ∑ r' ∈ range (N + 1),
      ((Q r r').eval t - (Q r r').eval 0) * jetCross P (γ r 0) (η r' 0) m w)
    (hd 0 m w hw) (fun t => ?_) (by simp) t
  have e := flowOperator_eq_sum hP.isSmoothKernel hP.isProper (hγ t)
    (As := fun r : ℕ => γ r) (Os := fun r : ℕ => η r)
    (fun r _ => hγ r) (hη t) (fun r _ => hη r) (i := 0) (m := m)
    (c := fun r => (L r).eval t) (e := fun r => (L r).eval t) (t := range (N + 1))
    (u := range (N + 1))
    (fun q hq p hp s hs => by
      obtain ⟨R, hR, hRe⟩ := hNg (q, 1 + p) P γ hP hγ hdγ s hs
      simp only [show ∀ t, γ t q (1 + p) s = R.eval t from hRe]
      exact eval_eq_sum_basis (hR.trans ((le_max_left _ _).trans (hN q (1 + p) (by omega)))) t)
    (fun q hq p hp s hs => by
      obtain ⟨R, hR, hRe⟩ := hNo (q, p) P γ η hP hγ hdγ hη' hd s hs
      simp only [show ∀ t, η t q p s = R.eval t from hRe]
      exact eval_eq_sum_basis (hR.trans ((le_max_right _ _).trans (hN q p (by omega)))) t)
    hw.1
  rw [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply] at e
  rw [e]
  refine (HasDerivAt.const_add (η 0 0 m w) (HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum
    fun r' _ => (((Q r r').hasDerivAt t).sub_const ((Q r r').eval 0)).mul_const
      (jetCross P (γ r 0) (η r' 0) m w))).congr_deriv ?_
  have h0 : ∀ a, hbarShift (fun _ => contract P) (η a) 0 m w = 0 := fun a => rfl
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, hcross, hQ, eval_mul]

/-- **Cross terms with a functional supported in a compact set see the other factor near a
compact set**, for all kernels in one proper set. -/
theorem crossContract_mulFunctional_left_of_confined {P : Kernel E 2} (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    {D L L' : Set M} (hPD : IsConfinedOver (tsupport P) D L)
    {F : Functional E (1 + k)} (hF : IsDistribution F) (hFp : HasProperSupport F)
    (hFL : IsConfinedOver (distSupport F) L L') {G : Functional E (1 + l)} (hG : IsDistribution G)
    (hGc : IsCompact (distSupport G)) (hGD : distSupport G ⊆ univ.pi fun _ => D)
    {χ : (Fin (1 + k) → M) → ℝ} (hχ : ContMDiff (powModel n (1 + k)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ1 : ∀ x ∈ univ.pi (fun _ : Fin (1 + k) => L'), χ =ᶠ[𝓝 x] 1)
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    crossContract P (mulFunctional χ F) G w = crossContract P F G w := by
  rw [crossContract_apply, crossContract_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  refine (isTensorAdmissible_crossArray hP hPp hFp (hasProperSupport_of_isCompact hGc) hπ hw
    (.inr (.inl hGc))).tensor_mulFunctional hF hG hχ ?_
  rintro x hx ⟨y, hy, hxy⟩
  obtain ⟨a, b, hab⟩ := exists_related_crossArray P hπ
  have hb : y b ∈ D := hGD hy b trivial
  refine hχ1 x fun i _ => hFL x hx a ?_ i
  rcases hab x y (tsupport_crossArray_subset P π w hxy).1 with h | h
  · exact hPD _ h 1 hb 0
  · exact hPD _ h 0 hb 1

namespace IsConvergentFlowFamily

variable [MeasurableSpace M] {μ : Measure M} {A : Series E} {S : Set (Fin 2 → M)}
  {P : ℕ → Kernel E 2} {γ : ℕ → ℝ → Series E}

/-- **Observables with convergent initial parts of order zero keep them convergent along the
flows.** -/
theorem exists_tendsto_observablePath [LocallyCompactSpace M]
    (h : IsConvergentFlowFamily μ A S P γ) (hδ : ∀ k, ∃ δ, IsFirstDerivative μ (A 0 (1 + k)) δ)
    {η : ℕ → ℝ → Series E} (hη : ∀ j t i l, η j t i l ∈ observableTerms E l univ d)
    (hd : ∀ j i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η j t i m w) (hbarShift (fun _ => contract (P j)) (η j t) i m w +
        seriesCross (P j) (γ j t) (η j t) i m w) t)
    {C : Set M} (hC : IsCompact C) (m : ℕ)
    (hsupp : ∀ (j : ℕ) (b : ℕ × ℕ), 2 * b.1 + b.2 ≤ m →
      distSupport (η j 0 b.1 b.2) ⊆ univ.pi fun _ => C)
    (hlim : ∀ l ≤ m, ∀ w : Kernel E l, IsTestKernel w →
      ∃ a, Tendsto (fun j => η j 0 0 l w) atTop (𝓝 a)) (t : ℝ) :
    ∃ D, IsCompact D ∧ (∀ j, distSupport (η j t 0 m) ⊆ univ.pi fun _ => D) ∧
      ∀ s, IsSmoothKernel s → ∃ a, Tendsto (fun j => η j t 0 m s) atTop (𝓝 a) := by
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
  classical
  have hA : IsInteraction A := h.apply_zero 0 ▸ h.isInteraction 0 0
  choose D' hD' hconf using fun l : Fin (m + 1) =>
    exists_confined_support h.isProper hA.hasProperSupport (0, (l : ℕ)) hC
  set D := ⋃ l, D' l
  have hD : IsCompact D := isCompact_iUnion hD'
  have hηD : ∀ l ≤ m, ∀ j t, distSupport (η j t 0 l) ⊆ univ.pi fun _ => D := fun l hl j t =>
    (hconf ⟨l, by omega⟩ (P j) (h.tsupport_subset j) (γ j) (η j) (h.apply_zero j)
      (h.isInteraction j) (h.hasDerivAt j) (fun t i k => (hη j t i k).1) (hd j)
      (fun b hb => hsupp j b (le_trans hb (by simp only; omega))) t).trans
        (pi_mono fun _ _ => subset_iUnion D' _)
  -- it suffices to test on test kernels
  suffices ht : ∀ w : Kernel E m, IsTestKernel w →
      ∃ a, Tendsto (fun j => η j t 0 m w) atTop (𝓝 a) by
    refine ⟨D, hD, fun j => hηD m le_rfl j t, fun s hs => ?_⟩
    obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n)
      (isCompact_univ_pi fun _ : Fin m => hD) isOpen_univ (subset_univ _)
    obtain ⟨a, ha⟩ := ht _ (hs.isTestKernel_mul_fun hχ hχc)
    exact ⟨a, ha.congr fun j => (hη j t 0 m).1.apply_mul_fun
      ((hη j t 0 m).2.1.isCompact_distSupport) hχ (fun x hx => h1 x (hηD m le_rfl j t hx)) hs⟩
  intro w hw
  obtain ⟨N, c, hc⟩ := exists_weights_observablePath (E := E) (d := d) m
  suffices hX : ∀ r r', ∃ a, Tendsto (fun j => jetCross (P j) (γ j (r : ℕ) 0) (η j (r' : ℕ) 0) m w)
      atTop (𝓝 a) by
    obtain ⟨a, ha⟩ := hlim m le_rfl w hw
    choose b hb using hX
    refine ⟨a + ∑ r ∈ range (N + 1), ∑ r' ∈ range (N + 1), c t r r' * b r r', ?_⟩
    refine (ha.add (tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun r' _ =>
      (hb r r').const_mul (c t r r'))).congr fun j => ?_
    exact (hc (P j) (γ j) (η j) (h.isContractionKernel j) (h.isInteraction j) (h.hasDerivAt j)
      (hη j) (hd j) w hw t).symm
  intro r r'
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · refine ⟨0, tendsto_const_nhds.congr fun j => ?_⟩
    simp only [jetCross, Finset.sum_apply, castFunctional]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    rcases Nat.eq_zero_or_pos p.1.1 with hp | hp
    · rw [show γ j (r : ℕ) 0 (1 + p.1.1) = 0 from
        (h.isInteraction j r).apply_of_lt _ (by omega), crossContract_zero_left]
      rfl
    · have : IsEmpty (Fin (1 + p.1.1) → M) := ⟨fun x => hM.false (x 0)⟩
      rw [show γ j (r : ℕ) 0 (1 + p.1.1) = 0 from funext fun s => by
        rw [Subsingleton.elim s 0, ((h.isInteraction j r).isDistribution 0 _).map_zero]
        rfl, crossContract_zero_left]
      rfl
  obtain ⟨L, hL, hPL⟩ := exists_isConfinedOver h.isProper hD
  obtain ⟨L', hL', hL'c⟩ := h.exists_confined (m + 1) hL
  obtain ⟨ψ, hψ, hψc, hψ1⟩ := exists_cutoff (n := n) hL'
  let X : ℕ → Jet E := fun j => cutJet ψ (γ j r 0)
  let O : ℕ → Jet E := fun j => lowJet m (η j r' 0)
  have hX : ∀ j, IsClassicalObservable univ 0 (X j) := fun j =>
    isClassicalObservable_cutJet ((h.isInteraction j r).isDistribution 0)
      ((h.isInteraction j r).isSymmetric 0) ((h.isInteraction j r).isOfDegree 0) hψ hψc
      (subset_univ _)
  have hO : ∀ j, IsClassicalObservable univ d (O j) := fun j =>
    (isClassicalObservable_of_coeff fun l => hη j r' 0 l).lowJet m
  have hOc : ∀ l, IsConvergentFamily fun j (_ : M) => O j l := fun l => by
    by_cases hl : l < m
    · obtain ⟨C', hC', hs', hl'⟩ := ih l hl
        (fun j b hb => hsupp j b (by omega)) (fun l' hl' => hlim l' (by omega)) (r' : ℕ)
      simpa only [O, lowJet, if_pos hl] using isConvergentFamily_const hC'
        (fun j => ⟨(hη j r' 0 l).1, hs' j⟩) hl'
    · simpa only [O, lowJet, if_neg hl] using IsConvergentFamily.zero
  have hV : ∀ j l, IsInsertion 0 (kernelField (P j) 0 (X j) l) := fun j l => by
    simpa using isInsertion_kernelField (h.isContractionKernel j).isSmoothKernel
      (h.isContractionKernel j).apply_eq_zero (h.isContractionKernel j).projectKernel_eq
      (h.isContractionKernel j).reindex_eq (hX j) l
  have hVc : ∀ l c', IsConvergentFamily fun j z => evalFunctional (kernelField (P j) 0 (X j) l) z c' :=
    fun l c' => by
      simpa [evalFunctional_kernelField] using
        h.isConvergentFamily_fieldDerivative hδ (h.isConvergentFieldFamily_row c') hψ hψc (r : ℝ) l
  obtain ⟨a, ha⟩ :=
    (IsConvergentFamily.coderivation hV hVc (fun l => hOc (1 + l)) m).exists_tendsto x₀ hw.1
  refine ⟨a, ha.congr fun j => ?_⟩
  have hcomm := observableCross_comm (h.isContractionKernel j).isSmoothKernel (hO j) (hX j)
  rw [mul_zero, zpow_zero, one_smul, observableCross_eq_coderivation_zero
    (h.isContractionKernel j).isSmoothKernel (h.isContractionKernel j).apply_eq_zero
    (h.isContractionKernel j).projectKernel_eq (h.isContractionKernel j).reindex_eq (hO j) (hX j)]
    at hcomm
  rw [← hcomm, observableCross, onSmooth_apply _ hw.1]
  simp only [jetCross, Finset.sum_apply, castFunctional]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨k, l⟩, hp⟩ := p
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hp
  show crossContract (P j) (X j (1 + k)) (O j (1 + l)) _ =
    crossContract (P j) (γ j r 0 (1 + k)) (η j r' 0 (1 + l)) _
  by_cases hk : k < 2
  · have h0 : γ j r 0 (1 + k) = 0 := (h.isInteraction j r).apply_of_lt _ (by omega)
    have hX0 : X j (1 + k) = 0 := funext fun s => by simp [X, cutJet, mulFunctional, h0]
    rw [h0, hX0, crossContract_zero_left, crossContract_zero_left]
  · simp only [X, O, cutJet, lowJet, if_pos (show 1 + l < k + l by omega)]
    exact crossContract_mulFunctional_left_of_confined (h.isContractionKernel j).isSmoothKernel
      (h.isContractionKernel j).isProper (fun x hx => hPL x (h.tsupport_subset j hx))
      ((h.isInteraction j r).isDistribution 0 _) ((h.isInteraction j r).hasProperSupport 0 _)
      (hL'c (1 + k) (by omega) j r) (hη j r' 0 _).1 (hη j r' 0 _).2.1.isCompact_distSupport
      (hηD (1 + l) (by omega) j r') (contMDiff_powerCutoff hψ _)
      (fun x hx => powerCutoff_eventuallyEq_one fun i => hψ1 _ (hx i trivial)) hw.1

end IsConvergentFlowFamily

end BVTheory
