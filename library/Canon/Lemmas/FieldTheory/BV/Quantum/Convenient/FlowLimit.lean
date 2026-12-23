/-
Pointwise limits of quantum observables flow.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.CrossKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Interpolation
import Canon.Lemmas.FieldTheory.BV.Tensor

/-!
# Flows of pointwise limits

Along the segment of parametrices from `Φ` to `Ψ` the values of an observable are its linearised
flow, and on a test kernel they are polynomials in the time of a degree that depends on the
coefficient alone.  The right hand side is continuous for pointwise limits with common compact
supports, since in a cross term the observable may be applied last by Fubini's theorem.  So a
pointwise limit of observables with common supports at each parametrix satisfies the flow.

## Main results

* `BVTheory.tendsto_crossContract`, `BVTheory.tendsto_seriesCross`: continuity of cross terms.
* `BVTheory.QuantisationOf.observable_eq_of_path`: the values at the parametrices of a segment.
* `BVTheory.QuantisationOf.isObservableFlow_of_tendsto`: limits flow.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k l : ℕ} {P : Kernel E 2} {d : ℤ}

/-- **A cross term is continuous in the observable** for pointwise limits with common compact
supports. -/
theorem tendsto_crossContract (hP : IsContractionKernel P) {F : Functional E (1 + k)}
    (hF : IsDistribution F) (hFp : HasProperSupport F) (hFs : IsSymmetric F)
    (hFd : IsOfDegree F 0) {D : Set M} (hD : IsCompact D) {G : ℕ → Functional E (1 + l)}
    {G₀ : Functional E (1 + l)} (hG : ∀ j, G j ∈ observableTerms E (1 + l) Set.univ d)
    (hG₀ : G₀ ∈ observableTerms E (1 + l) Set.univ d)
    (hGD : ∀ j, distSupport (G j) ⊆ Set.univ.pi fun _ => D)
    (hG₀D : distSupport G₀ ⊆ Set.univ.pi fun _ => D)
    (hlim : ∀ s, IsSmoothKernel s → Tendsto (fun j => G j s) atTop (𝓝 (G₀ s)))
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    Tendsto (fun j => crossContract P F (G j) w) atTop (𝓝 (crossContract P F G₀ w)) := by
  obtain ⟨χ, hχ, hχc, hχs, hχF⟩ :=
    exists_cutoff_crossContract hP.isSmoothKernel hP.isProper hF hFp hD
  obtain ⟨hF', hsub⟩ := hF.cutoff_spec hχ hχc
  have hmem : mulFunctional χ F ∈ observableTerms E (1 + k) Set.univ 0 :=
    ⟨hF', ⟨⋃ a, (fun x : Fin (1 + k) → M => x a) '' tsupport χ, Set.subset_univ _,
      isCompact_iUnion fun a => hχc.image (continuous_apply a),
      fun x hx a _ => Set.mem_iUnion.2 ⟨a, x, (hsub hx).2, rfl⟩⟩,
      hFs.mulFunctional hχ hχs, hFd.mulFunctional hχ⟩
  choose V hV hVe using fun π => exists_tensor_eq_apply (l := 1 + l) hmem
    (isSmoothKernel_crossArray hP.isSmoothKernel (k := k) (l := l) π hw)
  have key : ∀ H : Functional E (1 + l), H ∈ observableTerms E (1 + l) Set.univ d →
      distSupport H ⊆ (Set.univ.pi fun _ => D) →
        crossContract P F H w = (1 / 2 : ℝ) * ∑ π ∈ crossShuffles k l, H (V π) := fun H hH hHD => by
    rw [← hχF l H hH.1 hHD w hw, crossContract_apply]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => hVe π H d hH)
  rw [key G₀ hG₀ hG₀D]
  simp only [key _ (hG _) (hGD _)]
  exact (tendsto_finsetSum _ fun π _ => hlim _ (hV π)).const_mul _

/-- **The cross terms of series are continuous in the observable.** -/
theorem tendsto_seriesCross (hP : IsContractionKernel P) {A : Series E} (hA : IsInteraction A)
    {O : ℕ → Series E} {O₀ : Series E} (hO : ∀ j i k, O j i k ∈ observableTerms E k Set.univ d)
    (hO₀ : ∀ i k, O₀ i k ∈ observableTerms E k Set.univ d)
    (hsupp : ∀ i k, ∃ D : Set M, IsCompact D ∧
      (∀ j, distSupport (O j i k) ⊆ Set.univ.pi fun _ => D) ∧
        distSupport (O₀ i k) ⊆ Set.univ.pi fun _ => D)
    (hlim : ∀ i k s, IsSmoothKernel s → Tendsto (fun j => O j i k s) atTop (𝓝 (O₀ i k s)))
    (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    Tendsto (fun j => seriesCross P A (O j) i m w) atTop (𝓝 (seriesCross P A O₀ i m w)) := by
  simp only [seriesCross_apply]
  refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun p _ => ?_
  obtain ⟨D, hD, hs, hs₀⟩ := hsupp q.2 (1 + p.1.2)
  exact tendsto_crossContract hP (hA.isDistribution _ _) (hA.hasProperSupport _ _)
    (hA.isSymmetric _ _) (hA.isOfDegree _ _) hD (fun j => hO j _ _) (hO₀ _ _) hs hs₀
    (hlim _ _) (hw.castKernel _)

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  (I : QuantisationOf G S₀) {U : Set M} {p : ℤ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] in
/-- The right hand sides for a multiple of the kernel. -/
theorem hbarShift_contract_smul_kernel (c : ℝ) (P : Kernel E 2) {O : Series E}
    (hO : ∀ i k, IsDistribution (O i k)) (i m : ℕ) (w : Kernel E m) :
    hbarShift (fun _ => contract (c • P)) O i m w =
      c * hbarShift (fun _ => contract P) O i m w := by
  rcases i with _ | i
  · simp [hbarShift]
  · exact contract_smul_kernel c P (hO i _) w

/-- At a parametrix on the segment an observable is the point of its flow. -/
theorem QuantisationOf.observable_eq_of_path {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) {Φ Φ' : Parametrix G} {P : Kernel T.bundle 2} {t : ℝ}
    (hd : IsPropagatorDifference Φ Φ' (t • P)) {γ η : ℝ → Series T.bundle}
    (hγ0 : γ 0 = I.interaction Φ) (hγ : ∀ s, IsInteraction (γ s))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ s : ℝ,
      HasDerivAt (fun s => γ s i m w) (hbarShift (fun _ => contract P) (γ s) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ s) (γ s) i m w) s)
    (hη0 : ∀ i m (w : Kernel T.bundle m), IsTestKernel w → η 0 i m w = O.family Φ i m w)
    (hη : ∀ s i k, IsDistribution (η s i k) ∧ HasCompactSupportIn (η s i k) Set.univ)
    (hdη : ∀ i m, ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ s : ℝ,
      HasDerivAt (fun s => η s i m w)
        (hbarShift (fun _ => contract P) (η s) i m w + seriesCross P (γ s) (η s) i m w) s) :
    O.family Φ' = η t := by
  obtain ⟨γ', η', h0, hi, hη'0, hη'1, hη', hd', hdη'⟩ := hO.isObservableFlow Φ Φ' _ hd
  have hscale : ∀ i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ s : ℝ,
      HasDerivAt (fun s => γ (s * t) i m w)
        (hbarShift (fun _ => contract (t • P)) (γ (s * t)) i m w +
          (1 / 2 : ℝ) * seriesCross (t • P) (γ (s * t)) (γ (s * t)) i m w) s := by
    intro i m hm w hw s
    have h := (hdγ i m hm w hw (s * t)).comp s ((hasDerivAt_id s).mul_const t)
    simp only [id, Function.comp_def, one_mul] at h
    refine h.congr_deriv ?_
    rw [hbarShift_contract_smul_kernel t P (hγ _).isDistribution,
      seriesCross_smul_kernel t P (hγ _).isDistribution (hγ _).isDistribution]
    ring
  have he : ∀ s, γ' s = γ (s * t) := interactionPath_unique (γ' := fun s => γ (s * t)) hi
    (fun s => hγ _) hd' hscale (by simp [h0, hγ0])
  funext i k
  rw [← hη'1, observablePath_unique (η' := fun s => η (s * t)) (N := seriesRank (i, k) + 1) hi
    (fun s i k => ⟨(hη' s i k).1, (hη' s i k).2.2⟩) (fun s => hη _) hdη' (fun i m w hw s => ?_)
    (fun i m _ w hw => by simp [hη'0 i m w hw, hη0 i m w hw]) (Nat.lt_succ_self _) 1, one_mul]
  have h := (hdη i m w hw (s * t)).comp s ((hasDerivAt_id s).mul_const t)
  simp only [id, Function.comp_def, one_mul] at h
  refine h.congr_deriv ?_
  rw [he s, hbarShift_contract_smul_kernel t P fun i k => (hη _ i k).1,
    seriesCross_smul_kernel t P (hγ _).isDistribution fun i k => (hη _ i k).1]
  ring

/-- **Pointwise limits of observables flow**, when their supports at each parametrix and index are
in one compact set. -/
theorem QuantisationOf.isObservableFlow_of_tendsto
    (hP : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2),
      IsPropagatorDifference Φ Ψ P → IsContractionKernel P)
    (hline : ∀ (Φ Ψ : Parametrix G) (P : Kernel T.bundle 2), IsPropagatorDifference Φ Ψ P →
      ∀ t : ℝ, ∃ Φ' : Parametrix G, IsPropagatorDifference Φ Φ' (t • P))
    {x : ℕ → QuantumSeries G} {O : QuantumSeries G} (hx : ∀ j, I.IsObservable U p (x j).family)
    (hsupp : ∀ a Φ, ∃ L : Set M, IsCompact L ∧
      ∀ j, distSupport (x j a Φ) ⊆ Set.univ.pi fun _ => L)
    (hO : ∀ a Φ, IsDistribution (O a Φ) ∧ IsSymmetric (O a Φ) ∧
      HasCompactSupportIn (O a Φ) Set.univ)
    (hlim : ∀ a Φ s, IsSmoothKernel s → Tendsto (fun j => x j a Φ s) atTop (𝓝 (O a Φ s)))
    {Φ Ψ : Parametrix G} {P : Kernel T.bundle 2} (hd : IsPropagatorDifference Φ Ψ P) :
    IsObservableFlow P (I.interaction Φ) (O.family Φ) (O.family Ψ) := by
  obtain ⟨γ, hγ0, hγ1, hγ, hdγ⟩ := I.isRGFlow Φ Ψ P hd
  choose γs ηs hγs0 hγs hη0 hη1 hη hdγs hdη using fun j => (hx j).isObservableFlow Φ Ψ P hd
  have hγe : ∀ j, γs j = γ := fun j => funext fun t =>
    interactionPath_unique (hγs j) hγ (hdγs j) hdγ ((hγs0 j).trans hγ0.symm) t
  simp only [hγe] at hdη
  choose S hS using hline Φ Ψ P hd
  have hxS : ∀ j t, (x j).family (S t) = ηs j t := fun j t =>
    I.observable_eq_of_path (hx j) (hS t) hγ0 hγ hdγ (hη0 j)
      (fun s i k => ⟨(hη j s i k).1, (hη j s i k).2.2⟩) (hdη j)
  have hdeg : ∀ a Φ, O a Φ ∈ observableTerms T.bundle a.2 Set.univ p := fun a Φ =>
    ⟨(hO a Φ).1, (hO a Φ).2.2, (hO a Φ).2.1, fun s hs h0 => tendsto_nhds_unique
      (hlim a Φ s hs.1)
      (tendsto_const_nhds.congr fun j => ((hx j).isOfDegree Φ a.1 a.2 s hs h0).symm)⟩
  -- the values on the segment
  have hlimS : ∀ t i k, ∀ s : Kernel T.bundle k, IsSmoothKernel s →
      Tendsto (fun j => ηs j t i k s) atTop (𝓝 (O.family (S t) i k s)) := fun t i k s hs => by
    refine (hlim (i, k) (S t) s hs).congr fun j => ?_
    rw [← hxS j t]
    rfl
  have hend : ∀ Φ' t, (∀ j i k (w : Kernel T.bundle k), IsTestKernel w →
      (x j).family Φ' i k w = ηs j t i k w) → O.family (S t) = O.family Φ' := fun Φ' t h =>
    funext fun i => funext fun k => (hO (i, k) (S t)).1.ext_of_testKernel (hO (i, k) Φ').1
      fun w hw => tendsto_nhds_unique (hlimS t i k w hw.1)
        ((hlim (i, k) Φ' w hw.1).congr fun j => h j i k w hw)
  refine ⟨γ, fun t => O.family (S t), hγ0, hγ, fun i m w hw => ?_, ?_,
    fun t i k => ⟨(hO (i, k) (S t)).1, (hO (i, k) (S t)).2.1, (hO (i, k) (S t)).2.2⟩, hdγ,
    fun i m w hw t => ?_⟩
  · exact congrFun (congrFun (congrFun
      (hend Φ 0 fun j i k w hw => (hη0 j i k w hw).symm) i) m) w
  · exact hend Ψ 1 fun j i k w _ => by rw [hη1 j]
  -- polynomials of bounded degree converge with their derivatives
  obtain ⟨N, hN⟩ := exists_natDegree_observablePath (E := T.bundle) (i, m)
  choose Q hQ hQe using fun j => hN P γ (ηs j) (hP Φ Ψ P hd) hγ hdγ
    (fun s i k => ⟨(hη j s i k).1, (hη j s i k).2.2⟩) (hdη j) w hw
  let L : ℕ → ℝ[X] := fun r => Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r
  have hf : ∀ j s, ηs j s i m w = ∑ r ∈ range (N + 1), (L r).eval s * ηs j r i m w := fun j s => by
    simp only [hQe j]
    exact eval_eq_sum_basis (hQ j) s
  have hf₀ : ∀ s, O.family (S s) i m w =
      ∑ r ∈ range (N + 1), (L r).eval s * O.family (S r) i m w := fun s =>
    tendsto_nhds_unique (hlimS s i m w hw.1) (((tendsto_finsetSum _ fun (r : ℕ) _ =>
      (hlimS r i m w hw.1).const_mul ((L r).eval s))).congr fun j => (hf j s).symm)
  have hder : ∀ (f : ℕ → ℝ), HasDerivAt (fun s => ∑ r ∈ range (N + 1), (L r).eval s * f r)
      (∑ r ∈ range (N + 1), (derivative (L r)).eval t * f r) t := fun f =>
    HasDerivAt.fun_sum fun r _ => ((L r).hasDerivAt t).mul_const _
  have hD : ∀ j, hbarShift (fun _ => contract P) (ηs j t) i m w +
      seriesCross P (γ t) (ηs j t) i m w =
        ∑ r ∈ range (N + 1), (derivative (L r)).eval t * ηs j r i m w := fun j =>
    (hdη j i m w hw t).unique ((hder fun r : ℕ => ηs j r i m w).congr_of_eventuallyEq
      (.of_forall fun s => hf j s))
  refine ((hder fun r : ℕ => O.family (S r) i m w).congr_of_eventuallyEq
    (.of_forall hf₀)).congr_deriv ?_
  refine tendsto_nhds_unique
    (tendsto_finsetSum _ fun (r : ℕ) _ => (hlimS r i m w hw.1).const_mul _) ?_
  simp only [← hD]
  refine Tendsto.add ?_ ?_
  · rcases i with _ | i
    · simp [hbarShift]
    · exact (hlimS t i (2 + m) _ ((hP Φ Ψ P hd).isSmoothKernel.insertKernel hw.1)).const_mul _
  · refine tendsto_seriesCross (hP Φ Ψ P hd) (hγ t) (d := p) (fun j i k => ?_)
      (fun i k => hdeg (i, k) (S t)) (fun i k => ?_) (hlimS t) i m hw.1
    · rw [← hxS j t]
      exact ⟨(hx j).isDistribution _ i k, (hx j).hasCompactSupportIn _ i k,
        (hx j).isSymmetric _ i k, (hx j).isOfDegree _ i k⟩
    · obtain ⟨D, hD', hs⟩ := hsupp (i, k) (S t)
      obtain ⟨D', -, hD'', hs'⟩ := (hO (i, k) (S t)).2.2
      refine ⟨D ∪ D', hD'.union hD'', fun j => ?_, hs'.trans
        (Set.pi_mono fun _ _ => Set.subset_union_right)⟩
      rw [← hxS j t]
      exact (hs j).trans (Set.pi_mono fun _ _ => Set.subset_union_left)

end BVTheory
