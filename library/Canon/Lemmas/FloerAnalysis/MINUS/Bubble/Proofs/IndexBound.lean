/-
Unbounded gradient costs two units of Maslov index.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.BubbledChain
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.GradientBound

/-!
# The index bound for discs with unbounded gradient

Suppose that `μ(φ) - 2 ∑ n_w(φ) = M x - M y` for the classes `φ` from `x` to `y`, the sum over
the basepoints, and that non-constant discs have index at least one.  Discs of one index between
two generators with bounded Dirichlet integrals and unbounded gradient leave a bubbled chain, so
the index is at least two, and it is two only for loops.  In the other cases the discs have chain
subsequences.

## Main results

* `FloerAnalysis.AnalyticData.two_le_index_of_chain`: the index against a shorter chain.
* `FloerAnalysis.AnalyticData.two_le_index_of_gradient_tendsto_sum`: the bound.
* `FloerAnalysis.AnalyticData.hasChainSubseq_of_index_sum`: compactness below the bound.
* `FloerAnalysis.AnalyticData.hasChainSubseq_of_index`: compactness with one basepoint.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hJ : A.IsPath J) {N : ℕ}
  {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
  (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
  {M : D.Generator → ℤ}

section Sum

variable
  (h1 : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
  {x y : D.Generator}
  {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 (φ n))
  {μ : ℤ} (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) μ)
  {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)

variable (hM : ∀ (x y : D.Generator)
  (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
  (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)

include hM in
omit A in
/-- **The index of a shorter chain.**  A class of index `μ` between the ends of a chain of classes
of index at least one whose multiplicities at the basepoints sum to less than those of the class
has `2 ≤ μ`, and `μ = 2` only if it is a loop. -/
theorem two_le_index_of_chain {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ} {m : Fin D.k → ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hm : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (m i)) {l : ℕ}
    {p : Fin (l + 1) → D.Generator}
    {ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p i.castSucc).1 (p i.succ).1} {r : Fin D.k → Fin l → ℤ} (hp0 : p 0 = x)
    (hp1 : p (Fin.last l) = y)
    (hr : ∀ i i₀, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (ψ i) (r i₀ i))
    (hone : ∀ i ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (ψ i) ν → 1 ≤ ν)
    (hsum : ∑ i₀, ∑ i, r i₀ i + 1 ≤ ∑ i₀, m i₀) : 2 ≤ μ ∧ (μ = 2 → x = y) := by
  choose ν hν _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
  have hlen : (l : ℤ) ≤ ∑ i, ν i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hone i _ (hν i)
  have htel : ∑ i : Fin l, (M (p i.castSucc) - M (p i.succ)) = M x - M y := by
    have h := (Fin.sum_univ_castSucc fun j => M (p j)).symm.trans
      (Fin.sum_univ_succ fun j => M (p j))
    rw [Finset.sum_sub_distrib, ← hp0, ← hp1]
    linarith
  have hdeg : ∑ i, ν i - 2 * ∑ i₀, ∑ i, r i₀ i = M x - M y := by
    rw [← htel, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (hM _ _ _ _ (fun i₀ => r i₀ i) (hν i) (hr i)).symm
  have hφ := hM x y _ μ m hμ hm
  simp only [maslovDifference] at hφ
  refine ⟨by omega, fun h2 => ?_⟩
  obtain rfl : l = 0 := by omega
  exact hp0.symm.trans hp1

include hJ T hM h1 hu hμ hB in
/-- **The index bound.**  Discs of index `μ` with gradient tending to infinity have `2 ≤ μ`, and
`μ = 2` only if they are loops. -/
theorem two_le_index_of_gradient_tendsto_sum {P : ℕ → ℝ × ℝ}
    (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) : 2 ≤ μ ∧ (μ = 2 → x = y) := by
  choose a ha using fun n i => CLS.exists_hasClassMultiplicity
    (fun j => (D.w_notMem_circle i j).1) (fun j => (D.w_notMem_circle i j).2) (φ n)
  have hnn : ∀ n i, 0 ≤ a n i := fun n i =>
    GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ (hu n) (D.w_notMem i) (ha n i)
  have htot : ∀ n, 2 * ∑ i, a n i = μ - (M x - M y) := fun n => by
    have := hM x y _ μ (a n) (hμ n) (ha n)
    simp only [maslovDifference] at this
    linarith
  -- a subsequence has the same multiplicities throughout
  have hfin : (range a).Finite := by
    refine (Set.Finite.pi fun _ : Fin D.k => Set.finite_Icc (0 : ℤ) (μ - (M x - M y))).subset ?_
    rintro _ ⟨n, rfl⟩ i -
    refine ⟨hnn n i, ?_⟩
    have h := Finset.single_le_sum (fun j _ => hnn n j) (Finset.mem_univ i)
    linarith [htot n, hnn n i]
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ n in atTop, a n = m := by
    by_contra! hno
    obtain ⟨n, hn⟩ := ((hfin.eventually_all (l := atTop)).2 fun m _ => hno m).exists
    exact hn (a n) (mem_range_self n) rfl
  obtain ⟨σ, hσ, hσm⟩ := extraction_of_frequently_atTop hm
  obtain ⟨l, p, v, ψ, r, hp0, hp1, hv, -, hsum⟩ := A.exists_bubbled_chain_basepoints hJ T
    (fun n => hu (σ n)) (m := m) (fun n i => ⟨_, le_rfl, hσm n ▸ ha (σ n) i⟩)
    (fun n => hB (σ n)) (fun n => hP (σ n)) (hbig.comp hσ.tendsto_atTop)
  exact two_le_index_of_chain hM (hμ (σ 0)) (fun i => hσm 0 ▸ ha (σ 0) i) hp0 hp1
    (fun i i₀ => ((hv i).2.2 i₀).2) (fun i => h1 _ _ _ (v i) (hv i).1 (hv i).2.1) hsum

include hJ T hM h1 hu hμ hB in
/-- **Compactness below the bound.**  Discs of index at most one, or of index two between
different generators, with bounded Dirichlet integrals have a chain subsequence. -/
theorem hasChainSubseq_of_index_sum (hlow : μ ≤ 1 ∨ μ = 2 ∧ x ≠ y) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u := by
  refine (A.hasChainSubseq_or_exists_gradient_tendsto hJ T (fun n => (hu n).2.1)
    (fun n => (hu n).2.2.2)
    (fun n => (holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y (φ n) (u n) (hu n)).1)
    hB).resolve_right ?_
  rintro ⟨σ, P, -, hP, hbig⟩
  obtain ⟨h2, hloop⟩ := A.two_le_index_of_gradient_tendsto_sum hJ T h1 (fun n => hu (σ n))
    (fun n => hμ (σ n)) (fun n => hB (σ n)) hM hP hbig
  rcases hlow with h | ⟨h, hne⟩
  · omega
  · exact hne (hloop h)

end Sum

section OneBasepoint

variable [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)

include hM in
omit A in
/-- With one basepoint the sum over the basepoints is its term. -/
theorem maslovDifference_of_subsingleton (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin D.k → ℤ) (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) :
    M x - M y = maslovDifference μ nw := by
  rw [maslovDifference, Fintype.sum_subsingleton _ i₀, hM x y φ μ _ hφ (hn i₀)]

variable
  (h1 : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
  {x y : D.Generator}
  {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 (φ n))
  {μ : ℤ} (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) μ)
  {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)

include hJ T hM h1 hu hμ hB in
/-- **Compactness below the bound with one basepoint.** -/
theorem hasChainSubseq_of_index (hlow : μ ≤ 1 ∨ μ = 2 ∧ x ≠ y) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u :=
  A.hasChainSubseq_of_index_sum hJ T h1 hu hμ hB (maslovDifference_of_subsingleton i₀ hM) hlow

end OneBasepoint

end AnalyticData

end FloerAnalysis
