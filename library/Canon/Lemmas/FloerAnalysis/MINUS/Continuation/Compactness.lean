/-
Compactness for continuation discs of index at most one with any multiplicities at the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.BubbledContinuation

/-!
# Compactness of continuation discs of small index

On an admissible diagram with any number of basepoints and a grading `μ - 2 ∑ n_w`, let a
family join two paths whose non-constant discs have index at least one, and let its solutions
have index at least zero.  As bubbles cost at least two of the index, solutions of index at most
one are uniformly bounded.  So they subconverge to chains that determine their classes: finitely
many classes of index at most one carry solutions, and the solutions of a class of index zero are
sequentially compact, hence finitely many once isolated.

## Main results

* `FloerAnalysis.Continuation.exists_subseq_chain_of_bounded`: chains of bounded solutions.
* `FloerAnalysis.Continuation.exists_tendsto_subseq_of_chain`: chains in index zero converge.
* `FloerAnalysis.Continuation.exists_subseq_chain_of_index`: the chains.
* `FloerAnalysis.Continuation.finite_classes_of_index`: finitely many classes.
* `FloerAnalysis.Continuation.finite_points_of_index_zero`: finitely many solutions of index zero.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

variable {D : PointedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
  (h₀ : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
  (h₁ : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
  (hK₀ : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 0 ≤ μ)
  (hadm : D.IsAdmissible)

/-- **Chains of bounded solutions.**  A sequence of solutions with one bound on the Dirichlet
integral and on each derivative has a subsequence that converges to a chain, non-constant discs of
`J₀`, one solution at time zero, non-constant discs of `J₁`, whose juxtaposition is eventually
the class. -/
theorem exists_subseq_chain_of_bounded (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {B : ℝ} (hB : 0 ≤ B) {C : ℕ → ℝ} {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hv : ∀ n, IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e
      (pointFamily K) B C (stripForm (u n))) :
    ∃ (σ : ℕ → ℕ) (m : ℕ) (k : Fin (m + 1)) (p : Fin (m + 2) → D.Generator)
      (v : Fin (m + 1) → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ i : Fin (m + 1), WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (c : ℕ → Fin (m + 1) → ℝ),
      StrictMono σ ∧ p 0 = x ∧ p (Fin.last (m + 1)) = y ∧
      (∀ n, c n k = 0) ∧
      v k ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p k.castSucc).1 (p k.succ).1 (ψ k) ∧
      (∀ i < k, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧
      (∀ i, k < i → v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (σ n)) z)) (m + 1) (fun j => e (p j).1)
        (fun i z => e (stripForm (v i) z)) c ∧
      ∀ᶠ n in atTop, φ (σ n) ≍ GLUA.juxtaposeChain (fun j => (p j).1) ψ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  have hJ₁ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  choose hfam hW hφ hsm heq using hu
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, hp, hp0, hpl, hck, hvk, hlo, hhi, hlim⟩ :=
    h.exists_chain_of_bounded hJ₀.1 hJ₁.1 Tg
      (fun q hq => isTamedCorner_translates A h hK hq) hB (x := x.1) (y := y.1) x.2 y.2 hW hv
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun q q' => (SymmetricProductSpace.mk_eq_mk_iff q q').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  have hWv : ∀ i, ∃ hv : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (p i.castSucc) (p i.succ) (v i), Quot.mk _ ⟨v i, hv⟩ = ψ i := fun i => by
    rcases lt_trichotomy i k with hik | rfl | hik
    · exact ⟨(hlo i hik).1.2.choose, (hlo i hik).1.2.choose_spec.1⟩
    · exact ⟨hvk.2.choose, hvk.2.choose_spec.1⟩
    · exact ⟨(hhi i hik).1.2.choose, (hhi i hik).1.2.choose_spec.1⟩
  choose hWv hclass using hWv
  obtain ⟨x, hxmem⟩ := x
  obtain ⟨y, hymem⟩ := y
  subst hp0 hpl
  have hev := hlim.eventually_eq_juxtaposeChain P Tg.isClosedEmbedding.continuous
    Tg.isClosedEmbedding.injective hp (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩
  simp only [hφ, hclass] at hev
  exact ⟨σ, m, k, fun j => ⟨p j, hp j⟩, v, ψ, c, hσ, rfl, rfl, hck, hvk, hlo, hhi, hlim,
    hev.mono fun n hn => heq_of_eq hn⟩

include h₀ h₁ hK₀ in
/-- **Chains in index zero converge.**  When the non-constant discs of the two paths have index at
least one and the solutions index at least zero, a chain of solutions of a class of index zero is
one solution, to which the subsequence converges. -/
theorem exists_tendsto_subseq_of_chain {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0)
    (u : ℕ → discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ)
    (hchain : ∃ (σ : ℕ → ℕ) (m : ℕ) (k : Fin (m + 1)) (p : Fin (m + 2) → D.Generator)
        (v : Fin (m + 1) → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (ψ : ∀ i : Fin (m + 1), WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc).1 (p i.succ).1)
        (c : ℕ → Fin (m + 1) → ℝ),
        StrictMono σ ∧ p 0 = x ∧ p (Fin.last (m + 1)) = y ∧
        (∀ n, c n k = 0) ∧
        v k ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p k.castSucc).1 (p k.succ).1 (ψ k) ∧
        (∀ i < k, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
          ∃ z z', v i z ≠ v i z') ∧
        (∀ i, k < i → v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
          ∃ z z', v i z ≠ v i z') ∧
        IsChainLimit (fun n z => e (stripForm (u (σ n)).1 z)) (m + 1) (fun j => e (p j).1)
          (fun i z => e (stripForm (v i) z)) c ∧
        ∀ᶠ _n : ℕ in atTop, χ ≍ GLUA.juxtaposeChain (fun j => (p j).1) ψ) :
    ∃ (q : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ) (j : ℕ → ℕ),
      StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 q) := by
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, hp0, hpl, hck, hvk, hlo, hhi, hlim, hev⟩ := hchain
  subst hp0 hpl
  obtain ⟨n, hn⟩ := hev.exists
  obtain rfl := eq_of_heq hn
  choose μ hμ _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
  obtain ⟨ν, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (GLUA.juxtaposeChain (fun j => (p j).1) ψ)
  have hsum : (∑ i, μ i) = 0 := (huniq _ (GLUA.isMaslovIndex_juxtaposeChain
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (fun j => (p j).2) hμ)).trans
      (huniq 0 hμ₀).symm
  have hk : 0 ≤ μ k := hK₀ _ _ _ _ hvk _ (hμ k)
  have hone : ∀ i ∈ Finset.univ.erase k, 1 ≤ μ i := fun i hi => by
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hik
    · exact h₀ _ _ _ _ (hlo i hik).1 (hlo i hik).2 _ (hμ i)
    · exact h₁ _ _ _ _ (hhi i hik).1 (hhi i hik).2 _ (hμ i)
  have hcard : (m : ℤ) ≤ ∑ i ∈ Finset.univ.erase k, μ i := by
    simpa using Finset.card_nsmul_le_sum (Finset.univ.erase k) μ 1 hone
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
  obtain rfl : m = 0 := by omega
  obtain rfl : k = 0 := Fin.fin_one_eq_zero k
  refine ⟨⟨v 0, hvk⟩, σ, hσ, tendsto_subtype_rng.2 ?_⟩
  refine (IsChainLimit.tendsto_translate Tg.isClosedEmbedding.isInducing hlim).congr fun n => ?_
  exact GLUB.eq_of_forall_stripPointIn fun s t => by
    rw [GLUB.translate_stripPointIn, hck n, add_zero]
    rfl

include hM h₀ h₁ hK₀ hadm

/-- **Chains of solutions of index at most one.**  A sequence of solutions in classes of index at
most one has a subsequence that converges to a chain, non-constant discs of `J₀`, one solution at
time zero, non-constant discs of `J₁`, whose juxtaposition is eventually the class. -/
theorem exists_subseq_chain_of_index (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ : ∀ n, ∃ μ ≤ 1, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) μ)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ n)) :
    ∃ (σ : ℕ → ℕ) (m : ℕ) (k : Fin (m + 1)) (p : Fin (m + 2) → D.Generator)
      (v : Fin (m + 1) → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ i : Fin (m + 1), WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (c : ℕ → Fin (m + 1) → ℝ),
      StrictMono σ ∧ p 0 = x ∧ p (Fin.last (m + 1)) = y ∧
      (∀ n, c n k = 0) ∧
      v k ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p k.castSucc).1 (p k.succ).1 (ψ k) ∧
      (∀ i < k, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧
      (∀ i, k < i → v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (σ n)) z)) (m + 1) (fun j => e (p j).1)
        (fun i z => e (stripForm (v i) z)) c ∧
      ∀ᶠ n in atTop, φ (σ n) ≍ GLUA.juxtaposeChain (fun j => (p j).1) ψ := by
  obtain ⟨B, C, hB, hC⟩ :=
    exists_isBoundedSolution_of_index A hM h₀ h₁ hK₀ h hK Tg hadm
  exact exists_subseq_chain_of_bounded A h hK Tg hB hu fun n =>
    let ⟨μ, hle, hμn⟩ := hμ n
    hC x y (φ n) μ hμn hle (u n) (hu n)

/-- **Finitely many classes of index at most one with solutions** between two generators. -/
theorem finite_classes_of_index (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (x y : D.Generator) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      (∃ μ ≤ 1, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) ∧
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite
    := by
  refine Set.not_infinite.1 fun hinf => ?_
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  set g := hinf.natEmbedding _
  choose u hu using fun n => (g n).2.2
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, -, -, -, -, -, -, -, hev⟩ :=
    exists_subseq_chain_of_index A hM h₀ h₁ hK₀ hadm h hK Tg (φ := fun n => (g n).1)
      (fun n => (g n).2.1) hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hg := g.injective
    (Subtype.ext (eq_of_heq ((hN₀ N₀ le_rfl).trans (hN₀ _ N₀.le_succ).symm)))
  exact (hσ N₀.lt_succ_self).ne hg

/-- **Compactness in index zero.**  A sequence of solutions of a class of index zero has a
convergent subsequence. -/
theorem exists_tendsto_subseq_of_grading (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) {x y : D.Generator}
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0)
    (u : ℕ → discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ) :
    ∃ (q : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ) (j : ℕ → ℕ),
      StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 q) := by
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  exact exists_tendsto_subseq_of_chain h₀ h₁ hK₀ Tg hμ₀ u
    (exists_subseq_chain_of_index A hM h₀ h₁ hK₀ hadm h hK Tg (φ := fun _ => χ)
      (fun _ => ⟨0, zero_le_one, hμ₀⟩) fun n => (u n).2)

/-- **Finitely many solutions of index zero** between two generators, once those of each class
are isolated. -/
theorem finite_points_of_index_zero (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (x y : D.Generator)
    (hchart : ∀ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0 →
      ∀ u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ,
      ∃ e : OpenPartialHomeomorph
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ)
        (EuclideanSpace ℝ (Fin 0)), u ∈ e.source) :
    Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0},
      discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1) := by
  set S := {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
      (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}
  have : Finite S := ((finite_classes_of_index A hM h₀ h₁ hK₀ hadm h hK x y).subset
    fun φ hφ => ⟨⟨0, zero_le_one, hφ.1⟩, hφ.2⟩).to_subtype
  have (φ : S) : Finite (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ.1) := finite_of_zero_dimensional (hchart φ.1 φ.2.1) fun f =>
    exists_tendsto_subseq_of_grading A hM h₀ h₁ hK₀ hadm h hK φ.2.1 f
  refine Finite.of_injective (β := Σ φ : S, discs K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1)
    (fun q => ⟨⟨q.1.1, q.1.2, q.2.1, q.2.2⟩, q.2⟩) ?_
  rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ he
  cases he
  rfl

end FloerAnalysis.Continuation
