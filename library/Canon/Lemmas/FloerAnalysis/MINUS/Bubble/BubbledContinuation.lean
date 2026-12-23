/-
Continuation discs of index at most one have bounded derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.AdmissibleBound
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.BubbledFamily
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay

/-!
# Bubbled chains of the continuation equation

Let `K` join the paths `J₀` and `J₁`.  Discs of the continuation equation with unbounded
gradient leave a chain of discs of `J₀`, of `J₁` and of the continuation equation with a smaller
multiplicity at one of the basepoints.  So if `μ - 2 ∑ n_w` is the difference of a grading at the
ends, if discs of `J₀` and `J₁` that are not constant have index at least one and discs of `K`
index at least zero, the gradient of discs of `K` of index at most one is bounded; if moreover the
diagram is admissible, their Dirichlet integrals and all their derivatives are.

## Main results

* `FloerAnalysis.Continuation.exists_member_of_translates`: discs of translates as members.
* `FloerAnalysis.Continuation.exists_bubbled_chain_basepoints`: the chain.
* `FloerAnalysis.Continuation.exists_gradient_bound_of_index`: the bound on the gradient.
* `FloerAnalysis.Continuation.exists_isBoundedSolution_of_index`: discs of index at most one
  as bounded solutions.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Continuation

variable {D : PointedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {N : ℕ}
  {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}

/-- A non-constant solution for a member of the translates is a disc of one of the two paths or,
translated, a continuation disc of the same class. -/
theorem exists_member_of_translates (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∃ h : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v,
      Quot.mk _ ⟨v, h⟩ = φ)
    {r : EReal} (hsol : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (translates K J₀ J₁ r) univ (stripForm v))
    (hne : ∃ z z', v z ≠ v z') :
    ∃ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ ∧ (∃ z z', w z ≠ w z') ∨
        w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ ∧ (∃ z z', w z ≠ w z') ∨
        w ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ := by
  obtain ⟨hw, hcls⟩ := hW
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  have hJ₁ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (stripForm v)
      (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    hsol.contMDiffOn.mono fun z hz => ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩
  revert hsol
  induction r using EReal.rec with
  | bot =>
    exact fun hsol => ⟨v, Or.inl ⟨⟨hJ₀.1, hw, hcls,
      isHolomorphicDisk_of_strip hJ₀.1.1 (fun _ _ => rfl) hsm fun z hz =>
        hsol.equation z ⟨mem_univ _, hz⟩⟩, hne⟩⟩
  | top =>
    exact fun hsol => ⟨v, Or.inr (Or.inl ⟨⟨hJ₁.1, hw, hcls,
      isHolomorphicDisk_of_strip hJ₁.1.1 (fun _ _ => rfl) hsm fun z hz =>
        hsol.equation z ⟨mem_univ _, hz⟩⟩, hne⟩)⟩
  | coe a =>
    intro hsol
    have hva : v ∈ discs (fun t => K (t + a)) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ :=
      (mem_discs_iff (h.comp_add a)).2
        ⟨hw, hcls, hsm, fun z hz => hsol.equation z ⟨mem_univ _, hz, mem_univ _⟩⟩
    have hback := translate_mem_discs (h.comp_add a) hva (-a)
    simp only [neg_add_cancel_right] at hback
    exact ⟨_, Or.inr (Or.inr hback)⟩

/-- **Bubbled chains of continuation discs.**  Continuation discs between `x` and `y` of
multiplicity at most `m i` at the basepoint `i`, with bounded Dirichlet integral and gradient
tending to infinity, give a chain from `x` to `y` of non-constant discs of the two paths and of
continuation discs, of non-negative multiplicities with sums at most `m i`, one of them smaller. -/
theorem exists_bubbled_chain_basepoints (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {m : Fin D.k → ℤ}
    (hm : ∀ n i, ∃ a ≤ m i,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ n) a)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (n : Fin D.k → Fin l → ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, (v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
              (∃ z z', v i z ≠ v i z') ∨
          v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
              (∃ z z', v i z ≠ v i z') ∨
          v i ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc).1
            (p i.succ).1 (ψ i)) ∧
        ∀ i₀, 0 ≤ n i₀ i ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (ψ i) (n i₀ i)) ∧
      (∀ i₀, ∑ i, n i₀ i ≤ m i₀) ∧ ∑ i₀, ∑ i, n i₀ i + 1 ≤ ∑ i₀, m i₀ := by
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming A h hK
  obtain ⟨l, p, v, idx, ψ, k, hp0, hp1, hv, hsum⟩ := A.exists_bubbled_family_basepoints Tg
    (isStructureFamily_translates A h hK)
    (fun r z hz => by
      obtain ⟨τ, -, hτ⟩ := h.exists_translates_eq r z
      rw [hτ]
      exact (hK τ).2.1 z.1 hz.1)
    hC₁
    (fun r z hz => by
      obtain ⟨τ, -, hτ⟩ := h.exists_translates_eq r z
      rw [hτ]
      exact fun q hq a b hab => (htame τ z.1 (Ioo_subset_Icc_self hz.1) q hq a b hab).2)
    (fun r τ => ⟨r + (τ : EReal), by
      rw [← translates_shift]
      funext z
      congr 1
      exact Prod.ext (add_zero _) rfl⟩)
    (fun r => by
      obtain ⟨a, -, χ, hχ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (r n)
      exact ⟨χ, a, hχ, fun q z hz z' hz' => h.tendsto_translates hlim q hz hz'⟩)
    (fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩) (r := fun _ => ((0 : ℝ) : EReal))
    (fun n => translates_zero (K := K) (J₀ := J₀) (J₁ := J₁) ▸
      isStripSolution_stripForm A h hK (hu n))
    hm hB hP hbig
  choose w hw using fun i =>
    exists_member_of_translates A h hK (hv i).1 (hv i).2.1 (hv i).2.2.1
  exact ⟨l, p, w, ψ, k, hp0, hp1, fun i => ⟨hw i, (hv i).2.2.2⟩, hsum⟩

variable {M : D.Generator → ℤ}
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

include hM h₀ h₁ hK₀ in
/-- **The gradient bound.**  Continuation discs of index at most one with bounded Dirichlet
integrals have one bound on the gradient. -/
theorem exists_gradient_bound_of_index (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (B : ℝ) :
    ∃ G : ℝ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
        ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
          dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B →
            ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
              ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  have : Finite D.Generator := D.finite_generator
  suffices hxy : ∀ q : D.Generator × D.Generator, ∃ G : ℝ, ∀
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q.1.1 q.2.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
        ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q.1.1 q.2.1 φ,
          dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B →
            ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
              ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G by
    choose G hG using hxy
    obtain ⟨G', hG'⟩ := Finite.exists_le G
    exact ⟨G', fun x y φ μ hμ hle u hu hB z hz =>
      (hG (x, y) φ μ hμ hle u hu hB z hz).trans (hG' (x, y))⟩
  rintro ⟨x, y⟩
  dsimp only
  by_contra hcon
  push Not at hcon
  choose φ μ hμ hle u hu hB P hP hbig using fun n : ℕ => hcon n
  -- a subsequence has the same multiplicities throughout
  choose f hf hnn using fun n => exists_nonneg_isDomain A hK (hu n)
  set a : ℕ → Fin D.k → ℤ := fun n i => f n (D.w i) with ha
  have hmult : ∀ n i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ n)
      (a n i) := fun n i => (hf n _ (D.w_notMem i) _).2 rfl
  have htot : ∀ n, 2 * ∑ i, a n i ≤ 1 - (M x - M y) := fun n => by
    have := hM x y _ (μ n) (a n) (hμ n) (hmult n)
    simp only [maslovDifference] at this
    linarith [hle n]
  have hfin : (range a).Finite := by
    refine (Set.Finite.pi fun _ : Fin D.k => Set.finite_Icc (0 : ℤ) (1 - (M x - M y))).subset ?_
    rintro _ ⟨n, rfl⟩ i -
    refine ⟨hnn n _ (D.w_notMem i), ?_⟩
    have h := Finset.single_le_sum (fun j _ => hnn n _ (D.w_notMem j)) (Finset.mem_univ i)
    linarith [htot n, hnn n _ (D.w_notMem i)]
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ n in atTop, a n = m := by
    by_contra! hno
    obtain ⟨n, hn⟩ := ((hfin.eventually_all (l := atTop)).2 fun m _ => hno m).exists
    exact hn (a n) (mem_range_self n) rfl
  obtain ⟨σ, hσ, hσm⟩ := extraction_of_frequently_atTop hm
  obtain ⟨l, p, v, ψ, r, hp0, hp1, hv, -, hsum⟩ := exists_bubbled_chain_basepoints A h hK Tg
    (fun n => hu (σ n)) (m := m) (fun n i => ⟨_, le_rfl, hσm n ▸ hmult (σ n) i⟩)
    (fun n => hB (σ n)) (fun n => hP (σ n))
    ((tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop)
  choose ν hν _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
  have hnn : 0 ≤ ∑ i, ν i := Finset.sum_nonneg fun i _ => by
    rcases (hv i).1 with ⟨hm, hne⟩ | ⟨hm, hne⟩ | hm
    · linarith [h₀ _ _ _ (v i) hm hne _ (hν i)]
    · linarith [h₁ _ _ _ (v i) hm hne _ (hν i)]
    · exact hK₀ _ _ _ (v i) hm _ (hν i)
  have htel : ∑ i : Fin l, (M (p i.castSucc) - M (p i.succ)) = M x - M y := by
    have h := (Fin.sum_univ_castSucc fun j => M (p j)).symm.trans
      (Fin.sum_univ_succ fun j => M (p j))
    rw [Finset.sum_sub_distrib, ← hp0, ← hp1]
    linarith
  have hdeg : ∑ i, ν i - 2 * ∑ i₀, ∑ i, r i₀ i = M x - M y := by
    rw [← htel, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (hM _ _ _ _ (fun i₀ => r i₀ i) (hν i) fun i₀ => ((hv i).2 i₀).2).symm
  have hφ := hM x y _ _ m (hμ (σ 0)) fun i => hσm 0 ▸ hmult (σ 0) i
  simp only [maslovDifference] at hφ
  have := hle (σ 0)
  omega

include hM h₀ h₁ hK₀ in
/-- **Discs of index at most one as bounded solutions.**  In an admissible diagram all
continuation discs of index at most one have one bound on the Dirichlet integral and common
bounds on all derivatives. -/
theorem exists_isBoundedSolution_of_index (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t))
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (hadm : D.IsAdmissible) :
    ∃ (B : ℝ) (C : ℕ → ℝ), 0 ≤ B ∧ ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
        ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
          IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e (pointFamily K)
            B C (stripForm u) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Finite D.Generator := D.finite_generator
  obtain ⟨F, ⟨hfin, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  -- the multiplicities at the marked points are bounded
  choose L hL using fun (q : D.Generator × D.Generator) (n : Fin D.k → ℤ) =>
    A.exists_domain_bound hadm q.1 q.2 n
  obtain ⟨L', hL'⟩ := Finite.exists_le fun q : D.Generator × D.Generator =>
    (Fintype.piFinset fun _ : Fin D.k => Finset.Icc 0 (1 - (M q.1 - M q.2))).sup (L q)
  obtain ⟨C₀, hC₀⟩ := exists_dirichletIntegral_le_mul A h hK Tg.contMDiff
  set B : ℝ := ((C₀ * L' : ℝ≥0) : ℝ)
  have hdir : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
        ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
          dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
    intro x y φ μ hμ hle u hu
    obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain A hK hu
    have hn := hM x y φ μ (fun i => f (D.w i)) hμ fun i => (hf _ (D.w_notMem i) _).2 rfl
    simp only [maslovDifference] at hn
    have hmem : (fun i => f (D.w i)) ∈
        Fintype.piFinset fun _ : Fin D.k => Finset.Icc 0 (1 - (M x - M y)) := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨hpos _ (D.w_notMem i), ?_⟩
      have h := Finset.single_le_sum (fun j _ => hpos _ (D.w_notMem j)) (Finset.mem_univ i)
      linarith [hpos _ (D.w_notMem i)]
    refine hC₀ x y φ u hu L' fun z hz a ha => ?_
    rw [(hf z (hmarked z hz) a).1 ha]
    refine (hL (x, y) _ φ f hf (fun z hz => hpos z (hmarked z hz)) (fun _ => rfl) z hz).trans ?_
    exact_mod_cast (Finset.le_sup (f := L (x, y)) hmem).trans (hL' (x, y))
  obtain ⟨G, hG⟩ := exists_gradient_bound_of_index A hM h₀ h₁ hK₀ h hK Tg B
  let S : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    {u | ∃ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ μ ≤ 1 ∧
        u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ}
  have hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun _ : S => pointFamily K) :=
    translates_zero (K := K) (J₀ := J₀) (J₁ := J₁) ▸
      (isStructureFamily_translates A h hK).comp fun _ : S => ((0 : ℝ) : EReal)
  have hsol : ∀ u : S, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (pointFamily K) univ (stripForm u.1) := fun ⟨u, hu⟩ => by
    obtain ⟨x, y, φ, μ, -, -, hu⟩ := hu
    exact isStripSolution_stripForm A h hK hu
  have hgrad : ∀ u : S, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ (e ∘ stripForm u.1) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := fun ⟨u, hu⟩ => by
    obtain ⟨x, y, φ, μ, hμ, hle, hu⟩ := hu
    exact hG x y φ μ hμ hle u hu (hdir x y φ μ hμ hle u hu)
  choose C hC using exists_deriv_bound_of_gradient_bound Tg hfam hsol isCompact_univ
    (fun _ _ _ => mem_univ _) hgrad
  exact ⟨B, C, NNReal.coe_nonneg _, fun x y φ μ hμ hle u hu =>
    ⟨isStripSolution_stripForm A h hK hu, hdir x y φ μ hμ hle u hu,
      fun k => hC k ⟨u, x, y, φ, μ, hμ, hle, hu⟩⟩⟩

end FloerAnalysis.Continuation
