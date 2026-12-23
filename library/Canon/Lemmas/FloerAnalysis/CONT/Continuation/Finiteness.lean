/-
Finiteness of the discs of the continuation equation of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Chains
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness

/-!
# Finiteness for continuation discs

Sequences of continuation discs of classes free of the basepoints converge to chains that
determine their classes, so only finitely many classes carry discs with bounded multiplicities,
and in an admissible diagram only finitely many carry discs at all (Ozsváth and Szabó, Lemma
4.13).  In a class of index zero, when non-constant discs of the two paths have index at least one
and continuation discs index at least zero, a chain is one continuation disc, so the discs of the
class are sequentially compact, and finitely many once they are isolated.

## Main results

* `FloerAnalysis.Continuation.exists_subseq_chain_of_class`: chains in one class.
* `FloerAnalysis.Continuation.finite_classes_of_isAdmissible`: finitely many classes with discs.
* `FloerAnalysis.Continuation.finite_discs_of_index_zero`: finitely many discs in index zero.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

variable {D : PointedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y : D.Generator}

/-- The Dirichlet integrals of the strip forms of the continuation discs of one class are
bounded. -/
theorem exists_dirichletIntegral_le_of_class (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    ∃ B : ℝ, ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  obtain ⟨F, ⟨hfin, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := exists_dirichletIntegral_le_mul A h hK he
  obtain ⟨M, hM⟩ := exists_natCast_bound hfin hoff φ
  exact ⟨_, fun u hu => hC x y φ u hu M hM⟩

/-- **Chains in one class.**  Continuation discs of one class free of the basepoints have a
subsequence that converges to a chain: non-constant discs of `J₀`, one continuation disc at time
zero, non-constant discs of `J₁`. -/
theorem exists_subseq_chain_of_class (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hχ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (u : ℕ → discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ)
      (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d)
      (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (c : ℕ → Fin m → ℝ) (i₀ : Fin m),
      (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ∧
      p 0 = x.1 ∧ p (Fin.last m) = y.1 ∧ (∀ n, c n i₀ = 0) ∧
      (∀ i < i₀, (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
      (∃ ψ, w i₀ ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i₀.castSucc) (p i₀.succ) ψ) ∧
      (∀ i, i₀ < i → (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
      IsChainLimit (fun n q => e (stripForm (u (j n)).1 q)) m (e ∘ p)
        (fun i q => e (stripForm (w i) q)) c := by
  obtain ⟨B, hB⟩ := exists_dirichletIntegral_le_of_class A h hK Tg.contMDiff χ
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, hp0, hpl, hck, hvk, hlo, hhi, hlim, -, -⟩ :=
    exists_subseq_chain_discs A h hK Tg (fun _ => hχ) (fun n => (u n).2) fun n => hB _ (u n).2
  exact ⟨σ, hσ, m + 1, fun i => (p i).1, v, c, k, fun i => (p i).2, congrArg Subtype.val hp0,
    congrArg Subtype.val hpl, hck, fun i hi => ⟨⟨_, (hlo i hi).1⟩, (hlo i hi).2⟩, ⟨_, hvk⟩,
    fun i hi => ⟨⟨_, (hhi i hi).1⟩, (hhi i hi).2⟩, hlim⟩

/-- Finitely many classes free of the basepoints carry continuation discs with multiplicities at
the marked points below a given bound. -/
theorem finite_classes_of_le (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (x y : D.Generator) (M : ℕ) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite := by
  refine Set.not_infinite.1 fun hinf => ?_
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  obtain ⟨C, hC⟩ := exists_dirichletIntegral_le_mul A h hK Tg.contMDiff
  set g := hinf.natEmbedding _
  choose u hu using fun n => (g n).2.2.1
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, -, -, -, -, -, -, -, -, hev⟩ :=
    exists_subseq_chain_discs A h hK Tg (φ := fun n => (g n).1) (fun n => (g n).2.1) hu
      fun n => hC x y _ (u n) (hu n) M (g n).2.2.2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hg := g.injective
    (Subtype.ext (eq_of_heq ((hN₀ N₀ le_rfl).trans (hN₀ _ N₀.le_succ).symm)))
  exact (hσ N₀.lt_succ_self).ne hg

/-- **Finitely many classes with discs.**  In an admissible diagram finitely many classes free of
the basepoints between two generators carry continuation discs. -/
theorem finite_classes_of_isAdmissible (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (hadm : D.IsAdmissible) (x y : D.Generator) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite
    := by
  obtain ⟨F, ⟨hfin, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hcl : ∀ k, IsClosed ((range ∘ D.lower) k) := fun k => (D.isClosed_circles k).1
  have hcu : ∀ k, IsClosed ((range ∘ D.upper) k) := fun k => (D.isClosed_circles k).2
  have hcirc : Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper =
      ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_union_distrib]
    rfl
  have hmarked : ∀ z ∈ A.marked,
      z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun z hz hz' =>
    Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  rw [← finite_coe_iff]
  have hdom : ∀ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty},
      ∃ f : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ.1 f ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := fun φ => by
    obtain ⟨u, hu⟩ := φ.2.2
    exact exists_nonneg_isDomain A hK hu
  choose dom hdomf hpos using hdom
  have hwzero : ∀ φ l, dom φ (D.w l) = 0 := fun φ l =>
    (φ.2.1 l _).1 ((hdomf φ _ (D.w_notMem l) _).2 rfl)
  refine finite_of_nonneg_domain hfin (hcirc ▸ hoff) A.meetsEveryRegion hadm dom
    (fun φ φ' => IsDomain.isPeriodicDomain_sub hcl hcu (hdomf φ) (hdomf φ')
      (by rintro _ ⟨l, rfl⟩; simp [hwzero]))
    (fun φ z hz => hpos φ z (hmarked z hz)) fun φ => ?_
  obtain ⟨M, hM⟩ := exists_natCast_bound hfin hoff φ.1
  refine Finite.of_finite_image ((finite_classes_of_le A h hK x y M).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨φ', hφ', rfl⟩
  refine ⟨φ'.2.1, φ'.2.2, fun z hz n hn => ?_⟩
  rw [(hdomf φ' z (hmarked z hz) n).1 hn, hφ' hz]
  exact hM z hz _ ((hdomf φ z (hmarked z hz) _).2 rfl)

/-- **Compactness in index zero.**  When non-constant discs of the two paths in classes free of
the basepoints have index at least one and continuation discs index at least zero, a sequence of
continuation discs of such a class of index zero has a convergent subsequence. -/
theorem exists_tendsto_subseq_of_index_zero (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t))
    (hge₀ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hge₁ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hgeK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ)
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hχ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0)
    (u : ℕ → discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ) :
    ∃ (q : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ) (j : ℕ → ℕ),
      StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 q) := by
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  obtain ⟨B, hB⟩ := exists_dirichletIntegral_le_of_class A h hK Tg.contMDiff χ
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, hp0, hpl, hck, hvk, hlo, hhi, hlim, hfree, hev⟩ :=
    exists_subseq_chain_discs A h hK Tg (fun _ => hχ) (fun n => (u n).2) fun n => hB _ (u n).2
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
  have hk : 0 ≤ μ k := hgeK _ _ _ (hfree k) _ hvk _ (hμ k)
  have h1 : ∀ i ∈ Finset.univ.erase k, 1 ≤ μ i := fun i hi => by
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hik | hik
    · exact hge₀ _ _ _ (hfree i) _ (hlo i hik).1 (hlo i hik).2 _ (hμ i)
    · exact hge₁ _ _ _ (hfree i) _ (hhi i hik).1 (hhi i hik).2 _ (hμ i)
  have hcard : (m : ℤ) ≤ ∑ i ∈ Finset.univ.erase k, μ i := by
    simpa using Finset.card_nsmul_le_sum (Finset.univ.erase k) μ 1 h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
  obtain rfl : m = 0 := by omega
  obtain rfl : k = 0 := Fin.fin_one_eq_zero k
  refine ⟨⟨v 0, hvk⟩, σ, hσ, tendsto_subtype_rng.2 ?_⟩
  refine (IsChainLimit.tendsto_translate Tg.isClosedEmbedding.isInducing hlim).congr fun n => ?_
  exact GLUB.eq_of_forall_stripPointIn fun s t => by
    rw [GLUB.translate_stripPointIn, hck n, add_zero]
    rfl

/-- **Finitely many discs in index zero.**  Isolated discs of a class of index zero free of the
basepoints are finitely many. -/
theorem finite_discs_of_index_zero (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t))
    (hge₀ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hge₁ : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    (hgeK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ)
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hχ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ₀ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0)
    (hchart : ∀ u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ,
      ∃ e : OpenPartialHomeomorph
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ)
        (EuclideanSpace ℝ (Fin 0)), u ∈ e.source) :
    (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ).Finite :=
  Set.finite_coe_iff.1 (finite_of_zero_dimensional hchart fun f =>
    exists_tendsto_subseq_of_index_zero A h hK hge₀ hge₁ hgeK hχ hμ₀ f)

end FloerAnalysis.Continuation
