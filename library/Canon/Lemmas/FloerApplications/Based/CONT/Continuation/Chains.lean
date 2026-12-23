/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Bounds
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Chains

/-!
# Compactness for continuation discs, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Continuation.Chains`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based.Continuation

open FloerAnalysis
open FloerAnalysis.Continuation

variable {D : BasedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- **Compactness for continuation discs of a diagram.**  Discs of the continuation equation of
classes free of the basepoints, with bounded Dirichlet integrals, have a subsequence that
converges to a chain: non-constant discs of `J₀`, one disc of the continuation equation at time
zero, non-constant discs of `J₁`.  All members are free of the basepoints and their juxtaposition
is eventually the class of the disc. -/
theorem exists_subseq_chain_discs (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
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
      (∀ i, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (ψ i)) ∧
      ∀ᶠ n in atTop, φ (σ n) ≍ GLUA.juxtaposeChain (fun j => (p j).1) ψ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hB' : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal (max B 0) :=
    fun n => (hB n).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))
  obtain ⟨C, hC⟩ := exists_isBoundedSolution A h hK Tg (x := fun _ => x) (y := fun _ => y) hfree
    hu hB'
  choose hfam hW hφ hsm heq using hu
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  have hJ₁ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  obtain ⟨σ, m, k, p, v, ψ, c, hσ, hp, hp0, hpl, hck, hvk, hlo, hhi, hlim⟩ :=
    h.exists_chain_of_bounded hJ₀.1 hJ₁.1 Tg
      (fun q hq => isTamedCorner_translates A h hK hq) (le_max_right B 0) (x := x.1) (y := y.1)
      x.2 y.2 hW hC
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
  refine ⟨σ, m, k, fun j => ⟨p j, hp j⟩, v, ψ, c, hσ, rfl, rfl, hck, hvk, hlo, hhi, hlim, ?_,
    hev.mono fun n hn => heq_of_eq hn⟩
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨F, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  refine GLUA.isWFree_of_juxtaposeChain (fun l => D.w_notMem l) hp (hn ▸ hfree (σ n))
    fun i l ν hν => ?_
  rcases lt_trichotomy i k with hik | rfl | hik
  · exact hasClassMultiplicity_nonneg (fun j => (D.isClosed_circles j).1)
      (fun j => (D.isClosed_circles j).2) A.meetsEveryRegion hV hBV hJ₀.2.1 (hlo i hik).1
      (by rw [iUnion_union_distrib]; exact D.w_notMem l) hν
  · obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain A hK (x := ⟨_, hp i.castSucc⟩)
      (y := ⟨_, hp i.succ⟩) hvk
    rw [(hf _ (D.w_notMem l) ν).1 hν]
    exact hpos _ (D.w_notMem l)
  · exact hasClassMultiplicity_nonneg (fun j => (D.isClosed_circles j).1)
      (fun j => (D.isClosed_circles j).2) A.meetsEveryRegion hV hBV hJ₁.2.1 (hhi i hik).1
      (by rw [iUnion_union_distrib]; exact D.w_notMem l) hν

end FarFloer.Based.Continuation
