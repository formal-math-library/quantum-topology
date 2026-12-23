/-
Chains of discs from sequences of discs of the continuation equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Bounds
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Sorting
import Canon.Lemmas.FloerAnalysis.CPT.ChainJuxtapose
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.EN.Domain

/-!
# Compactness for continuation discs

Discs of the continuation equation of classes free of the basepoints, between two generators and
with bounded Dirichlet integral, have a subsequence that converges to a chain of discs: a number
of non-constant discs of `J₀`, one disc of the continuation equation, seen from time zero, and a
number of non-constant discs of `J₁`, all of classes free of the basepoints, whose juxtaposition
is eventually the class of the disc.

## Main results

* `FloerAnalysis.Continuation.IsPathJoining.exists_chain_of_bounded`: the chain of discs, in a
  general target.
* `FloerAnalysis.Continuation.exists_subseq_chain_discs`: **compactness for continuation discs**.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Continuation

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W}
  {A : ℝ} {C : ℕ → ℝ} {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- A bounded strip with ends at two common points is the strip form of a holomorphic disc. -/
theorem exists_disc_of_isBoundedStrip (Tg : IsStripTarget (E := E) T₀ T₁ e)
    {J : EndomorphismPath 𝓘(ℝ, E) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {v : ℝ × ℝ → X}
    (hv : IsBoundedStrip T₀ T₁ e J A C v) {x y : X} (hx : x ∈ T₁ ∩ T₀) (hy : y ∈ T₁ ∩ T₀)
    (hne : ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ≠ x)
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), (∃ ψ, u ∈ moduliSpace 𝓘(ℝ, E) J T₁ T₀ x y ψ) ∧
      (∃ z z', u z ≠ u z') ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = v z := by
  obtain ⟨u, hu, huv⟩ := exists_whitneyDisk_of_strip Tg.isClosedEmbedding.isInducing hx hy
    (by simpa using hv.solution.contMDiffOn.continuousOn)
    (fun t => hv.solution.edge_zero t (mem_univ _)) (fun t => hv.solution.edge_one t (mem_univ _))
    hbot htop
  obtain ⟨z, hz, hzne⟩ := hne
  refine ⟨u, ⟨Quot.mk _ ⟨u, hu⟩, hJ, hu, rfl, isHolomorphicDisk_of_strip hJ.1 huv
    (hv.solution.contMDiffOn.mono fun q hq => ⟨mem_univ _, Ioo_subset_Icc_self hq.1, hq.2⟩)
    fun q hq => hv.solution.equation q ⟨mem_univ _, hq⟩⟩,
    ⟨StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩), StripPath.bottomPoint, ?_⟩, huv⟩
  rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm,
    hu.1 StripPath.bottomPoint rfl]
  exact (huv z hz).trans_ne hzne

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- A bounded solution of the family with ends at two common points is the strip form of a disc
of the continuation equation. -/
theorem exists_disc_of_isBoundedSolution (h : IsPathJoining K J₀ J₁ T)
    (Tg : IsStripTarget (E := E) T₀ T₁ e) {v : ℝ × ℝ → X}
    (hv : IsBoundedSolution T₀ T₁ e (pointFamily K) A C v) {x y : X} (hx : x ∈ T₁ ∩ T₀)
    (hy : y ∈ T₁ ∩ T₀)
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v z)) (e x) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v z)) (e y) < ε) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), (∃ ψ, u ∈ discs K T₁ T₀ x y ψ) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u z = v z := by
  obtain ⟨u, hu, huv⟩ := exists_whitneyDisk_of_strip Tg.isClosedEmbedding.isInducing hx hy
    (by simpa using hv.solution.contMDiffOn.continuousOn)
    (fun t => hv.solution.edge_zero t (mem_univ _)) (fun t => hv.solution.edge_one t (mem_univ _))
    hbot htop
  refine ⟨u, ⟨Quot.mk _ ⟨u, hu⟩, (mem_discs_iff h).2 ⟨hu, rfl, ?_, fun p hp => ?_⟩⟩, huv⟩
  · refine (hv.solution.contMDiffOn.mono fun q hq =>
      ⟨mem_univ _, Ioo_subset_Icc_self hq.1, hq.2⟩).congr fun q hq => ?_
    exact huv q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  · have hmem : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
    have hev : stripForm u =ᶠ[𝓝 p] v := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with q hq
      exact huv q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p (1, 0) : E) +
      K p.2 p.1 (stripForm u p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (stripForm u) p (0, 1)) = 0
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact hv.solution.equation p ⟨mem_univ _, hmem⟩

/-- **The chain of discs.**  Bounded solutions of the family that are strip forms of Whitney
discs from `x` to `y` have a subsequence that converges to a chain of discs from `x` to `y`:
non-constant discs of the first path, a disc of the continuation equation at time zero, and
non-constant discs of the second path. -/
theorem IsPathJoining.exists_chain_of_bounded (h : IsPathJoining K J₀ J₁ T)
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, E) J₀) (hJ₁ : IsAlmostComplexPath 𝓘(ℝ, E) J₁)
    (Tg : IsStripTarget (E := E) T₀ T₁ e)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (translates K J₀ J₁) x) (hA0 : 0 ≤ A)
    {x y : X} (hx : x ∈ T₁ ∩ T₀) (hy : y ∈ T₁ ∩ T₀) {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hW : ∀ n, IsWhitneyDisk T₁ T₀ x y (u n))
    (hv : ∀ n, IsBoundedSolution T₀ T₁ e (pointFamily K) A C (stripForm (u n))) :
    ∃ (σ : ℕ → ℕ) (m : ℕ) (k : Fin (m + 1)) (p : Fin (m + 2) → X)
      (v : Fin (m + 1) → C(closedBall (0 : ℂ) 1, X))
      (ψ : ∀ i : Fin (m + 1), WhitneyClass T₁ T₀ (p i.castSucc) (p i.succ))
      (c : ℕ → Fin (m + 1) → ℝ),
      StrictMono σ ∧ (∀ j, p j ∈ T₁ ∩ T₀) ∧ p 0 = x ∧ p (Fin.last (m + 1)) = y ∧
      (∀ n, c n k = 0) ∧ v k ∈ discs K T₁ T₀ (p k.castSucc) (p k.succ) (ψ k) ∧
      (∀ i < k, v i ∈ moduliSpace 𝓘(ℝ, E) J₀ T₁ T₀ (p i.castSucc) (p i.succ) (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧
      (∀ i, k < i → v i ∈ moduliSpace 𝓘(ℝ, E) J₁ T₁ T₀ (p i.castSucc) (p i.succ) (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (σ n)) z)) (m + 1) (e ∘ p)
        (fun i z => e (stripForm (v i) z)) c := by
  have hec := Tg.isClosedEmbedding.continuous
  obtain ⟨σ, m, k, p, w, c, hσ, hlim, hp, hp0, hpl, hck, hwk, hlo, hhi⟩ :=
    h.exists_subseq_sorted_chain Tg hcorner hA0 hv (x := x) (y := y) ⟨hx.2, hx.1⟩ ⟨hy.2, hy.1⟩
    (fun n ε hε => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW n)
        ((hec.tendsto x) (ball_mem_nhds (e x) hε))
      refine ⟨R, fun z hz => ?_⟩
      simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
    fun n ε hε => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW n)
        ((hec.tendsto y) (ball_mem_nhds (e y) hε))
      exact ⟨R, fun z hz => hR (x := z) hz⟩
  have hp' : ∀ j, p j ∈ T₁ ∩ T₀ := fun j => ⟨(hp j).2, (hp j).1⟩
  have hdisc : ∀ i, ∃ (v : C(closedBall (0 : ℂ) 1, X))
      (ψ : WhitneyClass T₁ T₀ (p i.castSucc) (p i.succ)),
      (i = k → v ∈ discs K T₁ T₀ (p i.castSucc) (p i.succ) ψ) ∧
      (i < k → v ∈ moduliSpace 𝓘(ℝ, E) J₀ T₁ T₀ (p i.castSucc) (p i.succ) ψ ∧
        ∃ z z', v z ≠ v z') ∧
      (k < i → v ∈ moduliSpace 𝓘(ℝ, E) J₁ T₁ T₀ (p i.castSucc) (p i.succ) ψ ∧
        ∃ z z', v z ≠ v z') ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v z = w i z := by
    intro i
    rcases lt_trichotomy i k with hik | rfl | hik
    · obtain ⟨v, ⟨ψ, hψ⟩, hne, hvw⟩ := exists_disc_of_isBoundedStrip Tg hJ₀ (hlo i hik).1 (hp' _)
        (hp' _) (hlo i hik).2 (hlim.end_bot i) (hlim.end_top i)
      exact ⟨v, ψ, fun he => absurd he hik.ne, fun _ => ⟨hψ, hne⟩,
        fun h' => absurd h' hik.not_gt, hvw⟩
    · obtain ⟨v, ⟨ψ, hψ⟩, hvw⟩ := exists_disc_of_isBoundedSolution h Tg hwk (hp' _) (hp' _)
        (hlim.end_bot _) (hlim.end_top _)
      exact ⟨v, ψ, fun _ => hψ, fun h' => absurd h' (lt_irrefl _),
        fun h' => absurd h' (lt_irrefl _), hvw⟩
    · obtain ⟨v, ⟨ψ, hψ⟩, hne, hvw⟩ := exists_disc_of_isBoundedStrip Tg hJ₁ (hhi i hik).1 (hp' _)
        (hp' _) (hhi i hik).2 (hlim.end_bot i) (hlim.end_top i)
      exact ⟨v, ψ, fun he => absurd he hik.ne', fun h' => absurd h' hik.not_gt,
        fun _ => ⟨hψ, hne⟩, hvw⟩
  choose v ψ hvk hvlo hvhi hvw using hdisc
  exact ⟨σ, m, k, p, v, ψ, c, hσ, hp', hp0, hpl, hck, hvk k rfl, hvlo, hvhi,
    hlim.congr fun i z hz => congrArg e (hvw i z hz)⟩

end General

variable {D : PointedDiagram} (A : AnalyticData D)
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

end FloerAnalysis.Continuation
