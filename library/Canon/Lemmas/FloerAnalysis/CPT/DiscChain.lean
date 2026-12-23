/-
Chains of holomorphic discs as limits of sequences of discs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Compactness
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.CPT.ChainJuxtapose
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.GLUA.BrokenChain

/-!
# Chains of discs

A subsequence of strip forms of discs that converges to a chain of strip solutions converges to a
chain of holomorphic discs between the same two points, and its classes are eventually one class,
the composite of the chain.  Discs whose strip forms are bounded strips for one structure have such
subsequences.  In index one the members of the chain have index at least one, so
there is one member and the translates converge uniformly: the unparametrised moduli space is
finite.

## Main definitions

* `FloerAnalysis.HasChainSubseq T₁ T₀ e J u`: a subsequence of the strip forms of the discs `u n`
  converges to a chain of non-constant strip solutions.

## Main results

* `FloerAnalysis.HasChainSubseq.exists_discs`: the chain consists of holomorphic discs.
* `FloerAnalysis.HasChainSubseq.exists_subseq_class_eq`: a subsequence has one class.
* `FloerAnalysis.hasChainSubseq_of_isBoundedStrip`, `FloerAnalysis.hasChainSubseq_of_tendsto`:
  bounded discs, of one structure or of converging ones, have chain subsequences.
* `FloerAnalysis.HasChainSubseq.exists_tendsto_translate`: compactness up to translation in index
  one.
* `FloerAnalysis.finite_unparametrizedModuli_of_hasChainSubseq`: finiteness in index one.
-/

open Filter Set Metric Topology
open HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

section Ends

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W} {m : ℕ} {p : Fin (m + 1) → W}
  {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}

/-- If every map tends to `q` at the lower end, the chain starts at `q`. -/
theorem IsChainLimit.first_eq (h : IsChainLimit f m p v c) {q : W}
    (hf : ∀ n, Tendsto (fun t => f n (0, t)) atBot (𝓝 q)) : p 0 = q := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨R, hR⟩ := h.neck ε hε
  obtain ⟨n, hn⟩ := hR.exists
  rw [dist_comm]
  refine le_of_tendsto ((hf n).dist tendsto_const_nhds) ?_
  filter_upwards [(eventually_all.2 fun i => eventually_le_atBot (c n i - R) :
    ∀ᶠ t in atBot, ∀ i, t ≤ c n i - R)] with t ht
  exact (hn 0 ((0 : ℝ), t) ⟨by simp, mem_univ _⟩ (fun i hi => absurd hi (Fin.not_lt_zero _))
    fun i _ => ht i).le

/-- If every map tends to `q` at the upper end, the chain ends at `q`. -/
theorem IsChainLimit.last_eq (h : IsChainLimit f m p v c) {q : W}
    (hf : ∀ n, Tendsto (fun t => f n (0, t)) atTop (𝓝 q)) : p (Fin.last m) = q := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨R, hR⟩ := h.neck ε hε
  obtain ⟨n, hn⟩ := hR.exists
  rw [dist_comm]
  refine le_of_tendsto ((hf n).dist tendsto_const_nhds) ?_
  filter_upwards [(eventually_all.2 fun i => eventually_ge_atTop (c n i + R) :
    ∀ᶠ t in atTop, ∀ i, c n i + R ≤ t)] with t ht
  exact (hn (Fin.last m) ((0 : ℝ), t) ⟨by simp, mem_univ _⟩ (fun i _ => ht i)
    fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge).le

/-- Along the lower edge the strip form of a Whitney disc tends to its two ends. -/
theorem tendsto_stripForm_edge {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) :
    Tendsto (fun t => stripForm u (0, t)) atBot (𝓝 x) ∧
      Tendsto (fun t => stripForm u (0, t)) atTop (𝓝 y) := by
  refine ⟨tendsto_nhds.2 fun U hU hx => ?_, tendsto_nhds.2 fun U hU hy => ?_⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu (hU.mem_nhds hx)
    filter_upwards [eventually_le_atBot (-R)] with t ht
    simpa using hR (x := ((0 : ℝ), -t)) ⟨by simp, le_neg.1 ht⟩
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (hU.mem_nhds hy)
    filter_upwards [eventually_ge_atTop R] with t ht
    exact hR (x := ((0 : ℝ), t)) ⟨by simp, ht⟩

end Ends

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [MetricSpace W]

/-- Some subsequence of the strip forms of the discs `u n`, read by `e`, converges to a chain of
non-constant solutions on the whole strip through common points of the two sets. -/
def HasChainSubseq (T₁ T₀ : Set X) (e : X → W)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (u : ℕ → C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ (σ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → X) (w : Fin m → ℝ × ℝ → X) (c : ℕ → Fin m → ℝ),
    StrictMono σ ∧ (∀ j, p j ∈ T₁ ∩ T₀) ∧
    (∀ i, IsStripSolution T₀ T₁ (fun z => J z.1) univ (w i) ∧
      ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc) ∧
    IsChainLimit (fun n z => e (stripForm (u (σ n)) z)) m (e ∘ p) (fun i z => e (w i z)) c

variable {T₁ T₀ : Set X} {e : X → W}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {x y : X}

/-- **The chain consists of holomorphic discs**, from the common lower end of the discs to their
common upper end. -/
theorem HasChainSubseq.exists_discs (h : HasChainSubseq T₁ T₀ e J u) (he : IsEmbedding e)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) (hu : ∀ n, IsWhitneyDisk T₁ T₀ x y (u n)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ) (p : Fin (m + 1) → X)
      (v : Fin m → C(closedBall (0 : ℂ) 1, X)) (c : ℕ → Fin m → ℝ),
      (∀ i, p i ∈ T₁ ∩ T₀) ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ i, (∃ ψ, v i ∈ moduliSpace 𝓘(ℝ, E) J T₁ T₀ (p i.castSucc) (p i.succ) ψ) ∧
        ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (j n)) z)) m (e ∘ p)
        (fun i z => e (stripForm (v i) z)) c := by
  obtain ⟨σ, m, p, w, c, hσ, hp, hw, hlim⟩ := h
  have hdisc : ∀ i, ∃ v : C(closedBall (0 : ℂ) 1, X),
      ((∃ ψ, v ∈ moduliSpace 𝓘(ℝ, E) J T₁ T₀ (p i.castSucc) (p i.succ) ψ) ∧
        ∃ z z', v z ≠ v z') ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v z = w i z := by
    intro i
    obtain ⟨hsol, z, hz, hzne⟩ := hw i
    have hcm := hsol.contMDiffOn
    rw [univ_inter] at hcm
    obtain ⟨v, hv, hvw⟩ := exists_whitneyDisk_of_strip he.isInducing (hp i.castSucc) (hp i.succ)
      hcm.continuousOn (fun t => hsol.edge_zero t (mem_univ _))
      (fun t => hsol.edge_one t (mem_univ _)) (hlim.end_bot i) (hlim.end_top i)
    refine ⟨v, ⟨⟨Quot.mk _ ⟨v, hv⟩, hJ, hv, rfl, isHolomorphicDisk_of_strip hJ.1 hvw
      (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      fun q hq => hsol.equation q ⟨mem_univ _, hq⟩⟩,
      StripPath.stripPoint (z.2, ⟨z.1, hz.1⟩), StripPath.bottomPoint, ?_⟩, hvw⟩
    rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm,
      hv.1 StripPath.bottomPoint rfl]
    exact (hvw z hz).trans_ne hzne
  choose v hv hvw using hdisc
  refine ⟨σ, hσ, m, p, v, c, hp, ?_, ?_, hv, ?_⟩
  · exact he.injective <| hlim.first_eq fun n =>
      (he.continuous.tendsto x).comp (tendsto_stripForm_edge (hu _)).1
  · exact he.injective <| hlim.last_eq fun n =>
      (he.continuous.tendsto y).comp (tendsto_stripForm_edge (hu _)).2
  · refine ⟨hlim.gap, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_, hlim.neck⟩
    · filter_upwards [hlim.tendsto i R ε hε] with n hn z hz
      rw [hvw i z ⟨hz.1, mem_univ _⟩]
      exact hn z hz
    · obtain ⟨R, hR⟩ := hlim.end_bot i ε hε
      exact ⟨R, fun z hz => by rw [hvw i z ⟨hz.1, mem_univ _⟩]; exact hR z hz⟩
    · obtain ⟨R, hR⟩ := hlim.end_top i ε hε
      exact ⟨R, fun z hz => by rw [hvw i z ⟨hz.1, mem_univ _⟩]; exact hR z hz⟩

variable [CompactSpace X]

/-- **A subsequence has one class.**  Whitney discs of any classes between two points with a chain
subsequence have a subsequence whose classes are eventually the same; the discs need not solve the
equation of the chain. -/
theorem HasChainSubseq.exists_subseq_whitneyClass_eq (h : HasChainSubseq T₁ T₀ e J u)
    (P : CPT.ShortPaths T₁ T₀) (he : IsEmbedding e) (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)
    {φ : ℕ → WhitneyClass T₁ T₀ x y} (hW : ∀ n, IsWhitneyDisk T₁ T₀ x y (u n))
    (hφ : ∀ n, (Quot.mk _ ⟨u n, hW n⟩ : WhitneyClass T₁ T₀ x y) = φ n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Φ : WhitneyClass T₁ T₀ x y,
      ∀ᶠ n in atTop, φ (σ n) = Φ := by
  obtain ⟨σ, hσ, m, p, v, c, hp, rfl, rfl, hv, hlim⟩ := h.exists_discs he hJ hW
  choose ψ hψ using fun i => (hv i).1
  choose hWv _ _ using fun i => (hψ i).2
  refine ⟨σ, hσ, (WhitneyPath.classEquiv (hp 0) (hp (Fin.last m))).symm
    (Path.Homotopic.Quotient.mk (Path.concat (fun j => WhitneyPath.constArc (p j) (hp j))
      fun i => CPT.timePath ⟨v i, hWv i⟩)), ?_⟩
  filter_upwards [hlim.eventually_classEquiv_eq P he.continuous he.injective hp
    (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩] with n hn
  rw [← hn]
  exact (hφ (σ n)).symm.trans ((WhitneyPath.classEquiv _ _).symm_apply_apply _).symm

/-- Holomorphic discs of any classes between two points with a chain subsequence have a
subsequence whose classes are eventually the same. -/
theorem HasChainSubseq.exists_subseq_class_eq (h : HasChainSubseq T₁ T₀ e J u)
    (P : CPT.ShortPaths T₁ T₀) (he : IsEmbedding e) {φ : ℕ → WhitneyClass T₁ T₀ x y}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, E) J T₁ T₀ x y (φ n)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Φ : WhitneyClass T₁ T₀ x y,
      ∀ᶠ n in atTop, φ (σ n) = Φ :=
  h.exists_subseq_whitneyClass_eq P he (hu 0).1 (fun n => (hu n).2.choose)
    fun n => (hu n).2.choose_spec.1

end General

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompactSpace X] {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T₀ T₁ : Set X} {e : X → W}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {A : ℝ} {C : ℕ → ℝ}

/-- **Bounded discs of converging structures have chain subsequences.**  Whitney discs between two
points whose strip forms are bounded strips for converging structures have a subsequence
converging to a chain of solutions for the limit. -/
theorem hasChainSubseq_of_tendsto (T : IsStripTarget (E := E) T₀ T₁ e)
    {J' : ℕ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J' p.1 z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J z.1) (z, y))))
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J z.1) x) (hA0 : 0 ≤ A)
    {x y : X} {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hW : ∀ n, IsWhitneyDisk T₁ T₀ x y (u n))
    (hv : ∀ n, IsBoundedStrip T₀ T₁ e (J' n) A C (stripForm (u n))) :
    HasChainSubseq T₁ T₀ e J u := by
  have hend : ∀ (n : ℕ) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      u n z ∈ T₀ ∩ T₁ := fun n z h h' =>
    ⟨(hW n).2.2.2 z h h'.le, (hW n).2.2.1 z h h'.ge⟩
  obtain ⟨σ, m, p, w, c, hσ, hlim, hp, -, -, hw⟩ := exists_subseq_isChainLimit T hJ hsq hcorner
    hA0 hv (x := fun _ => x) (y := fun _ => y)
    (fun n => (hW n).1 StripPath.bottomPoint rfl ▸ hend n StripPath.bottomPoint
      (by simp [StripPath.bottomPoint]) (by simp [StripPath.bottomPoint]))
    (fun n => (hW n).2.1 StripPath.topPoint rfl ▸ hend n StripPath.topPoint
      (by simp [StripPath.topPoint]) (by simp [StripPath.topPoint]))
    (fun n ε hε => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hW n)
        ((T.isClosedEmbedding.continuous.tendsto x) (ball_mem_nhds (e x) hε))
      refine ⟨R, fun z hz => ?_⟩
      simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
    fun n ε hε => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hW n)
        ((T.isClosedEmbedding.continuous.tendsto y) (ball_mem_nhds (e y) hε))
      exact ⟨R, fun z hz => hR (x := z) hz⟩
  exact ⟨σ, m, p, w, c, hσ, fun j => ⟨(hp j).2, (hp j).1⟩,
    fun i => ⟨(hw i).1.solution, (hw i).2⟩, hlim⟩

/-- **Bounded discs have chain subsequences.**  Whitney discs between two points whose strip forms
are bounded strips for one structure have a chain subsequence. -/
theorem hasChainSubseq_of_isBoundedStrip (T : IsStripTarget (E := E) T₀ T₁ e)
    (hJ : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => J z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => J z.1) (z, y))))
    (hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (a : TangentSpace 𝓘(ℝ, E) x), J s x (J s x a) = -a)
    (hcorner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) z => J z.1) x) (hA0 : 0 ≤ A)
    {x y : X} {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hW : ∀ n, IsWhitneyDisk T₁ T₀ x y (u n))
    (hv : ∀ n, IsBoundedStrip T₀ T₁ e J A C (stripForm (u n))) :
    HasChainSubseq T₁ T₀ e J u :=
  hasChainSubseq_of_tendsto T (J' := fun _ => J) hJ hsq hcorner hA0 hW hv

end Bounded

/-- Along a chain of one disc the translates converge uniformly to that disc. -/
theorem IsChainLimit.tendsto_translate {X W : Type*} [TopologicalSpace X] [MetricSpace W]
    {e : X → W} (he : IsInducing e) {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {p : Fin 2 → W}
    {v : Fin 1 → C(closedBall (0 : ℂ) 1, X)} {c : ℕ → Fin 1 → ℝ}
    (h : IsChainLimit (fun n q => e (stripForm (u n) q)) 1 p
      (fun i q => e (stripForm (v i) q)) c) :
    Tendsto (fun n => translate (c n 0) (u n)) atTop (𝓝 (v 0)) := by
  refine (tendsto_iff_forall_dist_stripForm he).2 fun ε hε => ?_
  filter_upwards [GLUA.eventually_dist_le_of_isChainLimit_one h (half_pos hε)] with n hn
  rintro ⟨s, t⟩ ⟨hs, -⟩
  have h' : stripForm (translate (c n 0) (u n)) (s, t) = stripForm (u n) (s, t + c n 0) := by
    have := DFunLike.congr_fun (StripPath.stripArc_comp_diskShift (u n) (c n 0) t) ⟨s, hs⟩
    rwa [StripPath.stripArc_eq_stripForm, StripPath.stripArc_eq_stripForm] at this
  rw [h']
  linarith [hn ⟨s, hs⟩ t]

section IndexOne

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d k : ℕ}

/-- **Compactness up to translation in index one.**  If a sequence of Whitney discs of a class of
index one with multiplicities at most `n₀` at the points `w` has a chain subsequence, non-constant
discs of classes with such multiplicities have index at least one and all discs have non-negative
multiplicities at these points, then translates of a subsequence converge uniformly to a disc of
the class. -/
theorem HasChainSubseq.exists_tendsto_translate_class {a b : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {w : Fin k → S}
    (hw : ∀ i, w i ∈ offCurves (range ∘ a) (range ∘ b))
    {J : ℝ → ∀ p : SymmetricProductSpace S d, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {n₀ : Fin k → ℤ}
    (hle : ∀ l n, IsClassMultiplicity (range ∘ a) (range ∘ b) (w l) φ n → n ≤ n₀ l)
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ 1)
    (hpos : ∀ (p q : SymmetricProductSpace S d)
      (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ a) (range ∘ b) (w l) ψ n → 0 ≤ n)
    (h1 : ∀ p ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ q ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q,
      (∀ l n, IsClassMultiplicity (range ∘ a) (range ∘ b) (w l) ψ n → n ≤ n₀ l) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) p q ψ,
        (∃ c c', u c ≠ u c') → ∀ μ, IsMaslovIndex (range ∘ a) (range ∘ b) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace S d → W} (he : IsEmbedding e)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y (u n))
    (hφ : ∀ n, (Quot.mk _ ⟨u n, hW n⟩ :
      WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) = φ)
    (h : HasChainSubseq (torus (range ∘ a)) (torus (range ∘ b)) e J u) :
    ∃ (σ : ℕ → ℕ) (w' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      StrictMono σ ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x y φ ∧
      (∀ n, IsTranslate (u (σ n)) (w' n)) ∧ Tendsto w' atTop (𝓝 v) := by
  have : CompactSpace (SymmetricProductSpace S d) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ a)) (torus (range ∘ b))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) ha hb
  obtain ⟨σ, hσ, m, p, v, c, hp, rfl, rfl, hv, hlim⟩ := h.exists_discs he hJ hW
  choose ψ hψ using fun i => (hv i).1
  choose hWv hclass hholv using fun i => (hψ i).2
  obtain ⟨r, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  match m with
  | 0 =>
    -- the class would have index zero
    obtain ⟨n, hn⟩ := (hlim.eventually_classEquiv_eq P he.continuous he.injective hp
      (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    rw [hφ, Path.concat_zero, Path.Homotopic.Quotient.mk_refl] at hn
    have h0 := MaslovSplice.maslovIndex_refl ha hb hab (hp 0)
    rw [← hn, Equiv.symm_apply_apply] at h0
    exact absurd ((huniq 1 hμ).trans (huniq 0 h0).symm) one_ne_zero
  | m + 1 =>
    obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P he.continuous he.injective hp
      (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    have hchainφ : φ = GLUA.juxtaposeChain p ψ := (hφ (σ n)).symm.trans (hn.trans
      (congrArg (GLUA.juxtaposeChain p) (funext hclass)))
    -- every member has index at least one, so there is only one
    have hψle : ∀ i l n,
        IsClassMultiplicity (range ∘ a) (range ∘ b) (w l) (ψ i) n → n ≤ n₀ l :=
      GLUA.multiplicity_le_of_juxtaposeChain hw hp (hchainφ ▸ hle) fun i => hpos _ _ _ _ (hψ i)
    choose μ hμi _ using fun i =>
      DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab (ψ i)
    have hsum : (∑ i, μ i) = 1 := (huniq _ (hchainφ ▸
      GLUA.isMaslovIndex_juxtaposeChain ha hb hab hp hμi)).trans (huniq 1 hμ).symm
    have hge : ∀ i, 1 ≤ μ i := fun i =>
      h1 _ (hp i.castSucc) _ (hp i.succ) (ψ i) (hψle i) (v i) (hψ i) (hv i).2 (μ i) (hμi i)
    have hle : ((Fintype.card (Fin (m + 1)) : ℕ) : ℤ) ≤ ∑ i, μ i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hge i
    obtain rfl : m = 0 := by
      rw [Fintype.card_fin, hsum] at hle
      omega
    exact ⟨σ, fun n => translate (c n 0) (u (σ n)), v 0, hσ, hchainφ ▸ hψ 0,
      fun n => isTranslate_comp_diskTranslation _ (abs_shiftParam_lt _),
      hlim.tendsto_translate he.isInducing⟩

/-- Holomorphic discs of a `w`-free class of index one with a chain subsequence have translates
that converge uniformly, along a subsequence, to a disc of the class. -/
theorem HasChainSubseq.exists_tendsto_translate {a b : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {w : Fin k → S}
    (hw : ∀ i, w i ∈ offCurves (range ∘ a) (range ∘ b))
    {J : ℝ → ∀ p : SymmetricProductSpace S d, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p}
    {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    (hfree : IsWFree (range ∘ a) (range ∘ b) w φ)
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ 1)
    (hpos : ∀ (p q : SymmetricProductSpace S d)
      (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ a) (range ∘ b) (w l) ψ n → 0 ≤ n)
    (h1 : ∀ p ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ q ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      ∀ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) p q,
      IsWFree (range ∘ a) (range ∘ b) w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) p q ψ,
        (∃ c c', u c ≠ u c') → ∀ μ, IsMaslovIndex (range ∘ a) (range ∘ b) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace S d → W} (he : IsEmbedding e)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ n, u n ∈
      moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x y φ)
    (h : HasChainSubseq (torus (range ∘ a)) (torus (range ∘ b)) e J u) :
    ∃ (σ : ℕ → ℕ) (w' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      StrictMono σ ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus (range ∘ a)) (torus (range ∘ b)) x y φ ∧
      (∀ n, IsTranslate (u (σ n)) (w' n)) ∧ Tendsto w' atTop (𝓝 v) :=
  h.exists_tendsto_translate_class ha hb hab hw (n₀ := fun _ => 0)
    (fun l n hn => ((hfree l n).1 hn).le) hμ hpos
    (fun p hp q hq ψ hψ v hv => h1 p hp q hq ψ (GLUA.isWFree_of_le_zero hw hψ (hpos p q ψ v hv))
      v hv) he (hu 0).1
    (fun n => (hu n).2.choose) fun n => (hu n).2.choose_spec.1

end IndexOne

/-- **Finiteness in index one from chains.**  For a path of nearly symmetric structures at which
the non-constant discs of the `w`-free classes are cut out transversally, a `w`-free class of index
one all whose sequences of discs have chain subsequences has finitely many unparametrised discs. -/
theorem finite_unparametrizedModuli_of_hasChainSubseq {D : PointedDiagram} (A : AnalyticData D)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hJ : A.IsPath J)
    (hTR : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
        let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
        (μ ≤ 0 → M = ∅) ∧
        (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
          Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
        (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
        ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
          IsProperMap fun p : ℝ × M => ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
    (hchain : ∀ u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      (∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ) →
      HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  refine CPT.finite_unparametrizedModuli_of_seq_compact hμ (hTR x y φ hfree) fun u hu =>
    (hchain u hu).exists_tendsto_translate D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (fun i => D.w_notMem i) hfree hμ (fun p q ψ v hv l n hn => ?_)
      (fun p hp q hq ψ hψ v hv hne μ hμψ => ?_) he hu
  · obtain ⟨J₀, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
    exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hv
      (by rw [iUnion_union_distrib]; exact D.w_notMem l) hn
  · obtain ⟨μ', hiff, hempty, -⟩ := hTR ⟨p, hp⟩ ⟨q, hq⟩ ψ hψ
    obtain rfl := (hiff μ).1 hμψ
    by_contra hlt
    exact (eq_empty_iff_forall_notMem.1 (hempty (by omega))) v ⟨hv, hne⟩

end FloerAnalysis
