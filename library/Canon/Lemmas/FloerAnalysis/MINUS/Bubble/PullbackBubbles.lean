/-
Discs of pulled back complex structures with unbounded gradient leave bubbled chains at the base.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceCompact
import Canon.Lemmas.FloerAnalysis.CONT.UniformSmallEnergy
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.BubbledFamily
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackDivisors

/-!
# Bubbled chains near a parameter

Let paths `K n` tend to a path `J₀` of the data of a diagram with any number of basepoints and be,
near the diagonal, the complex structures of the surfaces of a trivialised family at parameters
tending to the base, pulled back.  If discs of the `K n` of multiplicities at most `m i` at the
basepoints have bounded Dirichlet integrals and unbounded gradient, a chain of non-constant discs
of `J₀` joins their ends with multiplicities summing to at most `m i`, once to less.  The discs,
followed by the comparison maps, meet the divisors of the points near the basepoints as discs
holomorphic on the nearby surfaces do, and the comparison maps tend to the identity, so the
deficit is the same as for one structure (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FloerAnalysis.IsTrivialisedFamily.tendstoUniformly_comparisonMap`: the comparison maps tend
  to the identity.
* `FloerAnalysis.AnalyticData.sum_window_multiplicities_le_of_pullbacks`: the deficit in windows.
* `FloerAnalysis.AnalyticData.sum_window_multiplicity_le_of_pullbacks`: with one basepoint.
* `FloerAnalysis.AnalyticData.exists_bubbled_chain_of_pullbacks`: the chain.
-/

open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- **The comparison maps tend to the identity**, uniformly, as the parameter tends to the
base. -/
theorem IsTrivialisedFamily.tendstoUniformly_comparisonMap {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*} [∀ a, TopologicalSpace (T a)]
    [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
    {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
    {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T a) d}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace S d)}
    (hF : IsTrivialisedFamily h Φ g g' U a₀ W) {Y : Type*} [PseudoMetricSpace Y]
    {e : SymmetricProductSpace S d → Y} (he : Continuous e) {ι : Type*} {l : Filter ι}
    {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀)) :
    TendstoUniformly (fun i x => e (comparisonMap h Φ (τ i) x)) e l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hd : ∀ p : Fin d → S,
      ContinuousWithinAt (fun q : E × (Fin d → S) =>
        dist (e (tupleMap h Φ q.1 q.2)) (e (SymmetricProductSpace.mk q.2))) (U ×ˢ univ) (a₀, p) :=
    fun p => ((he.continuousAt.comp_continuousWithinAt
        (hF.contMDiffOn_tupleMap.continuousOn (a₀, p) ⟨hF.base_mem, mem_univ _⟩))).dist
      (he.comp (SymmetricProductSpace.mk.continuous.comp continuous_snd)).continuousWithinAt
  have hev : ∀ᶠ i in l, ∀ p ∈ (univ : Set (Fin d → S)),
      dist (e (tupleMap h Φ (τ i) p)) (e (SymmetricProductSpace.mk p)) < ε := by
    refine Bubble.eventually_forall_mem_of_isCompact isCompact_univ fun p _ => ?_
    have h0 : tupleMap h Φ a₀ p = SymmetricProductSpace.mk p := by
      refine tupleMap_eq_of_comparisonMap ?_
      rw [hF.comparisonMap_base]
    have hlim := ((hd p).continuousAt
      ((hF.isOpen_params.prod isOpen_univ).mem_nhds ⟨hF.base_mem, mem_univ _⟩)).tendsto
    rw [h0, dist_self] at hlim
    exact (hlim.comp ((hτ.comp tendsto_fst).prodMk_nhds
      (tendsto_snd.mono_right nhdsWithin_le_nhds))).eventually_lt_const hε
  filter_upwards [hev] with i hi x
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (comparisonMap h Φ (τ i) x)
  rw [← hp, ← tupleMap_eq_of_comparisonMap hp.symm]
  exact hi p (mem_univ p)

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : E → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace ℂ (S a)]
  [∀ a, RiemannSurface (S a)] [∀ a, Nonempty (S a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (S a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : S a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀)

include hF hWV hJ₀

/-- **The deficit in windows near a parameter.**  Discs of pulled back structures tending to a
path of the data, of multiplicity at most `m i` at the basepoint `i`, converge in windows drifting
apart to discs `v j` of that path of multiplicities `n i j`, off points of concentration.  These
are non-negative, every point of concentration belongs to some basepoints, and for every basepoint
the multiplicities and the numbers of its points sum to at most `m i`. -/
theorem sum_window_multiplicities_le_of_pullbacks {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {τ : ℕ → E} (hτ : Tendsto τ atTop (𝓝 a₀)) {r₀ : ℝ} (hr₀U : ball a₀ r₀ ⊆ U)
    (hball : ∀ n, τ n ∈ ball a₀ r₀)
    {K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Tendsto K atTop (𝓝 J₀))
    (hKV : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K n s x =
      pullbackPath (Φ (τ n)) (complexStructurePath (SymmetricProductSpace (S (τ n)) D.d)) s x)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K n) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n)) {m : Fin D.k → ℤ}
    (hm : ∀ n i, ∃ a ≤ m i,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ n) a)
    {q : ℝ} (hq : 0 < q) {k : ℕ} {c : ℕ → Fin k → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun s => |c s i - c s j|) atTop atTop)
    {Bc : Fin k → Set (ℝ × ℝ)} {a b : Fin k → SymmetricProductSpace D.Surface D.d}
    {v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j) (b j) (v j))
    (hvhol : ∀ j, Bubble.IsHolomorphicIn A.nearDiagonal (v j))
    (hlimv : ∀ j, IsPuncturedLimit (fun s z => e (stripForm (u s) (z.1, z.2 + c s j))) q (Bc j)
      (e ∘ stripForm (v j)))
    {n : Fin D.k → Fin k → ℤ}
    (hn : ∀ i j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i)
      (Quot.mk _ ⟨v j, hv j⟩) (n i j)) :
    (∀ i j, 0 ≤ n i j) ∧ ∃ B' : Fin D.k → Fin k → Set (ℝ × ℝ),
      (∀ i j, B' i j ⊆ Bc j) ∧ (∀ j, Bc j ⊆ ⋃ i, B' i j) ∧
        ∀ i, ∑ j, (n i j + (B' i j).ncard) ≤ m i := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨F₀, ⟨hBfin, hBoff, hV, hdiag, hBV, hdis, hg⟩, -⟩ := A.exists_isNearlySymmetric
  -- the multiplicities at the basepoints hold near them
  set O : Set D.Surface := (⋃ i, (range ∘ D.lower) i ∪ (range ∘ D.upper) i)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    (D.isClosed_circles i).1.union (D.isClosed_circles i).2).isOpen_compl
  have hwO : ∀ i₀, D.w i₀ ∈ O := fun i₀ => by
    simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or]
    exact fun i => D.w_notMem_circle i₀ i
  set G : Fin D.k → Set D.Surface := fun i₀ => connectedComponentIn O (D.w i₀) ∩
    {p | ∀ t : Fin D.d → D.Surface, (∃ i, t i = p) → SymmetricProductSpace.mk t ∈ A.nearDiagonal}
  have hG : ∀ i₀, IsOpen (G i₀) := fun i₀ =>
    hOo.connectedComponentIn.inter (isOpen_setOf_divisor_subset hV)
  have hwG : ∀ i₀, D.w i₀ ∈ G i₀ := fun i₀ => ⟨mem_connectedComponentIn (hwO i₀),
    fun t ⟨i, hi⟩ => hBV ⟨t, ⟨i, hi ▸ A.w_mem i₀⟩, rfl⟩⟩
  have hGoff : ∀ i₀, ∀ p ∈ G i₀, ∀ i, p ∉ (range ∘ D.lower) i ∧ p ∉ (range ∘ D.upper) i := by
    intro i₀ p hp
    have := connectedComponentIn_subset _ _ hp.1
    simpa only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] using this
  have hGmult : ∀ {a b : SymmetricProductSpace D.Surface D.d}
      {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b} {r : ℤ} {i₀},
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
        χ r → ∀ p ∈ G i₀, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) p χ r := fun {_ _ _ _ i₀} h p hp =>
    CLS.hasClassMultiplicity_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (hwO i₀) hp.1 h
  have hn0 : ∀ i₀ j, 0 ≤ n i₀ j := fun i₀ j => (Nat.cast_nonneg _).trans
    (Bubble.finite_and_ncard_preimage_le hV (fun i => (D.w_notMem_circle i₀ i).1)
      (fun i => (D.w_notMem_circle i₀ i).2) (hwG i₀).2 (hn i₀ j) (hv j) rfl (hvhol j)).2
  -- small connected sets away from the values of the limits at the points of concentration
  set Fc : Set D.Surface := ⋃ j, ⋃ z ∈ Bc j,
    {q | q ∈ SymmetricProductSpace.points (stripForm (v j) z)}
  have hFc : Fc.Finite := finite_iUnion fun j => (hlimv j).finite.biUnion fun z _ =>
    Multiset.finite_toSet _
  choose Q hQo hQne hQc hQsub using fun i₀ =>
    Bubble.exists_isPreconnected_closure_avoid (hG i₀) ⟨_, hwG i₀⟩ hFc
  have hQG : ∀ i₀, Q i₀ ⊆ G i₀ := fun i₀ p hp => (hQsub i₀ (subset_closure hp)).1
  -- the discs read by the comparison maps
  set f : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d :=
    fun s z => comparisonMap h Φ (τ s) (stripForm (u s) z)
  choose mu hmum hmu using hm
  have hcount := fun i₀ s p (hp : p ∈ G i₀) => hF.finite_and_ncard_comparison_le hr₀U (hball s) hg
    hV hdis hWV (hKV s) (hu s) (fun i => (hGoff i₀ p hp i).1)
    (fun i => (hGoff i₀ p hp i).2) hp.2 (hGmult (hmu s i₀) p hp)
  have hedge : ∀ s, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      ∀ i₀, ∀ p ∈ G i₀, p ∉ SymmetricProductSpace.points (f s z) := by
    intro s z hz hzΩ i₀ p hp hpz
    have hsol := isStripSolution_stripForm (T₀ := torus (range ∘ D.upper))
      (T₁ := torus (range ∘ D.lower)) (hu s).1.1 (hu s).2.1 (hu s).2.2.2 (hsm _)
    have hfix : ∀ x ∈ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper),
        comparisonMap h Φ (τ s) x = x := fun x hx =>
      hF.comparisonMap_of_notMem (hr₀U (hball s)) fun hxW =>
        disjoint_left.1 hdis (hWV hxW) hx
    have : z.1 = 0 ∨ z.1 = 1 := by
      by_contra h'
      push Not at h'
      exact hzΩ ⟨⟨hz.1.1.lt_of_ne h'.1.symm, hz.1.2.lt_of_ne h'.2⟩, mem_univ _⟩
    rcases this with h' | h'
    · have hmem := hsol.edge_zero z.2 (mem_univ _)
      obtain ⟨t, ht, htv⟩ := hmem
      have hz' : z = (0, z.2) := Prod.ext h' rfl
      rw [hz'] at hpz
      simp only [f] at hpz
      rw [hfix _ (Or.inr ⟨t, ht, htv⟩), ← htv] at hpz
      obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1 hpz
      exact (hGoff i₀ p hp i).2 (hi ▸ ht i)
    · have hmem := hsol.edge_one z.2 (mem_univ _)
      obtain ⟨t, ht, htv⟩ := hmem
      have hz' : z = (1, z.2) := Prod.ext h' rfl
      rw [hz'] at hpz
      simp only [f] at hpz
      rw [hfix _ (Or.inl ⟨t, ht, htv⟩), ← htv] at hpz
      obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1 hpz
      exact (hGoff i₀ p hp i).1 (hi ▸ ht i)
  have hunif := hF.tendstoUniformly_comparisonMap T.isClosedEmbedding.continuous
    hτ
  have hlim : ∀ j, TendstoLocallyUniformlyOn (fun s z => e (Bubble.shiftTime (f s) (c s j) z))
      (fun z => e (stripForm (v j) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ Bc j) := by
    intro j
    have h' := (hlimv j).tendsto
    rw [Metric.tendstoLocallyUniformlyOn_iff] at h' ⊢
    intro ε hε z hz
    obtain ⟨t, ht, hev⟩ := h' (ε / 2) (half_pos hε) z hz
    refine ⟨t, ht, ?_⟩
    filter_upwards [hev, Metric.tendstoUniformly_iff.1 hunif (ε / 2) (half_pos hε)]
      with s hs hs' w hw
    have h1 := hs w hw
    have h2 := hs' (stripForm (u s) (w.1, w.2 + c s j))
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  -- the concentration is met by the divisors of one of the small sets
  obtain ⟨O', lamA, lamB, C₂, hC₂, hlA, hlB, hbA, hbB, htA, htB, hNO⟩ :=
    A.exists_primitives (isOpen_iUnion hQo) fun i => by
      obtain ⟨r, hr⟩ := hQne i
      rw [← iUnion_union_distrib]
      exact ⟨r, (hQG i hr).1, mem_iUnion.2 ⟨i, hr⟩⟩
  have hmeet : ∀ j, ∀ z ∈ Bc j, ∀ δ > 0, ∀ᶠ s in atTop,
      ∃ i₀, ∃ w ∈ closedBall z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        ∃ p' ∈ Q i₀, p' ∈ SymmetricProductSpace.points (Bubble.shiftTime (f s) (c s j) w) := by
    intro j z hz δ hδ
    obtain ⟨r, hr, hev⟩ := hF.exists_eventually_small_energy (B := A.marked)
      (a := range ∘ D.lower) (b := range ∘ D.upper) ⟨hV, hdiag, hBV, hdis, hg⟩ hWV hJ₀ hτ hK
      (Eventually.of_forall fun n => (hu n).1) (Eventually.of_forall hKV)
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) D.lower_disjoint
      D.upper_disjoint hlA hlB hC₂ hbA hbB htA htB T.contMDiff (half_pos hq) hδ
    filter_upwards [(hlimv j).concentrates z hz r hr, hev] with s hs hsm'
    by_contra hno
    push Not at hno
    have hz' : ((z.1, z.2 + c s j) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨((hlimv j).subset hz).1, mem_univ _⟩
    have hle := hsm' x.1 y.1 (φ s) (u s) (hu _) (hsm _) _ hz' (fun w hw p' hp' => by
      refine hNO p' fun hpQ => ?_
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hpQ
      refine hno i₀ (w.1, w.2 - c s j) ⟨?_, hw.2.1, mem_univ _⟩ p' hi₀ ?_
      · have hd : dist ((w.1, w.2 - c s j) : ℝ × ℝ) z = dist w (z.1, z.2 + c s j) := by
          simp only [Prod.dist_eq, Real.dist_eq]
          congr 2
          ring
        exact mem_closedBall.2 (hd.trans_le (mem_ball.1 hw.1).le)
      · simpa only [Bubble.shiftTime, f, sub_add_cancel] using hp') r le_rfl
    rw [squareIntegral_shift (fun w => e (stripForm (u s) w))] at hs
    exact (hs.trans hle).not_gt ((ENNReal.ofReal_lt_ofReal_iff hq).2 (half_lt_self hq))
  let H : (Σ _ : Fin k, ℝ × ℝ) → Fin D.k → ℕ → ℕ → Prop := fun jz i₀ t s =>
    ∃ w ∈ closedBall jz.2 (1 / (t + 1)) ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∃ p ∈ Q i₀,
      p ∈ SymmetricProductSpace.points (Bubble.shiftTime (f s) (c s jz.1) w)
  have hS : {jz : Σ _ : Fin k, ℝ × ℝ | jz.2 ∈ Bc jz.1}.Finite :=
    (finite_iUnion fun j => (hlimv j).finite.image (Sigma.mk j)).subset fun jz hjz =>
      mem_iUnion.2 ⟨jz.1, jz.2, hjz, rfl⟩
  obtain ⟨σ, hσ, hlabel⟩ := Bubble.exists_subseq_labels hS (H := H)
    (fun jz i₀ t t' htt s ⟨w, hw, h'⟩ => ⟨w, ⟨closedBall_subset_closedBall
      (Nat.one_div_le_one_div htt) hw.1, hw.2⟩, h'⟩)
    (fun jz hjz t => hmeet jz.1 jz.2 hjz (1 / ((t : ℝ) + 1)) Nat.one_div_pos_of_nat)
  refine ⟨hn0, fun i₀ j => {z ∈ Bc j | ∀ t, ∀ᶠ s in atTop, H ⟨j, z⟩ i₀ t (σ s)},
    fun _ _ z hz => hz.1, fun j z hz => ?_, fun i₀ => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := hlabel ⟨j, z⟩ hz
    exact mem_iUnion.2 ⟨i₀, hz, hi₀⟩
  -- the count for one basepoint
  obtain ⟨p₁, hp₁, hreg⟩ := Bubble.exists_mem_forall_le_ncard_preimage hV hdiag
    (A.disjoint_closure.mono_left subset_closure) (hQo i₀) (hQne i₀)
    (fun r hr => hGoff i₀ r (hQG i₀ hr)) hv (fun _ => rfl) hvhol
  have hm0 : 0 ≤ m i₀ :=
    (Nat.cast_nonneg _).trans ((hcount i₀ 0 p₁ (hQG i₀ hp₁)).2.trans (hmum _ i₀))
  have hdef := Bubble.sum_ncard_add_le_of_isOpen T.isClosedEmbedding.isInducing
    (f := fun s => f (σ s)) (g := fun j => stripForm (v j)) (hQo i₀) (hQc i₀)
    (fun s z hz hzΩ p hp => hedge (σ s) z hz hzΩ i₀ p (hQG i₀ hp))
    (fun s P' hP' hPc Q' hQ' hQT hin q₁ hq₁ w hw hqw p hp =>
      hF.forall_exists_mem_comparison hr₀U (hball (σ s)) hg hV hdis hWV (hKV (σ s)) (hu (σ s)) hPc
        (fun q hq => hGoff i₀ q (hQG i₀ (hP' hq))) (fun q hq => (hQG i₀ (hP' hq)).2) hQ' hQT hin
        hq₁ hw hqw hp)
    (m := (m i₀).toNat)
    (fun s p hp => ⟨(hcount i₀ (σ s) p (hQG i₀ hp)).1, by
      have := (hcount i₀ (σ s) p (hQG i₀ hp)).2.trans (hmum (σ s) i₀)
      simp only [f]
      omega⟩)
    (c := fun s => c (σ s)) (fun i j hij => (hgap i j hij).comp hσ.tendsto_atTop)
    (fun j => (hlimv j).finite) (fun j => (hlimv j).subset)
    (fun j => StripDisc.continuousOn_stripForm (v j))
    (fun j U' hU' z hz => by
      obtain ⟨V', hV', hev⟩ := hlim j U' hU' z hz
      exact ⟨V', hV', hσ.tendsto_atTop.eventually hev⟩)
    (fun j z hz r hr hrz => (hQsub i₀ hr).2 (mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨z, hz, hrz⟩⟩))
    (B' := fun j => {z ∈ Bc j | ∀ t, ∀ᶠ s in atTop, H ⟨j, z⟩ i₀ t (σ s)}) (fun _ z hz => hz.1)
    (fun j z hz δ hδ => by
      obtain ⟨t, ht⟩ := exists_nat_one_div_lt hδ
      exact (hz.2 t).mono fun s ⟨w, hw, h'⟩ =>
        ⟨w, ⟨closedBall_subset_closedBall ht.le hw.1, hw.2⟩, h'⟩)
    hp₁ fun j => (Bubble.finite_and_ncard_preimage_le hV
      (fun i => (hGoff i₀ p₁ (hQG i₀ hp₁) i).1) (fun i => (hGoff i₀ p₁ (hQG i₀ hp₁) i).2)
      (hQG i₀ hp₁).2 (hGmult (hn i₀ j) p₁ (hQG i₀ hp₁)) (hv j) rfl (hvhol j)).1
  refine le_trans (Finset.sum_le_sum fun j _ =>
    add_le_add_left (hreg j (n i₀ j) (hGmult (hn i₀ j) p₁ (hQG i₀ hp₁))) _) ?_
  rw [← Int.toNat_of_nonneg hm0]
  exact_mod_cast hdef

/-- **The deficit in windows near a parameter.**  Discs of pulled back structures tending to a
path of the data, of multiplicity at most `m` at the basepoint, converge in windows drifting apart
to discs `v j` of that path of multiplicities `n j`, off points of concentration.  These are
non-negative and with the numbers of the points sum to at most `m`. -/
theorem sum_window_multiplicity_le_of_pullbacks [Subsingleton (Fin D.k)] {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (i₀ : Fin D.k) {τ : ℕ → E} (hτ : Tendsto τ atTop (𝓝 a₀)) {r₀ : ℝ} (hr₀U : ball a₀ r₀ ⊆ U)
    (hball : ∀ n, τ n ∈ ball a₀ r₀)
    {K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Tendsto K atTop (𝓝 J₀))
    (hKV : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K n s x =
      pullbackPath (Φ (τ n)) (complexStructurePath (SymmetricProductSpace (S (τ n)) D.d)) s x)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K n) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n)) {m : ℤ}
    (hm : ∀ n, ∃ a ≤ m, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (φ n) a)
    {q : ℝ} (hq : 0 < q) {k : ℕ} {c : ℕ → Fin k → ℝ}
    (hgap : ∀ i j, i ≠ j → Tendsto (fun s => |c s i - c s j|) atTop atTop)
    {Bc : Fin k → Set (ℝ × ℝ)} {a b : Fin k → SymmetricProductSpace D.Surface D.d}
    {v : Fin k → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ j, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (a j) (b j) (v j))
    (hvhol : ∀ j, Bubble.IsHolomorphicIn A.nearDiagonal (v j))
    (hlimv : ∀ j, IsPuncturedLimit (fun s z => e (stripForm (u s) (z.1, z.2 + c s j))) q (Bc j)
      (e ∘ stripForm (v j)))
    {n : Fin k → ℤ}
    (hn : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀)
      (Quot.mk _ ⟨v j, hv j⟩) (n j)) :
    (∀ j, 0 ≤ n j) ∧ ∑ j, (n j + (Bc j).ncard) ≤ m := by
  obtain ⟨h0, B', hsub, hcov, hsum⟩ := A.sum_window_multiplicities_le_of_pullbacks hF hWV hJ₀ T hτ
    hr₀U hball hK hKV hu hsm (m := fun _ => m) (fun s i => Subsingleton.elim i₀ i ▸ hm s) hq hgap
    hv hvhol hlimv (n := fun _ => n) (fun i j => Subsingleton.elim i₀ i ▸ hn j)
  have hB : ∀ j, B' i₀ j = Bc j := fun j => (hsub i₀ j).antisymm fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov j hz)
    exact Subsingleton.elim i i₀ ▸ hi
  exact ⟨h0 i₀, by simpa [hB] using hsum i₀⟩

/-- **Bubbled chains near a parameter.**  Discs of pulled back structures tending to a path of
the data, of multiplicity at most `m i` at the basepoint `i`, with bounded Dirichlet integrals and
gradient tending to infinity give a chain of non-constant discs of that path between their ends,
of non-negative multiplicities with sums at most `m i`, one of them smaller. -/
theorem exists_bubbled_chain_of_pullbacks {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {τ : ℕ → E} (hτ : Tendsto τ atTop (𝓝 a₀))
    {K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Tendsto K atTop (𝓝 J₀))
    (hKV : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K n s x =
      pullbackPath (Φ (τ n)) (complexStructurePath (SymmetricProductSpace (S (τ n)) D.d)) s x)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K n) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n)) {m : Fin D.k → ℤ}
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
      (∀ i, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        (∃ z z', v i z ≠ v i z') ∧ ∀ i₀, 0 ≤ n i₀ i ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (ψ i) (n i₀ i)) ∧
      (∀ i₀, ∑ i, n i₀ i ≤ m i₀) ∧ ∑ i₀, ∑ i, n i₀ i + 1 ≤ ∑ i₀, m i₀ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨F₀, ⟨hBfin, hBoff, hV, hdiag, hBV, hdis, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  -- a tail of the paths is a structure family with their limit
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hτ.eventually (ball_mem_nhds a₀ hr₀))
  obtain ⟨M, hfam⟩ := Persistence.exists_isStructureFamily_onePoint A.toNearlySymmetricData hJ₀
    (J := fun n => K (n + L)) (fun n => (hu (n + L)).1) (hK.comp (tendsto_add_atTop_nat L)) T
  have hshiftn : Tendsto (fun n => n + M + L) atTop atTop :=
    (tendsto_add_atTop_nat L).comp (tendsto_add_atTop_nat M)
  obtain ⟨q, σ, k, l, c, Bc, gw, ι, p, hq, hσ, hι, hgap, hwin, ⟨j₀, hj₀⟩, hp, hp0, hp1, hchain⟩ :=
    T.exists_concentration_chain hfam
      (fun i a => ⟨i, funext fun z => by simp [pathFamily]⟩)
      (r := fun n => (n : OnePoint ℕ)) (Λ := {OnePoint.infty})
      (fun φ' τ' r' hφ' hr' => ⟨id, OnePoint.infty, strictMono_id, rfl, fun x' z hz y' hy' => by
        have he : ∀ k, pathFamily (fun i : OnePoint ℕ => i.elim J₀ fun n => K (n + M + L)) (r' k) =
            fun z => K (φ' k + M + L) z.1 := fun k => by
          rw [← hr' k]
          funext z
          simp [pathFamily]
        simp only [id_eq, he]
        exact tendsto_chartCoeff_of_tendsto (fun n => (hu _).1) hJ₀.1
          (hK.comp (hshiftn.comp hφ'.tendsto_atTop)) x' hz hy'⟩)
      (v := fun n => stripForm (u (n + M + L)))
      (fun n => isStripSolution_stripForm (hu _).1.1 (hu _).2.1 (hu _).2.2.2 (hsm _))
      (fun n => hB _) (x := fun _ => x.1) (y := fun _ => y.1) (fun _ => ⟨x.2.2, x.2.1⟩)
      (fun _ => ⟨y.2.2, y.2.1⟩)
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hu (n + M + L)).2.1
          ((T.isClosedEmbedding.continuous.tendsto x.1) (ball_mem_nhds (e x.1) hε))
        refine ⟨R, fun z hz => ?_⟩
        simpa using hR (x := (z.1, -z.2)) ⟨hz.1, show R ≤ -z.2 by linarith [mem_Iic.1 hz.2]⟩)
      (fun n ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hu (n + M + L)).2.1
          ((T.isClosedEmbedding.continuous.tendsto y.1) (ball_mem_nhds (e y.1) hε))
        exact ⟨R, fun z hz => hR (x := z) hz⟩) (P := fun n => P (n + M + L)) (fun n => hP _)
      (hbig.comp hshiftn)
  have hgsol : ∀ j, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J₀ z.1) univ (gw j) := fun j => by
    obtain ⟨_, rfl, hi⟩ := (hwin j).1
    exact hi
  obtain ⟨a, b, v, hv, hvg, hab⟩ := exists_discs_of_windows T hfam
    (idx := fun _ => (OnePoint.infty : OnePoint ℕ)) hgsol
    (fun j => ((hwin j).2.1.trans_lt ENNReal.ofReal_lt_top).ne) (ι := ι)
    (fun i => ⟨(hchain i).1, (hchain i).2.1⟩)
  have hvmod : ∀ j, v j ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (a j).1 (b j).1 (Quot.mk _ ⟨v j, hv j⟩) := fun j =>
    ⟨hJ₀.1, hv j, rfl, isHolomorphicDisk_of_strip hJ₀.1.1 (hvg j)
      ((hgsol j).contMDiffOn.mono fun z hz =>
        ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
      fun z hz => (hgsol j).equation z ⟨mem_univ _, hz⟩⟩
  have hvhol : ∀ j, Bubble.IsHolomorphicIn A.nearDiagonal (v j) := fun j =>
    Bubble.IsHolomorphicIn.of_mem_moduliSpace hJ₀.2.1 (hvmod j)
  choose n hn using fun i₀ j => CLS.exists_hasClassMultiplicity
    (fun i => (D.w_notMem_circle i₀ i).1) (fun i => (D.w_notMem_circle i₀ i).2)
    (Quot.mk _ ⟨v j, hv j⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (a j).1 (b j).1)
  have hν : Tendsto (fun s => σ s + M + L) atTop atTop := hshiftn.comp hσ.tendsto_atTop
  obtain ⟨hn0, B', hsub, hcov, hsum⟩ := A.sum_window_multiplicities_le_of_pullbacks hF hWV hJ₀ T
    (hτ.comp hν) hr₀U (fun s => hL _ le_add_self) (hK.comp hν) (fun s => hKV _) (fun s => hu _)
    (fun s => hsm _) (fun s => hm _) hq hgap hv hvhol
    (fun j => (hwin j).2.2.congr_off fun z hz => congrArg e (hvg j z hz.1).symm) hn
  obtain ⟨p', χ, hp'0, hp'1, hχ, hle⟩ := exists_chain_of_window_discs hv hvg hι hp hab
    (fun i => (hchain i).2.2) hn hn0 (hp0 0) (hp1 0)
  refine ⟨l, p', fun i => v (ι i), χ, fun i₀ i => n i₀ (ι i), hp'0, hp'1,
    fun i => ⟨?_, (hχ i).2.1, fun i₀ => ⟨hn0 _ _, (hχ i).2.2 i₀⟩⟩, ?_⟩
  · obtain ⟨hw, hcls⟩ := (hχ i).1
    exact ⟨hJ₀.1, hw, hcls, (hvmod (ι i)).2.2.2⟩
  have h2 : ∀ i₀, ∑ i, n i₀ (ι i) + (∑ j, ((B' i₀ j).ncard : ℤ)) ≤ m i₀ := fun i₀ => by
    have := hsum i₀
    rw [Finset.sum_add_distrib] at this
    linarith [hle i₀]
  obtain ⟨z, hz⟩ := hj₀
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 (hcov j₀ hz)
  have hpos : 0 < (B' i₁ j₀).ncard :=
    (ncard_pos ((hwin j₀).2.2.finite.subset (hsub i₁ j₀))).2 ⟨z, hi₁⟩
  have h3 : (1 : ℤ) ≤ ∑ i₀, ∑ j, ((B' i₀ j).ncard : ℤ) := le_trans
    (le_trans (show (1 : ℤ) ≤ (B' i₁ j₀).ncard by exact_mod_cast hpos)
      (Finset.single_le_sum (f := fun j => ((B' i₁ j).ncard : ℤ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ j₀)))
    (Finset.single_le_sum (f := fun i₀ => ∑ j, ((B' i₀ j).ncard : ℤ))
      (fun i₀ _ => Finset.sum_nonneg fun j _ => Nat.cast_nonneg _) (Finset.mem_univ i₁))
  refine ⟨fun i₀ => le_trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)) (h2 i₀), ?_⟩
  have h4 := Finset.sum_le_sum (s := Finset.univ) fun i₀ _ => h2 i₀
  rw [Finset.sum_add_distrib] at h4
  linarith

end AnalyticData

end FloerAnalysis

end
