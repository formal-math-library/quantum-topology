/-
Near a path that is regular up to a multiplicity some regular path has its counts up to it.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusRelation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularContinuation
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.LowPersistence
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackDomain
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs

/-!
# Paths regular up to a multiplicity

On an admissible diagram with one basepoint let the non-constant discs of index at most one and
multiplicity at most `N` at the basepoint of a path be regular, whatever the higher multiplicities.
A bubble of the discs of index one and multiplicity at most `N` of nearby paths would leave a chain
of such discs of negative index, so their gradients are bounded, and the counts up to `N` persist.
Regular paths are dense, so one of them has these counts.  So diagrams whose discs of index one and
multiplicity at most `N` correspond at such paths, under a bijection of generators that keeps the
relative degrees, are equivalent up to `N` (Ozsváth and Szabó,
Holomorphic disks, Lemma 4.13 and p.50).

## Main definitions

* `FloerAnalysis.FlavourLevels.IsPlusRegularUpTo`: regularity up to a multiplicity.

## Main results

* `FloerAnalysis.FlavourLevels.IsPlusRegularUpTo.exists_gradient_le`: the gradient bound.
* `FloerAnalysis.FlavourLevels.IsPlusRegularUpTo.exists_isPlusRegular`: the regular path.
* `FloerAnalysis.FlavourLevels.arePlusEquivalentUpTo_of_orbits`: corresponding discs give
  equivalence up to the multiplicity.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {D : PointedDiagram}

/-- A path of the data whose non-constant discs of index at most one and of multiplicities at most
`N` at the basepoints are regular. -/
def IsPlusRegularUpTo (A : AnalyticData D) (J : PlusPath D) (N : ℕ) : Prop :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  A.IsPath J ∧ ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ (N : ℤ)) →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc 3 J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u

variable {A : AnalyticData D}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {N : ℕ}

/-- Such a path has no non-constant disc of index below one and multiplicities at most `N`. -/
theorem IsPlusRegularUpTo.one_le_index (h : IsPlusRegularUpTo A J₀ N) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hle : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n →
      n ≤ (N : ℤ))
    {μ : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : ∃ z z', u z ≠ u z') : 1 ≤ μ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  by_contra hlt
  have hempty := (TR.regular_moduli hp ENNReal.ofNat_ne_top
    (A.hasDiscIndex hp ENNReal.ofNat_ne_top) (TR.hasSmoothDiscs A x y) (J := ⟨J₀, h.1⟩)
    (fun v hv => h.2 x y φ μ hμ (by omega) hle v hv.1 hv.2) hμ).1 (by omega)
  exact eq_empty_iff_forall_notMem.1 hempty u ⟨hu, hne⟩

variable (hk : D.k = 1) (hD : D.IsAdmissible)
include hk hD

/-- **The gradient bound** for the discs of index one and multiplicity at most `N` of the nearby
paths. -/
theorem IsPlusRegularUpTo.exists_gradient_le (h : IsPlusRegularUpTo A J₀ N) {M : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin M)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e) :
    ∃ G : ℝ, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ (N : ℤ)) →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  classical
  have := A.isCountablyGenerated_nhdsWithin_isPath h.1
  have := D.finite_generator
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  let i₀ : Fin D.k := ⟨0, by omega⟩
  obtain ⟨B, hB⟩ := A.exists_eventually_dirichlet_le_of_multiplicity_le h.1 hD T N
  obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps i₀
  obtain ⟨-, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hoff := A.mem_offCurves_of_range_eq hw
  choose L hL using fun (q : D.Generator × D.Generator) (r : Fin (N + 1)) =>
    A.exists_domain_bound hD q.1 q.2 fun _ => (r : ℤ)
  obtain ⟨L', hL'⟩ := Finite.exists_le fun t : (D.Generator × D.Generator) × Fin (N + 1) =>
    L t.1 t.2
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  suffices hxy : ∀ q : D.Generator × D.Generator, ∃ G : ℝ,
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q.1.1 q.2.1,
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ (N : ℤ)) →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        q.1.1 q.2.1 φ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G by
    choose G hG using hxy
    obtain ⟨G', hG'⟩ := Finite.exists_le G
    refine ⟨G', ?_⟩
    filter_upwards [eventually_all.2 hG] with K hK x y φ hle hμ u hu z hz
    exact (hK (x, y) φ hle hμ u hu z hz).trans (hG' (x, y))
  rintro ⟨x, y⟩
  dsimp only
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := (𝓝[𝒥] J₀).exists_antitone_basis
  choose i hibad hi using fun n : ℕ => (((hcon n).and_eventually
    (hB.and hmem)).and_eventually (hb.mem n : ∀ᶠ K in 𝓝[𝒥] J₀, K ∈ b n)).exists
  have hlim : Tendsto i atTop (𝓝[𝒥] J₀) := hb.tendsto hi
  choose φ hle hμ u hu P hP hbig using fun n => (hibad n).1
  have hpath : ∀ n, A.IsPath (i n) := fun n => (hibad n).2.2
  -- a subsequence has one domain
  have hpos : ∀ n, ∀ z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ r,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z (φ n) r → 0 ≤ r :=
    fun n z hz r hr =>
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData (hpath n) (hu n) hz hr
  have hexp : ∀ n j, Degeneration.exponent D.lower D.upper w (φ n) j < L' + 1 := fun n j => by
    obtain ⟨f, hf⟩ := exists_isDomain (φ n)
    have h0 := hpos n _ (D.w_notMem i₀) _ ((hf _ (D.w_notMem i₀) _).2 rfl)
    have h1 := hle n i₀ _ ((hf _ (D.w_notMem i₀) _).2 rfl)
    have hb' := hL (x, y) ⟨(f (D.w i₀)).toNat, by omega⟩ (φ n) f hf
      (fun z hz => by
        obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
        exact hpos n _ (hoff j) _ ((hf _ (hoff j) _).2 rfl))
      (fun j' => by
        rw [Subsingleton.elim j' i₀]
        exact (Int.toNat_of_nonneg h0).symm)
      (w j) (hw ▸ mem_range_self j)
    rw [Degeneration.exponent_apply hoff ((hf _ (hoff j) _).2 rfl)]
    have : L (x, y) ⟨(f (D.w i₀)).toNat, by omega⟩ ≤ L' := hL' ((x, y), _)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin l → Fin (L' + 1), ∃ᶠ n in atTop,
      (fun j => (⟨_, hexp n j⟩ : Fin (L' + 1))) = c := by
    by_contra! hno
    obtain ⟨n, hn⟩ := (eventually_all.2 hno).exists
    exact hn _ rfl
  obtain ⟨σ, hσ, hσc⟩ := extraction_of_frequently_atTop hc
  have hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ (σ n)) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ (σ 0)) a := fun n =>
    A.multiplicity_congr_of_exponent hw (fun j => hpos _ _ (hoff j)) (fun j => hpos _ _ (hoff j))
      (Finsupp.ext fun j => congrArg Fin.val (congrFun ((hσc n).trans (hσc 0).symm) j))
  obtain ⟨k, q, v, ψ, r, hq0, hq1, hv, hr, hsum⟩ := A.exists_bubbled_chain_domain_of_pullbacks
    A.isTrivialisedFamily_refl (empty_subset _) h.1 T i₀ hU hV (τ := fun _ => (0 : ℝ))
    tendsto_const_nhds
    (K := fun n => i (σ n)) ((hlim.comp hσ.tendsto_atTop).mono_right nhdsWithin_le_nhds)
    (fun n s hs z hz => by
      rw [pullbackPath_refl]
      exact ContinuousLinearMap.ext fun v => (hpath (σ n)).2.1 s hs z hz v)
    (fun n => hu (σ n))
    (fun n => (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hpath (σ n))
      (hu (σ n)).2.1 (hu (σ n)).2.2.2).1)
    hdom (fun n => (hibad (σ n)).2.1 x y _ (hle (σ n)) _ (hu (σ n))) (fun n => hP (σ n))
    ((tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop)
  -- the chain has negative index
  choose ν hν _ using fun j => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ j)
  have hone : ∀ j, 1 ≤ ν j := fun j => by
    refine h.one_le_index (fun i' a ha => ?_) (hν j) (hv j).1 (hv j).2
    obtain ⟨s, hs, hs'⟩ := hsum _ (D.w_notMem i')
    rw [(Degeneration.existsUnique_mult (ψ j) (D.w_notMem i')).unique ha (hs j)]
    have h1 := hle (σ 0) i' _ hs'
    have h2 := Finset.single_le_sum (f := s) (fun a _ => GLUA.isClassMultiplicity_nonneg
      A.toNearlySymmetricData h.1 (hv a).1 (D.w_notMem i') (hs a)) (Finset.mem_univ j)
    omega
  have hnn : 0 ≤ ∑ j, ν j := Finset.sum_nonneg fun j _ => zero_le_one.trans (hone j)
  have he := D.index_eq_sum_add_of_chain (hμ (σ 0)) hq0 hq1 hν hsum
  rw [hk, Nat.cast_one, mul_one] at he
  omega

/-- **A regular path with the counts up to `N`.** -/
theorem IsPlusRegularUpTo.exists_isPlusRegular (h : IsPlusRegularUpTo A J₀ N) :
    ∃ K, IsPlusRegular A K ∧ ∀ m x y (n : ℤ), n ≤ (N : ℤ) →
      plusCount D m K x y n = plusCount D m J₀ x y n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨M, e, T⟩ := A.exists_isStripTarget
  have hev := A.eventually_forall_ncard_eq_of_multiplicity_le h.1 hD T hp ENNReal.ofNat_ne_top N
    (fun x y φ μ hle hμ v hv hne => h.one_le_index hle hμ hv hne)
    (h.exists_gradient_le hk hD T)
  obtain ⟨U, hU, hUE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨K, hKU, hKpath, hKreg⟩ := A.toNearlySymmetricData.exists_generic_near
    (holdsForGenericPath_isPlusRegular A) h.1 hU
  refine ⟨K, hKreg, fun m x y n hn => ?_⟩
  rcases lt_or_ge n 0 with hn0 | hn0
  · rw [plusCount_of_neg m K x y n hn0, plusCount_of_neg m J₀ x y n hn0]
  classical
  unfold plusCount DiscLevels.count levelCount diskCount
  rw [if_neg hn0.not_gt, if_neg hn0.not_gt]
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · have hle : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ r →
        r ≤ (N : ℤ) := fun i r hr => by
      rw [Subsingleton.elim i m] at hr
      rwa [(hφ.2.2 r).1 hr]
    refine congrArg Nat.cast (hUE ⟨hKU, hKpath⟩ x.1 y.1 φ hle hφ.1 fun u hu =>
      h.2 x.1 y.1 φ 1 hφ.1 le_rfl hle u hu ?_).2
    exact CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hφ.1) hu.2.choose
      hu.2.choose_spec.1
  · rfl

omit hk hD in
/-- The orbits of index one and of multiplicity `n` at the basepoint `m`. -/
def levelOrbits (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D) (x y : D.Generator) (n : ℤ) :
    Set (Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
  {O | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ}

omit hk hD in
/-- The discs of one multiplicity are these orbits. -/
theorem nonempty_levelDisc_equiv (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D)
    (x y : D.Generator) (n : ℤ) :
    Nonempty (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n ≃ levelOrbits D m J x y n) := by
  obtain ⟨e⟩ := Stab.nonempty_sigma_equiv (J := J) (Tα := torus (range ∘ D.lower))
    (Tβ := torus (range ∘ D.upper)) (x := x.1) (y := y.1) (fun φ =>
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n)
  refine ⟨Equiv.trans ⟨fun t => ⟨⟨t.1.1.1, t.1.1.2, t.2⟩, t.1.2⟩,
    fun t => ⟨⟨⟨t.1.1, t.1.2.1⟩, t.2⟩, t.1.2.2⟩, fun _ => rfl, fun _ => rfl⟩
      (e.trans (Equiv.setCongr ?_))⟩
  simp only [levelOrbits, and_assoc]

omit hk hD in
/-- **Counts up to `N` from corresponding discs.**  Let a bijection of the generators of two
admissible diagrams with one basepoint carry a set onto one, and the orbits of index one and
multiplicity at most `N` between its members at a regular path of the first to those of a path of
the second that is regular up to `N`.  Then a regular path of the second has, up to `N`, the
counts of the first on the sets. -/
theorem exists_isPlusRegular_setCount_eq {D' : PointedDiagram} (hk : D.k = 1) (hD : D.IsAdmissible)
    (hk' : D'.k = 1) (hD' : D'.IsAdmissible) (e : D.Generator ≃ D'.Generator) {S : Set D.Generator}
    {S' : Set D'.Generator} (he : ∀ x, x ∈ S ↔ e x ∈ S') (m : Fin D.k) (m' : Fin D'.k)
    {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    {A' : AnalyticData D'} {J' : PlusPath D'} (hJ' : IsPlusRegularUpTo A' J' N)
    (horb : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℤ, 0 ≤ n → n ≤ (N : ℤ) →
      Nonempty (levelOrbits D m J x y n ≃ levelOrbits D' m' J' (e x) (e y) n)) :
    ∃ K, IsPlusRegular A' K ∧ ∀ x y (n : ℤ), 0 ≤ n → n ≤ (N : ℤ) →
      setCount D' m' K S' (e.subtypeEquiv he x) (e.subtypeEquiv he y) n =
        setCount D m J S x y n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have := D.finite_generator
  have := D'.finite_generator
  obtain ⟨K, hK, hcount⟩ := hJ'.exists_isPlusRegular hk' hD'
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  refine ⟨K, hK, fun x y n h0 hn => ?_⟩
  have hfin : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x.1 y.1 n) :=
    A.finite_levelDisc hp ENNReal.ofNat_ne_top hJ.1 hJ.2 hk m hw
      (hasDomainAntichain_of_isAdmissible hD univ) (mem_univ _) (mem_univ _) n
  obtain ⟨d⟩ := nonempty_levelDisc_equiv D m J x.1 y.1 n
  obtain ⟨d'⟩ := nonempty_levelDisc_equiv D' m' J' (e x.1) (e y.1) n
  obtain ⟨g⟩ := horb x.1 x.2 y.1 y.2 n h0 hn
  have hfin' : Finite (DiscLevels.LevelDisc D'.lower D'.upper (D'.w m') J' (e x.1) (e y.1) n) :=
    Finite.of_equiv _ ((d.trans g).trans d'.symm)
  refine ((hcount m' ⟨e x.1, trivial⟩ ⟨e y.1, trivial⟩ n hn).trans ?_)
  rw [setCount, plusCount,
    DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (D.w_notMem m) h0 hfin]
  exact (DiscLevels.levelCount_eq_natCard D'.isCurveFamily_lower D'.isCurveFamily_upper
    D'.crosses (D'.w_notMem m') h0 hfin').trans
      (congrArg Nat.cast (Nat.card_congr ((d.trans g).trans d'.symm))).symm

omit hk hD in
/-- **Equivalence up to `N` on sets from corresponding discs.**  If these sets are closed under
classes and the bijection keeps the degrees, the counts on them at regular paths are equivalent up
to `N` by maps that pass degrees. -/
theorem areDegreeEquivalentUpTo_setCount_of_orbits {D' : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible) (hk' : D'.k = 1) (hD' : D'.IsAdmissible)
    (e : D.Generator ≃ D'.Generator)
    (hdeg : ∀ x y d, D'.HasDegreeDifference (e x) (e y) d ↔ D.HasDegreeDifference x y d)
    {S : Set D.Generator} {S' : Set D'.Generator}
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (he : ∀ x, x ∈ S ↔ e x ∈ S')
    (m : Fin D.k) (m' : Fin D'.k) {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    {A' : AnalyticData D'} {J' : PlusPath D'} (hJ' : IsPlusRegularUpTo A' J' N)
    (horb : ∀ x ∈ S, ∀ y ∈ S, ∀ n : ℤ, 0 ≤ n → n ≤ (N : ℤ) →
      Nonempty (levelOrbits D m J x y n ≃ levelOrbits D' m' J' (e x) (e y) n))
    {A₁ : AnalyticData D} {A₂ : AnalyticData D'} {J₁ : PlusPath D} {J₂ : PlusPath D'}
    (h₁ : IsPlusRegular A₁ J₁) (h₂ : IsPlusRegular A₂ J₂) (i : Fin D.k) (i' : Fin D'.k) :
    AreDegreeEquivalentUpTo N (setDegree D S) (setDegree D' S') (setCount D i J₁ S)
      (setCount D' i' J₂ S') := by
  have := D.finite_generator
  have := D'.finite_generator
  have : Finite S := Subtype.finite
  have : Finite S' := Subtype.finite
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin D'.k) := by rw [hk']; infer_instance
  obtain rfl := Subsingleton.elim i m
  obtain rfl := Subsingleton.elim i' m'
  obtain ⟨K, hK, hcount⟩ :=
    exists_isPlusRegular_setCount_eq hk hD hk' hD' e he i i' hJ hJ' horb
  have hJK : AreDegreeEquivalentUpTo N (setDegree D S) (setDegree D' S') (setCount D i J S)
      (setCount D' i' K S') :=
    .of_eq (e.subtypeEquiv he) (fun x y => hdeg x.1 y.1) hcount
  exact ((arePlusEquivalentOn_refl hk hS (hasDomainAntichain_of_isAdmissible hD S) A₁ A J₁ J h₁ hJ
    i i N).trans hJK (setCount_of_neg i J₁ S) (setCount_of_neg i J S)
      (setCount_of_neg i' K S')).trans
      (arePlusEquivalentOn_refl hk' hS' (hasDomainAntichain_of_isAdmissible hD' S') A' A₂ K J₂ hK
        h₂ i' i' N) (setCount_of_neg i J₁ S) (setCount_of_neg i' K S') (setCount_of_neg i' J₂ S')

omit hk hD in
/-- **Equivalence up to `N` from corresponding discs** between all generators. -/
theorem arePlusEquivalentUpTo_of_orbits {D' : PointedDiagram} (hk : D.k = 1) (hD : D.IsAdmissible)
    (hk' : D'.k = 1) (hD' : D'.IsAdmissible) (e : D.Generator ≃ D'.Generator)
    (hdeg : ∀ x y d, D'.HasDegreeDifference (e x) (e y) d ↔ D.HasDegreeDifference x y d)
    (m : Fin D.k) (m' : Fin D'.k) {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    {A' : AnalyticData D'} {J' : PlusPath D'} (hJ' : IsPlusRegularUpTo A' J' N)
    (horb : ∀ (x y : D.Generator) (n : ℤ), 0 ≤ n → n ≤ (N : ℤ) →
      Nonempty (levelOrbits D m J x y n ≃ levelOrbits D' m' J' (e x) (e y) n)) :
    ArePlusEquivalentUpTo N D D' := fun _ _ _ _ h₁ h₂ i i' =>
  areDegreeEquivalentUpTo_setCount_of_orbits hk hD hk' hD' e hdeg (isClassClosed_univ D)
    (isClassClosed_univ D') (fun _ => iff_of_true trivial trivial) m m' hJ hJ'
    (fun x _ y _ => horb x y) h₁ h₂ i i'

end FloerAnalysis.FlavourLevels

end
