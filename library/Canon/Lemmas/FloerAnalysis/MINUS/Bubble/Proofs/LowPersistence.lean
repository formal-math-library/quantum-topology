/-
Counts in the regular classes of index one persist at a path without discs of lower index.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.MinusCounts
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant
import Canon.Lemmas.FloerAnalysis.CONT.UniformEnergy
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.AdmissibleBound
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Persistence at a path without discs of low index

Let the non-constant discs of a path `J₀` of an admissible diagram with a grading `μ - 2 ∑ n_w`
have index at least one; they need not be regular.  The discs of index one of the nearby paths of
the same data have non-negative domains, so bounded Dirichlet integrals, and bounded gradients,
as a bubbled chain of `J₀` would cost two units of index.  So finitely many classes of index one
matter, and each all whose discs at `J₀` are regular keeps its count (Ozsváth and Szabó,
Holomorphic disks, p.50; Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.AnalyticData.exists_eventually_dirichlet_le_of_isPath`: the Dirichlet integrals.
* `FloerAnalysis.AnalyticData.exists_eventually_gradient_le_of_isPath`: the gradients.
* `FloerAnalysis.AnalyticData.eventually_forall_ncard_eq_of_multiplicity_le`: the counts in the
  classes of bounded multiplicities, without gradings.
* `FloerAnalysis.AnalyticData.eventually_forall_ncard_eq_of_regular_class`: the counts.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀)

include hJ₀ in
/-- The paths of the data near `J₀` form a countably generated filter. -/
theorem isCountablyGenerated_nhdsWithin_isPath :
    (𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      A.IsPath K}] J₀).IsCountablyGenerated := by
  have := firstCountableTopology_isNearlySymmetricPathFor (S := D.Surface) (d := D.d)
    (V := A.nearDiagonal) (g := A.metric)
  rw [nhdsWithin_eq_map_subtype_coe (s := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) | A.IsPath K}) hJ₀]
  infer_instance

/-- A path of the data is near the diagonal the complex structure pulled back by the identity. -/
private theorem eq_pullbackPath_refl_of_isPath
    {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : A.IsPath K) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (x : SymmetricProductSpace D.Surface D.d) (hx : x ∈ A.nearDiagonal) :
    K s x = pullbackPath (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) s x := by
  rw [pullbackPath_refl]
  exact ContinuousLinearMap.ext fun v => hK.2.1 s hs x hx v

variable (hadm : D.IsAdmissible) {N : ℕ}
  {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
  (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)

include hJ₀ hadm T in
/-- **The Dirichlet integrals** of the discs of the nearby paths in the classes with
multiplicities at most `b` at the basepoints are bounded. -/
theorem exists_eventually_dirichlet_le_of_multiplicity_le (b : ℕ) :
    ∃ B : ℝ, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ b) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Finite D.Generator := D.finite_generator
  obtain ⟨F, ⟨-, hoff, hV, hdiag, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := A.isTrivialisedFamily_refl.exists_eventually_energy_le_mul (G := G)
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
    (isChartNull_iUnion fun k =>
      (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
        (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    A.meetsEveryRegion ⟨hV, hdiag, hBV, hT, hg⟩ (empty_subset _) hJ₀
    (l := 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      A.IsPath K}] J₀) (τ := fun _ => 0) tendsto_const_nhds (K := fun K => K)
    nhdsWithin_le_nhds (eventually_mem_nhdsWithin.mono fun _ hK => hK.1)
    (eventually_mem_nhdsWithin.mono fun _ hK => A.eq_pullbackPath_refl_of_isPath hK)
  obtain ⟨C', hC'⟩ := exists_forall_dirichletIntegral_stripForm_le G T.contMDiff
    (isCompact_univ : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)))
  choose L hL using fun (q : D.Generator × D.Generator) (n : Fin D.k → ℤ) =>
    A.exists_domain_bound hadm q.1 q.2 n
  obtain ⟨L', hL'⟩ := Finite.exists_le fun q : D.Generator × D.Generator =>
    (Fintype.piFinset fun _ : Fin D.k => Finset.Icc (0 : ℤ) b).sup (L q)
  refine ⟨(C' * C : ℝ≥0) * L', ?_⟩
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, A.IsPath K :=
    eventually_mem_nhdsWithin
  filter_upwards [hC, hmem] with K hCK hK x y φ hb u hu
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hpos : ∀ z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f z := fun z hz =>
    GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hK hu hz ((hf z hz _).2 rfl)
  have hmem : (fun i => f (D.w i)) ∈ Fintype.piFinset fun _ : Fin D.k => Finset.Icc (0 : ℤ) b :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2
      ⟨hpos _ (D.w_notMem i), hb i _ ((hf _ (D.w_notMem i) _).2 rfl)⟩
  have hbound : ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) z φ n → n ≤ (L' : ℤ) := fun z hz a ha => by
    rw [(hf z (hmarked z hz) a).1 ha]
    refine (hL (x, y) _ φ f hf (fun z hz => hpos z (hmarked z hz)) (fun _ => rfl) z hz).trans ?_
    exact_mod_cast (Finset.le_sup (f := L (x, y)) hmem).trans (hL' (x, y))
  obtain ⟨hsm, hexp⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hu.2.1 hu.2.2.2
  refine (hC' u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hu.2.2.2.1.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [← NNReal.coe_natCast, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, mul_assoc,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  gcongr
  exact hCK x.1 y.1 φ u hu (EN.energy_ball_ne_top hsm hexp) L' hbound


include hJ₀ hadm T in
/-- **The counts at bounded multiplicities.**  Let the non-constant discs of `J₀` in classes with
multiplicities at most `b` at the basepoints have index at least one, and let the discs of index one
in such classes of the nearby paths have bounded gradients.  Then eventually, in every such class
all whose discs at `J₀` are regular, the nearby paths have as many discs as `J₀`, which has
finitely many. -/
theorem eventually_forall_ncard_eq_of_multiplicity_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (b : ℕ)
    (hlow : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ b) →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, (∃ z z', v z ≠ v z') → 1 ≤ μ)
    (hgrad : ∃ G : ℝ,
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
        (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ b) →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 φ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ b) →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 u) →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard := by
  classical
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  have : Finite D.Generator := D.finite_generator
  obtain ⟨B, hB⟩ := A.exists_eventually_dirichlet_le_of_multiplicity_le hJ₀ hadm T b
  obtain ⟨G, hG⟩ := hgrad
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  have hsm : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 :=
    hmem.mono fun K hK x y φ u hu =>
      isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hu.2.1 hu.2.2.2
  set Reg := fun (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) =>
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 u
  set Low := fun (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) =>
    ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ (b : ℤ)
  set orbits := fun (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)) (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) =>
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ
  -- the count of one class
  have hclass : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → Low x y φ → Reg x y φ →
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[𝒥] J₀, (orbits J₀ x y φ).Finite ∧
          (orbits K x y φ).ncard = (orbits J₀ x y φ).ncard := by
    intro x y φ hμ hb hreg
    have key := Persistence.eventually_card_unparametrizedModuli_eq_of_regular A
      (J₀ := ⟨J₀, hJ₀⟩) (φ := φ) hp hp' (A.hasDiscIndex hp hp') (w := D.w)
      mem_range_self
      (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hu.1 hu.2)
      (n₀ := fun _ => (b : ℤ)) hlow
      T (J := fun K => K) (l := 𝓝[𝒥] J₀) nhdsWithin_le_nhds (hmem.mono fun K hK => hK.1)
      hb hμ hreg (hsm.mono fun K hK u hu => hK x y φ u hu)
      ⟨B, hB.mono fun K hK u hu => hK x y φ hb u hu⟩
      fun η hη => by
        obtain ⟨r, hr, hsmall⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
          (W := EuclideanSpace ℝ (Fin N)) G hη
        exact ⟨r, hr, hG.mono fun K hK u hu z _ => hsmall _ (hK x y φ hb hμ u hu) z⟩
    filter_upwards [key] with K hK
    exact ⟨hK.1, by simpa [orbits, Nat.card_coe_set_eq] using hK.2⟩
  suffices h : ∀ x y : D.Generator,
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
        𝓝[𝒥] J₀,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      Low x y φ → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → Reg x y φ →
      (orbits J₀ x y φ).Finite ∧ (orbits K x y φ).ncard = (orbits J₀ x y φ).ncard from
    eventually_all.2 fun x => eventually_all.2 (h x)
  intro x y
  -- a sequence of classes with discs of paths tending to `J₀` has a constant subsequence
  have hseq : ∀ (K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d))
      (φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      Tendsto K atTop (𝓝[𝒥] J₀) →
      (∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) 1) →
      (∀ n, Low x y (φ n)) → (∀ n, (orbits (K n) x y (φ n)).Nonempty) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ψ, ∀ᶠ n in atTop, φ (σ n) = ψ := by
    intro K φ hK hμ hlo hnon
    obtain ⟨L, hL⟩ := eventually_atTop.1 (hK.eventually ((hB.and hG).and hsm))
    choose _ u hu _ using fun n => hnon (n + L)
    obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
      (J := fun n => K (n + L)) ((hK.comp (tendsto_add_atTop_nat L)).mono_right nhdsWithin_le_nhds)
      (φ := fun n => φ (n + L)) (u := fun n => u n) (fun n => hu n)
      (fun n => ((hL (n + L) le_add_self).2 x y _ _ (hu n)).1)
      (B := B) (fun n => (hL (n + L) le_add_self).1.1 x y _ (hlo _) _ (hu n))
      fun η hη => by
        obtain ⟨r, hr, hsmall⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
          (W := EuclideanSpace ℝ (Fin N)) G hη
        exact ⟨r, hr, Eventually.of_forall fun n z _ => hsmall _
          ((hL (n + L) le_add_self).1.2 x y _ (hlo _) (hμ _) _ (hu n)) z⟩
    exact ⟨fun n => σ n + L, hσ.add_const L, ψ, hψ⟩
  -- finitely many classes have discs of `J₀`
  set S : Set (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :=
    {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧ Low x y φ ∧
      (orbits J₀ x y φ).Nonempty}
  have hS : S.Finite := by
    by_contra hinf
    set f := Set.Infinite.natEmbedding S hinf
    have hpure : Tendsto (fun _ : ℕ => J₀) atTop (𝓝[𝒥] J₀) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hJ₀⟩
    obtain ⟨σ, hσ, ψ, hψ⟩ := hseq _ (fun n => (f n).1) hpure (fun n => (f n).2.1)
      (fun n => (f n).2.2.1) (fun n => (f n).2.2.2)
    obtain ⟨K, hK⟩ := eventually_atTop.1 hψ
    exact (hσ K.lt_succ_self).ne
      (f.injective (Subtype.ext ((hK K le_rfl).trans (hK (K + 1) K.le_succ).symm)))
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hlo hμ hreg hne using hbad
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hi.eventually (hS.eventually_all.2 fun ψ hψ =>
    (eventually_imp_distrib_left.2 (hclass x y ψ hψ.1 hψ.2.1))))
  have hnon : ∀ n, (orbits (i (n + L)) x y (φ (n + L))).Nonempty := fun n => by
    by_contra h0
    by_cases h₀ : φ (n + L) ∈ S
    · exact hne (n + L) (hL (n + L) le_add_self _ h₀ (hreg _)).1
        (hL (n + L) le_add_self _ h₀ (hreg _)).2
    · have he : orbits J₀ x y (φ (n + L)) = ∅ :=
        not_nonempty_iff_eq_empty.1 fun h => h₀ ⟨hμ _, hlo _, h⟩
      exact hne (n + L) (he ▸ finite_empty) (by rw [not_nonempty_iff_eq_empty.1 h0, he])
  have hiL : Tendsto (fun n => i (n + L)) atTop (𝓝[𝒥] J₀) := hi.comp (tendsto_add_atTop_nat L)
  obtain ⟨σ, hσ, ψ, hψ⟩ := hseq _ (fun n => φ (n + L)) hiL (fun n => hμ _) (fun n => hlo _) hnon
  obtain ⟨K, hK⟩ := eventually_atTop.1 hψ
  obtain ⟨n, hn, hnK⟩ := (((hiL.comp hσ.tendsto_atTop).eventually
    (hclass x y ψ (hK K le_rfl ▸ hμ _) (hK K le_rfl ▸ hlo _) (hK K le_rfl ▸ hreg _))).and
      (eventually_ge_atTop K)).exists
  simp only [Function.comp_apply, ← hK n hnK] at hn
  exact hne _ hn.1 hn.2

variable {M : D.Generator → ℤ}
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)

include hM in
omit T in
/-- The classes of index one of discs of paths of the data have bounded multiplicities at the
basepoints. -/
theorem exists_multiplicity_le_of_grading :
    ∃ b : ℕ, ∀ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      A.IsPath K → ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ i n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n → n ≤ b := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨b, hb⟩ := Finite.exists_le fun q : D.Generator × D.Generator =>
    (1 - (M q.1 - M q.2)).toNat
  refine ⟨b, fun K hK x y φ hμ u hu i n hn => ?_⟩
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hpos : ∀ j, 0 ≤ f (D.w j) := fun j => GLUA.isClassMultiplicity_nonneg
    A.toNearlySymmetricData hK hu (D.w_notMem j) ((hf _ (D.w_notMem j) _).2 rfl)
  have h := hM x y φ 1 (fun j => f (D.w j)) hμ fun j => (hf _ (D.w_notMem j) _).2 rfl
  simp only [maslovDifference] at h
  have h' := Finset.single_le_sum (fun j _ => hpos j) (Finset.mem_univ i)
  rw [(hf _ (D.w_notMem i) n).1 hn]
  have hxy : (1 - (M x - M y)).toNat ≤ b := hb (x, y)
  have := hpos i
  omega

include hJ₀ hadm hM T

/-- **The Dirichlet integrals** of the discs of index one of the nearby paths are bounded. -/
theorem exists_eventually_dirichlet_le_of_isPath :
    ∃ B : ℝ, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  obtain ⟨b, hb⟩ := A.exists_multiplicity_le_of_grading hM
  obtain ⟨B, hB⟩ := A.exists_eventually_dirichlet_le_of_multiplicity_le hJ₀ hadm T b
  refine ⟨B, ?_⟩
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, A.IsPath K :=
    eventually_mem_nhdsWithin
  filter_upwards [hB, hmem] with K hBK hK x y φ hμ u hu
  exact hBK x y φ (hb K hK x y φ hμ u hu) u hu

variable (h1 : ∀ (x y : D.Generator)
  (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
  ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1 φ, (∃ z z', v z ≠ v z') →
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)

include h1

/-- **The gradients** of the discs of index one of the nearby paths are bounded. -/
theorem exists_eventually_gradient_le_of_isPath :
    ∃ G : ℝ, ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  have : Finite D.Generator := D.finite_generator
  obtain ⟨B, hB⟩ := A.exists_eventually_dirichlet_le_of_isPath hJ₀ hadm T hM
  set 𝒥 := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
    A.IsPath K}
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[𝒥] J₀, A.IsPath K := eventually_mem_nhdsWithin
  suffices hxy : ∀ q : D.Generator × D.Generator, ∃ G : ℝ,
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in 𝓝[𝒥] J₀,
      ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) q.1.1 q.2.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        q.1.1 q.2.1 φ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G by
    choose G hG using hxy
    obtain ⟨G', hG'⟩ := Finite.exists_le G
    refine ⟨G', ?_⟩
    filter_upwards [eventually_all.2 hG] with K hK x y φ hμ u hu z hz
    exact (hK (x, y) φ hμ u hu z hz).trans (hG' (x, y))
  rintro ⟨x, y⟩
  dsimp only
  by_contra hcon
  push Not at hcon
  -- a sequence of discs with unbounded gradient
  obtain ⟨b, hb⟩ := (𝓝[𝒥] J₀).exists_antitone_basis
  have hev : ∀ n, ∀ᶠ K in 𝓝[𝒥] J₀, K ∈ b n := hb.mem
  choose i hibad hi using fun n : ℕ => (((hcon n).and_eventually
    (hB.and hmem)).and_eventually (hev n)).exists
  have hlim : Tendsto i atTop (𝓝[𝒥] J₀) := hb.tendsto hi
  choose φ hμ u hu P hP hbig using fun n => (hibad n).1
  have hpath : ∀ n, A.IsPath (i n) := fun n => (hibad n).2.2
  -- a subsequence has the same multiplicities throughout
  choose a ha using fun n j => CLS.exists_hasClassMultiplicity
    (fun k => (D.w_notMem_circle j k).1) (fun k => (D.w_notMem_circle j k).2) (φ n)
  have hnn : ∀ n j, 0 ≤ a n j := fun n j => GLUA.isClassMultiplicity_nonneg
    A.toNearlySymmetricData (hpath n) (hu n) (D.w_notMem j) (ha n j)
  have htot : ∀ n, 2 * ∑ j, a n j = 1 - (M x - M y) := fun n => by
    have := hM x y _ 1 (a n) (hμ n) (ha n)
    simp only [maslovDifference] at this
    linarith
  have hfin : (range a).Finite := by
    refine (Set.Finite.pi fun _ : Fin D.k => Set.finite_Icc (0 : ℤ) (1 - (M x - M y))).subset ?_
    rintro _ ⟨n, rfl⟩ j -
    refine ⟨hnn n j, ?_⟩
    have h := Finset.single_le_sum (fun l _ => hnn n l) (Finset.mem_univ j)
    linarith [htot n, hnn n j]
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ n in atTop, a n = m := by
    by_contra! hno
    obtain ⟨n, hn⟩ := ((hfin.eventually_all (l := atTop)).2 fun m _ => hno m).exists
    exact hn (a n) (mem_range_self n) rfl
  obtain ⟨σ, hσ, hσm⟩ := extraction_of_frequently_atTop hm
  obtain ⟨l, q, v, ψ, r, hq0, hq1, hv, -, hsum⟩ := A.exists_bubbled_chain_of_pullbacks
    A.isTrivialisedFamily_refl (empty_subset _) hJ₀ T (τ := fun _ => (0 : ℝ)) tendsto_const_nhds
    (K := fun n => i (σ n)) ((hlim.comp hσ.tendsto_atTop).mono_right nhdsWithin_le_nhds)
    (fun n => A.eq_pullbackPath_refl_of_isPath (hpath (σ n))) (fun n => hu (σ n))
    (fun n => (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A (hpath (σ n))
      (hu (σ n)).2.1 (hu (σ n)).2.2.2).1)
    (m := m) (fun n j => ⟨_, le_rfl, hσm n ▸ ha (σ n) j⟩)
    (fun n => (hibad (σ n)).2.1 x y _ (hμ (σ n)) _ (hu (σ n))) (fun n => hP (σ n))
    ((tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop)
  have := (two_le_index_of_chain hM (hμ (σ 0)) (fun j => hσm 0 ▸ ha (σ 0) j) hq0 hq1
    (fun i i₀ => ((hv i).2.2 i₀).2) (fun i => h1 _ _ _ (v i) (hv i).1 (hv i).2.1) hsum).1
  omega

omit T in
/-- **The counts.**  Eventually, in every class of index one all whose discs at `J₀` are regular,
the nearby paths have as many discs as `J₀`, which has finitely many. -/
theorem eventually_forall_ncard_eq_of_regular_class {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, TR.IsRegularDisc p J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 u) →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard =
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨b, hb⟩ := A.exists_multiplicity_le_of_grading hM
  obtain ⟨G, hG⟩ := A.exists_eventually_gradient_le_of_isPath hJ₀ hadm T hM h1
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{K | A.IsPath K}] J₀, A.IsPath K :=
    eventually_mem_nhdsWithin
  filter_upwards [A.eventually_forall_ncard_eq_of_multiplicity_le hJ₀ hadm T hp hp' b
    (fun x y φ μ _ hμ v hv hne => h1 x y φ v hv hne μ hμ)
    ⟨G, hG.mono fun K hK x y φ _ => hK x y φ⟩, hmem] with K hK hpath x y φ hμ hreg
  -- a class with a disc of one of the two paths has bounded multiplicities
  by_cases hne : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∨
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty
  · refine hK x y φ (fun i n hn => ?_) hμ hreg
    rcases hne with ⟨-, u, hu, -⟩ | ⟨-, u, hu, -⟩
    exacts [hb J₀ hJ₀ x y φ hμ u hu i n hn, hb K hpath x y φ hμ u hu i n hn]
  · push Not at hne
    rw [hne.1, hne.2]
    exact ⟨finite_empty, rfl⟩

end FloerAnalysis.AnalyticData

end
