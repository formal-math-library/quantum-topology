/-
The coefficients of the diagram with a small free pair from the discs of a model.
-/
import Canon.FloerAnalysis.PositivityEnergy.Proofs
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.LINK.FreeModelDiscs
import Canon.Lemmas.FloerAnalysis.LINK.FreePositivity
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreePieceCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepComparison
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LowPersistence
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.OrbitCounts
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# The counts of a small free pair

At a model the discs without multiplicity in the lens between the generators over `θ` correspond
to the old discs, up to translation, and so do those between the others that avoid all basepoints
and keep the Alexander gradings; to the other point lead only the two bigons, and from it the lens
alone.  A generic path nearby has as many discs of the first kind and counts each bigon and the
lens oddly, so the bigons cancel and it has the coefficients of a free stabilisation (Manolescu,
Ozsváth and Sarkar, Proposition 2.3).

## Main results

* `FloerAnalysis.Link.HasPairDiscs.bijOn_orbits`: orbits of the pair and old orbits.
* `FloerAnalysis.Link.FreeSetup.hasPairCounts_of_hasPairDiscs`: the coefficients.
-/

open Set Metric Function HeegaardFloer MvPolynomial
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsGood)

/-- The exponents of an old monomial at the old pairs. -/
theorem mapDomain_castSucc_apply {k : ℕ} (n : Fin k →₀ ℕ) (i : Fin k) :
    n.mapDomain Fin.castSucc i.castSucc = n i :=
  Finsupp.mapDomain_apply (Fin.castSucc_injective k) _ _

/-- An old monomial is free of the new variable. -/
theorem mapDomain_castSucc_last {k : ℕ} (n : Fin k →₀ ℕ) :
    n.mapDomain Fin.castSucc (Fin.last k) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi

variable {k r : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r} {j₀ : Fin k}
  {c : BoundaryCoordinates P.D.Surface 1} {τ l : ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w)}
  {hs : IsFreeScale τ l} [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hτ : 0 < τ)

include hτ in
/-- The class of the lens or of a bigon over an old generator, from its values. -/
theorem exists_piece_class (x : P.D.Generator) {a b : Bool} {v : Fin 3 → ℤ}
    (h1 : v 1 + v 2 = v 0 + a.toNat - b.toNat) (h2 : 2 * v 0 + a.toNat - b.toNat = 1)
    {n : Fin (k + 1) →₀ ℕ} (hn : ∀ i, n (Fin.castSucc i) = 0) (hl : (n (Fin.last k) : ℤ) = v 0) :
    ∃ φ : WhitneyClass (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
        (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
        (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (x, b)).1,
      IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ 1 ∧
      (∀ i, IsClassMultiplicity (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) ((freePointed P j₀ hc hdis hs).w i) φ
          (n i : ℤ)) ∧
      IsDomain (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ (freeDomain c τ l (fun _ => 0) v) := by
  obtain ⟨ι, hι, hι0⟩ : ∃ ι : WhitneyClass (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 x.1,
      IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) ι (fun _ => 0) ∧
        IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) ι 0 := by
    refine ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _),
      fun p hp m => ?_, MaslovSplice.maslovIndex_refl P.D.isCurveFamily_lower
        P.D.isCurveFamily_upper P.D.crosses x.2⟩
    obtain ⟨ha, hb⟩ := notMem_of_mem_offCurves hp
    have h0 := hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff ha x.2
      (φ := (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
      (Equiv.apply_symm_apply _ _)
    exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique ha hb h h0, fun h => h ▸ h0⟩
  have hv : v 1 + v 2 = (fun _ : P.D.Surface => (0 : ℤ)) (c.point 0) + 0 + v 0 + a.toNat -
      b.toNat := by simpa using h1
  obtain ⟨φ, hd⟩ := exists_free_class hc hdis hs hτ hι 0 hv
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
    (freePairData hc hdis hs).addPair.isCurveFamily_lower
    (freePairData hc hdis hs).addPair.isCurveFamily_upper
    (freePairData hc hdis hs).addPair.crosses φ).exists
  obtain rfl : μ = 1 := by
    rw [isMaslovIndex_free hc hdis hs hτ hι hv hd hι0 hμ]
    linarith
  obtain ⟨hout, -, hin⟩ := freeDomain_values hc hdis hs hτ hι 0 v
  refine ⟨φ, hμ, fun i => ?_, by simpa using hd⟩
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨h0, -, -⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
    simp only [freePointed, Fin.snoc_last]
    exact (hd _ (freeRegion_subset_offCurves hc hdis hs hτ 0 h0) _).2 (hl.trans (hin 0 _ h0).symm)
  | cast i =>
    simp only [freePointed, Fin.snoc_castSucc]
    exact (hd _ (mem_offCurves_of_notMem_source hc hdis hs (P.w_mem_offCurves i)
      (w_notMem_source hdis i)) _).2 (by rw [hout _ (w_notMem_source hdis i), hn i]; rfl)

variable {J : P.Path} {B : AnalyticData (freePairData hc hdis hs).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {π : SymmetricProductSpace P.D.Surface (P.D.d + 1) → SymmetricProductSpace P.D.Surface P.D.d}
  (H : HasPairDiscs hc hdis hs J B J' π)

include H hτ

/-- **The values of a disc**: an old class raised by a constant and three values, none negative,
which give its index and its multiplicities at the basepoints. -/
theorem HasPairDiscs.exists_values {x y : P.D.Generator} {a b : Bool}
    {φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, b)).1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, b)).1 φ') {μ' : ℤ}
    (hμ' : IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) φ' μ') :
    ∃ (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
      (g : P.D.Surface → ℤ) (e μ : ℤ) (v : Fin 3 → ℤ),
      IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g ∧
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ ∧
      v 1 + v 2 = g (c.point 0) + e + v 0 + a.toNat - b.toNat ∧
      μ' = μ + 2 * e * k + 2 * v 0 + a.toNat - b.toNat ∧
      IsDomain (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ'
        (freeDomain c τ l (fun p => g p + e) v) ∧
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), 0 ≤ g p + e) ∧ (∀ i, 0 ≤ v i) ∧
      ∀ n : Fin (k + 1) → ℤ, (∀ i, IsClassMultiplicity
          (range ∘ (freePairData hc hdis hs).addPair.lower)
          (range ∘ (freePairData hc hdis hs).addPair.upper)
          ((Fin.snoc P.w (c.point 0) : Fin (k + 1) → P.D.Surface) i) φ' (n i)) →
        (∀ i, g (P.w i) + e = n i.castSucc) ∧ v 0 = n (Fin.last k) := by
  obtain ⟨f, hf⟩ := exists_isDomain φ'
  obtain ⟨φ, g, e, v, hg, -, hv, hd⟩ := exists_class_of_free hc hdis hs hτ hf
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses φ).exists
  have hI := isMaslovIndex_free hc hdis hs hτ hg hv hd hμ hμ'
  rw [P.k_eq] at hI
  obtain ⟨hnn, hv0⟩ := nonneg_of_freeDomain hc hdis hs hτ hg (v := v) fun p hp =>
    GLUA.isClassMultiplicity_nonneg B.toNearlySymmetricData H.isPath hu hp ((hd p hp _).2 rfl)
  refine ⟨φ, g, e, μ, v, hg, hμ, hv, hI, hd, hnn, hv0, fun n hn => ⟨fun i => ?_, ?_⟩⟩
  · have h := hn i.castSucc
    simp only [Fin.snoc_castSucc] at h
    rw [(hd _ (mem_offCurves_of_notMem_source hc hdis hs (P.w_mem_offCurves i)
      (w_notMem_source hdis i)) _).1 h, (freeDomain_values hc hdis hs hτ hg e v).1 _
      (w_notMem_source hdis i)]
  · have h := hn (Fin.last k)
    simp only [Fin.snoc_last] at h
    obtain ⟨h0, -, -⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
    rw [(hd _ (freeRegion_subset_offCurves hc hdis hs hτ 0 h0) _).1 h,
      (freeDomain_values hc hdis hs hτ hg e v).2.2 0 _ h0]

/-- **No non-constant disc of index at most zero.** -/
theorem HasPairDiscs.eq_of_le_zero (x' y' : (freePairData hc hdis hs).addPair.Generator)
    (φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper)) x'.1 y'.1) (μ' : ℤ)
    (hμ' : IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) φ' μ') (hle : μ' ≤ 0)
    (u) (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper)) x'.1 y'.1 φ')
    (z z' : closedBall (0 : ℂ) 1) : u z = u z' := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (freeGenerators hc hdis hs).surjective x'
  obtain ⟨⟨y, b⟩, rfl⟩ := (freeGenerators hc hdis hs).surjective y'
  obtain ⟨φ, g, e, μ, v, hg, hμ, hv, hI, hd, -, hv0, -⟩ := H.exists_values hτ hu hμ'
  by_contra hne
  have h0 := hv0 0
  have h1 := hv0 1
  have h2 := hv0 2
  have hab : (a.toNat : ℤ) ≤ 1 ∧ (b.toNat : ℤ) ≤ 1 := by cases a <;> cases b <;> simp
  rcases H.classify x y a b φ g e μ v hg hμ (by omega) hv (by omega) u ⟨φ', hd, hu⟩
      ⟨z, z', hne⟩ with
    ⟨-, hμ0, hz⟩ | ⟨hμ1, hab', hv00, -⟩
  · have hz' := hz _ (source_subset_offCurves hdis (c.point_mem 0))
    have hvz : v = fun _ => 0 := funext fun i => by fin_cases i <;> dsimp <;> omega
    obtain ⟨G, hG⟩ :=
      exists_metric_forall_domain_nonneg_and_energy_le_proved (freePairData hc hdis hs).addPair
    obtain ⟨f, hf, -, hconst⟩ := (hG B J' H.isPath (freeGenerators hc hdis hs (x, a))
      (freeGenerators hc hdis hs (y, b)) φ').1 u hu
    refine hne ?_
    have hu' := hconst fun p hp => ?_
    · exact (hu' z).trans (hu' z').symm
    · have hp' : p ∈ offCurves (range ∘ (freePairData hc hdis hs).addPair.lower)
          (range ∘ (freePairData hc hdis hs).addPair.upper) := hp
      rw [(hd p hp' _).1 ((hf p hp' _).2 rfl),
        freeDomain_congr hc hdis hs (g' := fun _ => 0) (fun q hq => hz q hq) v hp', hvz]
      simp [freeDomain]
  · subst hab'
    omega

/-- **The discs between generators over one of the two points** without multiplicity in the lens
lie over the old discs with their multiplicities, when those to the other point avoid the centre. -/
theorem HasPairDiscs.bijOn_orbits (x y : P.D.Generator) (a : Bool) (n : Fin k →₀ ℕ)
    (hn : ∀ g w, IsOldDisc J x y g w → (∀ i, g (P.w i) = n i) → a = true ∨ g (c.point 0) = 0) :
    BijOn (fun O => {w | ∃ u ∈ O, IsOver π u w})
      ((freePointed P j₀ hc hdis hs).indexOneOrbits J' (freeGenerators hc hdis hs (x, a))
        (freeGenerators hc hdis hs (y, a)) (n.mapDomain Fin.castSucc))
      (P.indexOneOrbits J x y n) ∧
    ∀ φ', IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ' 1 →
      (∀ i, IsClassMultiplicity (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) ((freePointed P j₀ hc hdis hs).w i) φ'
          (((n.mapDomain Fin.castSucc : Fin (k + 1) →₀ ℕ) i : ℕ) : ℤ)) →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
          (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
          (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
          (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, a)).1 φ',
        TR.IsRegularDisc 3 J' (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
          (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
          (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, a)).1 u := by
  set M := {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1)) | ∃ φ',
    IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) φ' 1 ∧
    (∀ i, IsClassMultiplicity (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) ((freePointed P j₀ hc hdis hs).w i) φ'
        (((n.mapDomain Fin.castSucc : Fin (k + 1) →₀ ℕ) i : ℕ) : ℤ)) ∧
    u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, a)).1 φ'} with hM
  set N := {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d) |
    ∃ g, IsOldDisc J x y g w ∧ ∀ i, g (P.w i) = n i} with hN
  have hdata : ∀ u ∈ M, ∃ g w v, IsOldDisc J x y g w ∧ (∀ i, g (P.w i) = n i) ∧ v 0 = 0 ∧
      IsPairDisc hc hdis hs J' x y a a g v u ∧ IsOver π u w := by
    rintro u ⟨φ', hμ', hmult, hu⟩
    obtain ⟨φ, g, e, μ, v, hg, hμ, hv, hI, hd, -, -, hval⟩ := H.exists_values hτ hu hμ'
    obtain ⟨hw, hl⟩ := hval _ hmult
    simp only [mapDomain_castSucc_apply, mapDomain_castSucc_last, Nat.cast_zero] at hw hl
    have hne := CPT.not_forall_eq_of_isMaslovIndex_one
      (x := freeGenerators hc hdis hs (x, a)) (y := freeGenerators hc hdis hs (y, a))
      (fun ν hν => (DiagramClasses.existsUnique_hasClassMaslovIndex
        (freePairData hc hdis hs).addPair.isCurveFamily_lower
        (freePairData hc hdis hs).addPair.isCurveFamily_upper
        (freePairData hc hdis hs).addPair.crosses φ').unique hν hμ')
      hu.2.choose hu.2.choose_spec.1
    rcases H.classify x y a a φ g e μ v hg hμ (by omega) hv (by omega) u ⟨φ', hd, hu⟩ hne with
      ⟨-, hμ0, -⟩ | ⟨-, -, -, w, hold, hover⟩
    · omega
    · exact ⟨_, w, v, hold, hw, hl, ⟨φ', hd, hu⟩, hover⟩
  have hsame : ∀ {g g' w}, IsOldDisc J x y g w → IsOldDisc J x y g' w →
      EqOn g g' (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) := by
    rintro g g' w ⟨ψ, -, hg, hw⟩ ⟨ψ', -, hg', hw'⟩ p hp
    obtain rfl : ψ = ψ' := hw.2.choose_spec.1.symm.trans hw'.2.choose_spec.1
    exact (hg' p hp _).1 ((hg p hp _).2 rfl)
  have hover : ∀ u ∈ M, ∃ w ∈ N, IsOver π u w := fun u hu => by
    obtain ⟨g, w, v, hold, hw, -, -, h⟩ := hdata u hu
    exact ⟨w, ⟨g, hold, hw⟩, h⟩
  have hlift : ∀ w ∈ N, ∃ u ∈ M, IsOver π u w := by
    rintro w ⟨g, hold, hw⟩
    obtain ⟨v, u, hv0, hv, ⟨φ', hd, hu⟩, h⟩ := H.exists_lift x y a g w hold (hn g w hold hw)
    obtain ⟨ψ, hψ, hg, -⟩ := hold
    have hd0 : IsDomain (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ'
        (freeDomain c τ l (fun p => g p + 0) v) := by simpa using hd
    obtain ⟨μ', hμ'⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
      (freePairData hc hdis hs).addPair.isCurveFamily_lower
      (freePairData hc hdis hs).addPair.isCurveFamily_upper
      (freePairData hc hdis hs).addPair.crosses φ').exists
    obtain rfl : μ' = 1 := by
      rw [isMaslovIndex_free hc hdis hs hτ hg (by rw [hv, hv0]; ring) hd0 hψ hμ', hv0]
      ring
    refine ⟨u, ⟨φ', hμ', fun i => ?_, hu⟩, h⟩
    obtain ⟨hout, -, hin⟩ := freeDomain_values hc hdis hs hτ hg 0 v
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨h0, -, -⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
      simp only [freePointed, Fin.snoc_last, mapDomain_castSucc_last, Nat.cast_zero]
      exact (hd0 _ (freeRegion_subset_offCurves hc hdis hs hτ 0 h0) _).2
        ((hin 0 _ h0).trans hv0).symm
    | cast i =>
      simp only [freePointed, Fin.snoc_castSucc, mapDomain_castSucc_apply]
      exact (hd0 _ (mem_offCurves_of_notMem_source hc hdis hs (P.w_mem_offCurves i)
        (w_notMem_source hdis i)) _).2 (by rw [hout _ (w_notMem_source hdis i), add_zero, hw i])
  have huniq : ∀ u ∈ M, ∀ u' ∈ M, ∀ w ∈ N, IsOver π u w → IsOver π u' w → u = u' := by
    rintro u hu u' hu' w ⟨g, hold, hw⟩ h h'
    obtain ⟨g₁, w₁, v₁, hold₁, -, hv₁, ⟨φ₁, hd₁, hu₁⟩, h₁⟩ := hdata u hu
    obtain ⟨g₂, w₂, v₂, hold₂, -, hv₂, ⟨φ₂, hd₂, hu₂⟩, h₂⟩ := hdata u' hu'
    obtain rfl := h.unique h₁
    obtain rfl := h'.unique h₂
    exact H.eq_of_over x y a g w hold (hn g w hold hw) v₁ v₂ u u' hv₁ hv₂
      ⟨φ₁, hd₁.congr (freeDomain_congr hc hdis hs (hsame hold₁ hold) v₁), hu₁⟩
      ⟨φ₂, hd₂.congr (freeDomain_congr hc hdis hs (hsame hold₂ hold) v₂), hu₂⟩ h h'
  refine ⟨?_, fun φ' hμ' hmult u hu => ?_⟩
  · have := IsOver.bijOn_orbits (π := π) (M := M) (N := N) (fun u hu τ' => ?_) hover hlift huniq
    · have e₁ : (freePointed P j₀ hc hdis hs).indexOneOrbits J' (freeGenerators hc hdis hs (x, a))
          (freeGenerators hc hdis hs (y, a)) (n.mapDomain Fin.castSucc) =
            {O | ∃ u ∈ M, O = {v | IsTranslate u v}} := by
        ext O
        exact ⟨fun ⟨φ', h1, h2, u, hu, hO⟩ => ⟨u, ⟨φ', h1, h2, hu⟩, hO⟩,
          fun ⟨u, ⟨φ', h1, h2, hu⟩, hO⟩ => ⟨φ', h1, h2, u, hu, hO⟩⟩
      have e₂ : P.indexOneOrbits J x y n = {O | ∃ w ∈ N, O = {v | IsTranslate w v}} := by
        ext O
        refine ⟨fun ⟨ψ, h1, h2, w, hw, hO⟩ => ?_, ?_⟩
        · obtain ⟨g, hg⟩ := exists_isDomain ψ
          exact ⟨w, ⟨g, ⟨ψ, h1, hg, hw⟩, fun i => ((hg _ (P.w_mem_offCurves i) _).1 (h2 i)).symm⟩,
            hO⟩
        · rintro ⟨w, ⟨g, ⟨ψ, h1, hg, hw⟩, hn'⟩, hO⟩
          exact ⟨ψ, h1, fun i => (hg _ (P.w_mem_offCurves i) _).2 (hn' i).symm, w, hw, hO⟩
      rw [e₁, e₂]
      exact this
    · obtain ⟨φ', h1, h2, hu⟩ := hu
      exact ⟨φ', h1, h2, translate_mem_moduliSpace hu τ'⟩
  · obtain ⟨g, w, v, hold, hw, hv0, hpd, h⟩ := hdata u ⟨φ', hμ', hmult, hu⟩
    exact H.regular_of_over x y a g w hold (hn g w hold hw) v u hv0 hpd h

/-- **The discs between generators over different points** have no old part, when there is one
in the lens or the first point is `θ`: they lie in the classes of the lens and the two bigons. -/
theorem HasPairDiscs.exists_constant_class (x y : P.D.Generator) {a b : Bool} (hab : a ≠ b)
    {n : Fin (k + 1) →₀ ℕ} (hn : a = true ∨ 1 ≤ n (Fin.last k))
    {φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, b)).1}
    (hμ' : IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) φ' 1)
    (hmult : ∀ i, IsClassMultiplicity (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) ((freePointed P j₀ hc hdis hs).w i) φ' (n i
          : ℤ))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, b)).1 φ') :
    x = y ∧ ∃ v : Fin 3 → ℤ, (∀ i, 0 ≤ v i) ∧ v 1 + v 2 = v 0 + a.toNat - b.toNat ∧
      2 * v 0 + a.toNat - b.toNat = 1 ∧ (∀ i, n (Fin.castSucc i) = 0) ∧ (n (Fin.last k) : ℤ) = v 0 ∧
      IsDomain (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper) φ'
        (freeDomain c τ l (fun _ => 0) v) := by
  obtain ⟨φ, g, e, μ, v, hg, hμ, hv, hI, hd, -, hv0, hval⟩ := H.exists_values hτ hu hμ'
  obtain ⟨hw, hl⟩ := hval (fun i => (n i : ℤ)) hmult
  have hne := CPT.not_forall_eq_of_isMaslovIndex_one
    (x := freeGenerators hc hdis hs (x, a)) (y := freeGenerators hc hdis hs (y, b))
    (fun ν hν => (DiagramClasses.existsUnique_hasClassMaslovIndex
      (freePairData hc hdis hs).addPair.isCurveFamily_lower
      (freePairData hc hdis hs).addPair.isCurveFamily_upper
      (freePairData hc hdis hs).addPair.crosses φ').unique hν hμ')
    hu.2.choose hu.2.choose_spec.1
  have h0 := hv0 0
  have hle : μ + 2 * e * k ≤ 1 := by
    rcases hn with rfl | hn
    · cases b
      · simp only [Bool.toNat_true, Bool.toNat_false] at hI
        push_cast at hI
        omega
      · exact absurd rfl hab
    · have := a.toNat_le
      have := b.toNat_le
      omega
  rcases H.classify x y a b φ g e μ v hg hμ hle hv (by omega) u ⟨φ', hd, hu⟩ hne with
    ⟨hxy, hμ0, hz⟩ | ⟨-, hab', -⟩
  · refine ⟨hxy, v, hv0, ?_, by omega, fun i => ?_, hl.symm,
      hd.congr (freeDomain_congr hc hdis hs (g' := fun _ => 0) (fun p hp => hz p hp) v)⟩
    · rw [hv, hz _ (source_subset_offCurves hdis (c.point_mem 0))]
      ring
    · have := hw i
      rw [hz _ (P.w_mem_offCurves i)] at this
      exact_mod_cast this.symm
  · exact absurd hab' hab

/-- Between generators over one of the points no disc of index one has something in the lens. -/
theorem HasPairDiscs.last_eq_zero (x y : P.D.Generator) (a : Bool) {n : Fin (k + 1) →₀ ℕ}
    {φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, a)).1}
    (hμ' : IsMaslovIndex (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) φ' 1)
    (hmult : ∀ i, IsClassMultiplicity (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper) ((freePointed P j₀ hc hdis hs).w i) φ' (n i
          : ℤ))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData hc hdis hs).addPair.lower))
      (torus (range ∘ (freePairData hc hdis hs).addPair.upper))
      (freeGenerators hc hdis hs (x, a)).1 (freeGenerators hc hdis hs (y, a)).1 φ') :
    n (Fin.last k) = 0 := by
  obtain ⟨φ, g, e, μ, v, hg, hμ, hv, hI, hd, -, hv0, hval⟩ := H.exists_values hτ hu hμ'
  obtain ⟨-, hl⟩ := hval (fun i => (n i : ℤ)) hmult
  have hne := CPT.not_forall_eq_of_isMaslovIndex_one
    (x := freeGenerators hc hdis hs (x, a)) (y := freeGenerators hc hdis hs (y, a))
    (fun ν hν => (DiagramClasses.existsUnique_hasClassMaslovIndex
      (freePairData hc hdis hs).addPair.isCurveFamily_lower
      (freePairData hc hdis hs).addPair.isCurveFamily_upper
      (freePairData hc hdis hs).addPair.crosses φ').unique hν hμ')
    hu.2.choose hu.2.choose_spec.1
  have := hv0 0
  rcases H.classify x y a a φ g e μ v hg hμ (by omega) hv (by omega) u ⟨φ', hd, hu⟩ hne with
    ⟨-, hμ0, -⟩ | ⟨-, -, h0, -⟩ <;> omega

end FloerAnalysis.Link

namespace FloerAnalysis.Link

variable {k r : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r} {A : AnalyticData P.D} {J : P.Path}
  {j₀ : Fin k} [Fact (1 ≤ (3 : ℝ≥0∞))]

variable (S : FreeSetup P A J j₀) {τ l : ℝ} {hs : IsFreeScale τ l}

/-- **The coefficients of a small pair from its model.**  A generic path nearby has the discs of
the model and counts the lens and each bigon oddly, so it has the coefficients of a free
stabilisation. -/
theorem FreeSetup.hasPairCounts_of_hasPairDiscs (hP : P.IsValid comp) (hτ : 0 < τ)
    {B : AnalyticData (freePairData S.target S.disjoint hs).addPair}
    {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
      (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
    {π : SymmetricProductSpace P.D.Surface (P.D.d + 1) → SymmetricProductSpace P.D.Surface P.D.d}
    (H : HasPairDiscs S.target S.disjoint hs J B J' π) :
    S.HasPairCounts comp := by
  have hFv := isValid_freePointed S.target S.disjoint hs hτ S.source_subset S.notMem hP
  obtain ⟨K, -, hK, hodd, hcount⟩ := LinkPointed.exists_isGood_mem_nhds_generic hFv B
    (holdsForGenericPath_odd_freeRegion S.target S.disjoint hs hτ hP.isAdmissible B) (J₀ := J')
    H.isPath (fun x y φ μ hμ hle u hu => H.eq_of_le_zero hτ x y φ μ hμ hle u hu)
    (O := univ) Filter.univ_mem
  let K' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1)) := K
  have hpiece : ∀ (x : P.D.Generator) (a b : Bool) (i : Fin 3)
      (φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
          ((freeGenerators S.target S.disjoint hs) (x, a)).1
          ((freeGenerators S.target S.disjoint hs) (x, b)).1),
      IsDomain (range ∘ (freePairData S.target S.disjoint hs).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint hs).addPair.upper) φ
          (freeDomain S.coord τ l (fun _ => 0) (Pi.single i 1)) →
      Odd (unparametrizedModuli 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) K'
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
          ((freeGenerators S.target S.disjoint hs) (x, a)).1
          ((freeGenerators S.target S.disjoint hs) (x, b)).1 φ).ncard :=
    fun x a b i φ hφ => hodd i _ _ φ (indicator_freeRegion_eq (c := S.coord) i ▸ hφ)
  -- a class with discs at the good path has discs at the model
  have hback : ∀ {p q : (freePairData S.target S.disjoint hs).addPair.Generator}
      {φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper)) p.1 q.1},
      IsMaslovIndex (range ∘ (freePairData S.target S.disjoint hs).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint hs).addPair.upper) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) K'
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper)) p.1 q.1
        φ).Nonempty →
      ∃ u, u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
          (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper)) p.1 q.1 φ := by
    intro p q φ hμ hne
    by_contra hno
    obtain ⟨-, hfin, hcard⟩ := hcount p q φ hμ fun u hu => absurd ⟨u, hu⟩ hno
    refine ((ncard_pos hfin).2 hne).ne' (hcard.trans ?_)
    refine (congrArg ncard (eq_empty_of_forall_notMem fun O hO => ?_)).trans (ncard_empty _)
    obtain ⟨u, hu, -⟩ := hO
    exact hno ⟨u, hu⟩
  -- the orbits over one point are those of the model, and so the old ones
  have hold : ∀ (x y : P.D.Generator) (a : Bool) (n : Fin k →₀ ℕ),
      (∀ g w, IsOldDisc J x y g w → (∀ i, g (P.w i) = n i) → a = true ∨ g (S.coord.point 0) = 0) →
      coeff (n.mapDomain Fin.castSucc) ((freePointed P j₀ S.target S.disjoint hs).differential K
          (Finsupp.single ((freeGenerators S.target S.disjoint hs) (x, a)) 1)
              ((freeGenerators S.target S.disjoint hs) (y, a))) =
        coeff n (P.differential J (Finsupp.single x 1) y) := by
    intro x y a n hn
    obtain ⟨hb, hreg⟩ := H.bijOn_orbits hτ (j₀ := j₀) x y a n hn
    refine (LinkPointed.coeff_differential_eq_natCard hK hFv _ _ _).trans ?_
    rw [LinkPointed.natCard_indexOneOrbits_congr fun φ hμ hm => hcount _ _ φ hμ (hreg φ hμ hm),
      LinkPointed.coeff_differential_eq_natCard S.good hP, Nat.card_congr hb.equiv]
  refine ⟨τ, l, hs, B, K, hτ, hK, fun x => ?_, fun M L hML x y hL => ⟨?_, ?_⟩⟩
  · refine Finsupp.ext fun q => MvPolynomial.ext _ _ fun m => ?_
    obtain ⟨⟨y, b⟩, rfl⟩ := (freeGenerators S.target S.disjoint hs).surjective q
    cases b
    · -- to the other point lead only the two bigons
      refine Eq.trans ?_ (congrArg (coeff m) (freeInclusion_apply_false _ _ y)).symm
      rw [coeff_zero]
      refine (LinkPointed.coeff_differential_eq_natCard hK hFv _ _ _).trans ?_
      rw [Nat.card_coe_set_eq, ZMod.natCast_eq_zero_iff_even]
      rcases ((freePointed P j₀ S.target S.disjoint hs).indexOneOrbits K
          ((freeGenerators S.target S.disjoint hs) (x, true))
          ((freeGenerators S.target S.disjoint hs) (y, false)) m).eq_empty_or_nonempty with h |
            ⟨O, φ, hμ, hn, hO⟩
      · exact ⟨0, (congrArg ncard h).trans (ncard_empty _)⟩
      obtain ⟨u, hu⟩ := hback hμ ⟨O, hO⟩
      obtain ⟨rfl, v, h0, h1, h2, hm0, hml, -⟩ :=
        H.exists_constant_class hτ x y (by decide) (Or.inl rfl) hμ hn hu
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, sub_zero] at h1 h2
      have hv0 : v 0 = 0 := by omega
      obtain ⟨φ₁, hμ₁, hn₁, hd₁⟩ := exists_piece_class (hc := S.target) (hdis := S.disjoint)
        (hs := hs) (j₀ := j₀) hτ x (a := true) (b := false) (v := Pi.single 1 1) (by simp) (by simp)
        hm0 (by simpa [hv0] using hml)
      obtain ⟨φ₂, hμ₂, hn₂, hd₂⟩ := exists_piece_class (hc := S.target) (hdis := S.disjoint)
        (hs := hs) (j₀ := j₀) hτ x (a := true) (b := false) (v := Pi.single 2 1) (by simp) (by simp)
        hm0 (by simpa [hv0] using hml)
      have hne : φ₁ ≠ φ₂ := fun h => by
        subst h
        obtain ⟨-, h1', -⟩ := centres_mem_freeRegion hτ (c := S.coord) (l := l)
        have hg : ∀ p ∉ BP.PairData.old (D := P.D),
            ∀ᶠ q in nhds p, (fun _ : P.D.Surface => (0 : ℤ)) q = 0 := fun _ _ =>
          Filter.Eventually.of_forall fun _ => rfl
        have hoff := freeRegion_subset_offCurves S.target S.disjoint hs hτ 1 h1'
        have e := (hd₂ _ hoff _).1 ((hd₁ _ hoff _).2 rfl)
        rw [freeDomain_of_mem S.target S.disjoint hs hτ hg h1',
          freeDomain_of_mem S.target S.disjoint hs hτ hg h1'] at e
        simp at e
      have o₁ := hpiece x true false 1 φ₁ hd₁
      have o₂ := hpiece x true false 2 φ₂ hd₂
      have hset : (freePointed P j₀ S.target S.disjoint hs).indexOneOrbits K
          ((freeGenerators S.target S.disjoint hs) (x, true))
          ((freeGenerators S.target S.disjoint hs) (x, false)) m =
          unparametrizedModuli 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) K'
              (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
              (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
              ((freeGenerators S.target S.disjoint hs) (x, true)).1
              ((freeGenerators S.target S.disjoint hs) (x, false)).1 φ₁ ∪
            unparametrizedModuli 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) K'
                (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
                (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
              ((freeGenerators S.target S.disjoint hs) (x, true)).1
              ((freeGenerators S.target S.disjoint hs) (x, false)).1 φ₂ := by
        ext O'
        constructor
        · rintro ⟨ψ, hψ, hψn, hO'⟩
          obtain ⟨u', hu'⟩ := hback hψ ⟨O', hO'⟩
          obtain ⟨-, w, w0, w1, w2, -, -, hwd⟩ :=
            H.exists_constant_class hτ x x (by decide) (Or.inl rfl) hψ hψn hu'
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
            sub_zero] at w1 w2
          have := w0 1
          have := w0 2
          rcases (show w 1 = 1 ∨ w 1 = 0 by omega) with hw | hw
          · obtain rfl : w = Pi.single 1 1 := funext fun i => by fin_cases i <;> simp <;> omega
            obtain rfl := eq_of_isDomain_free S.target S.disjoint hs hwd hd₁ fun _ _ => rfl
            exact Or.inl hO'
          · obtain rfl : w = Pi.single 2 1 := funext fun i => by fin_cases i <;> simp <;> omega
            obtain rfl := eq_of_isDomain_free S.target S.disjoint hs hwd hd₂ fun _ _ => rfl
            exact Or.inr hO'
        · rintro (hO' | hO')
          exacts [⟨φ₁, hμ₁, hn₁, hO'⟩, ⟨φ₂, hμ₂, hn₂, hO'⟩]
      refine (congrArg ncard hset).symm ▸ ?_
      refine (ncard_union_eq (disjoint_left.2 fun O' h h' =>
        hne (Stab.eq_of_mem_unparametrizedModuli h h')) (finite_of_ncard_pos o₁.pos)
        (finite_of_ncard_pos o₂.pos)).symm ▸ ?_
      exact o₁.add_odd o₂
    · refine Eq.trans ?_ (congrArg (coeff m) (freeInclusion_apply_true _ _ y)).symm
      by_cases hm : m (Fin.last k) = 0
      · obtain ⟨n, rfl⟩ : ∃ n : Fin k →₀ ℕ, n.mapDomain Fin.castSucc = m :=
          ⟨_, Finsupp.mapDomain_comapDomain _ (Fin.castSucc_injective k) m fun i hi => by
            induction i using Fin.lastCases with
            | last => simp [hm] at hi
            | cast i => exact mem_range_self i⟩
        rw [coeff_rename_mapDomain _ (Fin.castSucc_injective k)]
        exact hold x y true _ fun _ _ _ _ => Or.inl rfl
      · rw [coeff_rename_eq_zero]
        swap
        · intro u hu
          exact absurd (hu ▸ mapDomain_castSucc_last u) hm
        refine (LinkPointed.coeff_differential_eq_natCard hK hFv _ _ _).trans ?_
        rw [Nat.card_coe_set_eq]
        refine (congrArg Nat.cast ((congrArg ncard (eq_empty_of_forall_notMem fun O hO => ?_)).trans
          (ncard_empty _))).trans Nat.cast_zero
        obtain ⟨φ, hμ, hn, hO⟩ := hO
        obtain ⟨u, hu⟩ := hback hμ ⟨O, hO⟩
        exact hm (H.last_eq_zero hτ x y true hμ hn hu)
  · have h := hold x y false 0 fun g w hgw hw => Or.inr ?_
    · simpa using h
    obtain ⟨ψ, hψ, hg, hwm⟩ := hgw
    have hnn : ∀ i, 0 ≤ g (P.z i) := fun i =>
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData S.good.1 hwm (hP.z_mem_offCurves i)
        ((hg _ (hP.z_mem_offCurves i) _).2 rfl)
    have hA := hML.2 x y ψ (comp j₀) (fun i => g (P.w i)) (fun i => g (P.z i))
      (fun i _ => (hg _ (P.w_mem_offCurves i) _).2 rfl)
      fun i _ => (hg _ (hP.z_mem_offCurves i) _).2 rfl
    rw [hL, sub_self, alexanderDifference] at hA
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
      simpa [hw i] using hnn i).1 hA.symm j₀ (by simp)
    have hc0 : g (P.z j₀) = g (S.coord.point 0) := (BP.eq_on_regions
      (eventually_and_hasCorners_of_isDomain hg).1 _ (hP.z_mem_offCurves j₀) _
      (S.source_subset (S.coord.point_mem 0))).symm
    simp only [hw j₀, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, Int.cast_zero, sub_zero,
      Int.cast_eq_zero] at h0
    exact hc0.symm.trans h0
  · -- from the other point with one in the lens leads the lens alone
    refine (LinkPointed.coeff_differential_eq_natCard hK hFv _ _ _).trans ?_
    rw [Nat.card_coe_set_eq]
    have hl : ((Finsupp.single (Fin.last k) 1 : Fin (k + 1) →₀ ℕ) (Fin.last k) : ℤ) =
        (Pi.single 0 1 : Fin 3 → ℤ) 0 := by simp
    have h0' : ∀ i, (Finsupp.single (Fin.last k) 1 : Fin (k + 1) →₀ ℕ) (Fin.castSucc i) = 0 :=
      fun i => by simp [Fin.castSucc_ne_last]
    have hcases : ∀ {O}, O ∈ (freePointed P j₀ S.target S.disjoint hs).indexOneOrbits K
        ((freeGenerators S.target S.disjoint hs) (x, false))
        ((freeGenerators S.target S.disjoint hs) (y, true)) (Finsupp.single (Fin.last k) 1) →
        x = y ∧ ∃ φ : WhitneyClass
            (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
            (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
            ((freeGenerators S.target S.disjoint hs) (x, false)).1
            ((freeGenerators S.target S.disjoint hs) (y, true)).1,
          IsDomain (range ∘ (freePairData S.target S.disjoint hs).addPair.lower)
              (range ∘ (freePairData S.target S.disjoint hs).addPair.upper) φ
              (freeDomain S.coord τ l (fun _ => 0) (Pi.single 0 1)) ∧
          O ∈ unparametrizedModuli 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) K'
              (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
              (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
            ((freeGenerators S.target S.disjoint hs) (x, false)).1
            ((freeGenerators S.target S.disjoint hs) (y, true)).1 φ := by
      rintro O ⟨φ, hμ, hn, hO⟩
      obtain ⟨u, hu⟩ := hback hμ ⟨O, hO⟩
      obtain ⟨hxy, w, w0, w1, w2, -, -, hwd⟩ :=
        H.exists_constant_class hτ x y (by decide) (Or.inr (by simp)) hμ hn hu
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
        add_zero] at w1 w2
      obtain rfl : w = Pi.single 0 1 := funext fun i => by
        have := w0 1
        have := w0 2
        fin_cases i <;> simp <;> omega
      exact ⟨hxy, φ, hwd, hO⟩
    rcases eq_or_ne x y with rfl | hxy
    · obtain ⟨φ, hμ, hn, hd⟩ := exists_piece_class (hc := S.target) (hdis := S.disjoint)
        (hs := hs) (j₀ := j₀) hτ x (a := false) (b := true) (v := Pi.single 0 1) (by simp) (by simp)
        h0' hl
      have o := hpiece x false true 0 φ hd
      rw [Finsupp.single_eq_same, ZMod.natCast_eq_one_iff_odd]
      suffices hset : (freePointed P j₀ S.target S.disjoint hs).indexOneOrbits K
          ((freeGenerators S.target S.disjoint hs) (x, false))
          ((freeGenerators S.target S.disjoint hs) (x, true))
          (Finsupp.single (Fin.last k) 1) =
            unparametrizedModuli 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) K'
                (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.lower))
                (torus (range ∘ (freePairData S.target S.disjoint hs).addPair.upper))
              ((freeGenerators S.target S.disjoint hs) (x, false)).1
              ((freeGenerators S.target S.disjoint hs) (x, true)).1 φ from
        (congrArg ncard hset).symm ▸ o
      refine Set.ext fun O => ⟨fun hO => ?_, fun hO => ⟨φ, hμ, hn, hO⟩⟩
      obtain ⟨-, ψ, hψ, hO'⟩ := hcases hO
      obtain rfl := eq_of_isDomain_free S.target S.disjoint hs hψ hd fun _ _ => rfl
      exact hO'
    · rw [Finsupp.single_eq_of_ne' hxy]
      refine (congrArg Nat.cast ((congrArg ncard (eq_empty_of_forall_notMem fun O hO => ?_)).trans
        (ncard_empty _))).trans Nat.cast_zero
      exact hxy (hcases hO).1

end FloerAnalysis.Link

end
