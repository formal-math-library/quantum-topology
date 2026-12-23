/-
Discs of old index one near pairs lie over discs of the diagram.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeCrossingTimes
import Canon.Lemmas.FloerAnalysis.LINK.FreeModelDiscs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeDiscData
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeExactness
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeProjectionDisc

/-!
# The old disc of a disc near pairs

A disc of a model of a small free pair over the domain `f` of an old class of index one, without
multiplicity in the lens and with no more than `c` in the two bigons, that is up to translation
near pairs at `c` crossings, starts at the point at which it ends and lies over a disc of the
diagram of index one with domain `f`: exactness gives the hypotheses under which it projects,
the multiplicities of the projection give the domain and the gradings of a valid diagram the
index.  The translates have the shape, with the poles at the crossings of the translated old
disc, which are as many.

## Main results

* `FloerAnalysis.Link.FreeSetup.exists_free_exact_disc`: the old disc and the shape.
-/

open Set Filter Metric Topology Complex SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k r₀ : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r₀} {A : AnalyticData P.D} {J : P.Path}
  {j₀ : Fin k} {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}

open Classical in
/-- **The old disc.**  Near pairs a disc of old index one ends at the point at which it starts,
lies over an old disc and has the shape over it. -/
theorem FreeSetup.exists_free_exact_disc (S : FreeSetup P A J j₀) (hP : P.IsValid comp)
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    (hOO' : O ⊆ O') {c : ℕ} {p : Fin c → ℂ} (hp : Function.Injective p)
    (hq : ∀ i, p i ∈ quadrant) {g' : Fin c → ℂ → ℂ} (hg' : ∀ i, AnalyticAt ℂ (g' i) (p i))
    (hg0 : ∀ i, g' i (p i) = 0) (hg1 : ∀ i, deriv (g' i) (p i) ≠ 0) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀,
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (x y : P.D.Generator) (a b : Bool) (f : P.D.Surface → ℤ) (v : Fin 3 → ℤ) (N : ℕ)
        (D : FreeNeckDisc S τ η O O' x y a b f v N t)
        (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1),
        IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f →
        IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 →
        (c : ℤ) = f (S.coord.point 0) → v 0 = 0 → v 1 + v 2 ≤ (c : ℤ) →
        ∀ σ : ℝ, IsNearPairs S O t
          (fun z => diskExtension (translate σ D.disc) (quadrantDisc z)) p g' ρ r ε →
        a = b ∧ ∃ (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d))
          (X : Fin (2 * c) → ℝ), IsOldDisc J x y f w ∧
          IsOver (freeProjection S.coord D.bump (t ^ 10)) D.disc w ∧
          IsFreeShape S.coord D.bump (t ^ 10) (t ^ 40) b τ X (translate σ w)
            (translate σ D.disc) ∧
          ∀ z ∈ closedQuadrant,
            S.coord.point 0 ∈ points (diskExtension (translate σ w) (quadrantDisc z)) ↔
              freePoly (innerWeight b τ) X z = 0 := by
  have hOnd : ∀ x ∈ O, (points x).Nodup := fun x hx => (hO' x (hOO' hx)).1
  filter_upwards [S.exists_free_exactness (O := O) (O' := O') hO' hOO' hp hq hg' hg0 hg1,
    self_mem_nhdsWithin] with τ ⟨η₀, hη₀, hexact⟩ (hτ : 0 < τ)
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  filter_upwards [hexact η hη] with ρ hρ
  filter_upwards [hρ, eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds
    (eventually_closedBall_subset (isOpen_quadrant.mem_nhds (hq i)))] with r ⟨ε, hε, hev⟩ hrq
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev] with t hevt
  intro x y a b f v N D
  obtain ⟨h, χ, β, A', J', hM, φ', hd, -, u, hu⟩ := D
  intro φ hf hμ hcf hv0 hvc σ hnear
  obtain ⟨-, -, hin⟩ := freeDomain_values S.target S.disjoint h hτ hf 0 v
  simp only [add_zero] at hin
  obtain ⟨h0, h1, h2⟩ := centres_mem_freeRegion hτ (c := S.coord) (l := t ^ 40)
  have hmult : ∀ (i : Fin 3) (q : P.D.Surface), q ∈ freeRegion S.coord τ (t ^ 40) i →
      IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
          (range ∘ (freePairData S.target S.disjoint h).addPair.upper) q φ' (v i) ∧ 0 ≤ v i :=
    fun i q hq => by
    have hoff := freeRegion_subset_offCurves S.target S.disjoint h hτ i hq
    have hm := (hd q hoff _).2 (hin i q hq).symm
    exact ⟨hm, GLUA.isClassMultiplicity_nonneg A'.toNearlySymmetricData hM.isPath hu hoff hm⟩
  obtain ⟨nA, hA⟩ := Int.eq_ofNat_of_zero_le (hmult 1 _ h1).2
  obtain ⟨nB, hB⟩ := Int.eq_ofNat_of_zero_le (hmult 2 _ h2).2
  obtain ⟨hab, C₁, C₂, hC₁, hC₂, hmem, hzone, hcut, qs, X, hqr, hinj, hcross, hX, hshape⟩ :=
    hevt h χ β A' J' hM x y a b φ' u hu nA nB (by omega) (hv0 ▸ (hmult 0 _ h0).1)
      (hA ▸ (hmult 1 _ h1).1) (hB ▸ (hmult 2 _ h2).1) σ hnear
  obtain ⟨w, ψ, hw, hproj, hiff⟩ := hM.exists_projection hOnd hu hC₁ hC₂ hmem
    (fun q hq hp' hni => hzone q hq hp' hni) hcut
  -- the old part and the index
  obtain ⟨f', hf'⟩ := exists_isDomain ψ
  have hold : EqOn f f' (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) := fun q hq => by
    simpa using eqOn_of_multiplicity_iff S.target S.disjoint h hτ hf (e := 0)
      (by simpa using hd) hf' hiff hq
  obtain ⟨ν, hν⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses ψ).exists
  have hidx := hP.shifted_index_congr hf hf' hμ hν (e := 0) (e' := 0) fun i => by
    simp [hold (P.w_mem_offCurves i)]
  obtain rfl : ν = 1 := by linarith
  have hψf := hf'.congr fun q hq => (hold hq).symm
  -- all crossings of the translate are poles
  have hw' := translate_mem_moduliSpace hw σ
  obtain ⟨m, pc, -, hm, -, -, hpc, -⟩ := S.exists_crossing_times hν le_rfl
    ((hψf _ (source_subset_offCurves S.disjoint (S.coord.point_mem 0)) _).2 rfl) hw'
    (GLUA.exists_ne_of_isMaslovIndex P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses
      x.2 hν one_ne_zero hw'.2.1 hw'.2.2.1)
  obtain rfl : m = c := by exact_mod_cast hm.trans hcf.symm
  have hqc : ∀ i, qs i ∈ closedQuadrant := fun i =>
    have hm := hrq i (mem_closedBall.2 (hqr i).le)
    ⟨hm.1.le, hm.2.le⟩
  refine ⟨hab, w, X, ⟨ψ, hν, hψf, hw⟩, fun q hq => (hproj q hq).symm, hshape w hproj,
    fun z hz => ?_⟩
  rw [hX z hz, Finset.mem_image, hpc z hz]
  choose j hj using fun i => (hpc _ (hqc i)).1 (hcross w hproj i)
  have hjs : Function.Surjective j := Finite.surjective_of_injective fun i i' e =>
    hinj (by rw [← hj i, ← hj i', e])
  constructor
  · rintro ⟨l, rfl⟩
    obtain ⟨i, rfl⟩ := hjs l
    exact ⟨i, Finset.mem_univ _, (hj i).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨j i, hj i⟩

end FloerAnalysis.Link

end
