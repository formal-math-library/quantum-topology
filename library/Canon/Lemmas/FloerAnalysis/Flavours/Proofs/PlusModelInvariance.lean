/-
Stabilisation keeps the counts up to a multiplicity, from long necks.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusNearby
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusStabilisation
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.Confinement
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ModelSetup
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBounds
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists

/-!
# Models with equivalent counts up to a multiplicity

An admissible diagram with one basepoint has, at a regular path, finitely many discs of index one
and multiplicity at most `N` at the basepoint.  So some point near the basepoint is a point of
stabilisation for these discs.  The discs of its long necks up to `N` are confined, so they
correspond to those of the diagram and are regular, and, the bijection of generators keeping the
relative degrees, the model has equivalent counts up to `N`.

## Main results

* `FloerAnalysis.FlavourLevels.exists_plusStabSetup`: the point of stabilisation up to `N`.
* `FloerAnalysis.FlavourLevels.exists_model_levelOrbits`: the model with corresponding discs.
* `FloerAnalysis.FlavourLevels.hasPlusModelInvariance`: the models have equivalent counts.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.FlavourLevels

open PointedDiagram Stab

variable {D : PointedDiagram}

/-- A regular path is regular up to every multiplicity. -/
theorem IsPlusRegular.isPlusRegularUpTo {A : AnalyticData D} {J : PlusPath D}
    (h : IsPlusRegular A J) (N : ℕ) : IsPlusRegularUpTo A J N := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact ⟨h.1, fun x y φ μ _ _ _ u hu hne => A.isRegularDisc_of_isMinusRegular h.1 h.2
    (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, h.1⟩).1 hu).1 hne⟩

/-- The orbits of one multiplicity, with the redundant bound on the multiplicities. -/
theorem levelOrbits_eq (m : Fin D.k) (J : PlusPath D) (x y : D.Generator) {n : ℤ} {L : WithTop ℤ}
    (hn : (n : WithTop ℤ) ≤ L) :
    levelOrbits D m J x y n =
      {O | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n ∧ ∀ k : ℤ,
            IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ k →
              (k : WithTop ℤ) ≤ L) ∧
          O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ} := by
  ext O
  refine ⟨fun ⟨φ, h1, h2, h3⟩ => ⟨φ, h1, ⟨h2, fun k hk => ?_⟩, h3⟩,
    fun ⟨φ, h1, h2, h3⟩ => ⟨φ, h1, h2.1, h3⟩⟩
  rwa [(Degeneration.existsUnique_mult φ (D.w_notMem m)).unique hk h2]

variable (hk : D.k = 1) (hD : D.IsAdmissible)
include hk hD

/-- Finitely many discs of index one have multiplicity at most `N` at a regular path. -/
theorem finite_lowDiscs {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    (m : Fin D.k) (N : ℕ) (x y : D.Generator) :
    Finite {t : Degeneration.Disc D.lower D.upper J x y //
      ∀ k : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 k →
        k ≤ (N : ℤ)} := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have : ∀ n : Icc (0 : ℤ) N,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) := fun n =>
    A.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 hk m hw
      (hasDomainAntichain_of_isAdmissible hD univ) (mem_univ _) (mem_univ _) n
  choose f hf using fun t : {t : Degeneration.Disc D.lower D.upper J x y //
      ∀ k : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 k →
        k ≤ (N : ℤ)} => (Degeneration.existsUnique_mult t.1.1.1 (D.w_notMem m)).exists
  have h0 : ∀ t, 0 ≤ f t := fun t => by
    obtain ⟨u, hu, -⟩ := t.1.2.2
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu (D.w_notMem m) (hf t)
  exact Finite.of_injective (fun t => (⟨⟨f t, h0 t, t.2 _ (hf t)⟩, t.1, hf t⟩ :
      Σ n : Icc (0 : ℤ) N, DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n))
    fun a b h => Subtype.ext (congrArg (fun s : Σ n : Icc (0 : ℤ) N,
      DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n => s.2.1) h)

/-- **The point of stabilisation up to `N`**, at any regular path. -/
theorem exists_plusStabSetup {A : AnalyticData D} {J : PlusPath D} (hJ : IsPlusRegular A J)
    (m : Fin D.k) (N : ℕ) :
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    ∃ S : StabSetup D A J, S.index = m ∧ S.level = ((N : ℤ) : WithTop ℤ) ∧ S.HasRegularDiscs := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hreg := hJ.isPlusRegularUpTo N
  have hfin (x y : D.Generator) : Finite {t : Degeneration.Disc D.lower D.upper J x y //
      ∀ k : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 k →
        (k : WithTop ℤ) ≤ ((N : ℤ) : WithTop ℤ)} := by
    simpa only [WithTop.coe_le_coe] using finite_lowDiscs hk hD hJ m N x y
  have hle {x y : D.Generator}
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      (hl : ∀ n : ℤ, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n →
        (n : WithTop ℤ) ≤ ((N : ℤ) : WithTop ℤ)) (i : Fin D.k) (n : ℤ)
      (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n) : n ≤ (N : ℤ) :=
    WithTop.coe_le_coe.1 (hl n (Subsingleton.elim i m ▸ hn))
  obtain ⟨S, hi, hlevel, -⟩ := exists_stabSetup_of_level hJ m ((N : ℤ) : WithTop ℤ) hfin
    (fun x y φ μ hμ hl u hu hne => hreg.one_le_index (hle hl) hμ hu hne) finite_empty
  refine ⟨S, hi, hlevel, fun x y => ?_, fun x y φ μ h h1 hl u hu hne =>
    hreg.2 x y φ μ h h1 (hle (hi ▸ hlevel ▸ hl)) u hu hne⟩
  show Finite {t // _}
  rw [hi, hlevel]
  exact hfin x y

/-- **A model with corresponding discs up to `N`.**  Some model in the region of the basepoint
has a path that is regular up to `N`, whose orbits of index one of each multiplicity up to `N`
correspond to those of a regular path of the diagram. -/
theorem exists_model_levelOrbits (N : ℕ) :
    ∃ (A : AnalyticData D) (J : PlusPath D) (m : Fin D.k)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (A' : AnalyticData (modelDiagram D c hc hdis)) (J' : PlusPath (modelDiagram D c hc hdis)),
      IsPlusRegular A J ∧
      c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m) ∧
      IsPlusRegularUpTo A' J' N ∧ ∀ (x y : D.Generator) (n : ℤ), n ≤ (N : ℤ) →
        Nonempty (levelOrbits D m J x y n ≃ levelOrbits (modelDiagram D c hc hdis) m J'
          (modelGenerator hc hdis x) (modelGenerator hc hdis y) n) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  obtain ⟨S, -, hlevel, hR⟩ := exists_plusStabSetup hk hD hJ ⟨0, by omega⟩ N
  obtain ⟨B, K, χ, O, -, -, hχ, hO, hξ, hev⟩ := S.hasNeckModels
  obtain ⟨t, ⟨c, hc, hdis, β, A', J', Θ, hM⟩, hconf, hfit⟩ :=
    (hev.and ((S.hasConfinedDiscs_of_level hk hD (S.hasNeckBounds hD) N hlevel.le
      B K χ O hχ hO hξ).and (S.eventually_fit_discs hR hO hξ))).exists
  have hconf := hconf c hc hdis β A' J' Θ hM
  refine ⟨A, J, S.index, c, hc, hdis, A', J', hJ, ?_, ?_, fun x y n hn => ?_⟩
  · rw [hM.point_eq]
    have := S.source_subset (S.coord.point_mem 0)
    rwa [offCurves_eq] at this
  · exact ⟨hM.isPath, fun x y ψ ν hν hν1 hle u hu hne =>
      hM.isRegularDisc_of_model hfit hconf hR x y ψ ν hν hν1
        (fun n hn => hlevel ▸ WithTop.coe_le_coe.2 (hle S.index n hn)) u hu hne⟩
  have hnL : (n : WithTop ℤ) ≤ S.level := hlevel ▸ WithTop.coe_le_coe.2 hn
  rw [levelOrbits_eq S.index J x y hnL,
    levelOrbits_eq (D := modelDiagram D c hc hdis) S.index J' _ _ hnL]
  exact ⟨(hM.bijOn_orbits hfit hconf x y
    (fun M => M S.index n ∧ ∀ k : ℤ, M S.index k → (k : WithTop ℤ) ≤ S.level)
    fun _ h => h.2).equiv⟩

omit hk hD in
/-- **The models have equivalent counts up to each multiplicity.** -/
theorem hasPlusModelInvariance : HasPlusModelInvariance := by
  intro D hk hD N
  obtain ⟨A, J, m, c, hc, hdis, A', J', hJ, hm, hJ', horb⟩ := exists_model_levelOrbits hk hD N
  obtain ⟨hD', hk'⟩ :=
    admissible_and_k_of_isStabilisationAt hk hD (isStabilisationAt_model hc hdis)
  exact ⟨c, hc, hdis, ⟨m, hm⟩, arePlusEquivalentUpTo_of_orbits hk hD hk' hD'
    (modelGenerator hc hdis) hasDegreeDifference_modelGenerator_iff m m hJ hJ'
    fun x y n _ hn => horb x y n hn⟩

end FloerAnalysis.FlavourLevels

end
