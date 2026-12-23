/-
The discs of the shape over one disc of index one: the parameters and their properties.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.LINK.FreeModelDiscs
import Canon.Lemmas.FloerAnalysis.LINK.FreeShapeMap
import Canon.Lemmas.FloerAnalysis.LINK.FreeShapeUnique
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeShapeDisc
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeShapeRegular

/-!
# The shape over one disc

For a disc of index one of the good path there are, for small `τ`, small marks and small `t`,
coefficients with the poles at its crossings, unique with these zeros, such that a model has one
disc of that shape over it, between generators over the same point and without multiplicity in
the lens, and this disc has index one and is regular.

## Main results

* `FloerAnalysis.Link.eq_centre_of_freeDomain`: the sum rule at equal ends.
* `FloerAnalysis.Link.FreeSetup.exists_free_regular`: existence, uniqueness and regularity.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerAnalysis.Link

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l)

/-- Between generators over one of the two points the bigons make up the centre and the lens. -/
theorem eq_centre_of_freeDomain (hτ : 0 < τ) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {g : D.Surface → ℤ} (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g) {a : Bool}
    {v : Fin 3 → ℤ}
    {φ' : WhitneyClass (torus (range ∘ (freePairData hc hdis h).addPair.lower))
      (torus (range ∘ (freePairData hc hdis h).addPair.upper))
      (freeGenerators hc hdis h (x, a)).1 (freeGenerators hc hdis h (y, a)).1}
    (hd : IsDomain (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper) φ' (freeDomain c τ l g v)) :
    v 1 + v 2 = g (c.point 0) + v 0 := by
  classical
  set F := freePairData hc hdis h
  have hrel := (hasCorners_of_freeDomain hc hdis h hτ (eventually_and_hasCorners_of_isDomain hg).1
    (hd.hasCorners F.addPair.isCurveFamily_lower F.addPair.isCurveFamily_upper
      F.addPair.crosses)).2
  rw [count_points_freeGenerators hc hdis h hτ, count_points_freeGenerators hc hdis h hτ] at hrel
  omega

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}

/-- **Existence, uniqueness and regularity over one disc.** -/
theorem FreeSetup.exists_free_regular [Fact (1 ≤ (3 : ℝ≥0∞))] (S : FreeSetup P A J j₀)
    (hOo : IsOpen O) (hSO : ∀ ξ ∈ S.crossings, ξ ∈ O) (hOnd : ∀ x ∈ O, (points x).Nodup)
    {x y : P.D.Generator} {g : P.D.Surface → ℤ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hw : IsOldDisc J x y g w) {a : Bool} (ha : a = true ∨ g (S.coord.point 0) = 0) :
    ∃ F : Finset ℂ, ↑F ⊆ quadrant ∧ (F.card : ℤ) = g (S.coord.point 0) ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ᶠ t : ℝ in 𝓝[>] 0,
        ∃ X₀ : Fin (2 * F.card) → ℝ,
          (∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) X₀ z = 0 ↔ z ∈ F) ∧
          (∀ X : Fin (2 * F.card) → ℝ, (∀ z ∈ F, freePoly (innerWeight a τ) X z = 0) → X = X₀) ∧
          (∀ q ∈ strip, S.coord.point 0 ∈ points (stripForm w q) ↔ quadrantTime q ∈ F) ∧
          ∀ (h : IsFreeScale τ (t ^ 40)) (χ : P.D.Surface → ℝ) (β : ℝ → ℝ)
            (A' : AnalyticData (freePairData S.target S.disjoint h).addPair)
            (J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
              (SymmetricProductSpace P.D.Surface (P.D.d + 1))),
            IsFreeNeckModel S τ η O O' t h χ β A' J' →
            (∃ (v : Fin 3 → ℤ) (u :
                C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))),
              v 0 = 0 ∧ v 1 + v 2 = g (S.coord.point 0) ∧
                IsPairDisc S.target S.disjoint h J' x y a a g v u ∧
                IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ X₀ w u) ∧
            (∀ u u', IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ X₀ w u →
              IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ X₀ w u' → u = u') ∧
            ∀ (v : Fin 3 → ℤ) u, v 0 = 0 → IsPairDisc S.target S.disjoint h J' x y a a g v u →
              IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ X₀ w u →
              TR.IsRegularDisc 3 J'
                (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
                (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
                (freeGenerators S.target S.disjoint h (x, a)).1
                (freeGenerators S.target S.disjoint h (y, a)).1 u := by
  obtain ⟨ψ, hμ, hg, hwmem⟩ := hw
  have hne : ∃ z z', w z ≠ w z' := by
    obtain ⟨-, hW, hcl, -⟩ := id hwmem
    exact GLUA.exists_ne_of_isMaslovIndex P.D.isCurveFamily_lower P.D.isCurveFamily_upper
      P.D.crosses x.2 hμ one_ne_zero hW hcl
  have hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (S.coord.point 0) ψ
      (g (S.coord.point 0)) :=
    (hg _ (source_subset_offCurves S.disjoint (S.coord.point_mem 0)) _).2 rfl
  obtain ⟨F, hF, hcard, hbound⟩ := S.exists_isDiscBound hμ le_rfl hn hwmem hne hOo hSO
  obtain ⟨ε, hε, hε2, hedge⟩ := S.exists_edge_width
  have hδ : 0 < Real.sin (π / 2 * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have haF : a = true ∨ F = ∅ := ha.imp id fun h0 => Finset.card_eq_zero.1 (by omega)
  refine ⟨F, hF, hcard, ?_⟩
  filter_upwards [exists_isCrossingQuotient hF haF hδ, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with τ ⟨X₀, huniq, η₀, hη₀, hQ⟩ (hτ : 0 < τ) hτ1
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨C, hB⟩ := hbound hε hedge hQ η ⟨hη.1.le, hη.2.le⟩
  have hlim : ∀ K : ℝ, ∀ n : ℕ, n ≠ 0 → Tendsto (fun t : ℝ => K * t ^ n) (𝓝[>] 0) (𝓝 0) :=
    fun K n hn => ((by fun_prop : Continuous fun t : ℝ => K * t ^ n).tendsto' 0 0
      (by simp [zero_pow hn])).mono_left nhdsWithin_le_nhds
  filter_upwards [(hlim (12 * C) 1 one_ne_zero).eventually (eventually_le_nhds zero_lt_one),
    (hlim (3 / τ + 3) 30 (by norm_num)).eventually (eventually_lt_nhds zero_lt_one),
    self_mem_nhdsWithin] with t htC ht30 (ht : 0 < t)
  rw [pow_one] at htC
  refine ⟨X₀, hQ.zero, huniq, hB.cross, fun h χ β A' J' hM => ⟨?_, fun u u' hu hu' =>
    hu.eq_of_projection hM htC hB hF hQ.zero hu', fun v u hv0 hu hshape => ?_⟩⟩
  · obtain ⟨u, hshape, hW, hsm⟩ := hM.exists_shape_disc hτ htC hB hQ hμ le_rfl hn hwmem hne
    obtain ⟨φ', V, hV0, hV, -, hd, hu⟩ :=
      hshape.exists_class hM htC hB hF hQ.zero hτ hOo hOnd hQ.neg hwmem hμ hg hW hsm
    exact ⟨V, u, hV0, hV, ⟨φ', hd, hu⟩, hshape⟩
  obtain ⟨φ', hd, hu'⟩ := hu
  have hsum := eq_centre_of_freeDomain S.target S.disjoint h hτ hg hd
  obtain ⟨μ', hμ'⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
    (freePairData S.target S.disjoint h).addPair.isCurveFamily_lower
    (freePairData S.target S.disjoint h).addPair.isCurveFamily_upper
    (freePairData S.target S.disjoint h).addPair.crosses φ').exists
  have hidx := isMaslovIndex_free S.target S.disjoint h hτ hg (e := 0) (a := a) (b := a) (v := v)
    (by omega) (by simpa using hd) hμ hμ'
  have hμ1 : μ' = 1 := by omega
  refine hM.isRegularDisc_of_shape hτ hτ1 ?_ htC hB hF hQ.zero hOo hOnd hwmem hμ hne hshape hu'
    (hμ1 ▸ hμ')
  rw [show t ^ 40 * (3 / τ + 3) = (3 / τ + 3) * t ^ 30 * t ^ 10 by ring]
  exact mul_lt_of_lt_one_left (pow_pos ht 10) ht30

end FloerAnalysis.Link

end
