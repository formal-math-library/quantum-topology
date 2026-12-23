/-
The discs of the shape of a regular disc are regular.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.DiscChartExists
import Canon.Lemmas.FloerAnalysis.LINK.FreeConfined
import Canon.Lemmas.FloerAnalysis.LINK.FreeTori
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeProjectionDisc

/-!
# Regularity over a regular disc

Let a disc `u` of a model of a small free pair have the shape of a disc `v` of index one of the
good path, with bounds `C`, and have index one itself.  The projection takes its kernel fields to
those of `v` and kills no field but zero, so `u` is regular.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.isRegularDisc_of_shape`: the statement.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t C : ℝ} {a : Bool} {F : Finset ℂ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x : Fin (2 * F.card) → ℝ}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x₀ y₀ : P.D.Generator}
  {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x₀.1 y₀.1}
  {φ' : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
    (freeGenerators S.target S.disjoint h (x₀, a)).1
    (freeGenerators S.target S.disjoint h (y₀, a)).1}

/-- The kernel fields along a disc of the shape killed by the projection vanish. -/
theorem IsFreeNeckModel.eq_zero_of_shape (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hl : t ^ 40 * (3 / τ + 3) < t ^ 10) (htC : 12 * C * t ≤ 1)
    (hB : IsDiscBound S O a τ η F x v C) (hF : ↑F ⊆ quadrant)
    (hN : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F)
    (hOo : IsOpen O) (hOnd : ∀ x ∈ O, (points x).Nodup)
    (hu : IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u)
    (hu' : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x₀, a)).1
      (freeGenerators S.target S.disjoint h (y₀, a)).1 φ')
    {w : ℝ × ℝ → Fin (P.D.d + 1) → ℂ}
    (hw : GLUA.IsKernelField J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x₀, a)).1
      (freeGenerators S.target S.disjoint h (y₀, a)).1 u w)
    (hπw : ∀ q ∈ interior strip, mapDeriv (e := P.D.d) (freeProjection S.coord β (t ^ 10))
      (stripForm u q) (w q) = 0) :
    ∀ q ∈ interior strip, w q = 0 := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  obtain ⟨-, -, -, -, hρ4, -⟩ := small_facts hM.pos hM.lt_half hB.one_lt htC
  have htor := fun z => circle_of_mem_torus (P := P) (S := S) (β := β) (h := h) (z := z) hτ hτ1 hl
    hρ'
  have hl' : t ^ 40 < t ^ 10 := pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half])
    (by norm_num)
  obtain ⟨hJ', hW, -, hhol⟩ := hu'
  exact eq_zero_of_kernelField_shape hρ hρ4 hM.contDiff_beta hM.beta_one hM.beta_zero hM.beta_mem
    hM.deriv_beta (pow_pos hM.pos 40).ne' hF hN hJ'.1 hu hhol hB.cross hB.value hB.simple
    (fun q hq hy hin => by
      obtain ⟨h1, h2⟩ := hM.eventually_intertwines_pair htC hB hF hN hu hOo hOnd hq hy hin
      exact ⟨h1, h2.mono fun z hz w => (hz w).2⟩)
    (fun q hq hy =>
      (hM.eventually_intertwines_inner htC hB hN hu hq hy).mono fun z hz w => (hz w).2)
    hW (freeGenerators_mem_innerRegion (S := S) (h := h) hl' hρ' x₀ a).1
    (freeGenerators_mem_innerRegion (S := S) (h := h) hl' hρ' y₀ a).1
    (fun z hz _ => ((htor z).1 hz).2) (fun z hz _ => ((htor z).2 hz).2)
    (fun s => ⟨StripDisc.stripForm_mem_of_zero hW s, StripDisc.stripForm_mem_of_one hW s⟩) hw hπw

/-- **Regularity.** -/
theorem IsFreeNeckModel.isRegularDisc_of_shape [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hl : t ^ 40 * (3 / τ + 3) < t ^ 10) (htC : 12 * C * t ≤ 1)
    (hB : IsDiscBound S O a τ η F x v C) (hF : ↑F ⊆ quadrant)
    (hN : ∀ z ∈ closedQuadrant, freePoly (innerWeight a τ) x z = 0 ↔ z ∈ F)
    (hOo : IsOpen O) (hOnd : ∀ x ∈ O, (points x).Nodup)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x₀.1 y₀.1 φ)
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1)
    (hne : ∃ z z', v z ≠ v z')
    (hu : IsFreeShape S.coord β (t ^ 10) (t ^ 40) a τ x v u)
    (hu' : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x₀, a)).1
      (freeGenerators S.target S.disjoint h (y₀, a)).1 φ')
    (hμ' : IsMaslovIndex (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper) φ' 1) :
    TR.IsRegularDisc 3 J' (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper))
      (freeGenerators S.target S.disjoint h (x₀, a)).1
      (freeGenerators S.target S.disjoint h (y₀, a)).1 u := by
  obtain ⟨hρ, hρ', -⟩ := hM.radius_facts
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set c := S.coord
  set ρ := t ^ 10
  set Z : Set (SymmetricProductSpace P.D.Surface (P.D.d + 1)) :=
    pairRegion c β ρ ∪ innerRegion c ρ
  have hl' : t ^ 40 < ρ := pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half])
    (by norm_num)
  -- the generators
  have hgen : ∀ g : P.D.Generator, (freeGenerators S.target S.disjoint h (g, a)).1 ∈ Z ∧
      freeProjection c β ρ (freeGenerators S.target S.disjoint h (g, a)).1 = g.1 := fun g => by
    obtain ⟨hin, hout⟩ := freeGenerators_mem_innerRegion (S := S) (h := h) hl' hρ' g a
    refine ⟨Or.inr hin, ?_⟩
    rw [coe_freeGenerators] at hin ⊢
    exact freeProjection_appendPoint hρ' hM.beta_one hM.beta_zero hout (Or.inr hin)
  have hlow : ∀ i, Disjoint (range (P.D.lower i)) (c.coord 0).source := fun i =>
    disjoint_left.2 fun p hp hs => notMem_of_mem_source S.disjoint hs
      (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hp⟩)))
  have hupp : ∀ i, Disjoint (range (P.D.upper i)) (c.coord 0).source := fun i =>
    disjoint_left.2 fun p hp hs => notMem_of_mem_source S.disjoint hs
      (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hp⟩)))
  -- the intertwining
  have hint : ∀ q ∈ interior strip, ∀ᶠ z in 𝓝 (stripForm u q), ∀ w,
      mapDeriv (e := P.D.d) (freeProjection c β ρ) z (GLUB.flatPath J' q.1 z w) =
        GLUB.flatPath J q.1 (freeProjection c β ρ z)
          (mapDeriv (e := P.D.d) (freeProjection c β ρ) z w) := fun q hq => by
    by_cases hin : stripForm u q ∈ innerRegion c ρ
    · exact (hM.eventually_intertwines_inner htC hB hN hu hq hin).mono fun z hz w => (hz w).1
    · exact (hM.eventually_intertwines_pair htC hB hF hN hu hOo hOnd hq
        ((hu.mem q (interior_subset hq)).resolve_right hin) hin).2.mono fun z hz w => (hz w).1
  have hne' : ∃ z, v z ≠ x₀.1 := by
    by_contra! hall
    obtain ⟨z, z', hz⟩ := hne
    exact hz ((hall z).trans (hall z').symm)
  -- the implicit arguments are given, as unifying for them is slow
  have hcrit := GLUA.isRegularDisc_of_projection (A₁ := A') (A₂ := A) (J₁ := ⟨J', hM.isPath⟩)
    (J₂ := ⟨J, S.good.1⟩) hp hp' (GLUA.hasDiscCharts A' 3) (A'.hasDiscIndex hp hp')
    (GLUA.hasDiscCharts A 3) (A.hasDiscIndex hp hp')
    (x₁ := freeGenerators S.target S.disjoint h (x₀, a))
    (y₁ := freeGenerators S.target S.disjoint h (y₀, a)) (φ₁ := φ') (u := u) (v := v) (x₂ := x₀)
    (y₂ := y₀) (φ₂ := φ) (by exact_mod_cast hμ') (by exact_mod_cast hμ) hu' hv
    (S.good.2 x₀ y₀ φ v hv hne') (π := freeProjection c β ρ) (Z := Z)
    ((isOpen_pairRegion hM.contDiff_beta hρ hM.beta_one).union isOpen_innerRegion)
    (contMDiffOn_freeProjection hρ hρ' hM.contDiff_beta hM.beta_one hM.beta_zero)
    (fun q hq => ⟨hu.mem q hq, hu.projection q hq⟩) (hgen x₀) (hgen y₀)
  exact hcrit
    (fun z hz => freeProjection_mem_torus hρ' hM.beta_one hM.beta_zero hlow hz.2 hz.1)
    (fun z hz => freeProjection_mem_torus hρ' hM.beta_one hM.beta_zero hupp hz.2 hz.1) hint
    fun w hw hπw => hM.eq_zero_of_shape hτ hτ1 hl htC hB hF hN hOo hOnd hu hu' hw hπw

end FloerAnalysis.Link

end
