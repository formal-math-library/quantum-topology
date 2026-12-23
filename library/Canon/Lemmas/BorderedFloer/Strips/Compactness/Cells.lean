/-
Translates of tautological maps, and the cells in which they are away from few heights.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitEnds
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate

/-!
# Translates and cells

A translate of the tautological map of a curve is one too.  Away from boundedly many heights the
tuples of a tautological map are nearly constant across the strip, so they are near tuples with
all points on β-circles and on α-curves at once, of which there are finitely many.

## Main definitions

* `BorderedFloer.Strips.crossingTuples`: the tuples of crossings.

## Main results

* `BorderedFloer.Strips.IsCurveMap.translate`: translates.
* `BorderedFloer.Strips.exists_quiet_cells`: off few heights the tuples are near crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {M : ℕ}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **A translate of a tautological map of a curve is one.** -/
theorem IsCurveMap.translate (hw : IsCurveMap H J x y ρs M w) (τ : ℝ) :
    IsCurveMap H J x y ρs M (FloerAnalysis.translate τ w) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hn, hM, B, hB, hfib⟩ := hw
  refine ⟨X, inferInstance, inferInstance, Pm, Pp, E, u, fun q => v q + (-τ : ℝ) * Complex.I, n,
    h.translate (-τ), hn, hM, (fun p : ℝ × ℝ => (p.1, p.2 - τ)) '' B, hB.image _,
    fun p hp hp1 => ?_⟩
  obtain ⟨s, hs, hsw⟩ :=
    hfib (p.1, p.2 + τ) (fun hB' => hp ⟨_, hB', Prod.ext rfl (add_sub_cancel_right _ _)⟩) hp1
  refine ⟨s, fun q => ?_, ?_⟩
  · rw [hs]
    push_cast
    exact and_congr_right fun _ =>
      ⟨fun e => by rw [e]; ring, fun e => by linear_combination e⟩
  · rwa [NICE.stripForm_translate τ w ⟨Ioo_subset_Icc_self hp1, mem_univ _⟩]

/-- Over the edge at zero the points of a curve are on β-circles. -/
theorem IsCurveMap.mem_betaSet (hw : IsCurveMap H J x y ρs M w) (t : ℝ) {a : H.Surface}
    (ha : a ∈ SymmetricProductSpace.points (stripForm w (0, t))) : a ∈ H.betaSet := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hT⟩ := hw
  have := h.source.2
  obtain ⟨w', hw', hpts, -⟩ := (isSimpleCurve_of_isCurve h).exists_isTautological
  rw [hT.unique hw', hpts (0, t) (by simp)] at ha
  obtain ⟨q, hq, hv, rfl⟩ := ha
  have h0 : (v q).re = 0 := by simp [hv]
  have hb : q ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    exact ((CurveProjection.isStripMap h).re_mem_Ioo hb).1.ne' h0
  have hE : q ∉ E := fun hE => by
    have := CurveProjection.re_east h hE
    simp [h0] at this
  rcases h.boundary q ⟨hb, fun h' => h'.elim hq hE⟩ with h1 | h1
  · exact absurd (h0.symm.trans h1.1) zero_ne_one
  · exact h1.2

variable (H) in
/-- The tuples of crossings of β-circles with α-curves. -/
def crossingTuples : Set (SymmetricProductSpace H.Surface H.genus) :=
  {Q | ∀ a ∈ SymmetricProductSpace.points Q, a ∈ H.alphaSet ∩ H.betaSet}

variable (H) in
/-- They are finitely many. -/
theorem finite_crossingTuples : (crossingTuples H).Finite := by
  refine ((Set.Finite.pi fun _ : Fin H.genus => finite_crossings H).image
    SymmetricProductSpace.mk).subset fun Q hQ => ?_
  obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective Q
  exact ⟨P, fun i _ => hQ _ (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩), rfl⟩

/-- The tuple of a generator consists of crossings. -/
theorem mem_crossingTuples {Q : SymmetricProductSpace H.Surface H.genus} {y : H.Generator}
    (hQ : ∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ y.1) : Q ∈ crossingTuples H :=
  fun a ha => ⟨(y.2.1 ((hQ a).1 ha)).1.1, (y.2.1 ((hQ a).1 ha)).2⟩

/-- Tuples matched closely with one on β-circles and one on α-curves are near crossings. -/
theorem exists_matched_cell {G : Type*} [NormedAddCommGroup G] {e : H.Surface → G}
    (he : Continuous e) (hinj : Function.Injective e)
    {O : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hF : crossingTuples H ⊆ O) :
    ∃ ε > 0, ∀ s₀ t s₁ : SymmetricProductSpace H.Surface H.genus,
      (∀ a ∈ SymmetricProductSpace.points s₀, a ∈ H.betaSet) →
      (∀ a ∈ SymmetricProductSpace.points s₁, a ∈ H.alphaSet) →
      IsMatched e ε s₀ t → IsMatched e ε t s₁ → t ∈ O := by
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hclosed : ∀ {C : Set H.Surface}, IsClosed C → IsClosed
      {s : SymmetricProductSpace H.Surface H.genus |
        ∀ a ∈ SymmetricProductSpace.points s, a ∈ C} := fun {C} hC => by
    have h : {s : SymmetricProductSpace H.Surface H.genus |
        ∀ a ∈ SymmetricProductSpace.points s, a ∈ C} =
        SymmetricProductSpace.mk '' {P | ∀ i, P i ∈ C} := by
      ext s
      obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
      refine ⟨fun hs => ⟨P, fun i => hs _ (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩), rfl⟩,
        ?_⟩
      rintro ⟨Q, hQ, e⟩ a ha
      rw [← e, SymmetricProductSpace.mem_points_mk] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hQ i
    rw [h]
    refine SymmetricProductSpace.isClosedMap_mk _ ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => hC.preimage (continuous_apply i)
  set K : Set (SymmetricProductSpace H.Surface H.genus ×
      SymmetricProductSpace H.Surface H.genus × SymmetricProductSpace H.Surface H.genus) :=
    {s | (∀ a ∈ SymmetricProductSpace.points s.1, a ∈ H.betaSet) ∧ s.2.1 ∈ Oᶜ ∧
      ∀ a ∈ SymmetricProductSpace.points s.2.2, a ∈ H.alphaSet}
  have hK : IsCompact K :=
    (((hclosed (DomainFiniteness.isClosed_betaSet H)).preimage continuous_fst).inter
      ((hO.isClosed_compl.preimage (continuous_fst.comp continuous_snd)).inter
        ((hclosed (DomainFiniteness.isClosed_alphaSet H)).preimage
          (continuous_snd.comp continuous_snd)))).isCompact
  set A : {ε : ℝ // 0 < ε} → Set (SymmetricProductSpace H.Surface H.genus ×
      SymmetricProductSpace H.Surface H.genus × SymmetricProductSpace H.Surface H.genus) :=
    fun ε => {s | IsMatched e ε s.1 s.2.1} ∩ {s | IsMatched e ε s.2.1 s.2.2}
  have hAc : ∀ ε, IsClosed (A ε) := fun ε =>
    ((isClosed_setOf_isMatched he _).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
    ((isClosed_setOf_isMatched he _).preimage continuous_snd)
  have hmono : ∀ {ε ε' : ℝ} {s s'}, ε ≤ ε' → IsMatched (H := H) e ε s s' → IsMatched e ε' s s' :=
    fun h ⟨P, P', h1, h2, h3⟩ => ⟨P, P', h1, h2, fun i => (h3 i).trans h⟩
  have hdir : Directed (· ⊇ ·) A := fun ε ε' => ⟨⟨min ε.1 ε'.1, lt_min ε.2 ε'.2⟩,
    fun s hs => ⟨hmono (min_le_left _ _) hs.1, hmono (min_le_left _ _) hs.2⟩,
    fun s hs => ⟨hmono (min_le_right _ _) hs.1, hmono (min_le_right _ _) hs.2⟩⟩
  have : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  have hempty : K ∩ ⋂ ε, A ε = ∅ := eq_empty_of_forall_notMem fun s ⟨⟨h0, ht, h1⟩, hs⟩ => ht <| by
    have heq : ∀ {a b : SymmetricProductSpace H.Surface H.genus},
        (∀ ε > (0 : ℝ), IsMatched e ε a b) → b = a := fun {a b} hab => by
      have := tendsto_of_isMatched he hinj (α := Unit) (l := pure ()) (F := fun _ => a)
        (F' := fun _ => b) tendsto_const_nhds (fun ε hε => eventually_pure.2 (hab ε hε))
      rw [tendsto_pure_left] at this
      exact ((specializes_iff_eq.1 (specializes_iff_forall_open.2 fun U hU haU =>
        this U (hU.mem_nhds haU))) : b = a)
    have e1 : s.2.1 = s.1 := heq fun ε hε => (mem_iInter.1 hs ⟨ε, hε⟩).1
    have e2 : s.2.2 = s.2.1 := heq fun ε hε => (mem_iInter.1 hs ⟨ε, hε⟩).2
    exact hF fun a ha => ⟨h1 a (e2.symm ▸ ha), h0 a (e1 ▸ ha)⟩
  obtain ⟨ε, hε⟩ := hK.elim_directed_family_closed A hAc hempty hdir
  refine ⟨ε, ε.2, fun s₀ t s₁ h0 h1 hm0 hm1 => by_contra fun ht => ?_⟩
  exact (eq_empty_iff_forall_notMem.1 hε) (s₀, t, s₁) ⟨⟨h0, ht, h1⟩, hm0, hm1⟩

/-- **Quiet cells.**  For every neighbourhood of the tuples of crossings there is a number such
that every tautological map of a curve has at most that many heights farther than two from which
its tuples lie in the neighbourhood. -/
theorem exists_quiet_cells {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (M : ℕ)
    {O : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hF : crossingTuples H ⊆ O) :
    ∃ K : ℕ, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ p ∈ closedStrip,
        (∀ t ∈ T, 2 ≤ |p.2 - t|) → stripForm w p ∈ O := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := H.Surface)
  obtain ⟨L, e, he, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  have he1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) 1 e := he.of_le (by simp)
  obtain ⟨ε, hε, hcell⟩ := exists_matched_cell he.continuous hemb.injective hO hF
  obtain ⟨δ, hδ, hall⟩ := exists_quiet_matched hg hJ he1 hemb.injective M
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < (N : ℝ) := (one_div_pos.2 hδ).trans hN
  obtain ⟨K, hK⟩ := hall (ε / N) (div_pos hε hN0)
  refine ⟨K, fun x y ρs w hw => ?_⟩
  obtain ⟨T, hTK, hT⟩ := hK x y ρs w hw
  refine ⟨T, hTK, fun p hp hpT => ?_⟩
  -- a chain across the strip
  have hchain : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IsMatched e ε (stripForm w (a, p.2)) (stripForm w (b, p.2)) := fun a ha b hb => by
    set c : ℕ → ℝ := fun i => a + (i / N : ℝ) * (b - a)
    have hcI : ∀ i ≤ N, c i ∈ Icc (0 : ℝ) 1 := fun i hi =>
      (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb
        ⟨by positivity, (div_le_one hN0).2 (Nat.cast_le.2 hi)⟩
    have key : ∀ i ≤ N, IsMatched e (i * (ε / N)) (stripForm w (c 0, p.2))
        (stripForm w (c i, p.2)) := fun i hi => by
      induction i with
      | zero => exact IsMatched.refl (by simp) _
      | succ i ih =>
        rw [Nat.cast_succ, add_one_mul]
        refine (ih (by omega)).trans (hT (c i, p.2) ⟨hcI i (by omega), mem_univ _⟩ hpT
          (c (i + 1), p.2) ⟨hcI _ hi, mem_univ _⟩ ?_)
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
          show c i - c (i + 1) = (a - b) / N by simp only [c]; push_cast; field_simp; ring,
          abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
        have h1 : |a - b| ≤ 1 :=
          abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
        rw [div_lt_iff₀ hδ] at hN
        nlinarith
    have := key N le_rfl
    rwa [mul_div_cancel₀ ε hN0.ne', show c 0 = a by simp [c],
      show c N = b by simp [c, div_self hN0.ne']] at this
  refine hcell _ _ (stripForm w (1, p.2)) (fun a ha => hw.mem_betaSet p.2 ha) (fun a ha => ?_)
    (hchain 0 (by simp) p.1 hp.1) (hchain p.1 hp.1 1 (by simp))
  exact hw.mem_alphaSet (z := 1 + p.2 * Complex.I) (by simp) (by
    show a ∈ SymmetricProductSpace.points
      (stripForm w ((1 + p.2 * Complex.I : ℂ).re, (1 + p.2 * Complex.I : ℂ).im))
    rwa [show ((1 + p.2 * Complex.I : ℂ).re, (1 + p.2 * Complex.I : ℂ).im) =
      ((1 : ℝ), p.2) by simp])

end BorderedFloer.Strips

end
