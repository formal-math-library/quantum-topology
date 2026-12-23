/-
Additivity of the embedded index of domains under juxtaposition.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.RaySum
import Canon.Lemmas.BorderedFloer.QuadrantSum

/-!
# Additivity of the index

Let `f` run from `x` to `y` and `g` from `y` to `w`: functions on the regions with these corners
and with the chord numbers of sequences `ρs`, `σs` at the puncture.  Summing the local identity
at all crossings, the increases along the curves cancel except at the puncture, where they give
the linking of the sequences.  Hence the point measures and the Maslov components of the chord
sequences of the two domains add up to those of their sum.

## Main results

* `BorderedFloer.IndexAdditivity.sum_crossings_eq`: the sum over the crossings.
* `BorderedFloer.IndexAdditivity.finsum_quadrantSum_sub`: the exchange of point measures.
* `BorderedFloer.IndexAdditivity.index_add`: additivity under juxtaposition.
-/

noncomputable section

open Set Filter Topology Manifold3 HeegaardFloer FloerAnalysis BorderedFloer.DomainFiniteness
open scoped Manifold ContDiff Real

namespace BorderedFloer.IndexAdditivity

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- At every crossing the alternating sum of the four quarters in a positive crossing chart is the
number of points of `x` there less the number of points of `y`. -/
def HasCornerJumps (f : H.Surface → ℤ) (x y : H.Generator) : Prop :=
  ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
    IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ H.alphaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.betaSet ↔ (Ψ z).re = 0)) ∧
      CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
        x.1.indicator 1 p - y.1.indicator 1 p

/-- The quadrant sum at a crossing is the sum over the middles of the quarters of any chart. -/
theorem hasQuadrantSum_eq {f : H.Surface → ℤ}
    (hf : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, f y = f x)
    {p : H.Surface} {m : ℤ} (hm : H.HasQuadrantSum f p m)
    {c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
    (hc : IsCrossingChart univ H.alphaSet H.betaSet p c) :
    m = ∑ j, f (quadrantPoint c j) := by
  obtain ⟨c', hc', q, hq, rfl⟩ := hm
  rw [← FloerAnalysis.Index.sum_quadrantPoint_eq
    (fun T hT hsub z hz z' hz' => eq_of_isPreconnected hf hT hsub hz hz') hc' hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨z, hz, hzq⟩ := hq j
  rw [← hzq]
  exact CornerChart.apply_eq_quadrantPoint hf hc' hz

/-- At a crossing of a domain with corners there is a quadrant sum. -/
theorem exists_hasQuadrantSum {f : H.Surface → ℤ} {x y : H.Generator}
    (h : HasCornerJumps f x y) {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    ∃ m, H.HasQuadrantSum f p m := by
  obtain ⟨Ψ, hΨ, hax, -⟩ := h p hp
  exact ⟨_, CornerChart.onUniv Ψ,
    CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax, _,
    fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩, rfl⟩

/-- Quadrant sums add. -/
theorem hasQuadrantSum_add {f g : H.Surface → ℤ}
    (hf : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, f y = f x)
    (hg : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, g y = g x)
    {p : H.Surface} {m m' : ℤ} (hm : H.HasQuadrantSum f p m) (hm' : H.HasQuadrantSum g p m') :
    H.HasQuadrantSum (f + g) p (m + m') := by
  have hm₀ := hm
  obtain ⟨c, hc, -, -, -⟩ := hm₀
  rw [hasQuadrantSum_eq hf hm hc, hasQuadrantSum_eq hg hm' hc, ← Finset.sum_add_distrib]
  exact ⟨c, hc, _, fun j => ⟨_, CornerChart.middle_mem_sector j, rfl⟩, rfl⟩

/-- Corners add under juxtaposition. -/
theorem HasCornerJumps.add {f g : H.Surface → ℤ} {x y w : H.Generator}
    (hg' : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, g y = g x)
    (hf : HasCornerJumps f x y) (hg : HasCornerJumps g y w) : HasCornerJumps (f + g) x w := by
  intro p hp
  obtain ⟨Ψ, hΨ, hax, he⟩ := hf p hp
  obtain ⟨Ψ', hΨ', hax', he'⟩ := hg p hp
  refine ⟨Ψ, hΨ, hax, ?_⟩
  have h := CornerChart.alternatingSum_eq_of_isStraightening hg' one_ne_zero one_ne_zero hΨ hΨ'
    hax hax'
  simp only [CornerChart.alternatingSum, Pi.add_apply] at *
  linarith

/-- The exceptional angles of a curve together with the angle zero: the increases there add up to
zero, so those at the crossings are minus the one at the angle zero. -/
theorem eventually_sum_angles_eq {A B : Set H.Surface} {f g : H.Surface → ℤ}
    (hf : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, f y = f x)
    (hg : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, g y = g x)
    (hB : IsClosed B) {c : Circle → H.Surface} {T : Finset ℝ}
    (hT : ∀ v ∈ T, v ∈ Ico 0 (2 * π))
    (hfree : ∀ v ∈ Ico 0 (2 * π), v ∉ T → v ≠ 0 →
      ∀ θ, Circle.exp θ = Circle.exp v → IsBranch A c θ ∧ c (Circle.exp θ) ∉ B) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∑ v ∈ T, (sideForm f g c (v + δ) - sideForm f g c (v - δ)) =
      if (0 : ℝ) ∈ T then 0 else -(sideForm f g c δ - sideForm f g c (-δ)) := by
  classical
  have hT' : ∀ v ∈ insert 0 T, v ∈ Ico 0 (2 * π) := fun v hv =>
    (Finset.mem_insert.1 hv).elim (fun e => by simp [e, Real.pi_pos]) (hT v)
  filter_upwards [eventually_sum_jumps_eq_zero hf hg hB hT' (Finset.mem_insert_self 0 T)
    fun θ hθ => by
      obtain ⟨v, hv, m, hm, he⟩ := exists_Ico_turn θ
      have hvT : v ∉ insert 0 T := fun h => hθ v h m ⟨hm.le, hm.ge⟩
      exact hfree v hv (fun h => hvT (Finset.mem_insert_of_mem h))
        (fun h => hvT (h ▸ Finset.mem_insert_self 0 T)) θ he.symm] with δ hδ
  split_ifs with h0
  · rwa [Finset.insert_eq_of_mem h0] at hδ
  · rw [Finset.sum_insert h0, zero_add, zero_sub] at hδ
    linarith

/-- **The sum over the crossings.** -/
theorem sum_crossings_eq {f g : H.Surface → ℤ}
    (hf : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, f y = f x)
    (hg : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, g y = g x)
    {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hfc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      f (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H ρs t)
    (hgc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      g (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H σs t)
    {df dg mf mg : H.Surface → ℤ}
    (hdf : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
      IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ H.alphaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.betaSet ↔ (Ψ z).re = 0)) ∧
      CornerChart.alternatingSum f (CornerChart.onUniv Ψ) = df p)
    (hdg : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
      IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ H.alphaSet ↔ (Ψ z).im = 0) ∧ (z ∈ H.betaSet ↔ (Ψ z).re = 0)) ∧
      CornerChart.alternatingSum g (CornerChart.onUniv Ψ) = dg p)
    (hmf : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum f p (mf p))
    (hmg : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum g p (mg p)) :
    ∑ p ∈ (finite_crossings H).toFinset, (df p * mg p - dg p * mf p) =
      2 * ∑ q, rayForm ρs σs q := by
  classical
  set P := (finite_crossings H).toFinset with hP
  have hmem : ∀ p, p ∈ P ↔ p ∈ H.alphaSet ∩ H.betaSet := fun p => Set.Finite.mem_toFinset _
  have hnp : ∀ {p}, p ∈ H.alphaSet ∩ H.betaSet → p ≠ H.puncture := fun {p} hp e =>
    puncture_notMem_betaSet H (e ▸ hp.2)
  choose Ta hTa using fun i => exists_angles (alphaCurve_spec H i).1.injective P
  choose Tb hTb using fun j => exists_angles (H.circle_spec.1 j).1.isEmbedding.injective P
  have hswap : ∀ {u : H.Surface → ℤ},
      (∀ x ∉ H.alphaSet ∪ H.betaSet,
        ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, u y = u x) →
      ∀ x ∉ H.betaSet ∪ H.alphaSet,
        ∀ y ∈ connectedComponentIn (H.betaSet ∪ H.alphaSet)ᶜ x, u y = u x := fun {u} hu x => by
    rw [union_comm]; exact hu x
  have hsumA : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ v ∈ Ta i,
          (sideForm f g (alphaCurve H i) (v + δ) - sideForm f g (alphaCurve H i) (v - δ)) =
        Sum.elim (fun _ => (0 : ℤ))
          (fun a => -∑ q ∈ Finset.univ.filter (fun q => Z.matching q = a), rayForm ρs σs q) i := by
    intro i
    have hs := eventually_sum_angles_eq hf hg (isClosed_betaSet H) (c := alphaCurve H i)
      (T := Ta i) (fun v hv => ((hTa i v).1 hv).1) fun v hv hvT hv0 θ he => by
        have hne : alphaCurve H i (Circle.exp θ) ≠ H.puncture := fun h =>
          hv0 (circleExp_injOn_Ico hv ⟨le_rfl, Real.two_pi_pos⟩
            (by rw [← he, (eq_one_of_alphaCurve_eq_puncture H h).2, Circle.exp_zero]))
        refine ⟨isBranch_alphaCurve H i hne, fun hb => hvT ((hTa i v).2 ⟨hv, ?_⟩)⟩
        rw [hmem, ← he]
        exact ⟨range_alphaCurve_subset H i (mem_range_self _), hb⟩
    rcases i with a | a
    · by_cases h0 : (0 : ℝ) ∈ Ta (.inl a)
      · filter_upwards [hs] with δ hδ
        simpa [if_pos h0] using hδ
      · have hne : alphaCurve H (.inl a) (Circle.exp 0) ≠ H.puncture := fun h => by
          obtain ⟨⟨_, e⟩, -⟩ := eq_one_of_alphaCurve_eq_puncture H h
          cases e
        have hloc := eventually_sideForm_eq hf hg (isClosed_betaSet H)
          (isBranch_alphaCurve H (.inl a) hne) fun hb => h0 ((hTa _ 0).2
            ⟨⟨le_rfl, Real.two_pi_pos⟩, (hmem _).2 ⟨range_alphaCurve_subset H _ (mem_range_self _), hb⟩⟩)
        filter_upwards [hs, hloc.filter_mono nhdsWithin_le_nhds,
          ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hloc).filter_mono
            nhdsWithin_le_nhds] with δ hδ h1 h2
        rw [if_neg h0] at hδ
        simp only [Sum.elim_inl]
        rw [hδ, h1, h2, sub_self, neg_zero]
    · have h0 : (0 : ℝ) ∉ Ta (.inr a) := fun h => hnp ((hmem _).1 ((hTa _ 0).1 h).2)
        (by simpa [alphaCurve] using (H.arc_spec.1 a).2.1)
      filter_upwards [hs, exists_arc_jump hf hg hfc hgc a] with δ hδ hjump
      rw [if_neg h0, hjump] at hδ
      simpa using hδ
  have hsumB : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ v ∈ Tb j, (sideForm f g (H.beta j) (v + δ) - sideForm f g (H.beta j) (v - δ)) = 0 := by
    intro j
    have hs := eventually_sum_angles_eq (hswap hf) (hswap hg) (isClosed_alphaSet H)
      (c := H.beta j) (T := Tb j) (fun v hv => ((hTb j v).1 hv).1) fun v hv hvT _ θ he =>
        ⟨isBranch_beta H j θ, fun ha => hvT ((hTb j v).2 ⟨hv, (hmem _).2
          (he ▸ ⟨ha, mem_iUnion.2 ⟨j, mem_range_self _⟩⟩)⟩)⟩
    by_cases h0 : (0 : ℝ) ∈ Tb j
    · filter_upwards [hs] with δ hδ
      simpa [if_pos h0] using hδ
    · have hloc := eventually_sideForm_eq (hswap hf) (hswap hg) (isClosed_alphaSet H)
        (isBranch_beta H j 0) fun ha => h0 ((hTb j 0).2
          ⟨⟨le_rfl, Real.two_pi_pos⟩, (hmem _).2 ⟨ha, mem_iUnion.2 ⟨j, mem_range_self _⟩⟩⟩)
      filter_upwards [hs, hloc.filter_mono nhdsWithin_le_nhds,
        ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hloc).filter_mono
          nhdsWithin_le_nhds] with δ hδ h1 h2
      rw [if_neg h0] at hδ
      rw [hδ, h1, h2, sub_self, neg_zero]
  have hlocal : ∀ i, ∀ v ∈ Ta i, ∀ j, ∀ w ∈ Tb j, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      alphaCurve H i (Circle.exp v) = H.beta j (Circle.exp w) →
        df (alphaCurve H i (Circle.exp v)) * mg (alphaCurve H i (Circle.exp v)) -
            dg (alphaCurve H i (Circle.exp v)) * mf (alphaCurve H i (Circle.exp v)) =
          2 * ((sideForm f g (H.beta j) (w + δ) - sideForm f g (H.beta j) (w - δ)) -
            (sideForm f g (alphaCurve H i) (v + δ) - sideForm f g (alphaCurve H i) (v - δ))) := by
    intro i v hv j w _
    by_cases heq : alphaCurve H i (Circle.exp v) = H.beta j (Circle.exp w)
    swap
    · exact Eventually.of_forall fun δ h => absurd h heq
    have hp := (hmem _).1 ((hTa i v).1 hv).2
    obtain ⟨Ψ, hΨ, hax, hev⟩ := eventually_sideForm_crossing hf hg
      (isBranch_alphaCurve H i (hnp hp)) (isBranch_beta H j w) heq (transverse_alphaCurve H i j heq)
    obtain ⟨Ψf, hΨf, haxf, hdf'⟩ := hdf _ hp
    obtain ⟨Ψg, hΨg, haxg, hdg'⟩ := hdg _ hp
    have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    filter_upwards [hev] with δ hδ _
    rw [hδ, hasQuadrantSum_eq hf (hmf _ hp) hc, hasQuadrantSum_eq hg (hmg _ hp) hc, ← hdf', ← hdg',
      CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨf hΨ haxf hax,
      CornerChart.alternatingSum_eq_of_isStraightening hg one_ne_zero one_ne_zero hΨg hΨ haxg hax]
  obtain ⟨δ, hA, hB, hL⟩ := ((eventually_all.2 hsumA).and ((eventually_all.2 hsumB).and
    (eventually_all.2 fun i => (Finset.eventually_all _).2 fun v (hv : v ∈ Ta i) =>
      eventually_all.2 fun j => (Finset.eventually_all _).2 fun w (hw : w ∈ Tb j) =>
        hlocal i v hv j w hw))).exists
  obtain ⟨KA, hKA, hKAsum⟩ := exists_sum_crossings (P := P) (c := alphaCurve H)
    (fun i => (alphaCurve_spec H i).1.injective)
    (fun p hp => exists_alphaCurve H ((hmem p).1 hp).1 (hnp ((hmem p).1 hp)))
    (fun p hp i i' h h' => eq_of_mem_range_alphaCurve H (hnp ((hmem p).1 hp)) h h') hTa
    fun i v => sideForm f g (alphaCurve H i) (v + δ) - sideForm f g (alphaCurve H i) (v - δ)
  obtain ⟨KB, hKB, hKBsum⟩ := exists_sum_crossings (P := P) (c := H.beta)
    (fun j => (H.circle_spec.1 j).1.isEmbedding.injective)
    (fun p hp => by obtain ⟨j, s, hs⟩ := mem_iUnion.1 ((hmem p).1 hp).2; exact ⟨j, s, hs⟩)
    (fun p _ j j' h h' => by
      by_contra hne
      exact disjoint_left.1 (H.circle_spec.2.2.1 hne) h h') hTb
    fun j w => sideForm f g (H.beta j) (w + δ) - sideForm f g (H.beta j) (w - δ)
  have hpoint : ∀ p ∈ P, df p * mg p - dg p * mf p = 2 * (KB p - KA p) := by
    intro p hp
    obtain ⟨i, s, rfl⟩ := exists_alphaCurve H ((hmem p).1 hp).1 (hnp ((hmem p).1 hp))
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨v, hv, -, -, he⟩ := exists_Ico_turn θ
    rw [← he] at hp ⊢
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 ((hmem _).1 hp).2
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
    obtain ⟨w, hw, -, -, he'⟩ := exists_Ico_turn φ
    rw [← he'] at ht
    have hvT : v ∈ Ta i := (hTa i v).2 ⟨hv, hp⟩
    have hwT : w ∈ Tb j := (hTb j w).2 ⟨hw, ht ▸ hp⟩
    have hkA := hKA i v hvT
    have hkB := hKB j w hwT
    rw [ht] at hkB
    rw [hL i v hvT j w hwT ht.symm, hkA, hkB]
  rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum, Finset.sum_sub_distrib, hKBsum, hKAsum,
    Finset.sum_eq_zero fun j _ => hB j, Finset.sum_congr rfl fun i _ => hA i,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib,
    sub_neg_eq_add]
  rw [Finset.sum_fiberwise]

/-- A sum over a generator as a sum over the crossings weighted by its indicator. -/
theorem finsum_generator (x : H.Generator) (m : H.Surface → ℤ) :
    ∑ᶠ a ∈ x.1, m a =
      ∑ p ∈ (finite_crossings H).toFinset, x.1.indicator 1 p * m p := by
  classical
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := (finite_crossings H).toFinset) ?_]
  · exact Finset.sum_congr rfl fun p _ => by by_cases hp : p ∈ x.1 <;> simp [hp]
  · intro p hp
    rw [Set.Finite.coe_toFinset]
    have hpx : p ∈ x.1 := Set.mem_of_indicator_ne_zero hp
    exact ⟨(x.2.1 hpx).1.1, (x.2.1 hpx).2⟩

/-- **The exchange of point measures**: for `f` from `x` to `y` and `g` from `y` to `w` the
differences of the point measures differ by minus twice the linking of the chord sequences. -/
theorem finsum_quadrantSum_sub {f g : H.Surface → ℤ}
    (hf : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, f y = f x)
    (hg : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, g y = g x)
    {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hρ : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) (hσ : ∀ σ ∈ σs, ∀ c ∈ σ, c.1 < c.2)
    (hfc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      f (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H ρs t)
    (hgc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      g (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H σs t)
    {x y w : H.Generator} (hfx : HasCornerJumps f x y) (hgx : HasCornerJumps g y w)
    {mf mg : H.Surface → ℤ} (hmf : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum f p (mf p))
    (hmg : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum g p (mg p)) :
    ((∑ᶠ a ∈ x.1, mg a) - ∑ᶠ a ∈ y.1, mg a) - ((∑ᶠ a ∈ y.1, mf a) - ∑ᶠ a ∈ w.1, mf a) =
      -2 * (ρs.map fun ρ => (σs.map (twiceLink ρ)).sum).sum := by
  have h := sum_crossings_eq hf hg hfc hgc hfx hgx hmf hmg
  rw [sum_rayForm hρ hσ] at h
  simp only [finsum_generator, ← Finset.sum_sub_distrib]
  rw [neg_mul, ← mul_neg, ← h]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **Additivity of the index under juxtaposition**: the terms of the index that depend on the
generators and the chord sequences add up; the Euler measure and the number of levels are
additive by themselves. -/
theorem index_add {f g : H.Surface → ℤ}
    (hf : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, f y = f x)
    (hg : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, g y = g x)
    {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hρ : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) (hσ : ∀ σ ∈ σs, ∀ c ∈ σ, c.1 < c.2)
    (hfc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      f (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H ρs t)
    (hgc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      g (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount H σs t)
    {x y w : H.Generator} (hfx : HasCornerJumps f x y) (hgx : HasCornerJumps g y w)
    {mf mg m : H.Surface → ℤ}
    (hmf : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum f p (mf p))
    (hmg : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum g p (mg p))
    (hm : ∀ p ∈ H.alphaSet ∩ H.betaSet, H.HasQuadrantSum (f + g) p (m p)) :
    ((∑ᶠ a ∈ x.1, mf a) + (∑ᶠ a ∈ y.1, mf a) + 2 * twiceIotaSequence ρs) +
        ((∑ᶠ a ∈ y.1, mg a) + (∑ᶠ a ∈ w.1, mg a) + 2 * twiceIotaSequence σs) =
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ w.1, m a) + 2 * twiceIotaSequence (ρs ++ σs) := by
  have h := finsum_quadrantSum_sub hf hg hρ hσ hfc hgc hfx hgx hmf hmg
  have hfg : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, (f + g) b = (f + g) a :=
    fun a ha b hb => by simp [hf a ha b hb, hg a ha b hb]
  have hsum : ∀ p ∈ (finite_crossings H).toFinset, m p = mf p + mg p := fun p hp => by
    rw [Set.Finite.mem_toFinset] at hp
    have hp' := hm p hp
    obtain ⟨c, hc, -, -, -⟩ := hmf p hp
    rw [hasQuadrantSum_eq hfg hp' hc, hasQuadrantSum_eq hfg
      (hasQuadrantSum_add hf hg (hmf p hp) (hmg p hp)) hc]
  rw [ChordIota.twiceIotaSequence_append]
  simp only [finsum_generator] at h ⊢
  rw [Finset.sum_congr rfl fun p hp => congrArg (x.1.indicator 1 p * ·) (hsum p hp),
    Finset.sum_congr rfl fun p hp => congrArg (w.1.indicator 1 p * ·) (hsum p hp)]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end BorderedFloer.IndexAdditivity
