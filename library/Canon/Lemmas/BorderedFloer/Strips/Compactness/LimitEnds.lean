/-
The ends of a limit of tautological maps are generators.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitEdge
import Canon.Lemmas.BorderedFloer.Strips.Compactness.QuietHeights

/-!
# Ends of the limit

As the curves have boundedly many heights with energy, far out the limit is nearly constant across
the strip.  So the points of a tuple that is a limit value at an end lie on a β-circle each and on
the α-curves at once: the crossings of a generator.  These are finitely many, so the limit exists.

## Main results

* `BorderedFloer.Strips.IsMatched.trans`: matchings compose.
* `BorderedFloer.Strips.IsLimitMap.exists_matched_far`: far out the limit is nearly constant.
* `BorderedFloer.Strips.IsLimitMap.exists_end`: the end is a generator.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}
  {G : Type*} [NormedAddCommGroup G] {e : H.Surface → G}

/-- Matchings compose. -/
theorem IsMatched.trans {ε ε' : ℝ} {s t r : SymmetricProductSpace H.Surface H.genus}
    (h : IsMatched e ε s t) (h' : IsMatched e ε' t r) : IsMatched e (ε + ε') s r := by
  obtain ⟨P, Q, rfl, hQ, hPQ⟩ := h
  obtain ⟨Q', R, hQ', rfl, hQR⟩ := h'
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff Q' Q).1 (hQ'.trans hQ.symm)
  refine ⟨P, R ∘ σ, rfl, ((SymmetricProductSpace.mk_eq_mk_iff R (R ∘ σ)).2 ⟨σ, rfl⟩).symm,
    fun i => (dist_triangle _ _ _).trans (add_le_add (hPQ i) ?_)⟩
  rw [show Q i = Q' (σ i) from congrFun hσ i]
  exact hQR (σ i)

/-- A tuple is matched with itself. -/
theorem IsMatched.refl {ε : ℝ} (hε : 0 ≤ ε) (s : SymmetricProductSpace H.Surface H.genus) :
    IsMatched e ε s s := by
  obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective s
  exact ⟨P, P, rfl, rfl, fun i => by simpa using hε⟩

/-- A family matched ever more closely with one that converges has the same limit. -/
theorem tendsto_of_isMatched (he : Continuous e) (hinj : Function.Injective e) {α : Type*}
    {l : Filter α} {F F' : α → SymmetricProductSpace H.Surface H.genus}
    {Q : SymmetricProductSpace H.Surface H.genus} (hF : Tendsto F l (𝓝 Q))
    (hm : ∀ ε > (0 : ℝ), ∀ᶠ a in l, IsMatched e ε (F a) (F' a)) : Tendsto F' l (𝓝 Q) := by
  let : MetricSpace H.Surface := (he.isClosedEmbedding hinj).isEmbedding.comapMetricSpace e
  have : SecondCountableTopology H.Surface :=
    EMetric.secondCountable_of_sigmaCompact H.Surface
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology
      SymmetricProductSpace.isOpenMap_mk
  let : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  have huc : UniformContinuous (SymmetricProductSpace.mk : (Fin H.genus → H.Surface) →
      SymmetricProductSpace H.Surface H.genus) :=
    CompactSpace.uniformContinuous_of_continuous SymmetricProductSpace.mk.continuous
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.1 hF (ε / 2) (half_pos hε), hm (η / 2) (half_pos hη)]
    with a ha ⟨P, P', h1, h2, h3⟩
  have h4 : dist (SymmetricProductSpace.mk P) (SymmetricProductSpace.mk P') < ε / 2 :=
    hηε ((dist_pi_lt_iff hη).2 fun i => lt_of_le_of_lt (h3 i) (half_lt_self hη))
  rw [h1, h2] at h4
  linarith [dist_triangle_left (F' a) Q (F a)]

namespace IsLimitMap

variable [NormedSpace ℝ G] [CompleteSpace G]
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **Far out the limit is nearly constant across the strip.** -/
theorem exists_matched_far
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IsMatched e ε (W (a, s)) (W (b, s)) := by
  obtain ⟨δ, hδ, hall⟩ := exists_quiet_matched hg hJ he hinj M
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : 0 < (N : ℝ) := (one_div_pos.2 hδ).trans hN
  have hN0' : 0 < N := Nat.cast_pos.1 hN0
  obtain ⟨K, hK⟩ := hall (ε / N) (div_pos hε hN0)
  choose x y ρs hc using h.curves
  choose T hTK hT using fun n => hK (x n) (y n) (ρs n) (w n) (hc n)
  obtain ⟨φ, S, hφ, hS, -, hmiss⟩ := FiniteSets.exists_subseq_disjoint (N := K)
    (f := fun n => (T n : Set ℝ)) (fun n => (T n).finite_toSet)
    fun n => (ncard_coe_finset (T n)).trans_le (hTK n)
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨R + 3, fun s hs => ?_⟩
  -- late curves have no height with energy near `s`
  have hout : ∀ t ∈ Icc (s - 2) (s + 2), ∃ U ∈ 𝓝 t, ∀ᶠ n in atTop, Disjoint U (T (φ n) : Set ℝ) :=
    fun t ht => hmiss t fun htS => by
      have h1 := mem_closedBall_zero_iff.1 (hR htS)
      rw [Real.norm_eq_abs] at h1
      have : |s - t| ≤ 2 := abs_sub_le_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith [abs_sub_abs_le_abs_sub s t]
  have hev : ∀ᶠ n in atTop, Disjoint (Icc (s - 2) (s + 2)) (T (φ n) : Set ℝ) :=
    isCompact_Icc.induction_on (p := fun A => ∀ᶠ n in atTop, Disjoint A (T (φ n) : Set ℝ))
      (.of_forall fun _ => empty_disjoint _)
      (fun A A' hA hA' => hA'.mono fun n hn => hn.mono_left hA)
      (fun A A' hA hA' => (hA.and hA').mono fun n hn => hn.1.union_left hn.2)
      fun t ht => let ⟨U, hU, hUev⟩ := hout t ht; ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUev⟩
  -- one step
  have hstep : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |a - b| < δ →
      IsMatched e (ε / N) (W (a, s)) (W (b, s)) := fun a ha b hb hab => by
    have hp : (a, s) ∈ closedStrip := ⟨ha, mem_univ _⟩
    have hq : (b, s) ∈ closedStrip := ⟨hb, mem_univ _⟩
    refine (isClosed_setOf_isMatched (e := e) he.continuous (ε / N)).mem_of_tendsto
      (((h.tendsto_point hp).comp hφ.tendsto_atTop).prodMk_nhds
        ((h.tendsto_point hq).comp hφ.tendsto_atTop)) (hev.mono fun n hn => ?_)
    refine hT (φ n) (a, s) hp (fun t ht => ?_) (b, s) hq
      (by simpa [Prod.dist_eq, Real.dist_eq] using hab)
    by_contra! hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    exact disjoint_left.1 hn ⟨by linarith, by linarith⟩ ht
  -- a chain of `N` steps
  intro a ha b hb
  set c : ℕ → ℝ := fun i => a + (i / N : ℝ) * (b - a)
  have hcI : ∀ i ≤ N, c i ∈ Icc (0 : ℝ) 1 := fun i hi => by
    have h1 : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0).2 (Nat.cast_le.2 hi)⟩
    exact (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hb h1
  have hcd : ∀ i, |c i - c (i + 1)| < δ := fun i => by
    rw [show c i - c (i + 1) = (a - b) / N by simp only [c]; push_cast; field_simp; ring,
      abs_div, abs_of_pos hN0, div_lt_iff₀ hN0]
    have h1 : |a - b| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
    have h2 : 1 < δ * N := by rw [div_lt_iff₀ hδ] at hN; linarith
    linarith
  have key : ∀ i ≤ N, IsMatched e (i * (ε / N)) (W (c 0, s)) (W (c i, s)) := fun i hi => by
    induction i with
    | zero => exact IsMatched.refl (by simp) _
    | succ i ih =>
      rw [Nat.cast_succ, add_one_mul]
      exact (ih (by omega)).trans (hstep _ (hcI i (by omega)) _ (hcI _ hi) (hcd i))
  have := key N le_rfl
  rwa [mul_div_cancel₀ ε hN0.ne', show c 0 = a by simp [c],
    show c N = b by simp [c, div_self hN0.ne']] at this

/-- **The ends are generators.**  Along a filter of heights tending to infinity with small
connected sets the limit converges, uniformly across the strip, to a generator. -/
theorem exists_end
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) {l : Filter ℝ} [l.NeBot]
    (hl : ∀ R : ℝ, ∀ᶠ s in l, R ≤ |s|)
    (hconn : ∀ t ∈ l, ∃ t' ∈ l, t' ⊆ t ∧ IsPreconnected t') :
    ∃ (y : H.Generator) (Q : SymmetricProductSpace H.Surface H.genus),
      (SymmetricProductSpace.points Q).Nodup ∧
      (∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ y.1) ∧
      Tendsto W (comap Prod.snd l ⊓ 𝓟 closedStrip) (𝓝 Q) := by
  classical
  obtain ⟨hcl, hcov, huniq⟩ := alphaPiece_spec H
  set L := comap Prod.snd l ⊓ 𝓟 closedStrip
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : L.NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨t, ht, htU⟩ := mem_comap.1 hU
    obtain ⟨s, hs⟩ := Filter.nonempty_of_mem ht
    exact ⟨(0, s), htU (show (0, s).2 ∈ t from hs), by simp, mem_univ _⟩
  -- a limit value lies on both edges
  have hprops : ∀ (u : Filter (ℝ × ℝ)), u ≤ L → ∀ Q, Tendsto W u (𝓝 Q) →
      Tendsto (fun p => W (0, p.2)) u (𝓝 Q) ∧ Tendsto (fun p => W (1, p.2)) u (𝓝 Q) :=
    fun u hu Q hQ => by
    have key : ∀ c ∈ Icc (0 : ℝ) 1, Tendsto (fun p => W (c, p.2)) u (𝓝 Q) := fun c hc => by
      refine tendsto_of_isMatched he.continuous hinj hQ fun ε hε => ?_
      obtain ⟨R, hR⟩ := h.exists_matched_far hg hJ he hinj hε
      exact Eventually.filter_mono hu (mem_inf_of_inter (preimage_mem_comap (hl R))
        (mem_principal_self _) fun p hp => hR p.2 hp.1 p.1 hp.2.1 c hc)
    exact ⟨key 0 (by simp), key 1 (by simp)⟩
  -- such a value is a generator
  have hgen : ∀ (u : Filter (ℝ × ℝ)) [u.NeBot], u ≤ L → ∀ Q, Tendsto W u (𝓝 Q) →
      ∃ y : H.Generator, (SymmetricProductSpace.points Q).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ y.1 := by
    intro u _ hu Q hQ
    obtain ⟨h0, h1⟩ := hprops u hu Q hQ
    have hopen : ∀ C : Set H.Surface, IsClosed C →
        IsOpen {s : SymmetricProductSpace H.Surface H.genus |
          ∀ a ∈ SymmetricProductSpace.points s, a ∈ Cᶜ} := fun C hC =>
      SymmetricProductSpace.isOpen_setOf_forall_mem hC.isOpen_compl
    have hex : ∀ (f : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus), Tendsto f u (𝓝 Q) →
        ∀ C, IsClosed C → (∀ p, ∃ a ∈ SymmetricProductSpace.points (f p), a ∈ C) →
        ∃ a ∈ SymmetricProductSpace.points Q, a ∈ C := fun f hf C hC hall => by
      by_contra hno
      obtain ⟨p, hp⟩ := (hf.eventually ((hopen C hC).mem_nhds
        (show Q ∈ {s | ∀ a ∈ SymmetricProductSpace.points s, a ∈ Cᶜ} from
          fun a ha haC => hno ⟨a, ha, haC⟩))).exists
      obtain ⟨a, ha, haC⟩ := hall p
      exact hp a ha haC
    have hbeta : ∀ j, ∃ a ∈ SymmetricProductSpace.points Q, a ∈ range (H.beta j) := fun j =>
      hex _ h0 _ (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
        fun p => h.exists_mem_beta p.2 j
    have halpha : ∀ i, ∃ a ∈ SymmetricProductSpace.points Q, a ∈ range (H.alpha i) := fun i =>
      hex _ h1 _ (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed
        fun p => h.exists_mem_alpha p.2 i
    obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective Q
    have hα : ∀ i, P i ∈ H.alphaSet := fun i => by
      by_contra hi
      set Ω : Set (Fin H.genus → H.Surface) := {Q | Q i ∈ H.alphaSetᶜ}
      obtain ⟨p, Q', hQ', hpQ⟩ := (h1.eventually ((SymmetricProductSpace.isOpenMap_mk _
        ((DomainFiniteness.isClosed_alphaSet H).isOpen_compl.preimage
          (continuous_apply (A := fun _ : Fin H.genus => H.Surface) i) : IsOpen Ω)).mem_nhds
        ⟨P, hi, rfl⟩)).exists
      exact hQ' (h.mem_alphaSet p.2 (hpQ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩))
    choose b hb hbj using hbeta
    choose f hf using fun j => SymmetricProductSpace.mem_points_mk.1 (hb j)
    have hfinj : Function.Injective f := fun j j' e' => by
      by_contra hne
      exact disjoint_left.1 (H.circle_spec.2.2.1 hne) (hbj j)
        (by rw [← hf j, e', hf j']; exact hbj j')
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hfinj
    have hβ : ∀ i, ∃ j, P i ∈ range (H.beta j) ∧ f j = i := fun i => by
      obtain ⟨j, rfl⟩ := hfsurj i
      exact ⟨j, hf j ▸ hbj j, rfl⟩
    have hPinj : Function.Injective P := fun i i' e' => by
      obtain ⟨j, hj, rfl⟩ := hβ i
      obtain ⟨j', hj', rfl⟩ := hβ i'
      by_contra hne
      exact disjoint_left.1 (H.circle_spec.2.2.1 fun e'' => hne (congrArg f e'')) hj (e' ▸ hj')
    have hne : ∀ i, P i ≠ H.puncture := fun i e' => by
      obtain ⟨j, hj, -⟩ := hβ i
      exact puncture_notMem_betaSet H (mem_iUnion.2 ⟨j, e' ▸ hj⟩)
    have hpiece : ∀ a, {i | P i ∈ alphaPiece H a ∧ P i ≠ H.puncture}.Subsingleton := by
      intro a i hi j hj
      by_contra hij
      set O : Set H.Surface := (({H.puncture} : Set H.Surface) ∪
        ⋃ c ∈ {c | c ≠ a}, alphaPiece H c)ᶜ
      have hO : IsOpen O := (isClosed_singleton.union
        ((toFinite {c | c ≠ a}).isClosed_biUnion fun c _ => hcl c)).isOpen_compl
      have hPO : ∀ l, P l ∈ alphaPiece H a → P l ∈ O := by
        rintro l hl (e' | e')
        · exact hne l e'
        · obtain ⟨c, hc, hm⟩ := mem_iUnion₂.1 e'
          exact hc (huniq c a _ hm hl (hne l))
      set Ω : Set (Fin H.genus → H.Surface) := {Q | Q i ∈ O ∧ Q j ∈ O}
      obtain ⟨p, Q', ⟨hQi, hQj⟩, hpQ⟩ := (h1.eventually ((SymmetricProductSpace.isOpenMap_mk _
        ((hO.preimage (continuous_apply (A := fun _ : Fin H.genus => H.Surface) i)).inter
          (hO.preimage (continuous_apply (A := fun _ : Fin H.genus => H.Surface) j)) :
            IsOpen Ω)).mem_nhds ⟨P, ⟨hPO i hi.1, hPO j hj.1⟩, rfl⟩)).exists
      have hin : ∀ l, Q' l ∈ O → Q' l ∈ alphaPiece H a ∧ Q' l ≠ H.puncture := fun l hl => by
        have hne' : Q' l ≠ H.puncture := fun e' => hl (.inl e')
        obtain ⟨c, hc⟩ := hcov _ (h.mem_alphaSet p.2
          (hpQ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨l, rfl⟩)) hne'
        by_cases hca : c = a
        · exact ⟨hca ▸ hc, hne'⟩
        · exact absurd (mem_biUnion (show c ∈ {c | c ≠ a} from hca) hc) fun h' => hl (.inr h')
      exact hij (h.subsingleton_piece hpQ a (hin i hQi) (hin j hQj))
    refine ⟨⟨range P, range_subset_iff.2 fun i => ⟨⟨hα i, hne i⟩, ?_⟩, fun j => ?_, fun i => ?_,
      fun i => ?_⟩, SymmetricProductSpace.nodup_points_mk.2 hPinj,
      fun a => SymmetricProductSpace.mem_points_mk⟩
    · obtain ⟨j, hj, -⟩ := hβ i
      exact mem_iUnion.2 ⟨j, hj⟩
    · refine ⟨P (f j), ⟨mem_range_self _, hf j ▸ hbj j⟩, ?_⟩
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      obtain ⟨j', hj', rfl⟩ := hβ i
      by_contra hne'
      exact disjoint_left.1 (H.circle_spec.2.2.1 fun e'' => hne' (congrArg (P ∘ f) e'')) hj' hi
    · obtain ⟨a, ha, hai⟩ := halpha i
      obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
      refine ⟨P l, ⟨mem_range_self _, hai⟩, ?_⟩
      rintro _ ⟨⟨l', rfl⟩, hl'⟩
      exact congrArg P (hpiece (.inl i) ⟨hl', hne l'⟩ ⟨hai, hne l⟩)
    · rintro _ ⟨⟨l, rfl⟩, hl⟩ _ ⟨⟨l', rfl⟩, hl'⟩
      exact congrArg P (hpiece (.inr i) ⟨hl, hne l⟩ ⟨hl', hne l'⟩)
  -- the possible values are finitely many
  set F : Set (SymmetricProductSpace H.Surface H.genus) :=
    {Q | ∀ a ∈ SymmetricProductSpace.points Q, a ∈ H.alphaSet ∩ H.betaSet}
  have hF : F.Finite := by
    refine ((Set.Finite.pi fun _ : Fin H.genus => finite_crossings H).image
      SymmetricProductSpace.mk).subset fun Q hQ => ?_
    obtain ⟨P, rfl⟩ := SymmetricProductSpace.mk_surjective Q
    exact ⟨P, fun i _ => hQ _ (SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩), rfl⟩
  have hvalue : ∀ u : Ultrafilter (ℝ × ℝ), (u : Filter (ℝ × ℝ)) ≤ L → ∀ Q, Tendsto W u (𝓝 Q) →
      Q ∈ F := fun u hu Q hQ a ha => by
    obtain ⟨y, -, hy⟩ := hgen u hu Q hQ
    exact ⟨(y.2.1 ((hy a).1 ha)).1.1, (y.2.1 ((hy a).1 ha)).2⟩
  obtain ⟨N, hN, hdisj⟩ := hF.t2_separation
  have hev : ∀ᶠ p in L, W p ∈ ⋃ Q ∈ F, N Q := by
    by_contra hno
    rw [Filter.not_eventually] at hno
    have : (L ⊓ 𝓟 {p | W p ∉ ⋃ Q ∈ F, N Q}).NeBot := frequently_iff_neBot.1 hno
    obtain ⟨u, hu⟩ := Ultrafilter.exists_le (L ⊓ 𝓟 {p | W p ∉ ⋃ Q ∈ F, N Q})
    obtain ⟨Q, -, hQ⟩ := (isCompact_univ (X := SymmetricProductSpace H.Surface H.genus))
      |>.ultrafilter_le_nhds (u.map W) (by simp)
    have hQF := hvalue u (hu.trans inf_le_left) Q hQ
    have hbad : ∀ᶠ p in (u : Filter (ℝ × ℝ)), W p ∉ ⋃ Q ∈ F, N Q :=
      (hu.trans inf_le_right) (mem_principal_self _)
    obtain ⟨p, hp1, hp2⟩ :=
      (hbad.and (Tendsto.eventually hQ ((hN Q).2.mem_nhds (hN Q).1))).exists
    exact hp1 (mem_biUnion hQF hp2)
  obtain ⟨t, ht, htW⟩ : ∃ t ∈ l, ∀ s ∈ t, ∀ a ∈ Icc (0 : ℝ) 1, W (a, s) ∈ ⋃ Q ∈ F, N Q := by
    obtain ⟨t, ht, htW⟩ := mem_comap.1 (mem_inf_principal.1 hev)
    exact ⟨t, ht, fun s hs a ha => htW (show ((a, s) : ℝ × ℝ).2 ∈ t from hs) ⟨ha, mem_univ _⟩⟩
  obtain ⟨t', ht', ht't, htc⟩ := hconn t ht
  obtain ⟨s₀, hs₀⟩ := Filter.nonempty_of_mem ht'
  obtain ⟨Q₀, hQ₀, hmem₀⟩ := mem_iUnion₂.1 (htW s₀ (ht't hs₀) 0 (by simp))
  have himg : IsPreconnected (W '' (Icc (0 : ℝ) 1 ×ˢ t')) := (isPreconnected_Icc.prod htc).image _
    (h.continuousOn.mono (prod_mono le_rfl (subset_univ _)))
  have hone : W '' (Icc (0 : ℝ) 1 ×ˢ t') ⊆ N Q₀ := by
    refine himg.subset_left_of_subset_union (hN Q₀).2 (v := ⋃ Q ∈ F \ {Q₀}, N Q)
      (isOpen_biUnion fun Q _ => (hN Q).2) (disjoint_iUnion₂_right.2 fun Q hQ =>
        hdisj hQ₀ hQ.1 fun e' => hQ.2 e'.symm) ?_ ⟨_, ⟨(0, s₀), ⟨by simp, hs₀⟩, rfl⟩, hmem₀⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Q, hQ, hpQ⟩ := mem_iUnion₂.1 (htW p.2 (ht't hp.2) p.1 hp.1)
    by_cases hQQ : Q = Q₀
    · exact .inl (hQQ ▸ hpQ)
    · exact .inr (mem_biUnion ⟨hQ, hQQ⟩ hpQ)
  have hevN : ∀ᶠ p in L, W p ∈ N Q₀ := mem_inf_of_inter (preimage_mem_comap ht')
    (mem_principal_self _) fun p hp => hone ⟨p, ⟨hp.2.1, hp.1⟩, rfl⟩
  have hlim : Tendsto W L (𝓝 Q₀) := (tendsto_iff_ultrafilter W L (𝓝 Q₀)).2 fun u hu => by
    obtain ⟨Q, -, hQ⟩ := (isCompact_univ (X := SymmetricProductSpace H.Surface H.genus))
      |>.ultrafilter_le_nhds (u.map W) (by simp)
    suffices Q = Q₀ from this ▸ hQ
    by_contra hne
    have hevu : ∀ᶠ p in (u : Filter (ℝ × ℝ)), W p ∈ N Q₀ := hu hevN
    obtain ⟨p, hp1, hp2⟩ :=
      (hevu.and (Tendsto.eventually hQ ((hN Q).2.mem_nhds (hN Q).1))).exists
    exact disjoint_left.1 (hdisj (hvalue u hu Q hQ) hQ₀ hne) hp2 hp1
  obtain ⟨y, hy1, hy2⟩ := hgen L le_rfl Q₀ hlim
  exact ⟨y, Q₀, hy1, hy2, hlim⟩

end IsLimitMap

end BorderedFloer.Strips

end
