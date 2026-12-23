/-
Maps of the disc that are translates of two converging ones on two half strips.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedInjective
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedMap
import Canon.Lemmas.FloerAnalysis.CPT.ChainWinding

/-!
# Windings over a long neck

Let maps of the disc to a symmetric product agree below height `2` with translates by lengths going
to infinity of converging maps and above height `-2` with translates the other way of others, the
two limits meeting at one tuple.  Then they form a chain of two members, so late ones wind about a
point as often as the two limits together.

## Main results

* `BorderedFloer.Strips.eventually_forall_mem_of_tendsto_continuousMap`: converging maps are close
  everywhere.
* `BorderedFloer.Strips.eq_stripForm_of_eq_off_finite`: equal points over almost all of a part of
  the strip.
* `BorderedFloer.Strips.eventually_hasWindingAt_broken`: the windings add.
-/

open scoped Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- Converging maps of a compact locally compact space are uniformly close to their limit. -/
theorem eventually_forall_mem_of_tendsto_continuousMap {K S : Type*} [TopologicalSpace K]
    [TopologicalSpace S] [CompactSpace K] [T2Space K] {f : ℕ → C(K, S)} {g : C(K, S)}
    (h : Tendsto f atTop (𝓝 g)) {W : Set (S × S)} (hW : IsOpen W) (hd : ∀ a, (a, a) ∈ W) :
    ∀ᶠ n in atTop, ∀ z, (f n z, g z) ∈ W := by
  refine eventually_forall_of_compactSpace fun z => ?_
  have h1 : Tendsto (fun a : ℕ × K => (f a.1 a.2, g a.2)) (atTop ×ˢ 𝓝 z) (𝓝 (g z, g z)) :=
    (((continuous_eval.tendsto (g, z)).comp ((h.comp tendsto_fst).prodMk_nhds tendsto_snd)
      ).prodMk_nhds ((g.continuous.tendsto z).comp tendsto_snd))
  exact h1.eventually (hW.mem_nhds (hd _))

/-- Two maps of the disc whose strip forms agree off finitely many points of an open part of the
strip agree on its closure in the strip. -/
theorem eq_stripForm_of_eq_off_finite {S : Type*} [TopologicalSpace S] [T2Space S]
    {w w' : C(closedBall (0 : ℂ) 1, S)} {c : ℝ} {B : Set (ℝ × ℝ)} {I : Set ℝ} (hI : IsOpen I)
    (hB : B.Finite) (h : ∀ p ∉ B, p.1 ∈ Ioo (0 : ℝ) 1 → p.2 ∈ I →
      stripForm w p = stripForm w' (p.1, p.2 + c)) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ I) : stripForm w (σ, t) = stripForm w' (σ, t + c) := by
  set A : Set (ℝ × ℝ) := (Ioo (0 : ℝ) 1 ×ˢ I) \ B
  have hw : ContinuousOn (stripForm w) (Icc (0 : ℝ) 1 ×ˢ univ) := StripDisc.continuousOn_stripForm w
  have hw' : ContinuousOn (fun p : ℝ × ℝ => stripForm w' (p.1, p.2 + c))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (StripDisc.continuousOn_stripForm w').comp (by fun_prop) fun p hp => ⟨hp.1, mem_univ _⟩
  refine Set.EqOn.of_subset_closure (s := A) (t := Icc (0 : ℝ) 1 ×ˢ I)
    (fun p hp => h p hp.2 hp.1.1 hp.1.2) (hw.mono (prod_mono le_rfl (subset_univ _)))
    (hw'.mono (prod_mono le_rfl (subset_univ _)))
    (fun p hp => ⟨Ioo_subset_Icc_self hp.1.1, hp.1.2⟩) ?_
    (mk_mem_prod hσ ht)
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ I) := isOpen_Ioo.prod hI
  have hsub : Ioo (0 : ℝ) 1 ×ˢ I ⊆ closure A := fun p hp => by
    have hd : Dense Bᶜ := hB.countable.dense_compl ℝ
    exact hopen.inter_closure ⟨hp, hd p⟩
  refine subset_trans ?_ (closure_minimal hsub isClosed_closure)
  rw [closure_prod_eq, closure_Ioo (zero_ne_one (α := ℝ))]
  exact prod_mono le_rfl subset_closure

/-- Near an end of the strip a map of the disc is near its value there. -/
theorem exists_dist_stripForm_lt {S G : Type*} [TopologicalSpace S] [PseudoMetricSpace G]
    {e : S → G} (he : Continuous e) (w : C(closedBall (0 : ℂ) 1, S)) {ε : ℝ} (hε : 0 < ε) :
    (∃ R : ℝ, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → R ≤ p.2 →
      dist (e (stripForm w p)) (e (diskExtension w Complex.I)) < ε) ∧
    ∃ R : ℝ, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≤ -R →
      dist (e (stripForm w p)) (e (diskExtension w (-Complex.I))) < ε := by
  have key : ∀ c ∈ closedBall (0 : ℂ) 1, ∃ O ∈ 𝓝 c, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 →
      stripMap (Complex.equivRealProdCLM.symm p) ∈ O →
      dist (e (stripForm w p)) (e (diskExtension w c)) < ε := fun c hc => by
    obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (((he.tendsto _).comp (StripDisc.continuousOn_diskExtension (u := w) c hc)).eventually
        (ball_mem_nhds _ hε))
    refine ⟨O, hO, fun p hp hpO => ?_⟩
    rw [StripDisc.stripForm_eq]
    exact hsub ⟨hpO, StripDisc.stripMap_mem_closedBall (by
      rw [StripDisc.re_equivRealProdCLM_symm]; exact hp)⟩
  constructor
  · obtain ⟨O, hO, h⟩ := key Complex.I (by simp)
    obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_top hO
    exact ⟨R, fun p hp hpR => h p hp (hR _ (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hp)
      (by rw [StripDisc.im_equivRealProdCLM_symm]; exact hpR))⟩
  · obtain ⟨O, hO, h⟩ := key (-Complex.I) (by simp)
    obtain ⟨R, hR⟩ := StripDisc.exists_forall_stripMap_mem_bot hO
    exact ⟨R, fun p hp hpR => h p hp (hR _ (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hp)
      (by rw [StripDisc.im_equivRealProdCLM_symm]; linarith))⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
  {d : ℕ}
  {w wn₁ wn₂ : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {s : ℕ → ℝ} {a : S} {k₁ k₂ : ℤ}

/-- **The windings over a long neck add.** -/
theorem eventually_hasWindingAt_broken [SecondCountableTopology (SymmetricProductSpace S d)]
    (hs : Tendsto s atTop atTop) (h₁ : Tendsto wn₁ atTop (𝓝 w₁)) (h₂ : Tendsto wn₂ atTop (𝓝 w₂))
    (heq₁ : ∀ᶠ j in atTop, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t < (2 : ℝ),
      stripForm (w j) (σ, t) = stripForm (wn₁ j) (σ, t + s j))
    (heq₂ : ∀ᶠ j in atTop, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t > (-2 : ℝ),
      stripForm (w j) (σ, t) = stripForm (wn₂ j) (σ, t - s j))
    (hend : diskExtension w₁ Complex.I = diskExtension w₂ (-Complex.I))
    (ha₁ : a ∉ SymmetricProductSpace.points (diskExtension w₁ (-Complex.I)))
    (ha : a ∉ SymmetricProductSpace.points (diskExtension w₁ Complex.I))
    (ha₂ : a ∉ SymmetricProductSpace.points (diskExtension w₂ Complex.I))
    (hk₁ : HasWindingAt a w₁ k₁) (hk₂ : HasWindingAt a w₂ k₂) :
    ∀ᶠ j in atTop, HasWindingAt a (w j) (k₁ + k₂) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace S d) := TopologicalSpace.metrizableSpaceMetric _
  set e : SymmetricProductSpace S d → SymmetricProductSpace S d := id
  set Q : Fin 3 → SymmetricProductSpace S d := ![diskExtension w₁ (-Complex.I),
    diskExtension w₁ Complex.I, diskExtension w₂ Complex.I]
  -- uniform closeness, read on the strip
  have hclose : ∀ {f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {g}
      (_ : Tendsto f atTop (𝓝 g)) {ε : ℝ}, 0 < ε → ∀ᶠ j in atTop, ∀ p : ℝ × ℝ,
        p.1 ∈ Icc (0 : ℝ) 1 → dist (stripForm (f j) p) (stripForm g p) < ε :=
          fun {f g} hf ε hε => by
    filter_upwards [eventually_forall_mem_of_tendsto_continuousMap hf
      (W := {x | dist x.1 x.2 < ε}) (isOpen_lt continuous_dist continuous_const)
      (fun x => by simpa using hε)] with j hj p hp
    have hz := StripDisc.stripMap_mem_closedBall (w := Complex.equivRealProdCLM.symm p) (by
      rw [StripDisc.re_equivRealProdCLM_symm]; exact hp)
    rw [StripDisc.stripForm_eq, StripDisc.stripForm_eq, diskExtension, diskExtension, dif_pos hz,
      dif_pos hz]
    exact hj ⟨_, hz⟩
  have hchain : IsChainLimit (fun j p => e (stripForm (w j) p)) 2 (e ∘ Q)
      (fun i p => e (stripForm (![w₁, w₂] i) p)) fun j => ![-s j, s j] := by
    refine ⟨fun i j hij => ?_, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_,
      fun ε hε => ?_⟩
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simpa using hs.atTop_add_atTop hs
    · fin_cases i
      · filter_upwards [heq₁, hclose h₁ hε, hs.eventually_gt_atTop (R - 2)] with j he hc hj p hp
        show dist (stripForm (w j) (p.1, p.2 + -s j)) (stripForm w₁ p) < ε
        rw [he p.1 hp.1 _ (by linarith [hp.2.2]), neg_add_cancel_right]
        exact hc p hp.1
      · filter_upwards [heq₂, hclose h₂ hε, hs.eventually_gt_atTop (R - 2)] with j he hc hj p hp
        show dist (stripForm (w j) (p.1, p.2 + s j)) (stripForm w₂ p) < ε
        rw [he p.1 hp.1 _ (by linarith [hp.2.1]), add_sub_cancel_right]
        exact hc p hp.1
    · fin_cases i
      · obtain ⟨R, hR⟩ := (exists_dist_stripForm_lt (e := e) continuous_id w₁ hε).2
        exact ⟨R, fun p hp => hR p hp.1 hp.2⟩
      · obtain ⟨R, hR⟩ := (exists_dist_stripForm_lt (e := e) continuous_id w₂ hε).2
        refine ⟨R, fun p hp => ?_⟩
        show dist (stripForm w₂ p) (Q 1) < ε
        rw [show Q 1 = diskExtension w₂ (-Complex.I) from hend]
        exact hR p hp.1 hp.2
    · fin_cases i
      · obtain ⟨R, hR⟩ := (exists_dist_stripForm_lt (e := e) continuous_id w₁ hε).1
        exact ⟨R, fun p hp => hR p hp.1 hp.2⟩
      · obtain ⟨R, hR⟩ := (exists_dist_stripForm_lt (e := e) continuous_id w₂ hε).1
        exact ⟨R, fun p hp => hR p hp.1 hp.2⟩
    · obtain ⟨⟨A₁, hA₁⟩, B₁, hB₁⟩ :=
        exists_dist_stripForm_lt (e := e) continuous_id w₁ (half_pos hε)
      obtain ⟨⟨A₂, hA₂⟩, B₂, hB₂⟩ :=
        exists_dist_stripForm_lt (e := e) continuous_id w₂ (half_pos hε)
      set R := max (max A₁ B₁) (max A₂ B₂)
      have hR : A₁ ≤ R ∧ B₁ ≤ R ∧ A₂ ≤ R ∧ B₂ ≤ R :=
        ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
          (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
      replace hA₁ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → A₁ ≤ p.2 →
          dist (stripForm w₁ p) (Q 1) < ε / 2 := hA₁
      replace hB₁ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≤ -B₁ →
          dist (stripForm w₁ p) (Q 0) < ε / 2 := hB₁
      replace hA₂ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → A₂ ≤ p.2 →
          dist (stripForm w₂ p) (Q 2) < ε / 2 := hA₂
      replace hB₂ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ≤ -B₂ →
          dist (stripForm w₂ p) (diskExtension w₂ (-Complex.I)) < ε / 2 := hB₂
      refine ⟨R, ?_⟩
      filter_upwards [heq₁, heq₂, hclose h₁ (half_pos hε), hclose h₂ (half_pos hε),
        hs.eventually_gt_atTop |R|] with j he₁ he₂ hc₁ hc₂ hj i p hp hlo hhi
      have hRj := abs_lt.1 hj
      fin_cases i
      · have h0 : p.2 ≤ -s j - R := by simpa using hhi 0 le_rfl
        show dist (stripForm (w j) (p.1, p.2)) (Q 0) < ε
        rw [he₁ p.1 hp.1 _ (by linarith)]
        refine (dist_triangle _ (stripForm w₁ (p.1, p.2 + s j)) _).trans_lt ?_
        linarith [hc₁ (p.1, p.2 + s j) hp.1, hB₁ (p.1, p.2 + s j) hp.1 (by simp; linarith)]
      · have h0 : -s j + R ≤ p.2 := by simpa using hlo 0 (by decide)
        have h1 : p.2 ≤ s j - R := by simpa using hhi 1 le_rfl
        show dist (stripForm (w j) (p.1, p.2)) (Q 1) < ε
        rcases le_total p.2 0 with hp0 | hp0
        · rw [he₁ p.1 hp.1 _ (by linarith)]
          refine (dist_triangle _ (stripForm w₁ (p.1, p.2 + s j)) _).trans_lt ?_
          linarith [hc₁ (p.1, p.2 + s j) hp.1,
            hA₁ (p.1, p.2 + s j) hp.1 (by simp; linarith)]
        · rw [he₂ p.1 hp.1 _ (by linarith), show Q 1 = diskExtension w₂ (-Complex.I) from hend]
          refine (dist_triangle _ (stripForm w₂ (p.1, p.2 - s j)) _).trans_lt ?_
          linarith [hc₂ (p.1, p.2 - s j) hp.1,
            hB₂ (p.1, p.2 - s j) hp.1 (by simp; linarith)]
      · have h1 : s j + R ≤ p.2 := by simpa using hlo 1 (by decide)
        show dist (stripForm (w j) (p.1, p.2)) (Q 2) < ε
        rw [he₂ p.1 hp.1 _ (by linarith)]
        refine (dist_triangle _ (stripForm w₂ (p.1, p.2 - s j)) _).trans_lt ?_
        linarith [hc₂ (p.1, p.2 - s j) hp.1, hA₂ (p.1, p.2 - s j) hp.1 (by simp; linarith)]
  have h := hchain.eventually_hasWindingAt (a := a) continuous_id Function.injective_id
    (fun i => by fin_cases i <;> assumption) (k := ![k₁, k₂])
    (fun i => by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

end BorderedFloer.Strips
