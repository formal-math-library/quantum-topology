/-
Sequences of tautological maps of curves break into levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelLimits
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.Topology.FinsetClusters

/-!
# Levels

A sequence of tautological maps of curves with bounded multiplicities and few coincidences has a
subsequence that converges to a chain: near finitely many heights drifting apart its translates
converge to non-constant limits, and in between its tuples are uniformly near tuples of crossings.
The heights are the fewest that leave all other tuples in a fixed neighbourhood of the crossings;
a moving height at which the tuples left a smaller neighbourhood would carry a constant limit.

## Main definitions

* `BorderedFloer.Strips.IsLevelSystem`: the chain with its limits.

## Main results

* `BorderedFloer.Strips.exists_gap_radius`: between the levels the tuples are near the crossings.
* `BorderedFloer.Strips.exists_levelSystem`: the levels exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M N : ℕ} {V : Set H.Surface} {x y : H.Generator}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}

variable (H) in
/-- The maps `w n`, read by `e`, converge to the chain of the maps `W i` through the tuples of
crossings `Q j` from the tuple of `x` to that of `y`, and the `W i` are non-constant limits of the
translates by the heights `c n i`, with exceptional points `B i`. -/
structure IsLevelSystem (J : H.StructureFamily) (M : ℕ)
    (e : SymmetricProductSpace H.Surface H.genus → G) (x y : H.Generator)
    (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) {m : ℕ}
    (Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus)
    (W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Fin m → Set ℂ)
    (c : ℕ → Fin m → ℝ) : Prop where
  /-- The convergence to the chain. -/
  chain : IsChainLimit (fun n z => e (stripForm (w n) z)) m (e ∘ Q) (fun i z => e (W i z)) c
  /-- The levels are limits of translates. -/
  limit : ∀ i, IsLimitMap H J M (fun n => FloerAnalysis.translate (c n i) (w n)) (W i) (B i)
  /-- They are not constant. -/
  nontrivial : ∀ i, ∃ p ∈ closedStrip, W i p ≠ Q i.castSucc
  /-- The tuples between them are those of generators. -/
  generator : ∀ j, (SymmetricProductSpace.points (Q j)).Nodup ∧
    ∃ z : H.Generator, ∀ a, a ∈ SymmetricProductSpace.points (Q j) ↔ a ∈ z.1
  /-- The chain runs from `x`. -/
  bottom : ∀ a, a ∈ SymmetricProductSpace.points (Q 0) ↔ a ∈ x.1
  /-- The chain runs to `y`. -/
  top : ∀ a, a ∈ SymmetricProductSpace.points (Q (Fin.last m)) ↔ a ∈ y.1

/-- **Between the levels.**  If late tuples in a gap between moving heights are in a neighbourhood
in the closure of which limits are constant and that separates `Q'` from the other tuples of
crossings, they are near `Q'` far from the heights. -/
theorem exists_gap_radius
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {O U : Set (SymmetricProductSpace H.Surface H.genus)}
    (hconst : ∀ (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ),
      IsLimitMap H J M w W B → (∀ p ∈ closedStrip, W p ∈ closure O) →
      ∃ Q ∈ crossingTuples H, ∀ p ∈ closedStrip, W p = Q)
    (hw : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n))
    (hB : ∀ n, HasFewCoincidences H N (w n)) {m : ℕ} (c : ℕ → Fin m → ℝ) (R₀ : ℝ) (j : Fin (m + 1))
    {Q' : SymmetricProductSpace H.Surface H.genus}
    (hsep : ∀ Q ∈ crossingTuples H, Q ∈ closure U → Q = Q')
    (hgap : ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      (∀ i : Fin m, i.castSucc < j → c n i + R₀ ≤ p.2) →
      (∀ i : Fin m, j ≤ i.castSucc → p.2 ≤ c n i - R₀) → stripForm (w n) p ∈ U ∩ O)
    {O' : Set (SymmetricProductSpace H.Surface H.genus)} (hO' : O' ∈ 𝓝 Q') :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      (∀ i : Fin m, i.castSucc < j → c n i + R ≤ p.2) →
      (∀ i : Fin m, j ≤ i.castSucc → p.2 ≤ c n i - R) → stripForm (w n) p ∈ O' := by
  by_contra hno
  simp only [not_exists] at hno
  -- points ever deeper in the gap outside the neighbourhood
  have hfreq : ∀ l : ℕ, ∃ᶠ n in atTop, ∃ p ∈ closedStrip,
      (∀ i : Fin m, i.castSucc < j → c n i + l ≤ p.2) ∧
      (∀ i : Fin m, j ≤ i.castSucc → p.2 ≤ c n i - l) ∧ stripForm (w n) p ∉ O' := fun l => by
    refine (not_eventually.1 (hno l)).mono fun n hn => ?_
    simp only [not_forall] at hn
    obtain ⟨p, hp, h1, h2, h3⟩ := hn
    exact ⟨p, hp, h1, h2, h3⟩
  obtain ⟨φ, hφ, hφp⟩ := extraction_forall_of_frequently hfreq
  choose p hp h1 h2 h3 using hφp
  obtain ⟨a, ha, ψ, hψ, hψa⟩ := isCompact_Icc.tendsto_subseq fun l => (hp l).1
  obtain ⟨χ, W, B, hχ, -, hlim⟩ := exists_isLimitMap hJ (M := M) (N := N)
    (w := fun l => FloerAnalysis.translate (p (ψ l)).2 (w (φ (ψ l))))
    (fun l => by
      obtain ⟨x, y, ρs, h⟩ := hw (φ (ψ l))
      exact ⟨x, y, ρs, h.translate _⟩)
    fun l => (hB (φ (ψ l))).translate _
  -- the tuples about these points are eventually in the gap
  have hin : ∀ q ∈ closedStrip, W q ∈ closure (U ∩ O) := fun q hq => by
    refine mem_closure_of_tendsto (hlim.tendsto_point hq) ?_
    have hl : Tendsto (fun l => (ψ (χ l) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hψ.comp hχ).tendsto_atTop
    filter_upwards [((hφ.comp (hψ.comp hχ)).tendsto_atTop).eventually hgap,
      hl.eventually (eventually_ge_atTop (R₀ + |q.2|))] with l hl hlR
    rw [stripForm_translate_apply _ _ hq]
    refine hl (q.1, q.2 + (p (ψ (χ l))).2) ⟨hq.1, mem_univ _⟩ (fun i hi => ?_) fun i hi => ?_
    · have := h1 (ψ (χ l)) i hi
      simp only [Function.comp_apply] at this ⊢
      linarith [neg_abs_le q.2]
    · have := h2 (ψ (χ l)) i hi
      simp only [Function.comp_apply] at this ⊢
      linarith [le_abs_self q.2]
  obtain ⟨Q, hQ, hWQ⟩ := hconst _ W B hlim fun q hq => closure_mono inter_subset_right (hin q hq)
  have ha' : ((a, (0 : ℝ)) : ℝ × ℝ) ∈ closedStrip := ⟨ha, mem_univ _⟩
  obtain rfl : Q = Q' :=
    hsep Q hQ (closure_mono inter_subset_left (hWQ _ ha' ▸ hin _ ha'))
  have hpt : Tendsto (fun l : ℕ => (l, ((p (ψ (χ l))).1, (0 : ℝ)))) atTop
      (atTop ×ˢ 𝓝[closedStrip] (a, 0)) :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
      ⟨(hψa.comp hχ.tendsto_atTop).prodMk_nhds tendsto_const_nhds,
        .of_forall fun l => ⟨(hp _).1, mem_univ _⟩⟩)
  have hconv := Filter.Tendsto.comp (hlim.tendsto _ ha') hpt
  rw [hWQ _ ha'] at hconv
  simp only [Function.comp_def] at hconv
  obtain ⟨l, hl⟩ := (hconv.eventually hO').exists
  have hl' : stripForm (FloerAnalysis.translate (p (ψ (χ l))).2 (w (φ (ψ (χ l)))))
      ((p (ψ (χ l))).1, 0) ∈ O' := hl
  rw [stripForm_translate_apply _ _ (p := ((p (ψ (χ l))).1, 0)) ⟨(hp _).1, mem_univ _⟩,
    zero_add] at hl'
  exact h3 _ hl'

/-- The translates converge to the limit uniformly on compact sets. -/
theorem eventually_dist_lt {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}
    (h : IsLimitMap H J M w W B) (he : Continuous e) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ closedStrip) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ C, dist (e (stripForm (w n) p)) (e (W p)) < ε := by
  refine hC.induction_on
    (p := fun A => ∀ᶠ n in atTop, ∀ p ∈ A, dist (e (stripForm (w n) p)) (e (W p)) < ε)
    (.of_forall fun n p hp => hp.elim) (fun A A' hA h' => h'.mono fun n hn p hp => hn p (hA hp))
    (fun A A' h1 h2 => (h1.and h2).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p hp => ?_
  have hball : e ⁻¹' ball (e (W p)) (ε / 2) ∈ 𝓝 (W p) :=
    he.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
  obtain ⟨P, hP, P', hP', hPP⟩ :=
    eventually_prod_iff.1 ((h.tendsto p (hCs hp)).eventually hball)
  refine ⟨{q | P' q} ∩ W ⁻¹' (e ⁻¹' ball (e (W p)) (ε / 2)),
    inter_mem (nhdsWithin_mono p hCs hP')
      (((h.continuousOn p (hCs hp)).mono hCs).preimage_mem_nhdsWithin hball),
    hP.mono fun n hn q hq => ?_⟩
  have h1 := hPP hn hq.1
  have h2 := hq.2
  simp only [mem_preimage, mem_ball] at h1 h2
  linarith [dist_triangle_right (e (stripForm (w n) q)) (e (W q)) (e (W p))]

/-- **Levels exist.**  A sequence of tautological maps of curves between two generators with
bounded multiplicities and few coincidences has a subsequence with a level system. -/
theorem exists_levelSystem
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) (he : Continuous e)
    (hw : ∀ n, ∃ ρs, IsCurveMap H J x y ρs M (w n)) (hB : ∀ n, HasFewCoincidences H N (w n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (m : ℕ)
      (Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus)
      (W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Fin m → Set ℂ)
      (c : ℕ → Fin m → ℝ), IsLevelSystem H J M e x y (fun n => w (φ n)) Q W B c ∧
        ∀ i, (B i).ncard ≤ N := by
  classical
  have hw' : ∀ n, ∃ x y ρs, IsCurveMap H J x y ρs M (w n) := fun n => ⟨x, y, hw n⟩
  -- a neighbourhood of the crossings in pieces
  obtain ⟨O₁, hO₁, hFO₁, hconst⟩ := exists_constancy_nhd H
  obtain ⟨U, hU, hUd⟩ := (finite_crossingTuples H).t2_separation
  set O₀ := O₁ ∩ ⋃ Q ∈ crossingTuples H, U Q
  have hO₀ : IsOpen O₀ := hO₁.inter (isOpen_biUnion fun Q _ => (hU Q).2)
  have hFO₀ : crossingTuples H ⊆ O₀ := fun Q hQ => ⟨hFO₁ hQ, mem_biUnion hQ (hU Q).1⟩
  have hUeq : ∀ {Q Q' a}, Q ∈ crossingTuples H → Q' ∈ crossingTuples H → a ∈ U Q → a ∈ U Q' →
      Q = Q' := fun hQ hQ' ha ha' => by_contra fun hne => disjoint_left.1 (hUd hQ hQ' hne) ha ha'
  obtain ⟨K, hK⟩ := exists_quiet_cells hJ M hO₀ hFO₀
  choose T hTK hT using fun n => (hw n).elim fun ρs h => hK x y ρs (w n) h
  -- the fewest heights
  let P : ℕ → Prop := fun m => ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (c : ℕ → Fin m → ℝ) (R : ℝ),
    (∀ i i', i < i' → Tendsto (fun n => c n i' - c n i) atTop atTop) ∧
    ∀ n, ∀ p ∈ closedStrip, (∀ i, R ≤ |p.2 - c n i|) → stripForm (w (φ n)) p ∈ O₀
  have hP : ∃ m, P m := by
    obtain ⟨φ, hφ, m, c, R, -, hc, hcR⟩ := FiniteSets.exists_clusters hTK
    refine ⟨m, φ, hφ, fun n i => c i n, R + 2, hc, fun n p hp hpc => hT _ p hp fun t ht => ?_⟩
    obtain ⟨i, hi⟩ := hcR n t ht
    linarith [hpc i, abs_sub_le p.2 t (c i n)]
  obtain ⟨m, hm, hmin⟩ : ∃ m, P m ∧ ∀ l < m, ¬P l :=
    ⟨Nat.find hP, Nat.find_spec hP, fun l hl => Nat.find_min hP hl⟩
  obtain ⟨φ₀, hφ₀, c₀, R₀, hc₀, hcell₀⟩ := hm
  obtain ⟨ψ, hψ, W, B, hWB⟩ := exists_translate_limits hJ (fun n => hw' (φ₀ n))
    (fun n => hB (φ₀ n)) c₀
  choose hBN hlim using hWB
  set φ := φ₀ ∘ ψ
  set c : ℕ → Fin m → ℝ := fun n => c₀ (ψ n)
  have hsep : ∀ i i', i < i' → Tendsto (fun n => c n i' - c n i) atTop atTop :=
    fun i i' h => (hc₀ i i' h).comp hψ.tendsto_atTop
  have hcell : ∀ n, ∀ p ∈ closedStrip, (∀ i, R₀ ≤ |p.2 - c n i|) →
      stripForm (w (φ n)) p ∈ O₀ := fun n => hcell₀ (ψ n)
  -- the ends of the levels and of the maps
  choose xW yW Qb Qt hgen hbot htop using fun i => (hlim i).exists_ends hJ
  choose Qx Qy hxy hxt hyt using fun n => (hw n).elim fun ρs h => h.exists_ends
  have hgenmem : ∀ {Q : SymmetricProductSpace H.Surface H.genus} {z : H.Generator},
      (∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ z.1) → Q ∈ crossingTuples H :=
    fun hQ => mem_crossingTuples hQ
  set Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus := Fin.cases (Qx (φ 0)) Qt
  have hQ : ∀ j, (SymmetricProductSpace.points (Q j)).Nodup ∧
      ∃ z : H.Generator, ∀ a, a ∈ SymmetricProductSpace.points (Q j) ↔ a ∈ z.1 := by
    intro j
    induction j using Fin.cases with
    | zero => exact ⟨(hxy _).1.1, x, (hxy _).1.2⟩
    | succ i => exact ⟨(hgen i).2.1, yW i, (hgen i).2.2⟩
  have hQF : ∀ j, Q j ∈ crossingTuples H := fun j => (hQ j).2.elim fun z hz => hgenmem hz
  have htuple : ∀ {s s' : SymmetricProductSpace H.Surface H.genus} {z : Set H.Surface},
      (SymmetricProductSpace.points s).Nodup ∧ (∀ a, a ∈ SymmetricProductSpace.points s ↔ a ∈ z) →
      (SymmetricProductSpace.points s').Nodup ∧
        (∀ a, a ∈ SymmetricProductSpace.points s' ↔ a ∈ z) → s = s' := fun h h' =>
    SymmetricProductSpace.ext ((h.1.ext h'.1).2 fun a => (h.2 a).trans (h'.2 a).symm)
  -- the gaps
  set gap : ℕ → Fin (m + 1) → Set ℝ := fun n j => {t | (∀ i : Fin m, i.castSucc < j →
    c n i + R₀ ≤ t) ∧ ∀ i : Fin m, j ≤ i.castSucc → t ≤ c n i - R₀}
  have hone : ∀ n j t, t ∈ gap n j → ∀ Q' ∈ crossingTuples H,
      stripForm (w (φ n)) (0, t) ∈ U Q' → ∀ q ∈ closedStrip, q.2 ∈ gap n j →
        stripForm (w (φ n)) q ∈ U Q' ∩ O₁ := by
    intro n j t ht Q' hQ' htU q hq hqg
    have hconv : Convex ℝ (gap n j) := by
      refine convex_iff_ordConnected.2 ⟨fun a ha b hb s hs => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
      · linarith [ha.1 i hi, hs.1]
      · linarith [hb.2 i hi, hs.2]
    have hmem : ∀ q ∈ closedStrip, q.2 ∈ gap n j → stripForm (w (φ n)) q ∈ O₀ :=
      fun q hq hqg => hcell n q hq fun i => by
        rcases lt_or_ge i.castSucc j with hi | hi
        · exact (le_sub_iff_add_le'.2 (hqg.1 i hi)).trans (le_abs_self _)
        · exact (le_sub_comm.1 (hqg.2 i hi)).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    have himg : IsPreconnected (stripForm (w (φ n)) '' (Icc (0 : ℝ) 1 ×ˢ gap n j)) :=
      (isPreconnected_Icc.prod hconv.isPreconnected).image _
        ((StripDisc.continuousOn_stripForm _).mono (prod_mono le_rfl (subset_univ _)))
    refine ⟨?_, (hmem q hq hqg).1⟩
    refine himg.subset_left_of_subset_union (hU Q').2
      (v := ⋃ Q'' ∈ crossingTuples H \ {Q'}, U Q'') (isOpen_biUnion fun Q'' _ => (hU Q'').2)
      (disjoint_iUnion₂_right.2 fun Q'' h => hUd hQ' h.1 fun e' => h.2 e'.symm) ?_
      ⟨_, mem_image_of_mem _ (show ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ gap n j from ⟨by simp, ht⟩),
        htU⟩ (mem_image_of_mem _ (show q ∈ Icc (0 : ℝ) 1 ×ˢ gap n j from ⟨hq.1, hqg⟩))
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨Q'', hQ'', hrU⟩ := mem_iUnion₂.1 (hmem r ⟨hr.1, mem_univ _⟩ hr.2).2
    by_cases he' : Q'' = Q'
    · exact .inl (he' ▸ hrU)
    · exact .inr (mem_biUnion ⟨hQ'', he'⟩ hrU)
  have hbelow : ∀ n, ∀ᶠ t in atBot, t ∈ gap n 0 := fun n =>
    (eventually_all.2 fun i : Fin m => eventually_le_atBot (c n i - R₀)).mono fun t ht =>
      ⟨fun i hi => absurd hi (Fin.not_lt_zero _), fun i _ => ht i⟩
  have habove : ∀ n, ∀ᶠ t in atTop, t ∈ gap n (Fin.last m) := fun n =>
    (eventually_all.2 fun i : Fin m => eventually_ge_atTop (c n i + R₀)).mono fun t ht =>
      ⟨fun i _ => ht i, fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge⟩
  -- heights near a level
  have hnear : ∀ (i : Fin m) (s : ℝ), R₀ ≤ |s| → ∀ᶠ n in atTop,
      s + c n i ∈ gap n (if 0 ≤ s then i.succ else i.castSucc) := fun i s hs => by
    have h1 : ∀ᶠ n in atTop, ∀ i' : Fin m, (i' < i → c n i' + R₀ ≤ s + c n i) ∧
        (i < i' → s + c n i ≤ c n i' - R₀) := eventually_all.2 fun i' => by
      rcases lt_trichotomy i' i with h | h | h
      · filter_upwards [(hsep i' i h).eventually (eventually_ge_atTop (R₀ - s))] with n hn
        exact ⟨fun _ => by linarith, fun h' => absurd h' h.not_gt⟩
      · exact .of_forall fun n => ⟨fun h' => absurd h h'.ne, fun h' => absurd h h'.ne'⟩
      · filter_upwards [(hsep i i' h).eventually (eventually_ge_atTop (R₀ + s))] with n hn
        exact ⟨fun h' => absurd h' h.not_gt, fun _ => by linarith⟩
    filter_upwards [h1] with n hn
    split_ifs with h0
    · rw [abs_of_nonneg h0] at hs
      refine ⟨fun i' hi' => ?_, fun i' hi' => (hn i').2 (Fin.succ_le_castSucc_iff.1 hi')⟩
      rcases (Fin.castSucc_lt_succ_iff.1 hi').lt_or_eq with h | h
      · exact (hn i').1 h
      · subst h; linarith
    · rw [abs_of_neg (not_le.1 h0)] at hs
      refine ⟨fun i' hi' => (hn i').1 (Fin.castSucc_lt_castSucc_iff.1 hi'), fun i' hi' => ?_⟩
      rcases (Fin.castSucc_le_castSucc_iff.1 hi').lt_or_eq with h | h
      · exact (hn i').2 h
      · subst h; linarith
  -- a point of each gap in the right piece
  have hpt : ∀ j, ∀ᶠ n in atTop, ∃ t ∈ gap n j, stripForm (w (φ n)) (0, t) ∈ U (Q j) := by
    intro j
    induction j using Fin.cases with
    | zero =>
      refine .of_forall fun n => ?_
      have hQx : Qx (φ n) = Q 0 := htuple (hxy (φ n)).1 (hxy (φ 0)).1
      obtain ⟨t, ht, htU⟩ := ((hbelow n).and ((hxt (φ n)).eventually
        ((hU (Qx (φ n))).2.mem_nhds (hU _).1))).exists
      exact ⟨t, ht, hQx ▸ htU⟩
    | succ i =>
      have h1 : Tendsto (fun t : ℝ => W i (0, t)) atTop (𝓝 (Qt i)) :=
        (htop i).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
          tendsto_principal.2 (.of_forall fun t => ⟨by simp, mem_univ _⟩)⟩)
      obtain ⟨s, hsU, hs⟩ := ((h1.eventually ((hU _).2.mem_nhds (hU _).1)).and
        (eventually_ge_atTop (max R₀ 0))).exists
      have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
      filter_upwards [hnear i s (((le_max_left _ _).trans hs).trans (le_abs_self s)),
        ((hlim i).tendsto_point (p := (0, s)) ⟨by simp, mem_univ _⟩).eventually
          ((hU _).2.mem_nhds hsU)] with n hn hnU
      rw [if_pos hs0] at hn
      rw [stripForm_translate_apply _ _ ⟨by simp, mem_univ _⟩] at hnU
      exact ⟨_, hn, hnU⟩
  have hgap : ∀ j, ∀ᶠ n in atTop, ∀ q ∈ closedStrip,
      (∀ i : Fin m, i.castSucc < j → c n i + R₀ ≤ q.2) →
      (∀ i : Fin m, j ≤ i.castSucc → q.2 ≤ c n i - R₀) →
      stripForm (w (φ n)) q ∈ U (Q j) ∩ O₁ := fun j =>
    (hpt j).mono fun n ⟨t, ht, htU⟩ q hq h1 h2 => hone n j t ht _ (hQF j) htU q hq ⟨h1, h2⟩
  have hsepU : ∀ j, ∀ Q' ∈ crossingTuples H, Q' ∈ closure (U (Q j)) → Q' = Q j :=
    fun j Q' hQ' hcl => by
      obtain ⟨a, ha, ha'⟩ := mem_closure_iff.1 hcl (U Q') (hU Q').2 (hU Q').1
      exact hUeq hQ' (hQF j) ha ha'
  have hrad : ∀ j, ∀ O' ∈ 𝓝 (Q j), ∃ R : ℝ, ∀ᶠ n in atTop, ∀ q ∈ closedStrip,
      (∀ i : Fin m, i.castSucc < j → c n i + R ≤ q.2) →
      (∀ i : Fin m, j ≤ i.castSucc → q.2 ≤ c n i - R) → stripForm (w (φ n)) q ∈ O' :=
    fun j O' hO' => exists_gap_radius hJ (fun w W B => hconst J V M w W B hJ hV hpV)
      (fun n => hw' (φ n)) (fun n => hB (φ n)) c R₀ j (hsepU j) (hgap j) hO'
  -- the lower end of each level
  have hb : ∀ i, Qb i = Q i.castSucc := fun i => by
    have h1 : Tendsto (fun t : ℝ => W i (0, t)) atBot (𝓝 (Qb i)) :=
      (hbot i).comp (tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id,
        tendsto_principal.2 (.of_forall fun t => ⟨by simp, mem_univ _⟩)⟩)
    obtain ⟨s, hsU, hs, hs0⟩ := ((h1.eventually ((hU _).2.mem_nhds (hU _).1)).and
      ((eventually_le_atBot (-|R₀|)).and (eventually_lt_atBot 0))).exists
    have hsR : R₀ ≤ |s| := by rw [abs_of_neg hs0]; linarith [le_abs_self R₀]
    obtain ⟨n, hn, hnU, hg⟩ := ((hnear i s hsR).and
      ((((hlim i).tendsto_point (p := (0, s)) ⟨by simp, mem_univ _⟩).eventually
        ((hU _).2.mem_nhds hsU)).and (hgap i.castSucc))).exists
    rw [if_neg hs0.not_ge] at hn
    rw [stripForm_translate_apply _ _ ⟨by simp, mem_univ _⟩] at hnU
    exact hUeq (hgenmem (hgen i).1.2) (hQF _) hnU
      (hg (0, s + c n i) ⟨by simp, mem_univ _⟩ hn.1 hn.2).1
  -- the upper end
  have ht : ∀ a, a ∈ SymmetricProductSpace.points (Q (Fin.last m)) ↔ a ∈ y.1 := by
    obtain ⟨n, hg⟩ := (hgap (Fin.last m)).exists
    obtain ⟨t, ht1, ht2⟩ := ((habove n).and ((hyt (φ n)).eventually
      ((hU (Qy (φ n))).2.mem_nhds (hU _).1))).exists
    rw [← hUeq (hgenmem (hxy (φ n)).2.2) (hQF _) ht2
      (hg (0, t) ⟨by simp, mem_univ _⟩ ht1.1 ht1.2).1]
    exact (hxy (φ n)).2.2
  refine ⟨φ, hφ₀.comp hψ, m, Q, W, B, c,
    ⟨⟨hsep, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_, fun ε hε => ?_⟩, hlim,
      fun i => ?_, hQ, (hxy _).1.2, ht⟩, hBN⟩
  · refine (eventually_dist_lt (hlim i) he (isCompact_Icc.prod (isCompact_Icc (a := -R) (b := R)))
      (prod_mono le_rfl (subset_univ _)) hε).mono fun n hn z hz => ?_
    have h1 := hn z hz
    rwa [stripForm_translate_apply _ _ ⟨hz.1, mem_univ _⟩] at h1
  · obtain ⟨t, ht', hsub⟩ := mem_comap.1 (mem_inf_principal.1
      (Metric.tendsto_nhds.1 ((he.tendsto _).comp (hbot i)) ε hε))
    obtain ⟨a, ha⟩ := mem_atBot_sets.1 ht'
    refine ⟨-a, fun z hz => ?_⟩
    rw [neg_neg] at hz
    have h1 : dist (e (W i z)) (e (Qb i)) < ε := hsub (ha z.2 hz.2) ⟨hz.1, mem_univ _⟩
    rwa [hb i] at h1
  · obtain ⟨t, ht', hsub⟩ := mem_comap.1 (mem_inf_principal.1
      (Metric.tendsto_nhds.1 ((he.tendsto _).comp (htop i)) ε hε))
    obtain ⟨a, ha⟩ := mem_atTop_sets.1 ht'
    exact ⟨a, fun z hz => show dist (e (W i z)) (e (Qt i)) < ε from
      hsub (ha z.2 hz.2) ⟨hz.1, mem_univ _⟩⟩
  · choose R hR using fun j => hrad j (e ⁻¹' ball (e (Q j)) ε)
      (he.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε))
    obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
    refine ⟨R', (eventually_all.2 hR).mono fun n hn j z hz h1 h2 => ?_⟩
    have hle := hR' (mem_range_self j)
    exact hn j z hz (fun i hi => by linarith [h1 i hi]) fun i hi => by linarith [h2 i hi]
  · -- a constant level is superfluous
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    set R₁ := max R₀ 0
    have hwin := (hlim i).eventually_forall_mem
      (isCompact_Icc.prod (isCompact_Icc (a := -R₁) (b := R₁))) (prod_mono le_rfl (subset_univ _))
      hO₀ fun p hp => by
        rw [hcon p ⟨hp.1, mem_univ _⟩]
        exact hFO₀ (hQF _)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hwin
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
    refine hmin l (lt_add_one l) ⟨fun n => φ (n₀ + n),
      (hφ₀.comp hψ).comp fun a b h => Nat.add_lt_add_left h n₀,
      fun n i' => c (n₀ + n) (i.succAbove i'), R₁, fun a b hab => ?_, fun n p hp hpc => ?_⟩
    · exact (hsep _ _ (i.strictMono_succAbove hab)).comp
        (tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id)
    by_cases hwi : |p.2 - c (n₀ + n) i| ≤ R₁
    · have h1 := hn₀ (n₀ + n) (Nat.le_add_right _ _) (p.1, p.2 - c (n₀ + n) i)
        ⟨hp.1, abs_le.1 hwi⟩
      rw [stripForm_translate_apply _ _ (p := (p.1, p.2 - c (n₀ + n) i)) ⟨hp.1, mem_univ _⟩,
        sub_add_cancel] at h1
      exact h1
    · refine hcell _ p hp fun i' => (le_max_left R₀ 0).trans ?_
      by_cases hi' : i' = i
      · exact hi' ▸ (not_le.1 hwi).le
      · obtain ⟨i'', rfl⟩ := Fin.exists_succAbove_eq hi'
        exact hpc i''

end BorderedFloer.Strips

end
