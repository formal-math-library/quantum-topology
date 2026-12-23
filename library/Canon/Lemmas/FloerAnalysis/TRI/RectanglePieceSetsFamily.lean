/-
The pieces of rectangles as sequentially compact families over spaces of families.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieceSetsLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePieceSetsStructure

/-!
# The pieces of rectangles as compact families

Over a space of families over rectangles of nearly symmetric structures with jointly continuous
derivatives of all orders, read through a smooth map of the rectangles into themselves, the
rectangles of the heights from a fifth to `K` in the piece of level `K`, between any common points
of the tori, form a sequentially compact family.  The map is the identity for the families and
the turn for the turned ones.

## Main results

* `FloerAnalysis.MultiAnalyticData.isSeqCompactFamily_rectanglePieceSet`: compactness.
* `FloerAnalysis.MultiAnalyticData.isSeqCompactFamily_rectanglePieceSet_extendFamily`: compactness
  over the space of perturbed families.
-/

open Set Filter Metric Complex Topology
open HeegaardFloer (IsNearlySymmetricPathFor torus diskExtension)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- An extension of a perturbed family has smooth coefficients when the family has. -/
theorem contDiffOn_coefficients_extendFamily {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J₀ : RectangleFields S d} {a b : ℝ} (ha : 0 < a) (x₀ : SymmetricProductSpace S d)
    (hJ₀ : ContDiffOn ℝ ∞ (fun c : (ℝ × ℂ) × (Fin d → ℂ) =>
        HeegaardFloer.PathCoefficients.coefficients (fun _ => J₀ c.1) x₀ (0, c.2))
      (rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target))
    (J : PerturbedSpace V g J₀ a b) :
    ContDiffOn ℝ ∞ (fun c : (ℝ × ℂ) × (Fin d → ℂ) =>
        HeegaardFloer.PathCoefficients.coefficients (fun _ => extendFamily J₀ J.1 c.1) x₀ (0, c.2))
      (rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target) := by
  classical
  intro c hc
  have hproj : Tendsto Prod.fst (𝓝[rectangleDomain ×ˢ (chartAt (Fin d → ℂ) x₀).target] c)
      (𝓝[rectangleDomain] c.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.1
  have htgt : (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target = (chartAt (Fin d → ℂ) x₀).target := by simp
  rcases body_or_outside (a := a) (b := b) ha (q := c.1) with hev | hev
  · have hmem : c.1 ∈ rectangleBody a b := hev.self_of_nhdsWithin hc.1
    refine (((J.2.1.1 x₀) c ⟨hmem, htgt.symm ▸ hc.2⟩).mono_of_mem_nhdsWithin
      ?_).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hproj.eventually hev, self_mem_nhdsWithin] with p hp hp'
      exact ⟨hp, htgt.symm ▸ hp'.2⟩
    · filter_upwards [hproj.eventually hev] with p hp
      rw [show extendFamily J₀ J.1 p.1 = J.1 p.1 from if_pos hp]
    · rw [show extendFamily J₀ J.1 c.1 = J.1 c.1 from if_pos hmem]
  · refine (hJ₀ c hc).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hproj.eventually hev] with p hp
      rw [extendFamily_eq_of_notMem J hp]
    · rw [extendFamily_eq_of_notMem J (hev.self_of_nhdsWithin hc.1)]

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l)
  {𝒥 : Type*} [TopologicalSpace 𝒥] {G : 𝒥 → RectangleFields D.Surface D.d}
  (hsm : ∀ m (x₀ : SymmetricProductSpace D.Surface D.d), ContDiffOn ℝ ∞
    (fun a : (ℝ × ℂ) × (Fin D.d → ℂ) =>
      HeegaardFloer.PathCoefficients.coefficients (fun _ => G m a.1) x₀ (0, a.2))
    (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target))
  (hjet : ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (n : ℕ), ContinuousOn
    (fun a : 𝒥 × ((ℝ × ℂ) × (Fin D.d → ℂ)) => iteratedFDerivWithin ℝ n
      (fun b : (ℝ × ℂ) × (Fin D.d → ℂ) =>
        HeegaardFloer.PathCoefficients.coefficients (fun _ => G a.1 b.1) x₀ (0, b.2))
      (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target) a.2)
    (univ ×ˢ (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target)))
  (hns : ∀ m, ∀ q ∈ rectangleDomain,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => G m q)
  {τ : ℝ × ℂ → ℝ × ℂ} (hτ : ContDiffOn ℝ ∞ τ rectangleDomain)
  (hτm : MapsTo τ rectangleDomain rectangleDomain)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

include hij hjl hlo hio hil hsm hjet hns hτ hτm in
/-- **The pieces form a compact family.** -/
theorem isSeqCompactFamily_rectanglePieceSet [FiniteDimensional ℝ W]
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {K : ℝ} (hK : 0 < K) :
    TR.IsSeqCompactFamily fun J : 𝒥 =>
      rectanglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) e K fun p => G J (τ p) := by
  intro J J₀ hlim q hq
  choose hI x y z v hs hp using hq
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hVm := fun n => vertices_mem_of_boundaryIn (hs n).1.le (hs n).2.2 (hs n).2.1
  -- the vertices are constant along a subsequence
  have := ((he i j hij).finite_inter).to_subtype
  have := ((he j l hjl).finite_inter).to_subtype
  have := ((he l o hlo).finite_inter).to_subtype
  have := ((he i o hio).finite_inter).to_subtype
  obtain ⟨w, hw⟩ : ∃ w : ↥(torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve i)) ×
      ↥(torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve j)) ×
      ↥(torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve l)) ×
      ↥(torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve i)),
      ∃ᶠ n in atTop, x n = w.1 ∧ y n = w.2.1 ∧ z n = w.2.2.1 ∧ v n = w.2.2.2 := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    exact hn (⟨x n, (hVm n).1⟩, ⟨y n, (hVm n).2.1⟩, ⟨z n, (hVm n).2.2.1⟩, ⟨v n, (hVm n).2.2.2⟩)
      ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s, hsm', hsw⟩ := extraction_of_frequently_atTop hw
  -- the heights converge along a further one
  obtain ⟨h₀, hh₀, t, ht, hlimh⟩ := (isCompact_Icc (a := (1 / 5 : ℝ)) (b := K)).tendsto_subseq
    (x := fun n => (q (s n)).1) fun n => hI (s n)
  set m := s ∘ t
  have hm : StrictMono m := hsm'.comp ht
  set h : ℕ → ℝ := fun n => (q (m n)).1
  have hlimJ : Tendsto (fun n => J (m n)) atTop (𝓝 J₀) := hlim.comp hm.tendsto_atTop
  -- the families as one compact family
  set F : ℕ → 𝒥 := fun n => J (m n)
  have := isCompact_iff_compactSpace.1 hlimJ.isCompact_insert_range
  set mem : ℕ → ↥(insert J₀ (range F)) :=
    fun n => ⟨F n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hjet' : ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (n : ℕ), ContinuousOn
      (fun a : ↥(insert J₀ (range F)) × ((ℝ × ℂ) × (Fin D.d → ℂ)) => iteratedFDerivWithin ℝ n
        (fun b : (ℝ × ℂ) × (Fin D.d → ℂ) =>
          HeegaardFloer.PathCoefficients.coefficients (fun _ => G a.1.1 b.1) x₀ (0, b.2))
        (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target) a.2)
      (univ ×ˢ (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target)) := fun x₀ n =>
    (hjet x₀ n).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun a ha => ⟨mem_univ _, ha.2⟩
  have hfam : ∀ {E : Set (ℝ × ℝ)} (M : ℕ) {a b T : ℝ}, 0 < a → a < b →
      (∀ n, h (n + M) ∈ Icc a b) → IsOpen E → E ⊆ {p | |p.2| < T} →
      (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ E → t ≠ 0 ∧ ∀ c ∈ Icc a b, t ≠ c) → ∀ i j : Fin N,
      IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) E
        fun n (p : ℝ × ℝ) => G (F (n + M)) (τ (h (n + M), discChart 1 (p.1 + p.2 * I))) :=
    fun {E} M {a b T} ha hab hhab hE hET hEv i j =>
      Δ.isLocalStructureFamily_boundedDomain (G := fun m : ↥(insert J₀ (range F)) => G m.1)
        (fun m => hsm m.1) hjet' (fun m => hns m.1) hτ hτm (fun n => mem (n + M)) ha hab hhab hE
        hET hEv i j
  have hband : ∀ T : ℝ, IsOpen {p : ℝ × ℝ | |p.2| < T} := fun T =>
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hK5 : 1 / 5 < K + 1 := by linarith [hh₀.1, hh₀.2]
  have hhI : ∀ n, h n ∈ Icc (1 / 5) (K + 1) := fun n =>
    ⟨(hI (m n)).1, (hI (m n)).2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hLow : ∀ T : ℝ, IsLocalStructureFamily (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve i)) (lowerDomain ∩ {p | |p.2| < T})
      fun n (p : ℝ × ℝ) => G (F n) (τ (h n, discChart 1 (p.1 + p.2 * I))) := fun T =>
    hfam (a := 1 / 5) (b := K + 1) 0 (by norm_num) hK5 hhI (isOpen_lowerDomain.inter (hband T))
      inter_subset_right (fun r hr => by
        have hr0 : r < 0 := hr.1.resolve_left (lt_irrefl _)
        exact ⟨hr0.ne, fun c hc => (hr0.trans (lt_of_lt_of_le (by norm_num) hc.1)).ne⟩) j i
  have hMid : ∀ b, 0 < b → b < h₀ → ∀ T : ℝ, ∀ᶠ M in atTop, IsLocalStructureFamily
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) (middleDomain b ∩ {p | |p.2| < T})
      fun n (p : ℝ × ℝ) => G (F (n + M)) (τ (h (n + M), discChart 1 (p.1 + p.2 * I))) := by
    intro b hb0 hb T
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hlimh.eventually_const_lt hb)
    filter_upwards [eventually_ge_atTop M₀] with M hM
    refine hfam M (a := b) (b := max (K + 1) (b + 1)) hb0
      (lt_max_of_lt_right (lt_add_one b))
      (fun n => ⟨(hM₀ (n + M) (by omega)).le, (hhI _).2.trans (le_max_left _ _)⟩)
      ((isOpen_middleDomain b).inter (hband T)) inter_subset_right (fun r hr => ?_) l i
    obtain ⟨r0, r1⟩ := hr.1.resolve_left (lt_irrefl _)
    exact ⟨r0.ne', fun c hc => (r1.trans_le hc.1).ne⟩
  have hAbove : ∀ b, h₀ < b → ∀ T : ℝ, ∀ᶠ M in atTop, IsLocalStructureFamily
      (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) (aboveDomain b ∩ {p | |p.2| < T})
      fun n (p : ℝ × ℝ) => G (F (n + M)) (τ (h (n + M), discChart 1 (p.1 + p.2 * I))) := by
    intro b hb T
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hlimh.eventually_lt_const hb)
    filter_upwards [eventually_ge_atTop M₀] with M hM
    refine hfam M (a := 1 / 10) (b := b) (by norm_num) (by linarith [hh₀.1])
      (fun n => ⟨le_trans (by norm_num) (hhI _).1, (hM₀ (n + M) (by omega)).le⟩)
      ((isOpen_aboveDomain b).inter (hband T)) inter_subset_right (fun r hr => ?_) o i
    have hr0 : b < r := hr.1.resolve_left (lt_irrefl _)
    exact ⟨(by linarith [hh₀.1] : (0 : ℝ) < r).ne', fun c hc => (hc.2.trans_lt hr0).ne'⟩
  obtain ⟨φ, U, hφ, hU, hB, hrect, hpU⟩ := exists_subseq_pieceRectangle (he i j hij) (he i l hil)
    (he i o hio) hK (h := h) (h₀ := h₀) (x := w.1.1) (y := w.2.1.1) (z := w.2.2.1.1)
    (v := w.2.2.2.1) (fun n => (hI (m n)).1) hlimh
    (J := fun n ζ => G (F n) (τ (h n, ζ))) (J' := fun ζ => G J₀ (τ (h₀, ζ)))
    (fun ζ hζ p a => (hns J₀ _ (hτm (show (h₀, ζ) ∈ rectangleDomain from
      ⟨lt_of_lt_of_le (by norm_num) hh₀.1, ball_subset_closedBall hζ,
        disjoint_left.1 (disjoint_ball_rectangleCorners h₀) hζ⟩))).1.1 0
      (left_mem_Icc.2 zero_le_one) p a)
    hLow hMid hAbove
    (fun p r hr c hc => by
      have hev : ∀ᶠ n in atTop, (h n, discChart 1 (r.1 + r.2 * I)) ∈ rectangleDomain := by
        obtain ⟨hrs, hrne⟩ := (mem_rectangleStrip (s := r.1) (t := r.2)).1 hr
        rcases eq_or_ne r.1 0 with h1 | h1
        · filter_upwards [hlimh.eventually (eventually_ne_nhds (hrne h1).2.symm)] with n hn
          exact discChart_mem_rectangleDomain (lt_of_lt_of_le (by norm_num) (hI (m n)).1)
            hr.1 fun _ => ⟨(hrne h1).1, hn.symm⟩
        · exact Eventually.of_forall fun n => discChart_mem_rectangleDomain
            (lt_of_lt_of_le (by norm_num) (hI (m n)).1) hr.1 fun h' => absurd h' h1
      have hr₀ : (h₀, discChart 1 (r.1 + r.2 * I)) ∈ rectangleDomain :=
        discChart_mem_rectangleDomain (lt_of_lt_of_le (by norm_num) hh₀.1) hr.1
          ((mem_rectangleStrip (s := r.1) (t := r.2)).1 hr).2
      have e1 : ∀ (F' : RectangleFields D.Surface D.d) (η : ℝ) (y : Fin D.d → ℂ),
          chartCoeff (chartAt (Fin D.d → ℂ) p)
            (fun r' => F' (τ (η, discChart 1 (r'.1 + r'.2 * I)))) (r, y) =
          HeegaardFloer.PathCoefficients.coefficients
            (fun _ => F' (τ (η, discChart 1 (r.1 + r.2 * I)))) p (0, y) := fun F' η y =>
        chartCoeff_chartAt_parameter F' (fun r' => τ (η, discChart 1 (r'.1 + r'.2 * I))) p r y
      simp only [e1]
      have hcont : ContinuousOn (fun a : 𝒥 × ((ℝ × ℂ) × (Fin D.d → ℂ)) =>
          HeegaardFloer.PathCoefficients.coefficients (fun _ => G a.1 a.2.1) p (0, a.2.2))
          (univ ×ˢ (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) p).target)) :=
        ((continuous_eval_const (F := ContinuousMultilinearMap ℝ
          (fun _ : Fin 0 => (ℝ × ℂ) × (Fin D.d → ℂ)) ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ))) 0)
          |>.comp_continuousOn (hjet p 0)).congr fun a _ =>
            (iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (f := fun b : (ℝ × ℂ) × (Fin D.d → ℂ) =>
              HeegaardFloer.PathCoefficients.coefficients (fun _ => G a.1 b.1) p (0, b.2)) _).symm
      refine (hcont (J₀, (τ (h₀, discChart 1 (r.1 + r.2 * I)), c))
        ⟨mem_univ _, hτm hr₀, hc⟩).tendsto.comp
        (f := fun a : ℕ × (Fin D.d → ℂ) =>
          (F a.1, (τ (h a.1, discChart 1 (r.1 + r.2 * I)), a.2))) ?_
      have hτlim : Tendsto (fun n => τ (h n, discChart 1 (r.1 + r.2 * I))) atTop
          (𝓝 (τ (h₀, discChart 1 (r.1 + r.2 * I)))) :=
        (hτ.continuousOn _ hr₀).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hlimh.prodMk_nhds tendsto_const_nhds, hev⟩)
      refine tendsto_nhdsWithin_iff.2 ⟨(hlimJ.comp tendsto_fst).prodMk_nhds
        ((hτlim.comp tendsto_fst).prodMk_nhds tendsto_snd), ?_⟩
      filter_upwards [tendsto_fst.eventually hev,
        tendsto_snd.eventually ((chartAt (Fin D.d → ℂ) p).open_target.eventually_mem hc)]
        with a ha ha'
      exact ⟨mem_univ _, hτm ha, ha'⟩)
    (u := fun n => (q (m n)).2) (fun n => (hs (m n)).2.2)
    (fun n => by
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hsw (t n)
      exact e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸ (hs (m n)).2.1)
    (fun n => by
      obtain ⟨e₁, e₂, e₃, e₄⟩ := hsw (t n)
      exact e₁ ▸ e₂ ▸ e₃ ▸ e₄ ▸ hp (m n))
  exact ⟨m ∘ φ, (h₀, U), hm.comp hφ,
    ⟨hh₀, _, _, _, _, ⟨lt_of_lt_of_le (by norm_num) hh₀.1, hB, hrect⟩, hpU⟩,
    (hlimh.comp hφ.tendsto_atTop).prodMk_nhds hU⟩

include hij hjl hlo hio hil hτ hτm in
/-- **Over the perturbed families the pieces form a compact family**, read through the identity
or through the turn. -/
theorem isSeqCompactFamily_rectanglePieceSet_extendFamily [FiniteDimensional ℝ W]
    {J₀ : RectangleFields D.Surface D.d} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hJ₀ : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun c : (ℝ × ℂ) × (Fin D.d → ℂ) =>
        HeegaardFloer.PathCoefficients.coefficients (fun _ => J₀ c.1) x₀ (0, c.2))
      (rectangleDomain ×ˢ (chartAt (Fin D.d → ℂ) x₀).target))
    (hJ₀n : ∀ q ∈ rectangleDomain,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J₀ q)
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e) {K : ℝ} (hK : 0 < K) :
    TR.IsSeqCompactFamily fun J : PerturbedSpace Δ.nearDiagonal Δ.metric J₀ a b =>
      rectanglePieceSet (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) e K
        fun p => extendFamily J₀ J.1 (τ p) :=
  Δ.isSeqCompactFamily_rectanglePieceSet hij hjl hlo hio hil
    (G := fun J : PerturbedSpace Δ.nearDiagonal Δ.metric J₀ a b => extendFamily J₀ J.1)
    (fun J x₀ => contDiffOn_coefficients_extendFamily ha x₀ (hJ₀ x₀) J)
    (continuousOn_jet_extendFamily ha hab hJ₀)
    (fun J q hq => by
      classical
      by_cases hb : q ∈ rectangleBody a b
      · rw [show extendFamily J₀ J.1 q = J.1 q from if_pos hb]
        exact J.2.2 q hb
      · rw [show extendFamily J₀ J.1 q = J₀ q from if_neg hb]
        exact hJ₀n q hq)
    hτ hτm he hK

end MultiAnalyticData

end FloerAnalysis
