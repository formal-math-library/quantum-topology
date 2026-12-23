/-
The class of rectangles that break at the four vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.ChainReparam
import Canon.Lemmas.FloerAnalysis.TRI.PunctureCoordinate
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModels

/-!
# The class of a broken rectangle

Rectangles whose heights converge to a positive number, that converge away from the limit vertices
to a rectangle and break at each of the four vertices into a chain of discs, have from some index
on the class obtained from that of the limit by splicing in the classes of the discs (Ozsváth and
Szabó, §8.4.3).  The heights are first made equal by translations in a band.  As for triangles,
the class is described by an induction principle that also records how many discs have been
spliced in; if none has, the rectangles converge uniformly.

## Main results

* `FloerAnalysis.exists_fixedHeight_chains`: one height, with the chains read there.
* `FloerAnalysis.exists_rectangle_class_of_chains`: the class of the sequence.
-/
open Complex Filter Set Topology HeegaardFloer FloerAnalysis.CloseMaps
open FloerAnalysis.CornerBreaking
open scoped Real

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [MetricSpace X] {f : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
  {U : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- Composition with changes of coordinates that tend to the identity keeps convergence on
compact sets off a closed set. -/
theorem convergesOff_comp_of_tendsto {P : Set (Metric.closedBall (0 : ℂ) 1)} (hP : IsClosed P)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K → Disjoint K P →
      TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {p : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (hp : Tendsto p atTop (𝓝 (ContinuousMap.id _))) :
    ConvergesOff (fun n => (f n).comp (p n)) (fun _ => U) P := fun O hO δ hδ => by
  have hPO : P ⊆ interior O := subset_interior_iff_mem_nhdsSet.2 hO
  have hK : IsCompact (interior O)ᶜ := isOpen_interior.isClosed_compl.isCompact
  obtain ⟨ε, hε, hεP⟩ :=
    hK.exists_cthickening_subset_open hP.isOpen_compl (compl_subset_compl.2 hPO)
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous U.continuous) (δ / 2) (half_pos hδ)
  filter_upwards [Metric.tendsto_nhds.1 hp (min ε η) (lt_min hε hη),
    Metric.tendstoUniformlyOn_iff.1 (hloc _ Metric.isClosed_cthickening.isCompact
      (disjoint_left.2 fun z hz hzP => hεP hz hzP)) (δ / 2) (half_pos hδ)] with n hn hn' z hz
  have hd : dist (p n z) z < min ε η :=
    (ContinuousMap.dist_apply_le_dist (f := p n) (g := ContinuousMap.id _) z).trans_lt hn
  have h1 := hn' (p n z) (Metric.mem_cthickening_of_dist_le _ z ε _
    (fun h => hz (interior_subset h)) (hd.le.trans (min_le_left _ _)))
  have h2 := hUη (lt_of_lt_of_le hd (min_le_right _ _))
  change dist (f n (p n z)) (U z) ≤ δ
  rw [dist_comm] at h1
  linarith [dist_triangle (f n (p n z)) (U (p n z)) (U z)]

/-- A chain at an end at `±i`, read in the strip coordinate there of maps equal to the given ones
deep in the end. -/
theorem Chain.of_stripEnd {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    (hLine : ∀ w, Line w → Continuous w) {σ τ₀ T₀ a : ℝ} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : Chain Line (fun n => arcSlice (stripEnd σ τ₀) (f n)) (fun _ => a) g g')
    {f' : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)}
    (hf' : ∀ᶠ n in atTop, ∀ s t, T₀ ≤ t → f' n (endPoint 1 σ (s, t)) = f n (endPoint 1 σ (s, t))) :
    Chain Line (fun n => endSlice 1 σ (f' n)) (fun _ => a) g g' :=
  h.reparam (η := fun p => (p.1, p.2 - τ₀)) (c := -τ₀) (T₀ := T₀) (A := a)
    (fun ε hε => ⟨0, fun s t _ => by simp [sub_eq_add_neg, hε.le]⟩)
    (hf'.mono fun n hn s t ht => by
      refine (hn s t ht).trans (congrArg (f n) ?_)
      simp [stripEnd])
    hLine (Eventually.of_forall fun _ => le_rfl)

/-- A chain at a moving puncture, read in the turned coordinate of maps that near `-1` are the
given ones moved by the translation to the puncture. -/
theorem Chain.of_punctureEnd {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    (hLine : ∀ w, Line w → Continuous w) {τ a : ℝ} {c : ℕ → ℝ} {g g' : C(Icc (0 : ℝ) 1, X)}
    (h : Chain Line (fun n => arcSlice (punctureEnd (c n) τ) (f n)) (fun _ => a) g g')
    {f' : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1}
    (hf' : ∃ W ∈ 𝓝 (endVertex circleNegI (-1) hσ),
      ∀ᶠ n in atTop, ∀ z ∈ W, f' n z = f n (diskShift (c n) z)) :
    Chain Line (fun n => endSlice circleNegI (-1) (f' n)) (fun _ => a) g g' := by
  obtain ⟨W, hW, hWf⟩ := hf'
  obtain ⟨T, hT⟩ := exists_endPoint_mem circleNegI hσ hW
  obtain ⟨η, k, T₀, hη, hηe⟩ := exists_turnedCoordinate τ
  refine h.reparam (T₀ := max T T₀) (A := a) hη (hWf.mono fun n hn s t ht => ?_) hLine
    (Eventually.of_forall fun _ => le_rfl)
  refine (hn _ (hT s t ((le_max_left _ _).trans ht))).trans (congrArg (f n) ?_)
  rw [hηe s t ((le_max_right _ _).trans ht), diskShift_punctureEnd]
  rfl
/-- The lines of a chain that come from discs are continuous. -/
theorem continuous_of_exists_disc {σ : ℝ} {T T' : Set X}
    {Line : (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop}
    (hL : ∀ w, Line w → ∃ D p p', IsWhitneyDisk T T' p p' D ∧ endSlice 1 σ D = w)
    (w : ℝ → C(Icc (0 : ℝ) 1, X)) (hw : Line w) : Continuous w := by
  obtain ⟨D, -, -, -, rfl⟩ := hL w hw
  exact continuous_endSlice 1 σ D

/-- Closeness away from a closed set passes back through changes of coordinates onto the disc
that tend to the identity. -/
theorem ConvergesOff.of_comp_tendsto {P : Set (Metric.closedBall (0 : ℂ) 1)} (hP : IsClosed P)
    {p : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1)}
    (h : ConvergesOff (fun n => (f n).comp (p n)) (fun _ => U) P)
    (hp : Tendsto p atTop (𝓝 (ContinuousMap.id _)))
    (hsurj : ∀ᶠ n in atTop, Function.Surjective (p n)) :
    ConvergesOff f (fun _ => U) P := fun O hO δ hδ => by
  obtain ⟨ε, hε, hεO⟩ := hP.isCompact.exists_cthickening_subset_open isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hO)
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous U.continuous) (δ / 2) (half_pos hδ)
  filter_upwards [h (Metric.thickening (ε / 2) P)
      ((Metric.isOpen_thickening).mem_nhdsSet.2 (Metric.self_subset_thickening (half_pos hε) P))
      (δ / 2) (half_pos hδ),
    Metric.tendsto_nhds.1 hp (min (ε / 2) η) (lt_min (half_pos hε) hη), hsurj]
    with n hn hd hs ξ hξ
  obtain ⟨ζ, rfl⟩ := hs ξ
  have hdζ : dist (p n ζ) ζ < min (ε / 2) η :=
    (ContinuousMap.dist_apply_le_dist (f := p n) (g := ContinuousMap.id _) ζ).trans_lt hd
  have hζ : ζ ∉ Metric.thickening (ε / 2) P := fun hζ => by
    obtain ⟨q, hq, hdq⟩ := Metric.mem_thickening_iff.1 hζ
    refine hξ (interior_subset (hεO (Metric.mem_cthickening_of_dist_le _ q ε _ hq ?_)))
    linarith [dist_triangle (p n ζ) ζ q, hdζ.trans_le (min_le_left _ _)]
  have h1 : dist (f n (p n ζ)) (U ζ) ≤ δ / 2 := hn ζ hζ
  have h2 := hUη (lt_of_lt_of_le hdζ (min_le_right _ _))
  rw [dist_comm] at h2
  linarith [dist_triangle (f n (p n ζ)) (U ζ) (U (p n ζ))]

variable {Ta Tb Tc Td : Set X} {x y z v x' y' z' v' : X}

/-- **One height.**  Rectangles of converging height become, in coordinates onto the disc that
tend to the identity and keep a neighbourhood of each of `-i`, `-1` and `i`, rectangles of the
limit height that converge away from its vertices and break into the same chains; near the upper
middle vertex the coordinates are translations. -/
theorem exists_fixedHeight_chains
    {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K (range (rectangleVertex h₀)) →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line : Fin 4 → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {τ τ' a : ℝ}
    (hch : ∀ k, Chain (Line k) (fun n => arcSlice (rectangleEnd τ τ' (h n) k) (f n)) (fun _ => a)
      (ContinuousMap.const _ (![x', y', z', v'] k)) (ContinuousMap.const _ (![x, y, z, v] k)))
    (hL₁ : ∀ w, Line 0 w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line 1 w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line 2 w → ∃ D p p', IsWhitneyDisk Tc Td p p' D ∧ endSlice 1 (-1) D = w)
    (hL₄ : ∀ w, Line 3 w → ∃ D p p', IsWhitneyDisk Ta Td p p' D ∧ endSlice 1 1 D = w) :
    ∃ p : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1),
      (∀ n, IsRectangleMap 0 (Real.tanh (π * h₀)) 0 (Real.tanh (π * h n)) (p n)) ∧
      Tendsto p atTop (𝓝 (ContinuousMap.id _)) ∧ (∀ᶠ n in atTop, Function.Surjective (p n)) ∧
      (∀ k : Fin 4, k ≠ 2 → ∃ W ∈ 𝓝 (rectangleVertex h₀ k),
        ∀ᶠ n in atTop, ∀ ζ ∈ W, p n ζ = ζ) ∧
      (∃ W ∈ 𝓝 (heightPoint 0),
        ∀ᶠ n in atTop, ∀ ζ ∈ W, p n (diskShift h₀ ζ) = diskShift (h n) ζ) ∧
      ConvergesOff (fun n => (f n).comp (p n)) (fun _ => U) (range (rectangleVertex h₀)) ∧
      Chain (Line 0) (fun n => endSlice 1 (-1) ((f n).comp (p n))) (fun _ => a)
        (ContinuousMap.const _ x') (ContinuousMap.const _ x) ∧
      Chain (Line 1) (fun n => endSlice circleNegI (-1) ((f n).comp (p n))) (fun _ => a)
        (ContinuousMap.const _ y') (ContinuousMap.const _ y) ∧
      Chain (Line 2) (fun n => endSlice circleNegI (-1) (((f n).comp (p n)).comp (diskShift h₀)))
        (fun _ => a) (ContinuousMap.const _ z') (ContinuousMap.const _ z) ∧
      Chain (Line 3) (fun n => endSlice 1 1 ((f n).comp (p n))) (fun _ => a)
        (ContinuousMap.const _ v') (ContinuousMap.const _ v) := by
  classical
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hρ₁ : ((1 : Circle) : ℂ) * (1 : Circle) = 1 := by simp
  set m₀ := Real.tanh (π * h₀) with hm₀
  have hlm : -1 < (0 : ℝ) ∧ 0 < m₀ ∧ m₀ < 1 := tanh_heights hh₀
  set V₀ := endVertex 1 (-1) hm with hV₀
  set V₁ := endVertex circleNegI (-1) hm with hV₁
  set V₂ := heightPoint h₀ with hV₂
  set V₃ := endVertex 1 1 hp with hV₃
  have t₀ : discHeight (V₀ : ℂ) = -1 := by simp [hV₀, endVertex, discHeight_neg_I]
  have t₁ : discHeight (V₁ : ℂ) = 0 := by simp [hV₁, endVertex, circleNegI, discHeight]
  have t₂ : discHeight (V₂ : ℂ) = m₀ := by
    simp only [hV₂, heightPoint]
    rw [discHeight_stripMap (by simp)]
    simp [hm₀]
  have t₃ : discHeight (V₃ : ℂ) = 1 := by simp [hV₃, endVertex, discHeight_I]
  obtain ⟨P, hPc, hP0, hPsurj, hPmap, hPout, hPband⟩ := exists_rectangleBand hh₀
  set p : ℕ → C(Metric.closedBall (0 : ℂ) 1, Metric.closedBall (0 : ℂ) 1) := fun n =>
    if |h n - h₀| ≤ h₀ / 4 then P (h n - h₀)
    else (exists_isRectangleMap hlm (tanh_heights (hpos n))).choose with hp_def
  have hpmap : ∀ n, IsRectangleMap 0 m₀ 0 (Real.tanh (π * h n)) (p n) := fun n => by
    by_cases hd : |h n - h₀| ≤ h₀ / 4
    · simp only [hp_def, if_pos hd]
      simpa using hPmap _ hd
    · simp only [hp_def, if_neg hd]
      exact (exists_isRectangleMap hlm (tanh_heights (hpos n))).choose_spec
  have hpev : ∀ᶠ n in atTop, p n = P (h n - h₀) := by
    filter_upwards [Metric.tendsto_nhds.1 hh (h₀ / 4) (by linarith)] with n hn
    simp only [hp_def, if_pos (show |h n - h₀| ≤ h₀ / 4 from hn.le)]
  have hplim : Tendsto p atTop (𝓝 (ContinuousMap.id _)) := by
    refine Tendsto.congr' (hpev.mono fun n hn => hn.symm) ?_
    rw [← hP0]
    exact (hPc.tendsto 0).comp (by simpa using hh.sub_const h₀)
  have hcont : Continuous fun ζ : Metric.closedBall (0 : ℂ) 1 => discHeight (ζ : ℂ) :=
    continuous_discHeight.comp continuous_subtype_val
  have hb : (0 : ℝ) < Real.tanh (π * (h₀ / 4)) :=
    (tanh_heights (by linarith : (0 : ℝ) < h₀ / 4)).2.1
  have hlow : ∀ {q : Metric.closedBall (0 : ℂ) 1}, discHeight (q : ℂ) ≤ 0 →
      ∃ W ∈ 𝓝 q, ∀ᶠ n in atTop, ∀ ζ ∈ W, p n ζ = ζ := fun hq =>
    ⟨_, hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (hq.trans_lt hb)),
      hpev.mono fun n hn ζ hζ => by rw [hn, hPout _ _ (Or.inl (le_of_lt (mem_Iio.1 hζ)))]⟩
  have hband : ∃ W ∈ 𝓝 V₁, ∀ᶠ n in atTop, ∀ ζ ∈ W,
      p n (diskShift h₀ ζ) = diskShift (h n) ζ := by
    have hTV : diskShift h₀ V₁ = V₂ := by
      rw [hV₁, ← heightPoint_zero, diskShift_heightPoint, zero_add]
    refine ⟨_, (hcont.comp (diskShift h₀).continuous).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds
        (show Real.tanh (π * (h₀ / 2)) < discHeight (diskShift h₀ V₁ : ℂ) by
          rw [hTV, t₂]; exact strictMono_tanh (by nlinarith [Real.pi_pos]))
        (show discHeight (diskShift h₀ V₁ : ℂ) < Real.tanh (π * (2 * h₀)) by
          rw [hTV, t₂]; exact strictMono_tanh (by nlinarith [Real.pi_pos]))),
      hpev.mono fun n hn ζ hζ => ?_⟩
    rw [hn, hPband _ _ ⟨hζ.1.le, hζ.2.le⟩, ← ContinuousMap.comp_apply, ← diskShift_add,
      sub_add_cancel]
  refine ⟨p, hpmap, hplim, hpev.mono fun n hn => hn ▸ hPsurj _, fun k hk => ?_,
    by rwa [heightPoint_zero (hσ := hm)],
    convergesOff_comp_of_tendsto (finite_range _).isClosed hloc hplim, ?_, ?_, ?_, ?_⟩
  · fin_cases k
    · exact hlow (by show discHeight (V₀ : ℂ) ≤ 0; rw [t₀]; norm_num)
    · exact hlow (by show discHeight (heightPoint 0 : ℂ) ≤ 0; rw [heightPoint_zero (hσ := hm), t₁])
    · exact absurd rfl hk
    · exact ⟨_, hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
        (show Real.tanh (π * (3 * h₀)) < discHeight (V₃ : ℂ) by
          rw [t₃]; exact Real.tanh_lt_one _)),
        hpev.mono fun n hn ζ hζ => by rw [hn, hPout _ _ (Or.inr (le_of_lt (mem_Ioi.1 hζ)))]⟩
  · exact Chain.of_stripEnd (τ₀ := 0) (T₀ := 0) (continuous_of_exists_disc hL₁) (hch 0)
      (hpev.mono fun n hn s t ht => by
        change f n (p n _) = _
        rw [hn, hPout]
        refine Or.inl ?_
        have e := (discHeight_endPoint hρ₁ (-1) s t).2
        simp only [Circle.coe_one, one_mul] at e
        rw [e]
        exact tanh_pi_mul_le (by linarith))
  · obtain ⟨W, hW, hWp⟩ := hlow (q := V₁) t₁.le
    exact Chain.of_punctureEnd (τ := τ) (c := fun _ => 0) (hσ := hm)
      (continuous_of_exists_disc hL₂) (hch 1) ⟨W, hW, hWp.mono fun n hn ζ hζ => by
        change f n (p n ζ) = _
        rw [hn ζ hζ, diskShift_zero]
        rfl⟩
  · obtain ⟨W, hW, hWp⟩ := hband
    exact Chain.of_punctureEnd (τ := τ) (c := h) (hσ := hm) (continuous_of_exists_disc hL₃)
      (hch 2) ⟨W, hW, hWp.mono fun n hn ζ hζ => congrArg (f n) (hn ζ hζ)⟩
  · exact Chain.of_stripEnd (τ₀ := τ') (T₀ := 3 * h₀) (continuous_of_exists_disc hL₄) (hch 3)
      (hpev.mono fun n hn s t ht => by
        change f n (p n _) = _
        rw [hn, hPout]
        refine Or.inr ?_
        have e := (discHeight_endPoint hρ₁ 1 s t).2
        simp only [Circle.coe_one, one_mul] at e
        rw [e]
        exact tanh_pi_mul_le ht)

/-- Rectangles close to models of one class have that class from some index on. -/
theorem eventually_rectangleClassAt_eq [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    {l m : ℝ} (hlm : -1 < l ∧ l < m ∧ m < 1)
    {g M : ℕ → C(Metric.closedBall (0 : ℂ) 1, X)} {c : RectangleClass Ta Tb Tc Td x y z v}
    (hg : ∀ n, BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) (g n))
    (hM : ∀ n, ∃ hb : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) (M n),
      rectangleClassAt hlm (M n) hb = c)
    (hnear : ∀ δ > 0, ∀ᶠ n in atTop, ∀ ζ, dist (g n ζ) (M n ζ) ≤ δ) :
    ∀ᶠ n in atTop, rectangleClassAt hlm (g n) (hg n) = c := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_uniformity_dist.1
    (show N ∈ uniformity X by
      rw [← nhdsSet_diagonal_eq_uniformity]
      exact hopen.mem_nhdsSet.2 fun q (hq : q.1 = q.2) => by
        obtain ⟨q₁, q₂⟩ := q
        obtain rfl : q₁ = q₂ := hq
        exact hdiag q₁)
  filter_upwards [hnear _ (half_pos hε)] with n hn
  exact (rectangleClassAt_eq_of_close hN hlm (hg n) (hM n).fst fun ζ =>
    hεN ((hn ζ).trans_lt (half_lt_self hε))).trans (hM n).snd

/-- **The class of a broken rectangle.**  From some index on the rectangles have one class, and it
is obtained from that of the limit by splicing in the classes of the discs of the four chains; if
there is no disc, they converge uniformly to the limit. -/
theorem exists_rectangle_class_of_chains [CompactSpace X] {N : Set (X × X)}
    (hN : JoinsCloseMaps ![Ta, Tb, Tc, Td] N) (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    {h : ℕ → ℝ} {h₀ : ℝ} (hh : Tendsto h atTop (𝓝 h₀)) (hh₀ : 0 < h₀) (hpos : ∀ n, 0 < h n)
    (hf : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n)) Ta Tb Tc Td x y z v) (f n))
    (hU : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h₀)) Ta Tb Tc Td x' y' z' v') U)
    (hloc : ∀ K : Set (Metric.closedBall (0 : ℂ) 1), IsCompact K →
      Disjoint K (range (rectangleVertex h₀)) →
        TendstoUniformlyOn (fun n => ⇑(f n)) U atTop K)
    {Line : Fin 4 → (ℝ → C(Icc (0 : ℝ) 1, X)) → Prop} {τ τ' a : ℝ} (ha : 0 < a)
    (hch : ∀ k, Chain (Line k) (fun n => arcSlice (rectangleEnd τ τ' (h n) k) (f n)) (fun _ => a)
      (ContinuousMap.const _ (![x', y', z', v'] k)) (ContinuousMap.const _ (![x, y, z, v] k)))
    (hL₁ : ∀ w, Line 0 w → ∃ D p p', IsWhitneyDisk Ta Tb p p' D ∧ endSlice 1 (-1) D = w)
    (hL₂ : ∀ w, Line 1 w → ∃ D p p', IsWhitneyDisk Tb Tc p p' D ∧ endSlice 1 (-1) D = w)
    (hL₃ : ∀ w, Line 2 w → ∃ D p p', IsWhitneyDisk Tc Td p p' D ∧ endSlice 1 (-1) D = w)
    (hL₄ : ∀ w, Line 3 w → ∃ D p p', IsWhitneyDisk Ta Td p p' D ∧ endSlice 1 1 D = w)
    (R : ℕ → ∀ p q o m : X, RectangleClass Ta Tb Tc Td p q o m → Prop)
    (hR : R 0 x' y' z' v' (rectangleClassAt (tanh_heights hh₀) U hU))
    (h₁ : ∀ b p p' q o m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Tb p p' D) c, Line 0 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ p') →
        R b p' q o m c → R (b + 1) p q o m (spliceRectangleFirst (Quot.mk _ ⟨D, hD⟩) c))
    (h₂ : ∀ b p q q' o m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tb Tc q q' D) c, Line 1 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ q') →
        R b p q' o m c → R (b + 1) p q o m (spliceRectangleSecond (Quot.mk _ ⟨D, hD⟩) c))
    (h₃ : ∀ b p q o o' m (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Tc Td o o' D) c, Line 2 (endSlice 1 (-1) D) → (∃ ζ, D ζ ≠ o') →
        R b p q o' m c → R (b + 1) p q o m (spliceRectangleThird (Quot.mk _ ⟨D, hD⟩) c))
    (h₄ : ∀ b p q o m m' (D : C(Metric.closedBall (0 : ℂ) 1, X))
      (hD : IsWhitneyDisk Ta Td m' m D) c, Line 3 (endSlice 1 1 D) → (∃ ζ, D ζ ≠ m') →
        R b p q o m' c → R (b + 1) p q o m (spliceRectangleLast c (Quot.mk _ ⟨D, hD⟩))) :
    ∃ (b : ℕ) (c : RectangleClass Ta Tb Tc Td x y z v), R b x y z v c ∧
      (∀ᶠ n in atTop, rectangleClassAt (tanh_heights (hpos n)) (f n) (hf n) = c) ∧
      (b = 0 → TendstoUniformly (fun n => ⇑(f n)) U atTop) := by
  classical
  obtain ⟨p, hpmap, hplim, hsurj, -, -, hconv, hc₀, hc₁, hc₂, hc₃⟩ :=
    exists_fixedHeight_chains hh hh₀ hpos hloc hch hL₁ hL₂ hL₃ hL₄
  obtain ⟨b, c, hc, ⟨M, hM, hnear⟩, hzero, -⟩ := exists_rectangle_models_of_chains hh₀ hU hconv
    ha hc₀ hc₁ hc₂ hc₃ hL₁ hL₂ hL₃ hL₄ R hR h₁ h₂ h₃ h₄
  refine ⟨b, c, hc, ?_, fun hb => Metric.tendstoUniformly_iff.2 fun δ hδ => ?_⟩
  · filter_upwards [eventually_rectangleClassAt_eq hN hopen hdiag (tanh_heights hh₀)
      (fun n => (hpmap n).boundaryIn_comp (hf n)) hM hnear] with n hn
    exact (rectangleClassAt_comp (tanh_heights hh₀) (tanh_heights (hpos n)) (hpmap n)
      (hf n)).symm.trans hn
  · have hconv₀ : ConvergesOff (fun n => (f n).comp (p n)) (fun _ => U) ∅ := fun O _ ε hε =>
      (hzero hb ε hε).mono fun n hn ζ _ => hn ζ
    filter_upwards [(hconv₀.of_comp_tendsto isClosed_empty hplim hsurj).eventually_dist_le
      (half_pos hδ)] with n hn ξ
    rw [dist_comm]
    exact (hn ξ).trans_lt (half_lt_self hδ)

end FloerAnalysis
