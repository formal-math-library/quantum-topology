/-
The homotopy from a rectangle to the zero section of its chart family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCorners
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoord
import Canon.Lemmas.FloerAnalysis.TRI.RectangleOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.TriangleZeroSection

/-!
# The zero section of a chart family along a rectangle

Near each vertex of the disc the strip coordinate is deep in the end there, where the zero section
is the vertex, and the chart family is uniformly continuous in the fibre.  So multiplying the
section of a rectangle by `s ∈ [0, 1]` is a homotopy through rectangles with the same boundary
conditions, and the zero section is a rectangle of the same class.

## Main results

* `FloerAnalysis.stripPoint_mem_rectangleStrip`: the strip coordinates of a point off the vertices.
* `FloerAnalysis.eventually_rectangle_deep`: near a vertex they are deep in its end.
* `FloerAnalysis.IsRectangleChart.exists_zero_rectangle`: the rectangle of the zero section.
-/

open Set Metric Filter
open HeegaardFloer hiding stripPoint
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

open IndexBridge (stripPoint eventually_top eventually_bot)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A point of the disc other than the vertices has its strip coordinates in the strip without the
punctures, and there the map of the strip is the map of the disc. -/
theorem stripPoint_mem_rectangleStrip {ζ : ℂ}
    (hζ : ζ ∈ closedBall (0 : ℂ) 1 \ rectangleCorners h) :
    stripPoint ζ ∈ rectangleStrip h ∧ stripMap ((stripInv ζ).re + (stripInv ζ).im * Complex.I) = ζ ∧
      ∀ u : C(closedBall (0 : ℂ) 1, X), stripForm u (stripPoint ζ) = diskExtension u ζ := by
  obtain ⟨hb, hne⟩ := hζ
  simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] at hne
  obtain ⟨hn, h0, hh', hp⟩ := hne
  rw [mem_closedBall_zero_iff] at hb
  have e := stripMap_stripInv_of_ne hb hn hp
  refine ⟨⟨⟨re_stripInv_mem hb hn hp, trivial⟩, ?_⟩, by rw [Complex.re_add_im, e], fun u => by
    rw [stripForm, stripPoint, Complex.re_add_im, e]⟩
  simp only [stripPoint, mem_insert_iff, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero,
    Prod.snd_zero, not_or]
  refine ⟨fun h => h0 ?_, fun h' => hh' ?_⟩
  · rw [coe_heightPoint_zero, ← e, show stripInv ζ = 0 from Complex.ext h.1 h.2, stripMap_zero_eq]
  · rw [← e, show stripInv ζ = h * Complex.I from
      Complex.ext (by simp [h'.1]) (by simp [h'.2])]
    rfl

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Near each vertex of the disc the strip coordinates are deep in the end of that vertex. -/
theorem eventually_rectangle_deep (k : Fin 4) (T : ℝ) :
    ∀ᶠ ζ in 𝓝[closedBall (0 : ℂ) 1 \ rectangleCorners h] rectangleCorner h k,
      stripPoint ζ ∈ rectangleStrip h ∧ (rectangleEndCoord h k (stripPoint ζ)).2 ≤ -T := by
  set P := closedBall (0 : ℂ) 1 \ rectangleCorners h with hP
  have hsub : P ⊆ closedBall (0 : ℂ) 1 := sdiff_subset
  have hmem : ∀ ζ ∈ P, stripPoint ζ ∈ rectangleStrip h := fun ζ hζ =>
    (stripPoint_mem_rectangleStrip (X := ℂ) hζ).1
  have hpair : ∀ ζ ∈ P, ζ ≠ -Complex.I ∧ ζ ≠ Complex.I := fun ζ hζ =>
    ⟨fun e => hζ.2 (pair_subset_rectangleCorners h (Or.inl e)),
      fun e => hζ.2 (pair_subset_rectangleCorners h (Or.inr e))⟩
  obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := h) T
  have hat : ∀ c : ℝ, Tendsto stripPoint (𝓝[P] (heightPoint c : ℂ)) (𝓝 (0, c)) := fun c => by
    have hne : ((heightPoint c : ℂ)) ∉ ({-Complex.I, Complex.I} : Set ℂ) := by
      simp only [heightPoint, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero (by simp) (by simp)),
        stripMap_ne_I (by simp)⟩
    have hc : ContinuousWithinAt stripPoint P (heightPoint c : ℂ) :=
      (Complex.continuous_re.prodMk Complex.continuous_im).continuousAt.comp_continuousWithinAt
        ((continuousOn_stripInv _ ⟨(heightPoint c).2, hne⟩).mono fun ζ hζ =>
          ⟨hsub hζ, by simp [(hpair ζ hζ).1, (hpair ζ hζ).2]⟩)
    have h0 : stripPoint (heightPoint c : ℂ) = (0, c) := by
      simp [stripPoint, heightPoint, stripInv_stripMap]
    rw [← h0]
    exact hc
  fin_cases k
  · filter_upwards [nhdsWithin_mono _ hsub (eventually_bot (-T)), self_mem_nhdsWithin] with ζ hζ hp
    exact ⟨hmem ζ hp, (hζ.resolve_left (hpair ζ hp).1).2⟩
  · show ∀ᶠ ζ in 𝓝[P] (-1 : ℂ), _ ∧ (cornerCoord (stripPoint ζ)).2 ≤ -T
    rw [← coe_heightPoint_zero]
    filter_upwards [hat 0 (Metric.ball_mem_nhds _ hδ), self_mem_nhdsWithin] with ζ hζ hp
    refine ⟨hmem ζ hp, ((hdeep _ (hmem ζ hp)).1 ?_).le⟩
    simpa [mem_ball, dist_eq_norm, ← Prod.zero_eq_mk] using hζ
  · show ∀ᶠ ζ in 𝓝[P] (heightPoint h : ℂ), _ ∧ (cornerCoordAt h (stripPoint ζ)).2 ≤ -T
    filter_upwards [hat h (Metric.ball_mem_nhds _ hδ), self_mem_nhdsWithin] with ζ hζ hp
    refine ⟨hmem ζ hp, ((hdeep _ (hmem ζ hp)).2 ?_).le⟩
    simpa [mem_ball, dist_eq_norm, sub_eq_add_neg] using hζ
  · filter_upwards [nhdsWithin_mono _ hsub (eventually_top T), self_mem_nhdsWithin] with ζ hζ hp
    exact ⟨hmem ζ hp, neg_le_neg (hζ.resolve_left (hpair ζ hp).2).2⟩

namespace IsRectangleChart

variable [T2Space X]

/-- **The zero section is a rectangle of the class of every section.** -/
theorem exists_zero_rectangle (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : IsRectangleSection h Φ ρ ξ u) :
    ∃ u₀ : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u₀ ∧
      (∀ p ∈ rectangleStrip h, stripForm u₀ p = Φ (p, 0)) ∧
      ContinuousMap.HomotopicWith u₀ u
        (BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v)) := by
  classical
  set P := closedBall (0 : ℂ) 1 \ rectangleCorners h with hPd
  obtain ⟨g, hgd⟩ : ∃ g : ℂ → Fin d → ℂ, ∀ ζ, g ζ = Ψ (stripPoint ζ, diskExtension u ζ) :=
    ⟨_, fun _ => rfl⟩
  have hP : IsOpen {ζ : closedBall (0 : ℂ) 1 | (ζ : ℂ) ∈ P} := by
    have : {ζ : closedBall (0 : ℂ) 1 | (ζ : ℂ) ∈ P} =
        (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' (rectangleCorners h)ᶜ :=
      ext fun ζ => ⟨fun hz => hz.2, fun hz => ⟨ζ.2, hz⟩⟩
    rw [this, rectangleCorners_eq]
    exact (Set.finite_range _).isClosed.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨r, hr, hle⟩ := hξ.1
  have hval : ∀ ζ ∈ P, stripPoint ζ ∈ rectangleStrip h ∧ g ζ = ξ (stripPoint ζ) ∧ ‖g ζ‖ ≤ r ∧
      (stripPoint ζ, diskExtension u ζ) ∈ W ∧ Φ (stripPoint ζ, g ζ) = diskExtension u ζ :=
    fun ζ hζ => by
    obtain ⟨hp, -, hf⟩ := stripPoint_mem_rectangleStrip (X := X) hζ
    obtain ⟨hW, he⟩ := H.inverse_stripForm hξ hp
    rw [hf u] at hW he
    have hg : g ζ = ξ (stripPoint ζ) := (hgd ζ).trans he
    exact ⟨hp, hg, hg ▸ hle _ hp, hW, by rw [hg, ← hξ.2 _ hp, hf u]⟩
  have hball : ∀ ζ ∈ P, ∀ s ∈ Icc (0 : ℝ) 1, ‖s • g ζ‖ ≤ ‖g ζ‖ ∧
      (stripPoint ζ, s • g ζ) ∈ V := fun ζ hζ s hs => by
    have hle' : ‖s • g ζ‖ ≤ ‖g ζ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    exact ⟨hle', H.subset_source (mk_mem_prod (hval ζ hζ).1
      (mem_ball_zero_iff.2 ((hle'.trans (hval ζ hζ).2.2.1).trans_lt hr)))⟩
  have hsp : ContinuousOn stripPoint P :=
    (Complex.continuous_re.prodMk Complex.continuous_im).comp_continuousOn
      (continuousOn_stripInv.mono fun ζ hζ =>
        ⟨hζ.1, fun h' => hζ.2 (pair_subset_rectangleCorners h h')⟩)
  have hgc : ContinuousOn g P := by
    refine ContinuousOn.congr ?_ fun ζ _ => hgd ζ
    exact H.contMDiffOn_inverse.continuousOn.comp (hsp.prodMk
      ((MultiplicityUnique.continuousOn_diskExtension u).mono fun ζ hζ => hζ.1))
      fun ζ hζ => (hval ζ hζ).2.2.2.1
  obtain ⟨F, hFd⟩ : ∃ F : unitInterval × closedBall (0 : ℂ) 1 → X, ∀ q,
      F q = if (q.2 : ℂ) ∈ P then Φ (stripPoint q.2, (q.1 : ℝ) • g q.2) else u q.2 :=
    ⟨_, fun _ => rfl⟩
  have hin : ∀ q : unitInterval × closedBall (0 : ℂ) 1, (q.2 : ℂ) ∈ P →
      F q = Φ (stripPoint q.2, (q.1 : ℝ) • g q.2) := fun q hq => (hFd q).trans (if_pos hq)
  have hout : ∀ q : unitInterval × closedBall (0 : ℂ) 1, (q.2 : ℂ) ∉ P → F q = u q.2 :=
    fun q hq => (hFd q).trans (if_neg hq)
  -- the values at the vertices
  have hvert : ∀ (ζ : closedBall (0 : ℂ) 1) (k : Fin 4), (ζ : ℂ) = rectangleCorner h k →
      u ζ = ![x, y, z, v] k := fun ζ k hk => by
    have hn : ‖(ζ : ℂ)‖ = 1 := by
      rw [hk]
      fin_cases k <;>
        simp [rectangleCorner, heightPoint, norm_stripMap_of_re_eq_zero]
    obtain ⟨v1, v2, v3, v4, -⟩ := hu ζ hn
    fin_cases k
    · exact v1 hk
    · exact v2 (by rw [hk]; simp [rectangleCorner]) (by rw [hk]; simp [rectangleCorner])
    · refine v3 ?_ ?_
      · rw [hk]
        exact (re_stripMap_neg_of_re_eq_zero (by simp)).le
      · rw [hk]
        exact im_stripMap_mul_I h
    · exact v4 hk
  -- at a vertex
  have hvertex : ∀ (q₀ : unitInterval × closedBall (0 : ℂ) 1) (k : Fin 4),
      (q₀.2 : ℂ) ∉ P → (q₀.2 : ℂ) = rectangleCorner h k → ContinuousAt F q₀ := by
    intro q₀ k hq₀ hk O hO
    have hw := hvert _ k hk
    rw [hout q₀ hq₀, hw] at hO
    set w := ![x, y, z, v] k with hwd
    have hev : ∀ᶠ ζ in 𝓝[P] (q₀.2 : ℂ), Φ (stripPoint ζ, 0) = w := by
      rw [hk]
      exact (eventually_rectangle_deep k (R + 1)).mono fun ζ hζ =>
        H.zero_end hζ.1 k (by linarith [hζ.2])
    obtain ⟨K, hK, hKs, hrep⟩ := H.exists_representatives
    have hK' : IsCompact (K ∩ (fun p : ℝ × ℝ => Φ (p, 0)) ⁻¹' {w}) :=
      hK.of_isClosed_subset ((H.contMDiffOn.continuousOn.comp
        (Continuous.prodMk_left (0 : Fin d → ℂ)).continuousOn fun p hp => H.zero_mem
          (hKs hp)).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
    obtain ⟨m, hm, hmO⟩ := Metric.eventually_nhds_iff.1
      (hK'.eventually_forall_of_forall_eventually (x₀ := (0 : Fin d → ℂ))
        (P := fun ξ' p => (p, ξ') ∈ V ∧ Φ (p, ξ') ∈ O) fun p hp => by
        have hsw : Tendsto (fun q : (Fin d → ℂ) × (ℝ × ℝ) => (q.2, q.1)) (𝓝 (0, p)) (𝓝 (p, 0)) :=
          continuous_swap.tendsto _
        have hV := H.zero_mem (hKs hp.1)
        exact (hsw.eventually (H.isOpen_source.mem_nhds hV)).and (hsw.eventually
          ((H.contMDiffOn.continuousOn.continuousAt (H.isOpen_source.mem_nhds hV)).preimage_mem_nhds
            (by rwa [show Φ (p, 0) = w from hp.2]))))
    have hinv : ∀ᶠ w' in 𝓝 w, ∀ p ∈ K ∩ (fun p : ℝ × ℝ => Φ (p, 0)) ⁻¹' {w},
        (p, w') ∈ W ∧ ‖Ψ (p, w')‖ < m :=
      hK'.eventually_forall_of_forall_eventually (x₀ := w)
        (P := fun w' p => (p, w') ∈ W ∧ ‖Ψ (p, w')‖ < m) fun p hp => by
        obtain ⟨hW, h0⟩ := H.left_inv _ (H.zero_mem (hKs hp.1))
        rw [show Φ (p, 0) = w from hp.2] at hW h0
        have hsw : Tendsto (fun q : X × (ℝ × ℝ) => (q.2, q.1)) (𝓝 (w, p)) (𝓝 (p, w)) :=
          continuous_swap.tendsto _
        exact (hsw.eventually (H.isOpen_target.mem_nhds hW)).and (hsw.eventually
          ((H.contMDiffOn_inverse.continuousOn.continuousAt
            (H.isOpen_target.mem_nhds hW)).norm.preimage_mem_nhds
              (Iio_mem_nhds (by rwa [show Ψ (p, w) = 0 from h0, norm_zero]))))
    have hu' : Tendsto (fun q : unitInterval × closedBall (0 : ℂ) 1 => u q.2) (𝓝 q₀) (𝓝 w) :=
      hw ▸ (u.continuous.comp continuous_snd).tendsto q₀
    have hev' := ((continuous_subtype_val.comp continuous_snd).tendsto q₀).eventually
      (eventually_nhdsWithin_iff.1 hev)
    rw [mem_map]
    filter_upwards [hev', hu' hO, hu'.eventually hinv] with q hq hqO hqm
    by_cases hp : (q.2 : ℂ) ∈ P
    · obtain ⟨hs, -, -, hWu, -⟩ := hval _ hp
      have hu2 : diskExtension u (q.2 : ℂ) = u q.2 := dif_pos q.2.2
      obtain ⟨p', hp', hΦ, hΨ⟩ := hrep _ hs
      have hK0 : p' ∈ K ∩ (fun p : ℝ × ℝ => Φ (p, 0)) ⁻¹' {w} :=
        ⟨hp', (hΦ 0 (H.zero_mem (hKs hp'))).symm.trans (hq hp)⟩
      obtain ⟨hW', hlt⟩ := hqm p' hK0
      have hlt' : ‖g q.2‖ < m := by
        rw [hgd, hu2, (hΨ _ hW').2]
        exact hlt
      obtain ⟨hV', hO'⟩ := hmO (y := (q.1 : ℝ) • g q.2)
        (by rw [dist_zero_right]; exact (hball _ hp _ q.1.2).1.trans_lt hlt') p' hK0
      rw [mem_preimage, hin q hp, hΦ _ hV']
      exact hO'
    · rw [mem_preimage, hout q hp]
      exact hqO
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun q₀ => by
    by_cases hq₀ : (q₀.2 : ℂ) ∈ P
    · have ho : IsOpen {q : unitInterval × closedBall (0 : ℂ) 1 | (q.2 : ℂ) ∈ P} :=
        hP.preimage continuous_snd
      refine ContinuousOn.continuousAt (ContinuousOn.congr ?_ fun q hq => hin q hq)
        (ho.mem_nhds hq₀)
      have hc2 : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 => (q.2 : ℂ) :=
        continuous_subtype_val.comp continuous_snd
      exact H.contMDiffOn.continuousOn.comp ((hsp.comp hc2.continuousOn fun q hq => hq).prodMk
        (((continuous_subtype_val.comp continuous_fst).continuousOn).smul
          (hgc.comp hc2.continuousOn fun q hq => hq))) fun q hq => (hball _ hq _ q.1.2).2
    · have : (q₀.2 : ℂ) ∈ range (rectangleCorner h) := by
        rw [← rectangleCorners_eq]
        by_contra h'
        exact hq₀ ⟨q₀.2.2, h'⟩
      obtain ⟨k, hk⟩ := this
      exact hvertex q₀ k hq₀ hk.symm
  -- the edges
  have hedge : ∀ s : unitInterval, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h))
      Ta Tb Tc Td x y z v) ⟨fun ζ => F (s, ζ), hFc.comp (Continuous.prodMk_right s)⟩ := by
    intro s ζ hn
    show F (s, ζ) ∈ _
    obtain ⟨v1, v2, v3, v4, ea, eb, ec, ed⟩ := hu ζ hn
    by_cases hp : (ζ : ℂ) ∈ P
    · obtain ⟨hs, -, hlt, -, he⟩ := hval _ hp
      have hu2 : diskExtension u (ζ : ℂ) = u ζ := dif_pos ζ.2
      rw [hu2] at he
      have hgb : g ζ ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_zero_iff.2 (hlt.trans_lt hr)
      have hkey : ∀ (T : Set X), u ζ ∈ T →
          (∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (stripPoint ζ, w) ∈ T ↔ w ∈ realVectors d) →
          F (s, ζ) ∈ T := fun T huz hiff => by
        rw [hin (s, ζ) hp]
        refine (hiff _ (mem_ball_zero_iff.2
          (((hball _ hp _ s.2).1.trans hlt).trans_lt hr))).2 fun k => ?_
        simp [(hiff _ hgb).1 (by rwa [he]) k]
      obtain ⟨hne, h0, hh', hI⟩ : (ζ : ℂ) ≠ -Complex.I ∧ (ζ : ℂ) ≠ (heightPoint 0 : ℂ) ∧
          (ζ : ℂ) ≠ (heightPoint h : ℂ) ∧ (ζ : ℂ) ≠ Complex.I := by
        have := hp.2
        simpa only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] using this
      obtain ⟨hback, hr' | hr'⟩ := stripInv_of_norm_eq_one hn hne hI
      · have hpt : stripPoint (ζ : ℂ) = (1, (stripInv ζ).im) := by
          rw [stripPoint, hr'.2]; simp
        refine ⟨fun e => absurd e hne, fun h' _ => absurd h' (not_le.2 hr'.1),
          fun h' _ => absurd h' (not_le.2 hr'.1), fun e => absurd e hI,
          fun h' => hkey _ (ea h') fun w hw => hpt ▸ H.edge_one _ w hw,
          fun h' _ => absurd h' (not_le.2 hr'.1), fun h' _ _ => absurd h' (not_le.2 hr'.1),
          fun h' _ => absurd h' (not_le.2 hr'.1)⟩
      · set t := (stripInv (ζ : ℂ)).im with ht
        have hpt : stripPoint (ζ : ℂ) = (0, t) := by
          rw [stripPoint, hr'.2]; simp
        have him : (ζ : ℂ).im = Real.tanh (π * t) := by
          conv_lhs => rw [← hback, hr'.2]
          exact im_stripMap_mul_I t
        have hmono : ∀ {a b : ℝ}, Real.tanh (π * a) ≤ Real.tanh (π * b) → a ≤ b := fun h =>
          le_of_mul_le_mul_left (strictMono_tanh.le_iff_le.1 h) Real.pi_pos
        have ht0 : t ≠ 0 ∧ t ≠ h := (mem_rectangleStrip.1 (hpt ▸ hs)).2 rfl
        refine ⟨fun e => absurd e hne, fun _ e => ?_, fun _ e => ?_, fun e => absurd e hI,
          fun h' => absurd h' (not_le.2 hr'.1), fun h' ht' => hkey _ (eb h' ht') fun w hw =>
            hpt ▸ H.edge_lower t ?_ w hw,
          fun h' ht' ht'' => hkey _ (ec h' ht' ht'') fun w hw => hpt ▸ H.edge_middle t ?_ ?_ w hw,
          fun h' ht' => hkey _ (ed h' ht') fun w hw => hpt ▸ H.edge_upper t ?_ w hw⟩
        · have h1 : t ≤ 0 := hmono (by simpa using (him.symm.trans e).le)
          have h2 : 0 ≤ t := hmono (by simpa using (him.symm.trans e).ge)
          exact absurd (le_antisymm h1 h2) ht0.1
        · exact absurd (le_antisymm (hmono (him.symm.trans e).le) (hmono (him.symm.trans e).ge))
            ht0.2
        · exact lt_of_le_of_ne (hmono (by rw [← him]; simpa using ht')) ht0.1
        · exact lt_of_le_of_ne (hmono (by rw [← him]; simpa using ht')) ht0.1.symm
        · exact lt_of_le_of_ne (hmono (him ▸ ht'')) ht0.2
        · exact lt_of_le_of_ne (hmono (him ▸ ht')) ht0.2.symm
    · rw [hout (s, ζ) hp]
      exact hu ζ hn
  refine ⟨⟨fun ζ => F (0, ζ), hFc.comp (Continuous.prodMk_right 0)⟩, hedge 0, fun p hp => ?_, ?_⟩
  · have hz : stripMap (p.1 + p.2 * Complex.I) ∈ P := stripMap_mem_of_mem_rectangleStrip hp
    have hsp' : stripPoint (stripMap (p.1 + p.2 * Complex.I)) = p := by
      simp [stripPoint, stripInv_stripMap (show ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 by
        simpa using hp.1.1)]
    rw [stripForm, diskExtension, dif_pos hz.1]
    refine (hin (0, ⟨_, hz.1⟩) hz).trans ?_
    simp [hsp']
  · refine ⟨⟨⟨⟨F, hFc⟩, fun ζ => rfl, fun ζ => ?_⟩, hedge⟩⟩
    show F (1, ζ) = u ζ
    by_cases hp : (ζ : ℂ) ∈ P
    · rw [hin (1, ζ) hp]
      simp only [Icc.coe_one, one_smul]
      rw [(hval _ hp).2.2.2.2, diskExtension, dif_pos ζ.2]
    · exact hout (1, ζ) hp

end IsRectangleChart

end FloerAnalysis
