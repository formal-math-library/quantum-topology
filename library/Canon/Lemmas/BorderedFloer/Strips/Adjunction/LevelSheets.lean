/-
The tautological map near a point of the edge re = 1.
-/
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.BoundaryFibres
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog

/-!
# The sheets at a height

Near the point at height `T` of the edge over the α-curves the tautological map of a simple curve
is the tuple of `g` continuous sheets in the coordinate of the strip there.  The sheets through
the punctures of that height are exponentials in the chart at the puncture, the others have
different values on the α-curves at the height, none of them the puncture.

## Main definitions

* `BorderedFloer.Strips.Adjunction.IsLevel`: such sheets.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_isLevel`: they exist.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The half disc of a radius in the closed upper half-plane. -/
def halfDisc (R : ℝ) : Set ℂ :=
  ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}

/-- The map `f` of the disc is near the height `T` the tuple of the sheets `P`; those of `C` reach
the puncture at `T` with the chords `ch`, with logarithms given by `g`. -/
structure IsLevel (H : AnalyticBorderedDiagram Z)
    (f : ℂ → SymmetricProductSpace H.Surface H.genus) (T R : ℝ)
    (P : Fin H.genus → ℂ → H.Surface) (C : Finset (Fin H.genus))
    (ch : Fin H.genus → Fin (4 * k) × Fin (4 * k)) (g : Fin H.genus → ℂ → ℂ) : Prop where
  /-- The radius is positive and at most one. -/
  radius : 0 < R ∧ R ≤ 1
  /-- The sheets are continuous. -/
  continuous : ∀ i, ContinuousOn (P i) (halfDisc R)
  /-- The tuple is theirs. -/
  values : ∀ ζ ∈ halfDisc R,
    f (stripMap (East.eastPoint T ζ)) = SymmetricProductSpace.mk fun i => P i ζ
  /-- The sheets of `C` reach the puncture at the height. -/
  puncture : ∀ i ∈ C, P i 0 = H.puncture
  /-- Their logarithms. -/
  log : ∀ i ∈ C, (ch i).1 < (ch i).2 ∧ ContinuousOn (g i) (halfDisc R) ∧
    (∀ ζ ∈ halfDisc R, ζ.im = 0 → (g i ζ).im = 0) ∧
    ∀ ζ ∈ halfDisc R, P i ζ ∈ H.endChart.source ∧ (ζ ≠ 0 →
      H.endChart (P i ζ) = Complex.exp ((H.angle (ch i).2 : ℂ) * Complex.I +
        (East.exponent H (ch i) : ℂ) * upperLog ζ + g i ζ))
  /-- The other sheets are on the α-curves at the height, not at the puncture. -/
  others : ∀ i ∉ C, P i 0 ∈ H.alphaSet ∧ P i 0 ≠ H.puncture
  /-- Different sheets at the puncture have chords with different ends. -/
  ends : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (ch i).1 ≠ (ch j).1 ∧ (ch i).2 ≠ (ch j).2
  /-- They are different there. -/
  injOn : InjOn (fun i => P i 0) (↑C)ᶜ

variable {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- Near a point of the edge every fibre has `g` points, and the tautological map lists their
values. -/
theorem exists_full_halfDisc (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (T : ℝ) :
    ∃ R > 0, R ≤ 1 ∧ ∀ ζ ∈ halfDisc R,
      {q | q ∉ Pm ∪ Pp ∧ v q = East.eastPoint T ζ}.ncard = H.genus ∧
      ∃ s : Finset X, (∀ q, q ∈ s ↔ q ∉ Pm ∪ Pp ∧ v q = East.eastPoint T ζ) ∧
        SymmetricProductSpace.points (diskExtension w (stripMap (East.eastPoint T ζ))) =
          s.val.map u := by
  classical
  have := h.source.1
  have := h.source.2
  obtain ⟨hf, hnc, hcount, hcirc⟩ := h.exists_fibre_count
  obtain ⟨w', hw', -, hedge, -, -⟩ := h.exists_isTautological
  obtain ⟨B, hB, hBw⟩ := hw
  set bad : Set ℂ := (v '' {q | ¬ DiscBranchedCover.IsSimplePoint
      (StripCover.completion v Pm Pp) q} ∪ (fun p : ℝ × ℝ => (p.1 + p.2 * Complex.I : ℂ)) '' B) ∩
    {c | c.re ≠ 1}
  have hbad : bad.Finite :=
    (((hf.finite_not_isSimplePoint hnc).image v).union (hB.image _)).inter_of_left _
  have hnot : East.eastPoint T 0 ∉ bad := fun hh => hh.2 (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((East.continuous_eastPoint T).continuousAt.preimage_mem_nhds
      (hbad.isClosed.isOpen_compl.mem_nhds hnot))
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), (min_le_right _ _).trans (by norm_num),
    fun ζ hζ => ?_⟩
  have hζn : ‖ζ‖ < 1 / 2 := (mem_ball_zero_iff.1 hζ.1).trans_le (min_le_right _ _)
  set c := East.eastPoint T ζ
  have hre : c.re ∈ Icc (0 : ℝ) 1 := East.eastPoint_mem_strip T (by linarith) hζ.2
  have hpos : 0 < c.re := by
    rw [East.eastPoint_re]
    linarith [(le_abs_self ζ.im).trans (Complex.abs_im_le_norm ζ)]
  have hgood : c.re ≠ 1 → c ∉ bad := fun _ => hball (ball_subset_ball (min_le_left _ _) hζ.1)
  have hfib := h.isStripMap.completion_fibre hre
  refine ⟨?_, ?_⟩
  · rw [← hfib]
    refine hcount _ (StripCover.norm_toDisc_le hre) fun q hq => ?_
    rcases eq_or_ne c.re 1 with h1 | h1
    · exact hcirc q (by rw [hq]; exact StripCover.norm_toDisc_of_line (Or.inr h1))
    · by_contra hns
      obtain ⟨-, hv⟩ := hfib.subset hq
      exact hgood h1 ⟨Or.inl ⟨q, hns, hv⟩, h1⟩
  · have hc : ((c.re : ℂ) + c.im * Complex.I) = c := Complex.re_add_im c
    rcases eq_or_ne c.re 1 with h1 | h1
    · obtain ⟨s, hs, hsw⟩ := hedge (c.re, c.im) (Or.inr h1)
      refine ⟨s, fun q => by rw [hs, hc], ?_⟩
      rw [IsTautological.unique ⟨B, hB, hBw⟩ hw', ← hsw, stripForm]
      simp only [hc]
    · obtain ⟨s, hs, hsw⟩ := hBw (c.re, c.im)
        (fun hp => hgood h1 ⟨Or.inr ⟨_, hp, hc⟩, h1⟩) ⟨hpos, lt_of_le_of_ne hre.2 h1⟩
      refine ⟨s, fun q => by rw [hs, hc], ?_⟩
      rw [← hsw, stripForm]
      simp only [hc]

/-- **The sheets at a height.** -/
theorem exists_isLevel (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ b : ℂ, (J s a b : ℂ) = Complex.I * b) (T : ℝ)
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {lab : X → Fin (4 * k) × Fin (4 * k)}
    (hlab : BijOn lab {q | q ∈ E ∧ v q = 1 + T * Complex.I} ↑ρ)
    (hch : ∀ q ∈ E, v q = 1 + T * Complex.I → H.HasChord u q (lab q)) :
    ∃ R P C ch g, IsLevel H (diskExtension w) T R P C ch g ∧ BijOn ch ↑C ↑ρ := by
  classical
  obtain ⟨R₀, hR₀, hR₀1, hfull⟩ := exists_full_halfDisc h.toIsCurveData hw T
  obtain ⟨S, hS, hSi, hSall⟩ := East.exists_sheets h.toIsCurveData hR₀ hR₀1
    fun ζ hζ => (hfull ζ hζ).1
  have h0 : (0 : ℂ) ∈ halfDisc R₀ := ⟨mem_ball_self hR₀, le_refl (0 : ℝ)⟩
  have hv0 : ∀ i, S i 0 ∉ Pm ∪ Pp ∧ v (S i 0) = 1 + T * Complex.I := fun i => by
    simpa [East.eastPoint] using (hS i).lifts 0 h0
  set C : Finset (Fin H.genus) := Finset.univ.filter fun i => S i 0 ∈ E
  have hC : ∀ {i}, i ∈ C ↔ S i 0 ∈ E := fun {i} => by simp [C]
  have hlog : ∀ i ∈ C, ∃ r > 0, r ≤ R₀ ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g z).im = 0) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, u (S i z) ∈ H.endChart.source ∧ (z ≠ 0 →
        H.endChart (u (S i z)) = Complex.exp ((H.angle (lab (S i 0)).2 : ℂ) * Complex.I +
          (East.exponent H (lab (S i 0)) : ℂ) * upperLog z + g z)) := fun i hi =>
    (hS i).exists_log_at h.toIsCurveData hR₀ hR₀1 hV hJ (hC.1 hi) (hch _ (hC.1 hi) (hv0 i).2)
  choose! r hr hrR g hgd hgr hge using hlog
  obtain ⟨R, hRC, hRpos : 0 < R, hRR : R ≤ R₀⟩ :=
    ((C.eventually_all.2 fun i hi => eventually_le_nhds (hr i hi)).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin.and
        ((eventually_le_nhds hR₀).filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ R in 𝓝[>] (0 : ℝ), (∀ i ∈ C, R ≤ r i) ∧ R ∈ Ioi (0 : ℝ) ∧ R ≤ R₀).exists
  have hsub : halfDisc R ⊆ halfDisc R₀ := inter_subset_inter_left _ (ball_subset_ball hRR)
  have hsubC : ∀ i ∈ C, halfDisc R ⊆ ball (0 : ℂ) (r i) ∩ {z : ℂ | 0 ≤ z.im} := fun i hi =>
    inter_subset_inter_left _ (ball_subset_ball (hRC i hi))
  refine ⟨R, fun i ζ => u (S i ζ), C, fun i => lab (S i 0), g,
    { radius := ⟨hRpos, hRR.trans hR₀1⟩
      continuous := fun i => h.continuous.1.comp_continuousOn ((hS i).continuousOn.mono hsub)
      values := fun ζ hζ => ?_
      puncture := fun i hi => (h.eq_puncture_iff _).2 (hC.1 hi)
      log := fun i hi => ⟨(hch _ (hC.1 hi) (hv0 i).2).1,
        (hgd i hi).continuousOn.mono fun ζ hζ => (hsubC i hi hζ).1,
        fun ζ hζ => hgr i hi ζ (hsubC i hi hζ).1, fun ζ hζ => hge i hi ζ (hsubC i hi hζ)⟩
      others := fun i hi => ⟨h.mem_alphaSet (hv0 i).1 (by rw [(hv0 i).2]; simp),
        fun e => hi (hC.2 ((h.eq_puncture_iff _).1 e))⟩
      ends := fun i hi j hj hne => ?_
      injOn := fun i hi j _ e => hSi 0 h0 (h.eq_of_edge (hv0 i).1 (hv0 j).1
        (Or.inr (by rw [(hv0 i).2]; simp)) (by rw [(hv0 i).2, (hv0 j).2]) e
        fun e' => hi (Finset.mem_coe.2 (hC.2 ((h.eq_puncture_iff _).1 e')))) },
    ⟨fun i hi => hlab.mapsTo ⟨hC.1 hi, (hv0 i).2⟩, fun i hi j hj e => hSi 0 h0
      (hlab.injOn ⟨hC.1 hi, (hv0 i).2⟩ ⟨hC.1 hj, (hv0 j).2⟩ e), fun c hc => ?_⟩⟩
  · obtain ⟨-, s, hs, hsw⟩ := hfull ζ (hsub hζ)
    refine SymmetricProductSpace.ext ?_
    have hs' : s = Finset.univ.image fun i => S i ζ := Finset.ext fun q => by
      simp only [hs, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => hSall ζ (hsub hζ) q h1 h2,
        fun ⟨i, hi⟩ => hi ▸ (hS i).lifts ζ (hsub hζ)⟩
    rw [hsw, hs', Finset.image_val_of_injOn ((hSi ζ (hsub hζ)).injOn), Multiset.map_map,
      SymmetricProductSpace.points_mk, ← Fin.univ_val_map]
    rfl
  · have key : ∀ e : ℝ, |e| < R → e ≠ 0 → ∀ i ∈ C, ∀ (p : Fin (4 * k)),
        H.angle (lab (S i 0)).2 + East.exponent H (lab (S i 0)) * (upperLog (e : ℂ)).im =
          H.angle p → u (S i e) ∈ range (H.arc (Z.matching p)) := by
      intro e he he0 i hi p hp
      have heD : (e : ℂ) ∈ halfDisc R := ⟨by simpa using he, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
      obtain ⟨hsrc, hexp⟩ := hge i hi _ (hsubC i hi heD)
      refine CurveOccupancy.mem_arc_of_polar hsrc ?_
      rw [hexp (by simpa using he0), Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, ← hp]
      congr 1
      have := hgr i hi _ (hsubC i hi heD).1 (by simp)
      apply Complex.ext <;> simp [this]
    have sep : ∀ e : ℝ, |e| < R → e ≠ 0 → ∀ p : Fin (4 * k),
        u (S i e) ∈ range (H.arc (Z.matching p)) → u (S j e) ∈ range (H.arc (Z.matching p)) →
          False := by
      intro e he he0 p hi' hj'
      have heD : (e : ℂ) ∈ halfDisc R := ⟨by simpa using he, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
      have hedge : East.eastPoint T (e : ℂ) = 1 + ((T + e : ℝ) : ℂ) * Complex.I :=
        Complex.ext (by simp) (by simp)
      have hnp : ∀ {l}, l ∈ C → S l e ∉ Pm ∪ Pp ∪ E := fun {l} hl hh => by
        rcases hh with hh | hh
        · exact ((hS l).lifts _ (hsub heD)).1 hh
        · obtain ⟨hsrc, hexp⟩ := hge l hl _ (hsubC l hl heD)
          have := hexp (by simpa using he0)
          rw [(h.eq_puncture_iff _).2 hh, H.endChart_spec.2.1] at this
          exact Complex.exp_ne_zero _ this.symm
      exact hne (hSi _ (hsub heD) ((h.monotone (T + e)).2.2 (Z.matching p)
        ⟨hnp hi, hedge ▸ ((hS i).lifts _ (hsub heD)).2, hi'⟩
        ⟨hnp hj, hedge ▸ ((hS j).lifts _ (hsub heD)).2, hj'⟩))
    have hR2 : |R / 2| < R ∧ |-(R / 2)| < R := by
      rw [abs_neg, abs_of_pos (half_pos hRpos)]
      exact ⟨half_lt_self hRpos, half_lt_self hRpos⟩
    refine ⟨fun e => sep (-(R / 2)) hR2.2 (neg_ne_zero.2 (half_pos hRpos).ne') _
      (key _ hR2.2 (neg_ne_zero.2 (half_pos hRpos).ne') i hi _ ?_)
      (key _ hR2.2 (neg_ne_zero.2 (half_pos hRpos).ne') j hj (lab (S i 0)).1 ?_),
      fun e => sep (R / 2) hR2.1 (half_pos hRpos).ne' _
      (key _ hR2.1 (half_pos hRpos).ne' i hi _ ?_)
      (key _ hR2.1 (half_pos hRpos).ne' j hj (lab (S i 0)).2 ?_)⟩
    · rw [upperLog_im_of_neg (by simp) (by simpa using half_pos hRpos), East.exponent,
        div_mul_cancel₀ _ Real.pi_pos.ne']
      ring
    · rw [upperLog_im_of_neg (by simp) (by simpa using half_pos hRpos), East.exponent,
        div_mul_cancel₀ _ Real.pi_pos.ne', e]
      ring
    · rw [upperLog_im_of_pos (by simp) (by simpa using half_pos hRpos), mul_zero, add_zero]
    · rw [upperLog_im_of_pos (by simp) (by simpa using half_pos hRpos), mul_zero, add_zero, e]
  · obtain ⟨q, ⟨hqE, hqv⟩, rfl⟩ := hlab.surjOn hc
    obtain ⟨i, hi⟩ := hSall 0 h0 q (fun hh => disjoint_left.1 h.punctures.2.2.2 hh hqE)
      (by simpa [East.eastPoint] using hqv)
    exact ⟨i, Finset.mem_coe.2 (hC.2 (hi ▸ hqE)), by simp [hi]⟩

end BorderedFloer.Strips.Adjunction
