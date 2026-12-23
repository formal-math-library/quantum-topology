/-
The tautological maps of the curves glued from two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueFacts
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleRoots
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleValuesFamily
import Canon.Lemmas.BorderedFloer.Strips.Generic.Constancy
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.TautologicalFamily

/-!
# The tautological maps at two merging sheets

The tuple of a glued curve over a point off the inner half disc is that of the old source, and over
a point of it the values on the two sheets are replaced by those of the piece at the two roots.  So
on the old source the tautological map is that of a map which, about each fibre, is continuous in
the numbers, the parameter and the family, up to no merging: there the roots are numbered by
nearness to a root of the limit, and over the centre both values tend to the puncture.  Hence the
tautological map is continuous on the matched zeros and the points without merging, and glued
curves near a curve have its domain.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair.mixedCurve`: the map on the old source with the values of
  the piece near the centres.

## Main results

* `BorderedFloer.Strips.East.DoublePair.exists_continuousOn_tautological`: the continuous map.
* `BorderedFloer.Strips.East.DoublePair.eventually_isDomain`: the domain.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- The map on the old source with the values of the piece, at the roots numbered by nearness to
`t`, at the points of the sheets with coordinates of norm at most `c`. -/
def mixedCurve (t : ℂ) (c : ℝ) (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p)
    (r : X) : H.Surface :=
  if h : s ≠ 0 ∧ ∃ k, r ∈ D.disc k ∧ ‖D.coordOf k r‖ ≤ c then
    D.innerCurve s η (nearRoot s.1 s.2 t h.2.choose (D.coordOf h.2.choose r))
  else D.outerCurve s η r

variable {t : ℂ} {c : ℝ} {s : ℝ × ℝ} {η : Fin M.cover.size → TR.StripSections 1 p}

/-- Near a centre the values are those of the piece. -/
theorem mixedCurve_of_le (hs : s ≠ 0) {k : Bool} {r : X} (hr : r ∈ D.disc k)
    (hc : ‖D.coordOf k r‖ ≤ c) :
    D.mixedCurve t c s η r = D.innerCurve s η (nearRoot s.1 s.2 t k (D.coordOf k r)) := by
  classical
  have h : s ≠ 0 ∧ ∃ k, r ∈ D.disc k ∧ ‖D.coordOf k r‖ ≤ c := ⟨hs, k, hr, hc⟩
  rw [mixedCurve, dif_pos h, D.eq_of_mem_disc h.2.choose_spec.1 hr]

/-- Elsewhere it is the map on the old source. -/
theorem mixedCurve_of_lt {r : X} (h : ∀ k, r ∈ D.disc k → c < ‖D.coordOf k r‖) :
    D.mixedCurve t c s η r = D.outerCurve s η r := by
  classical
  rw [mixedCurve, dif_neg]
  rintro ⟨-, k, hk, hle⟩
  exact (h k hk).not_ge hle

/-- Without merging it is the map of the model. -/
theorem mixedCurve_zero (t : ℂ) (c : ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) :
    D.mixedCurve t c 0 η = M.curve η := by
  classical
  funext r
  rw [mixedCurve, dif_neg (fun h => h.1 rfl), D.outerCurve_zero]

namespace IsGlued

variable {D} {b : M.data.Parameter} {β : ℝ} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'} {j : ℂ → X'}
  (h : D.IsGlued b β s f i j)
include h

/-- **On the old source**, with the values of the piece near the centres, a glued curve has the
same tautological map. -/
theorem isTautological_mixedCurve
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η) (t : ℂ) (hc₁ : 8 * s.1 < c) (hc₂ : 8 * s.2 < c) (hcg : c < D.gluingRadius)
    {T : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve s η i j) (gluedProj f) T) :
    IsTautological H Pm Pp (D.mixedCurve t c s η) (M.data.deform b) T := by
  classical
  obtain ⟨hp, hq, -, -⟩ := h.small
  obtain ⟨hg, hg3, hlt⟩ := D.gluingRadius_spec
  have hs : s ≠ 0 := fun e => hp.ne' (by simp [e])
  -- the branch values
  set e := ((-(4 * s.1 * s.2) : ℝ) : ℂ) ^ (2⁻¹ : ℂ) with he
  have hB : {w : ℂ | (w - ((s.2 - s.1 : ℝ) : ℂ)) ^ 2 = -((4 * s.1 * s.2 : ℝ) : ℂ)}.Finite := by
    refine (({((s.2 - s.1 : ℝ) : ℂ) + e, ((s.2 - s.1 : ℝ) : ℂ) - e} : Set ℂ).toFinite).subset
      fun w hw => ?_
    have he2 : e ^ 2 = -((4 * s.1 * s.2 : ℝ) : ℂ) := by rw [he]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hw.trans he2.symm) with hh | hh
    · exact .inl (by linear_combination hh)
    · exact .inr (by rw [mem_singleton_iff]; linear_combination hh)
  set φ : X → X' := fun r =>
    if hr : ∃ k, r ∈ D.disc k ∧ ‖D.coordOf k r‖ < D.gluingRadius then
      j (if ‖D.coordOf hr.choose r‖ ≤ c then
          nearRoot s.1 s.2 t hr.choose (D.coordOf hr.choose r)
        else sheetRoot s.1 s.2 hr.choose (D.coordOf hr.choose r))
    else i r with hφ
  -- on the old part it is the map of that part
  have hφo : ∀ a ∈ D.outer, φ a = i a ∧ D.mixedCurve t c s η a = D.outerCurve s η a := by
    intro a ha
    have hfar : ∀ k, a ∈ D.disc k → D.gluingRadius ≤ ‖D.coordOf k a‖ := fun k hk =>
      D.gluingRadius_le_coordOf ha hk
    refine ⟨?_, D.mixedCurve_of_lt fun k hk => hcg.trans_le (hfar k hk)⟩
    rw [hφ]
    exact dif_neg fun ⟨k, hk, hlt⟩ => (hfar k hk).not_gt hlt
  refine IsTautological.of_bijOn (φ := φ) (hB.image (eastPoint (t₀ + β))) (fun c₀ _ hcB => ?_) hT
  rw [show {x | x ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f x = c₀} =
    {x | x ∉ i '' (Pm ∪ Pp) ∧ gluedProj f x = c₀} by rw [image_union]]
  by_cases hnear : c₀ ∈ eastPoint (t₀ + β) '' (ball 0 D.gluingRadius ∩ {w | 0 ≤ w.im})
  swap
  · obtain ⟨hfib, hsub⟩ := h.fibre_of_far hnear
    refine ⟨?_, fun a haP ha => ?_⟩
    · rw [hfib]
      exact ((h.injOn_left.mono hsub).bijOn_image).congr fun a ha => ((hφo a (hsub ha)).1).symm
    · rw [(hφo a (hsub ⟨haP, ha⟩)).1, (hφo a (hsub ⟨haP, ha⟩)).2,
        h.gluedCurve_left η (hsub ⟨haP, ha⟩)]
  obtain ⟨w, hw, rfl⟩ := hnear
  obtain ⟨hfib, hout, hrange, hdisj⟩ := h.fibre_of_near hw
  rw [hfib]
  have hwD : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw.1).trans (by linarith)), hw.2⟩
  have hwb : (w - ((s.2 - s.1 : ℝ) : ℂ)) ^ 2 ≠ -((4 * s.1 * s.2 : ℝ) : ℂ) :=
    fun hh => hcB (mem_image_of_mem _ hh)
  set z : Bool → ℂ := fun k =>
    if ‖w‖ ≤ c then nearRoot s.1 s.2 t k w else sheetRoot s.1 s.2 k w with hz
  -- the two roots
  have hroots : (∀ k, 0 ≤ (z k).im ∧ z k ≠ 0 ∧ doubleCover s.1 s.2 (z k) = w) ∧
      (∀ y, 0 ≤ y.im → y ≠ 0 → doubleCover s.1 s.2 y = w → ∃ k, y = z k) ∧ z true ≠ z false := by
    by_cases hwc : ‖w‖ ≤ c
    · obtain ⟨h1, h2, h3⟩ := nearRoot_spec (t := t) hp hq hw.2
      simp only [hz, if_pos hwc]
      exact ⟨h1, fun y _ hy => h2 y hy, h3 hwb⟩
    · have h1 : s.1 < ‖w‖ / 8 := by linarith [not_le.1 hwc]
      have h2 : s.2 < ‖w‖ / 8 := by linarith [not_le.1 hwc]
      have hsr := fun k => sheetRoot_spec hp hq h1 h2 hw.2 k
      simp only [hz, if_neg hwc]
      refine ⟨fun k => ⟨(hsr k).1, (hsr k).2.1, (hsr k).2.2.1⟩, fun y hyi hy hyw =>
        ⟨sheetIndex s.1 s.2 y, ?_⟩, fun e => ?_⟩
      · have := eq_sheetRoot hp hq hyi hy (hyw.symm ▸ h1) (hyw.symm ▸ h2)
        rwa [hyw] at this
      · have := (hsr true).2.2.2
        rw [e, (hsr false).2.2.2] at this
        exact Bool.false_ne_true this
  obtain ⟨hz1, hz2, hz3⟩ := hroots
  have hzp : ∀ k, z k ∈ D.piece s := fun k =>
    root_mem_piece hw.1 (hz1 k).1 (hz1 k).2.1 (hz1 k).2.2
  have hsheet : ∀ k, φ (D.sheet k w) = j (z k) ∧
      D.mixedCurve t c s η (D.sheet k w) = D.innerCurve s η (z k) := fun k => by
    obtain ⟨hd, hco, -⟩ := D.sheet_spec k hwD
    have hr : ∃ k', D.sheet k w ∈ D.disc k' ∧ ‖D.coordOf k' (D.sheet k w)‖ < D.gluingRadius :=
      ⟨k, hd, by rw [hco]; exact mem_ball_zero_iff.1 hw.1⟩
    refine ⟨?_, ?_⟩
    · rw [hφ]
      dsimp only
      rw [dif_pos hr, D.eq_of_mem_disc hr.choose_spec.1 hd, hco]
    · by_cases hwc : ‖w‖ ≤ c
      · rw [D.mixedCurve_of_le hs hd (hco.symm ▸ hwc), hco]
        simp only [hz, if_pos hwc]
      · rw [D.mixedCurve_of_lt fun k' hk' => by
          rw [D.eq_of_mem_disc hk' hd, hco]; exact not_le.1 hwc]
        simp only [hz, if_neg hwc]
        exact D.outerCurve_sheet_eq hp hq hmatch k hw.2 (by linarith [not_le.1 hwc])
          (by linarith [not_le.1 hwc]) (by linarith [mem_ball_zero_iff.1 hw.1])
  set F := {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = eastPoint (t₀ + β) w}
  have hFout : F \ range (fun k => D.sheet k w) ⊆ D.outer := fun a ha => (hout.symm.subset ha).2
  refine ⟨⟨fun a ha => ?_, fun a ha a' ha' hee => ?_, ?_⟩, fun a haP ha => ?_⟩
  · by_cases har : a ∈ range fun k => D.sheet k w
    · obtain ⟨k, rfl⟩ := har
      rw [(hsheet k).1]
      exact .inr (mem_image_of_mem j (hz1 k))
    · rw [(hφo a (hFout ⟨ha, har⟩)).1]
      exact .inl (mem_image_of_mem i ⟨ha, har⟩)
  · by_cases har : a ∈ range fun k => D.sheet k w <;>
      by_cases har' : a' ∈ range fun k => D.sheet k w
    · obtain ⟨k, rfl⟩ := har
      obtain ⟨k', rfl⟩ := har'
      rw [(hsheet k).1, (hsheet k').1] at hee
      have hk := h.injOn_right (hzp k) (hzp k') hee
      cases k <;> cases k'
      exacts [rfl, absurd hk.symm hz3, absurd hk hz3, rfl]
    · obtain ⟨k, rfl⟩ := har
      rw [(hsheet k).1, (hφo a' (hFout ⟨ha', har'⟩)).1] at hee
      exact (disjoint_left.1 hdisj (mem_image_of_mem i ⟨ha', har'⟩)
        ⟨_, hz1 k, hee⟩).elim
    · obtain ⟨k, rfl⟩ := har'
      rw [(hsheet k).1, (hφo a (hFout ⟨ha, har⟩)).1] at hee
      exact (disjoint_left.1 hdisj (mem_image_of_mem i ⟨ha, har⟩)
        ⟨_, hz1 k, hee.symm⟩).elim
    · rw [(hφo a (hFout ⟨ha, har⟩)).1, (hφo a' (hFout ⟨ha', har'⟩)).1] at hee
      exact h.injOn_left (hFout ⟨ha, har⟩) (hFout ⟨ha', har'⟩) hee
  · rintro _ (⟨a, ha, rfl⟩ | ⟨y, ⟨hyi, hy, hyw⟩, rfl⟩)
    · exact ⟨a, ha.1, (hφo a (hFout ha)).1⟩
    · obtain ⟨k, rfl⟩ := hz2 y hyi hy hyw
      exact ⟨D.sheet k w, hrange ⟨k, rfl⟩, (hsheet k).1⟩
  · by_cases har : a ∈ range fun k => D.sheet k w
    · obtain ⟨k, rfl⟩ := har
      rw [(hsheet k).1, (hsheet k).2, h.gluedCurve_right hmatch (hzp k)]
    · have hao := hFout ⟨⟨haP, ha⟩, har⟩
      rw [(hφo a hao).1, (hφo a hao).2, h.gluedCurve_left η hao]

/-- A glued curve with as many lower punctures as the genus has a tautological map. -/
theorem exists_isTautological_gluedCurve (hPm : Pm.ncard = H.genus)
    (hU : Continuous (D.gluedCurve s η i j)) :
    ∃ T, IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve s η i j) (gluedProj f) T := by
  have := h.surface.1
  have := h.surface.2
  have hv' : IsStripMap (gluedProj f) (i '' Pm) (i '' Pp) :=
    h.isDiscMap.1.isStripMap_stripInv h.isDiscMap.2 (fun _ => rfl)
      (fun _ => h.map_eq_one_iff.symm) (fun _ => h.map_eq_neg_one_iff.symm)
  have hncard : (i '' Pm).ncard = H.genus := by
    rw [(h.injOn_left.mono fun a ha => D.mem_outer_of_puncture (.inl ha)).ncard_image, hPm]
  obtain ⟨G, -, -, hG⟩ := exists_tuple_of_isStripMap (H := H) hv' hncard
  exact (hG _ hU).imp fun _ hT => hT.1

end IsGlued

/-- About a point of the old source with no small coordinate the map is that of the old source. -/
private theorem tendsto_mixedCurve_outer [T2Space X] {α : Type*} {l : Filter α} {S : α → ℝ × ℝ}
    {F : α → Fin M.cover.size → TR.StripSections 1 p} {R : α → X}
    {η₁ : Fin M.cover.size → TR.StripSections 1 p} {r : X} (hS : Tendsto S l (𝓝 s))
    (hF : Tendsto F l (𝓝 η₁)) (hR : Tendsto R l (𝓝 r)) (hc : c < D.radius)
    (hr : ∀ k, r ∈ D.disc k → c < ‖D.coordOf k r‖)
    (hout : ContinuousAt (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × X =>
      D.outerCurve a.1.1 a.1.2 a.2) ((s, η₁), r)) :
    Tendsto (fun a => D.mixedCurve t c (S a) (F a) (R a)) l (𝓝 (D.mixedCurve t c s η₁ r)) := by
  rw [D.mixedCurve_of_lt hr]
  refine (hout.tendsto.comp ((hS.prodMk_nhds hF).prodMk_nhds hR)).congr' ?_
  have hev : ∀ k, ∀ᶠ a in l, R a ∉ D.sheet k '' (closedBall (0 : ℂ) c ∩ {w | 0 ≤ w.im}) := by
    refine fun k => hR.eventually
      ((D.isCompact_sheet_image k hc).isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨w, hw, rfl⟩
    obtain ⟨hd, hco, -⟩ := D.sheet_spec k (w := w) ⟨closedBall_subset_ball hc hw.1, hw.2⟩
    exact (hr k hd).not_ge (hco.symm ▸ mem_closedBall_zero_iff.1 hw.1)
  filter_upwards [eventually_all.2 hev] with a ha
  refine (D.mixedCurve_of_lt fun k hk => ?_).symm
  by_contra hn
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
  exact ha k ⟨_, ⟨mem_closedBall_zero_iff.2 (not_lt.1 hn), hw.2⟩, he⟩

variable [BorderedRiemannSurface X] [CompactSpace X] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The two numbered roots at the limit of a target that is a root. -/
private theorem nearRoot_eq {w : ℂ}
    (ht : t ^ 2 - (w + ((s.1 - s.2 : ℝ) : ℂ)) * t - ((s.1 * s.2 : ℝ) : ℂ) = 0) (k : Bool) :
    nearRoot s.1 s.2 t k w = if k then t else w + ((s.1 - s.2 : ℝ) : ℂ) - t :=
  tendsto_nhds_unique (Y := Unit) (l := ⊤) tendsto_const_nhds
    (tendsto_nearRoot tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds ht k)

/-- About a point of a sheet with a small coordinate the map tends to its value. -/
private theorem tendsto_mixedCurve_sheet (hp : 2 < p) (hp' : p ≠ ⊤) {α : Type*} {l : Filter α}
    {S : α → ℝ × ℝ} {F : α → Fin M.cover.size → TR.StripSections 1 p} {R : α → X}
    {η₁ : Fin M.cover.size → TR.StripSections 1 p} {δ : ℝ} {k : Bool} {r : X}
    (hS : Tendsto S l (𝓝 s)) (hF : Tendsto F l (𝓝 η₁)) (hR : Tendsto R l (𝓝 r))
    (hr : r ∈ D.disc k) (hc : ‖D.coordOf k r‖ < c) (hcg : c < D.gluingRadius)
    (hsol : ∀ᶠ a in l, S a ≠ 0 → 0 < (S a).1 ∧ 0 < (S a).2 ∧
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (F a) i) x‖ ≤ δ) ∧
      (∀ k, DifferentiableOn ℂ (D.reading (F a) k) (ball 0 D.cut.rIn)) ∧
      (D.left - D.lower) * Real.log (S a).1 + (D.right - D.lower) * Real.log (S a).2 =
        D.matchValue (F a))
    (hcurve : ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      M.curve a.1 a.2) (η₁, r))
    (h0 : s = 0 → D.coordOf k r = 0)
    (hpos : s ≠ 0 → 0 < s.1 ∧ 0 < s.2 ∧
      (∀ k, DifferentiableOn ℂ (D.reading η₁ k) (ball 0 D.cut.rIn)) ∧
      (∀ z ∈ D.piece s, ‖D.innerValue s η₁ z‖ < M.size * Real.exp M.radius) ∧
      t ^ 2 - (D.coordOf k r + ((s.1 - s.2 : ℝ) : ℂ)) * t - ((s.1 * s.2 : ℝ) : ℂ) = 0) :
    Tendsto (fun a => D.mixedCurve t c (S a) (F a) (R a)) l (𝓝 (D.mixedCurve t c s η₁ r)) := by
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  obtain ⟨hwD, hre⟩ := D.exists_sheet_eq k hr
  set w := D.coordOf k r
  have hW : Tendsto (fun a => D.coordOf k (R a)) l (𝓝 w) :=
    ((D.continuousOn_coordOf k).continuousAt ((D.isOpen_disc k).mem_nhds hr)).tendsto.comp hR
  have hin : ∀ᶠ a in l, R a ∈ D.disc k ∧ ‖D.coordOf k (R a)‖ ≤ c :=
    (hR.eventually ((D.isOpen_disc k).mem_nhds hr)).and (hW.norm.eventually (eventually_le_nhds hc))
  set ζ := fun a => nearRoot (S a).1 (S a).2 t k (D.coordOf k (R a))
  by_cases hs : s = 0
  · subst hs
    have hw0 : w = 0 := h0 rfl
    rw [D.mixedCurve_zero]
    have hlim : M.curve η₁ r = H.puncture := by
      conv_lhs => rw [← hre, D.curve_sheet η₁ k hwD]
      rw [(M.isCentre.eq_puncture_iff _).2 ((D.sheet_mem_east_iff k hwD).2 hw0),
        H.endChart_spec.2.1, zero_mul, ← H.endChart_spec.2.1,
        H.endChart.left_inv H.endChart_spec.1]
    rw [hlim]
    have h₀ : Tendsto (fun a => M.curve (F a) (R a)) l (𝓝 H.puncture) :=
      hlim ▸ hcurve.tendsto.comp (hF.prodMk_nhds hR)
    have h₁ : Tendsto (fun a => H.endChart.symm (D.innerValue (S a) (F a) (ζ a)))
        (l ⊓ 𝓟 {a | ¬ S a = 0}) (𝓝 H.puncture) := by
      have hev : ∀ᶠ a in l ⊓ 𝓟 {a | ¬ S a = 0}, (0 < (S a).1 ∧ 0 < (S a).2 ∧ ζ a ≠ 0) ∧
          (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (F a) i) x‖ ≤ δ) ∧
          (∀ k, DifferentiableOn ℂ (D.reading (F a) k) (ball 0 D.cut.rIn)) ∧
          (D.left - D.lower) * Real.log (S a).1 + (D.right - D.lower) * Real.log (S a).2 =
            D.matchValue (F a) ∧ doubleCover (S a).1 (S a).2 (ζ a) = D.coordOf k (R a) := by
        refine eventually_inf_principal.2 ?_
        filter_upwards [hsol, hin] with a ha hina hne
        obtain ⟨hp0, hq0, hle, hd, hm⟩ := ha hne
        obtain ⟨-, hz, hz'⟩ :=
          (nearRoot_spec (t := t) hp0 hq0 (D.exists_sheet_eq k hina.1).1.2).1 k
        exact ⟨⟨hp0, hq0, hz⟩, hle, hd, hm, hz'⟩
      have hv0 := D.tendsto_innerValue_centre (p := p) hp' hv hbd
        (hev.mono fun a ha => ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩) (hS.mono_left inf_le_left)
        ((hw0 ▸ hW.mono_left inf_le_left).congr' (hev.mono fun a ha => ha.2.2.2.2.symm))
      have hsymm : H.endChart.symm 0 = H.puncture := by
        rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
      exact hsymm ▸ ((H.endChart.continuousAt_symm (by
        rw [← H.endChart_spec.2.1]
        exact H.endChart.map_source H.endChart_spec.1)).tendsto.comp hv0)
    classical
    refine ((Tendsto.if (p := fun a => S a = 0) (h₀.mono_left inf_le_left) h₁)).congr' ?_
    filter_upwards [hin] with a ha
    split_ifs with hz
    · rw [hz, D.mixedCurve_zero]
    · exact (D.mixedCurve_of_le hz ha.1 ha.2).symm
  obtain ⟨hp0, hq0, hd₁, hsmall, ht⟩ := hpos hs
  obtain ⟨hzi, hz, hzw⟩ := (nearRoot_spec (t := t) hp0 hq0 hwD.2).1 k
  have hζ : Tendsto ζ l (𝓝 (nearRoot s.1 s.2 t k w)) := by
    rw [nearRoot_eq ht k]
    exact tendsto_nearRoot ((continuous_fst.tendsto s).comp hS) ((continuous_snd.tendsto s).comp hS)
      hW ht k
  have hne : ∀ᶠ a in l, S a ≠ 0 := hS.eventually (eventually_ne_nhds hs)
  have hv1 := D.tendsto_innerValue hp hp'
    ((hsol.and hne).mono fun a ha => (ha.1 ha.2).2.2.2.1) hd₁ hS hF hζ hzi hz
    (by rw [hzw]; linarith)
  rw [D.mixedCurve_of_le hs hr hc.le]
  have hzp : nearRoot s.1 s.2 t k w ∈ D.piece s :=
    ⟨hzi, hz, by rw [hzw]; linarith⟩
  refine ((H.endChart.continuousAt_symm ?_).tendsto.comp hv1).congr' ?_
  · rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
    exact (hsmall _ hzp).trans M.east_spec.2.2.1
  · filter_upwards [hin, hne] with a ha hna
    exact (D.mixedCurve_of_le hna ha.1 ha.2).symm

/-- What holds near no merging and the reference: an adapted structure, small readings, small
values in the discs and on the piece, and continuity of the map of the model. -/
private structure IsGood (δ : ℝ)
    (a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) : Prop where
  adapted : let w := M.data.deform a.2.1.2
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp
  params : a.2.1.2 ∈ M.params
  readings : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p a.2.2 i) x‖ ≤ δ
  disc : (|a.1.1| < D.gluingRadius / 8 ∧ |a.1.2| < D.gluingRadius / 8) ∧
    ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}, D.gluingRadius ≤ ‖w‖ →
      ‖D.discValue a.1 a.2.2 k w‖ < M.size * Real.exp M.radius
  piece : D.IsMatchedZero hv hbd a.1 a.2 → ∀ z ∈ D.piece a.1,
    ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius
  curve : ∀ r, ContinuousAt (fun q : (Fin M.cover.size → TR.StripSections 1 p) × X =>
    M.curve q.1 q.2) (a.2.2, r)

variable {hv hbd} {δ : ℝ}
  {a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}

/-- In the zero set the map on the old source is continuous off the small coordinates. -/
private theorem IsGood.continuousAt_outerCurve (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : δ < M.radius)
    (h : D.IsGood hv hbd δ a) (ha : a ∈ D.zeroSet hv hbd) {r : X}
    (hr : ∀ k, r ∈ D.disc k → |a.1.1| < ‖D.coordOf k r‖ / 8 ∧ |a.1.2| < ‖D.coordOf k r‖ / 8) :
    ContinuousAt (fun q : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × X =>
      D.outerCurve q.1.1 q.1.2 q.2) ((a.1, a.2.2), r) := by
  refine D.continuousAt_outerCurve hp hp' (h.curve r) fun k hk _ => ⟨(hr k hk).1, (hr k hk).2, ?_⟩
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  obtain ⟨hw, -⟩ := D.exists_sheet_eq k hk
  rcases ha with h0 | hz
  · obtain ⟨h1, -⟩ := hr k hk
    rw [h0] at h1 ⊢
    rw [D.discValue_zero k (fun e => by simp [e] at h1)]
    exact (D.discValue_zero_spec hv hbd hp' hδ h.readings k hw).1
  rcases le_or_gt D.gluingRadius ‖D.coordOf k r‖ with hle | hlt
  · exact h.disc.2 k _ hw hle
  · obtain ⟨h1, h2⟩ := hr k hk
    rw [abs_of_pos hz.small.1] at h1
    rw [abs_of_pos hz.small.2.1] at h2
    obtain ⟨hi, hne, hcov, -⟩ := sheetRoot_spec hz.small.1 hz.small.2.1 h1 h2 hw.2 k
    have := h.piece hz _ (show sheetRoot a.1.1 a.1.2 k (D.coordOf k r) ∈ D.piece a.1 from
      ⟨hi, hne, by rw [hcov]; linarith⟩)
    rw [D.innerValue_sheetRoot hz.small.1 hz.small.2.1 hz.matched k hw.2 h1 h2
      (by linarith)] at this
    exact this

/-- Glued curves at good matched zeros are continuous. -/
private theorem IsGood.continuous_gluedCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : D.IsGood hv hbd δ a) (hz : D.IsMatchedZero hv hbd a.1 a.2) {β : ℝ} {X' : Type}
    [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ} {i : X → X'}
    {j : ℂ → X'} (hG : D.IsGlued a.2.1.2 β a.1 f i j) :
    Continuous (D.gluedCurve a.1 a.2.2 i j) := by
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  have := ‹BorderedRiemannSurface X›.toT2Space
  refine hG.continuous_gluedCurve hz.matched
    (D.continuousOn_outerCurve hp hp' (by linarith [h.disc.1.1]) (by linarith [h.disc.1.2])
      (continuous_iff_continuousAt.2 fun r => ContinuousAt.comp' (f := fun r : X => (a.2.2, r))
        (h.curve r) (continuous_const.prodMk continuous_id).continuousAt) h.disc.2)
    (D.continuousOn_innerCurve (hz.differentiableOn_reading hp hp') (h.piece hz))

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- An adapted structure is a surface over the strip. -/
private theorem exists_surface_of_adapted {w : X → ℂ}
    (h : ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp) :
    ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      @BorderedRiemannSurface X _ C ∧ @IsStripMap X _ C w Pm Pp :=
  h.imp fun C hC => ⟨@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC.1, hC.2⟩

/-- A good point of the zero set has one tautological map. -/
private theorem IsGood.exists_isTautological (hp : 2 < p) (hp' : p ≠ ⊤)
    (hPm : Pm.ncard = H.genus) (hEb : E ⊆ (𝓡∂ 2).boundary X) (hR : D.radius ≤ 1 / 2)
    (h : D.IsGood hv hbd δ a) (ha : a ∈ D.zeroSet hv hbd) :
    ∃ T, (a.1 = 0 → IsTautological H Pm Pp (M.curve a.2.2) (M.data.deform a.2.1.2) T) ∧
      (D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j →
          IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) T) := by
  by_cases hs : a.1 = 0
  · have hc : Continuous (M.curve a.2.2) := continuous_iff_continuousAt.2 fun r =>
      ContinuousAt.comp' (f := fun r : X => (a.2.2, r)) (h.curve r)
        (continuous_const.prodMk continuous_id).continuousAt
    obtain ⟨-, -, G, -, -, hG⟩ := M.data.exists_deformTuple (H := H) hPm h.adapted
    obtain ⟨T, hT, -⟩ := hG _ hc
    exact ⟨T, fun _ => hT, fun hz => absurd hz.small.1 (by simp [hs])⟩
  have hz : D.IsMatchedZero hv hbd a.1 a.2 := ha.resolve_left hs
  obtain ⟨hp0, hq0, h8p, h8q⟩ := hz.small
  obtain ⟨β₀, X₀, tX₀, cX₀, f₀, i₀, j₀, hG₀⟩ := D.exists_isGlued hEb h.params hR hp0 hq0 h8p h8q
    (exists_surface_of_adapted h.adapted)
  obtain ⟨T₀, hT₀⟩ := hG₀.exists_isTautological_gluedCurve hPm
    (IsGood.continuous_gluedCurve D hp hp' h hz hG₀)
  refine ⟨T₀, fun e => absurd e hs, fun _ β X' _ _ f i j hG => ?_⟩
  obtain ⟨T, hT⟩ := hG.exists_isTautological_gluedCurve hPm
    (IsGood.continuous_gluedCurve D hp hp' h hz hG)
  obtain ⟨c, hc, hcg⟩ := exists_between (max_lt h8p h8q)
  rw [max_lt_iff] at hc
  rw [(hG₀.isTautological_mixedCurve hz.matched 0 hc.1 hc.2 hcg hT₀).unique
    (hG.isTautological_mixedCurve hz.matched 0 hc.1 hc.2 hcg hT)]
  exact hT

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The small coordinates in one fibre are one. -/
private theorem coordOf_eq {b : M.data.Parameter} {β : ℝ} {ζ : ℂ}
    (hβ : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
      M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w)
    {k k' : Bool} {r r' : X} (hr : r ∈ D.disc k) (hlt : ‖D.coordOf k r‖ < D.gluingRadius)
    (he : completion (M.data.deform b) Pm Pp r = ζ) (hr' : r' ∈ D.disc k')
    (hlt' : ‖D.coordOf k' r'‖ < D.gluingRadius)
    (he' : completion (M.data.deform b) Pm Pp r' = ζ) : D.coordOf k r = D.coordOf k' r' := by
  obtain ⟨hg, hg3, hrad⟩ := D.gluingRadius_spec
  have := (D.spec true).radius.2
  obtain ⟨hw, hre⟩ := D.exists_sheet_eq k hr
  obtain ⟨hw', hre'⟩ := D.exists_sheet_eq k' hr'
  rw [← hre, IsStripMap.completion_of_notMem (D.sheet_notMem k hw), hβ k _ hw] at he
  rw [← hre', IsStripMap.completion_of_notMem (D.sheet_notMem k' hw'), hβ k' _ hw', ← he] at he'
  have hmem : ∀ w : ℂ, ‖w‖ < D.gluingRadius → 0 ≤ w.im →
      (eastPoint (t₀ + β) w).re ∈ Icc (0 : ℝ) 1 := fun w hw hi =>
    eastPoint_mem_strip _ (by linarith) hi
  have := congrArg (fun z => stripInv (-Complex.I * z)) he'
  simp only [stripInv_neg_I_mul_toDisc (hmem _ hlt' hw'.2),
    stripInv_neg_I_mul_toDisc (hmem _ hlt hw.2)] at this
  exact (eastPoint_injective _ this).symm

/-- Over a point a threshold separates the small coordinates from the others, and some number is
a root of the quadratic of the small ones. -/
private theorem exists_threshold
    {a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (hEb : E ⊆ (𝓡∂ 2).boundary X) (h : D.IsGood hv hbd δ a) (ha : a ∈ D.zeroSet hv hbd) (ζ : ℂ) :
    ∃ c : ℝ, ∃ t : ℂ, max (8 * |a.1.1|) (8 * |a.1.2|) < c ∧ c < D.gluingRadius ∧
      ∀ k r, r ∈ D.disc k → completion (M.data.deform a.2.1.2) Pm Pp r = ζ →
        ‖D.coordOf k r‖ ≤ c → ‖D.coordOf k r‖ ≤ max (8 * |a.1.1|) (8 * |a.1.2|) ∧
          (a.1 ≠ 0 → t ^ 2 - (D.coordOf k r + ((a.1.1 - a.1.2 : ℝ) : ℂ)) * t -
            ((a.1.1 * a.1.2 : ℝ) : ℂ) = 0) := by
  obtain ⟨β, hβ⟩ := D.exists_shift hEb h.params
  set m := max (8 * |a.1.1|) (8 * |a.1.2|)
  have hm : m < D.gluingRadius := max_lt (by linarith [h.disc.1.1]) (by linarith [h.disc.1.2])
  obtain ⟨c, hmc, hcg, hc⟩ : ∃ c, m < c ∧ c < D.gluingRadius ∧ ∀ k r, r ∈ D.disc k →
      completion (M.data.deform a.2.1.2) Pm Pp r = ζ → ‖D.coordOf k r‖ ≤ c →
      ‖D.coordOf k r‖ ≤ m := by
    by_cases hex : ∃ k r, r ∈ D.disc k ∧ completion (M.data.deform a.2.1.2) Pm Pp r = ζ ∧
        m < ‖D.coordOf k r‖ ∧ ‖D.coordOf k r‖ < D.gluingRadius
    · obtain ⟨k₀, r₀, hr₀, he₀, hm₀, hg₀⟩ := hex
      obtain ⟨c, hc1, hc2⟩ := exists_between hm₀
      refine ⟨c, hc1, hc2.trans hg₀, fun k r hr he hle => ?_⟩
      rw [D.coordOf_eq hβ hr (hle.trans_lt (hc2.trans hg₀)) he hr₀ hg₀ he₀] at hle
      linarith
    · obtain ⟨c, hc1, hc2⟩ := exists_between hm
      exact ⟨c, hc1, hc2, fun k r hr he hle => not_lt.1 fun hlt =>
        hex ⟨k, r, hr, he, hlt, hle.trans_lt hc2⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ, a.1 ≠ 0 → ∀ k r, r ∈ D.disc k →
      completion (M.data.deform a.2.1.2) Pm Pp r = ζ → ‖D.coordOf k r‖ ≤ m →
      t ^ 2 - (D.coordOf k r + ((a.1.1 - a.1.2 : ℝ) : ℂ)) * t -
        ((a.1.1 * a.1.2 : ℝ) : ℂ) = 0 := by
    by_cases hex : a.1 ≠ 0 ∧ ∃ k r, r ∈ D.disc k ∧
        completion (M.data.deform a.2.1.2) Pm Pp r = ζ ∧ ‖D.coordOf k r‖ ≤ m
    swap
    · exact ⟨0, fun hne k r hr he hle => absurd ⟨hne, k, r, hr, he, hle⟩ hex⟩
    obtain ⟨hne, k₀, r₀, hr₀, he₀, hle₀⟩ := hex
    have hz := ha.resolve_left hne
    set w₀ := D.coordOf k₀ r₀
    obtain ⟨-, hy, hyw⟩ := (nearRoot_spec (t := 0) hz.small.1 hz.small.2.1
      (D.exists_sheet_eq k₀ hr₀).1.2).1 true
    refine ⟨nearRoot a.1.1 a.1.2 0 true w₀, fun _ k r hr he hle => ?_⟩
    rw [D.coordOf_eq hβ hr (hle.trans_lt hm) he hr₀ (hle₀.trans_lt hm) he₀]
    set y := nearRoot a.1.1 a.1.2 0 true w₀
    show y ^ 2 - (w₀ + _) * y - _ = 0
    rw [show w₀ = doubleCover a.1.1 a.1.2 y from hyw.symm]
    simp only [doubleCover]
    field_simp
    push_cast
    ring
  exact ⟨c, t, hmc, hcg, fun k r hr he hle => ⟨hc k r hr he hle, fun hne =>
    ht hne k r hr he (hc k r hr he hle)⟩⟩

/-- Near no merging and the reference all is good. -/
private theorem eventually_isGood {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) {r c : ℝ} (hr : M.IsChangeRadius r) (hc : c < r)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∃ δ < M.radius, ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)), D.IsGood hv hbd δ a := by
  obtain ⟨hg, hg3, -⟩ := D.gluingRadius_spec
  obtain ⟨δ, hδ, hδr⟩ := exists_between (max_lt hc hr.pos)
  refine ⟨δ, hδr.trans_le hr.le_radius, ?_⟩
  have hs : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.1)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 0) := continuous_fst.tendsto _
  have hb : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.1.2)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 0) :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).tendsto _
  have hη : Tendsto (fun a : (ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p) => a.2.2)
      (𝓝 ((0 : ℝ × ℝ), (M.base, η₀))) (𝓝 η₀) := (continuous_snd.comp continuous_snd).tendsto _
  filter_upwards [hb.eventually (M.data.eventually_exists_adapted hv),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2),
      hη.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hδ
        fun i x => (hη₀ i x).trans (le_max_left c 0)),
      hs.norm.eventually (eventually_lt_nhds (show ‖(0 : ℝ × ℝ)‖ < D.gluingRadius / 8 by
        rw [norm_zero]; linarith)),
      (hs.prodMk_nhds hη).eventually
        (D.eventually_discValue hv hbd hp hp' h.avoids hr hc hη₀ hu hg),
      D.eventually_innerValue hv hbd hp hp' h.avoids hr hc hη₀ hu]
      with a h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, ⟨⟨(norm_fst_le a.1).trans_lt h4, (norm_snd_le a.1).trans_lt h4⟩,
    fun k w hw hle => (h5.2 k w hw hle).1⟩, fun hz z hzp => (h6 hz z hzp).1,
    fun q => M.continuousAt_curve hv hbd hp hp' hr hδr h3 q⟩

/-- A choice of tautological maps on good points of the zero set is continuous there. -/
private theorem continuousWithinAt_choice (hp : 2 < p) (hp' : p ≠ ⊤) (hδ : δ < M.radius)
    (hPm : Pm.ncard = H.genus) (hEb : E ⊆ (𝓡∂ 2).boundary X) (hR : D.radius ≤ 1 / 2)
    {S : Set ((ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))}
    (hS : ∀ a ∈ S, D.IsGood hv hbd δ a ∧ a ∈ D.zeroSet hv hbd)
    {T : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : ∀ a ∈ S,
      (a.1 = 0 → IsTautological H Pm Pp (M.curve a.2.2) (M.data.deform a.2.1.2) (T a)) ∧
      (D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j →
          IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f) (T a)))
    {a₁ : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (ha₁ : a₁ ∈ S) : ContinuousWithinAt T S a₁ := by
  have := ‹BorderedRiemannSurface X›.toT2Space
  obtain ⟨hg, hg3, hrad⟩ := D.gluingRadius_spec
  refine M.data.continuousWithinAt_tautological (S := S) (β := fun a => a.2.1.2) ha₁ hv hPm
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun a ha => (hS a ha).1.adapted) fun ζ => ?_
  obtain ⟨c, t, hmc, hcg, hc⟩ := D.exists_threshold hEb (hS a₁ ha₁).1 (hS a₁ ha₁).2 (ζ : ℂ)
  refine ⟨fun a => D.mixedCurve t c a.1 a.2.2, ?_, fun r hrζ => ?_⟩
  · have hev : ∀ᶠ a in 𝓝 a₁, max (8 * |a.1.1|) (8 * |a.1.2|) < c :=
      (((continuous_const.mul (continuous_abs.comp (continuous_fst.comp continuous_fst))).max
        (continuous_const.mul (continuous_abs.comp (continuous_snd.comp continuous_fst)))).tendsto
          a₁).eventually (eventually_lt_nhds hmc)
    filter_upwards [nhdsWithin_le_nhds hev, eventually_mem_nhdsWithin] with a hac ha
    rcases (hS a ha).2 with h0 | hz
    · rw [h0, D.mixedCurve_zero]
      exact (hT a ha).1 h0
    · obtain ⟨hp0, hq0, h8p, h8q⟩ := hz.small
      obtain ⟨β', X', _, _, f, i, j, hG⟩ :=
        D.exists_isGlued hEb (hS a ha).1.params hR hp0 hq0 h8p h8q
        (exists_surface_of_adapted (hS a ha).1.adapted)
      rw [max_lt_iff, abs_of_pos hp0, abs_of_pos hq0] at hac
      exact hG.isTautological_mixedCurve hz.matched t hac.1 hac.2 hcg
        ((hT a ha).2 hz β' X' f i j hG)
  have hl : ∀ {f : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
      ℝ × ℝ}, Continuous f → Tendsto (fun q : ((ℝ × ℝ) × (P × M.data.Parameter) ×
        (Fin M.cover.size → TR.StripSections 1 p)) × X => f q.1) (𝓝[S] a₁ ×ˢ 𝓝 r) (𝓝 (f a₁)) :=
    fun hf => (hf.tendsto a₁).comp (tendsto_fst.mono_right nhdsWithin_le_nhds)
  have hS₁ := hl continuous_fst
  have hF₁ : Tendsto (fun q : ((ℝ × ℝ) × (P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) × X => q.1.2.2) (𝓝[S] a₁ ×ˢ 𝓝 r)
      (𝓝 a₁.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto a₁).comp
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
  by_cases hin : ∃ k, r ∈ D.disc k ∧ ‖D.coordOf k r‖ ≤ c
  · obtain ⟨k, hk, hle⟩ := hin
    have hlem := (hc k r hk hrζ hle).1
    refine D.tendsto_mixedCurve_sheet hv hbd hp hp' (δ := δ) hS₁ hF₁ tendsto_snd hk
      (hlem.trans_lt hmc) hcg ?_ ((hS a₁ ha₁).1.curve r) (fun e => ?_) fun hne => ?_
    · filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with q hq hne
      have hz := (hS _ hq).2.resolve_left hne
      exact ⟨hz.small.1, hz.small.2.1, (hS _ hq).1.readings, hz.differentiableOn_reading hp hp',
        hz.matched⟩
    · have hm0 : max (8 * |a₁.1.1|) (8 * |a₁.1.2|) = 0 := by simp [e]
      exact norm_le_zero_iff.1 (hm0 ▸ hlem)
    · have hz := (hS a₁ ha₁).2.resolve_left hne
      exact ⟨hz.small.1, hz.small.2.1, hz.differentiableOn_reading hp hp', (hS a₁ ha₁).1.piece hz,
        (hc k r hk hrζ hle).2 hne⟩
  · push Not at hin
    refine D.tendsto_mixedCurve_outer hS₁ hF₁ tendsto_snd (by linarith) hin
      (IsGood.continuousAt_outerCurve D hp hp' hδ (hS a₁ ha₁).1 (hS a₁ ha₁).2 fun k hk => ?_)
    have := hin k hk
    constructor <;> linarith [le_max_left (8 * |a₁.1.1|) (8 * |a₁.1.2|),
      le_max_right (8 * |a₁.1.1|) (8 * |a₁.1.2|)]

variable (hv hbd) in
/-- **The tautological map is continuous**: near no merging and a small family whose map is that
of the curve there is one continuous map on the matched zeros and the points without merging,
tautological for the map of the model without merging and for every glued curve at a matched
zero. -/
theorem exists_continuousOn_tautological {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : D.radius ≤ 1 / 2) (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∃ W ∈ 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
      ∃ T : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) →
        C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
        ContinuousOn T (W ∩ D.zeroSet hv hbd) ∧
        (∀ a ∈ W, a.1 = 0 → IsTautological H Pm Pp (M.curve a.2.2) (M.data.deform a.2.1.2) (T a)) ∧
        ∀ a ∈ W, D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
          [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
          D.IsGlued a.2.1.2 β a.1 f i j →
          IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2 i j) (gluedProj f)
            (T a) := by
  have hPm : Pm.ncard = H.genus := by
    rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => h.punctures.2.1 (.inr hq)
  obtain ⟨δ', hδ', hW⟩ := D.eventually_isGood (hv := hv) (hbd := hbd) hp hp' h hδ hc hη₀ hu
  have hex : ∀ a : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p),
      D.IsGood hv hbd δ' a ∧ a ∈ D.zeroSet hv hbd → _ := fun a ha =>
    IsGood.exists_isTautological D hp hp' hPm hEb hR ha.1 ha.2
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
    ⟨(hex _ ⟨hW.self_of_nhds, .inl rfl⟩).choose⟩
  choose! T hT using hex
  exact ⟨{a | D.IsGood hv hbd δ' a}, hW, T,
    fun a₁ ha₁ => D.continuousWithinAt_choice hp hp' hδ' hPm hEb hR (fun a ha => ha)
      (fun a ha => hT a ha) ha₁,
    fun a ha h0 => (hT a ⟨ha, .inl h0⟩).1 h0, fun a ha hz => (hT a ⟨ha, .inr hz⟩).2 hz⟩

variable (hv hbd) in
/-- **Glued curves near a curve have its domain.** -/
theorem eventually_isDomain {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hR : D.radius ≤ 1 / 2) (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hn : H.IsDomain u n) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hc : c < δ)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
    ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
      D.IsMatchedZero hv hbd a.1 a.2 → ∀ (β : ℝ) (X' : Type) [TopologicalSpace X']
        [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued a.2.1.2 β a.1 f i j → ∀ (J' : H.StructureFamily) (x' y' : H.Generator)
          (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (E' : Set X'),
          IsSimpleCurve H J' x' y' ρs' (i '' Pm) (i '' Pp) E' (D.gluedCurve a.1 a.2.2 i j)
            (gluedProj f) →
          (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V →
            H.IsDomain (D.gluedCurve a.1 a.2.2 i j) n := by
  obtain ⟨W, hW, T, hT, h0, hz⟩ :=
    D.exists_continuousOn_tautological hv hbd hp hp' hR h hδ hc hη₀ hu
  set a₀ : (ℝ × ℝ) × (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) :=
    ((0 : ℝ × ℝ), (M.base, η₀))
  have ha₀ : a₀ ∈ W ∩ D.zeroSet hv hbd := ⟨mem_of_mem_nhds hW, .inl rfl⟩
  have hw : IsTautological H Pm Pp u v (T a₀) := by
    have := h0 a₀ ha₀.1 rfl
    simpa [a₀, CurveModel.base, hu] using this
  filter_upwards [eventually_nhdsWithin_iff.1
    ((hT a₀ ha₀).eventually (h.eventually_isDomain hw hJ hn)), hW]
    with a ha haW hza β X' _ _ f i j hG J' x' y' ρs' E' hc' hJ'
  exact ha ⟨haW, .inr hza⟩ X' J' x' y' ρs' _ _ E' _ _ hc' hJ' (hz a haW hza β X' f i j hG)

end BorderedFloer.Strips.East.DoublePair
