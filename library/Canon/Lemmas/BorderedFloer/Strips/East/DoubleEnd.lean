/-
One end at two merging sheets.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndAt
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGap
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSlab
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleZero

/-!
# The end at a join or an odd shuffle

At a curve with two merging sheets the matched zeros form a slab over the gap and the height of
the sheets.  Both are read from the tautological map, the gap as that of the branch value next to
the edge and the height as the one of the punctures at that level, so the slab maps injectively to
the maps of the disc and the orbits near the merged curve are one end.

## Main results

* `BorderedFloer.Strips.East.DoublePair.exists_isEndAt`: the end.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The matched value depends smoothly on the family. -/
theorem contDiff_matchValue (hp : 2 < p) (hp' : p ≠ ⊤) :
    ContDiff ℝ 1 fun η : Fin M.cover.size → TR.StripSections 1 p => D.matchValue η := by
  have hval : ∀ l, ContDiff ℝ 1
      fun η : Fin M.cover.size → TR.StripSections 1 p => D.sectionValue η l 0 := fun l => by
    let ev : TR.StripSections 1 p →L[ℝ] ℂ := scalarEquiv.toContinuousLinearMap.comp
      ((BoundedContinuousFunction.evalCLM ℝ (1, t₀)).comp (TR.stripEval hp hp'))
    have hev : (fun η : Fin M.cover.size → TR.StripSections 1 p => D.sectionValue η l 0) =
        fun η => ev (η (D.chart l)) := funext fun η => by
      have hm : ((1 : ℝ), t₀) ∈ strip := ⟨⟨zero_le_one, le_rfl⟩, trivial⟩
      simp [ev, sectionValue, planePoint, eastPoint, TR.stripEval_apply,
        TR.stripClamp_of_mem hm]
    rw [hev]
    exact ev.contDiff.comp (contDiff_apply ℝ _ (D.chart l))
  have heq : (fun η : Fin M.cover.size → TR.StripSections 1 p => D.matchValue η) = fun η =>
      Complex.reCLM (D.holo false 0 + D.sectionValue η false 0 -
        (D.holo true 0 + D.sectionValue η true 0)) := funext fun η => by
    simp [matchValue, reading, upperReflect_of_nonneg (w := (0 : ℂ)) le_rfl]
  rw [heq]
  exact Complex.reCLM.contDiff.comp
    ((contDiff_const.add (hval false)).sub (contDiff_const.add (hval true)))

variable [BorderedRiemannSurface X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))}

omit [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P] [BorderedRiemannSurface X] in
/-- The centre of the height component `c₀` moves by that component. -/
private theorem heightShift_centre {v : X → ℂ} (Q : DeformationData v ι κ) {c₀ : κ}
    (hsep : Pairwise fun l l' => Disjoint (closedBall (Q.centre l) (Q.bump l).rOut)
      (closedBall (Q.centre l') (Q.bump l').rOut))
    (hc₀ : Q.centre c₀ = 1 + t₀ * Complex.I) (b : Q.Parameter) :
    heightShift Q.bump b.2 (1 + t₀ * Complex.I) =
      1 + ((t₀ + b.2 c₀ : ℝ) : ℂ) * Complex.I := by
  have hd : dist (1 + t₀ * Complex.I) (Q.centre c₀) = 0 := dist_eq_zero.2 hc₀.symm
  rw [heightShift_of_dist_le _ b.2 (l := c₀) (hd.trans_le (Q.bump c₀).rIn_pos.le)
    fun l' hl' => le_of_lt <| not_le.1 fun h => disjoint_left.1 (hsep hl')
      (show 1 + t₀ * Complex.I ∈ closedBall (Q.centre l') (Q.bump l').rOut from h)
      (mem_closedBall.2 (hd.trans_le (Q.bump c₀).rOut_pos.le))]
  push_cast
  ring

omit [BorderedRiemannSurface X] in
/-- A point at east infinity is moved to the moved height of the pair or stays away from it. -/
private theorem exists_eventually_height_apart [BorderedRiemannSurface X]
    (h : IsSimpleCurve H Js x y ρ' Pm Pp E u v) {c₀ : κ}
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I) :
    ∃ ε > (0 : ℝ), ∀ᶠ b in 𝓝 (0 : M.data.Parameter), ∀ q ∈ E,
      M.data.deform b q = 1 + ((t₀ + b.2 c₀ : ℝ) : ℂ) * Complex.I ∨
        ε ≤ |(M.data.deform b q).im - t₀| := by
  have hE : E.Finite := h.punctures.1.subset subset_union_right
  have hev : ∀ q ∈ E, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      v q = 1 + t₀ * Complex.I ∨ 2 * ε ≤ |(v q).im - t₀| := by
    intro q hq
    obtain ⟨t, lab, -, -, hl⟩ := h.chords
    have hv := (hl ⟨q, hq⟩).1
    rcases eq_or_ne (t (lab ⟨q, hq⟩).1) t₀ with he | hne
    · exact Eventually.of_forall fun ε => .inl (by rw [← he]; exact hv)
    · refine ((ge_mem_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))).filter_mono
        nhdsWithin_le_nhds : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ |t (lab ⟨q, hq⟩).1 - t₀| / 2).mono
        fun ε hε => .inr ?_
      simp [hv]
      linarith
  obtain ⟨ε, hε, hall⟩ := (eventually_mem_nhdsWithin.and
    ((Filter.eventually_all_finite hE).2 hev)).exists
  refine ⟨ε, hε, ?_⟩
  filter_upwards [M.data.eventually_dist_deform_le (show (0 : ℝ) < ε from hε)] with b hb q hq
  rcases hall q hq with he | hfar
  · refine .inl ?_
    rw [M.data.deform_of_mem_boundary b (h.punctures.2.1 (.inr hq)), he,
      heightShift_centre M.data hsep hc₀ b]
  · refine .inr ?_
    have h1 : |(M.data.deform b q).im - (v q).im| ≤ ε := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le (hb q))
    have h2 := abs_sub_le (v q).im (M.data.deform b q).im t₀
    rw [abs_sub_comm] at h1
    linarith

omit [BorderedRiemannSurface X] in
/-- The shift of a glued surface is the height component. -/
private theorem IsGlued.shift_eq [BorderedRiemannSurface X] {b : M.data.Parameter} {β : ℝ}
    {s : ℝ × ℝ} {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
    {f : X' → ℂ} {i : X → X'} {j : ℂ → X'} {D : DoublePair M t₀} (hg : D.IsGlued b β s f i j)
    (hv : IsStripMap v Pm Pp) {c₀ : κ}
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I) : β = b.2 c₀ := by
  obtain ⟨h1, h2, h3⟩ := D.gluingRadius_spec
  have hw : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (by linarith), le_rfl (a := (0 : ℝ))⟩
  obtain ⟨-, -, hv0⟩ := D.sheet_spec true hw
  have hb : D.sheet true 0 ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    exact (hv.re_mem_Ioo hb).2.ne (by rw [hv0]; simp)
  have := (M.data.deform_of_mem_boundary b hb).symm.trans (hg.shift true 0 hw)
  rw [hv0, show eastPoint t₀ 0 = 1 + t₀ * Complex.I by simp [eastPoint],
    heightShift_centre M.data hsep hc₀ b] at this
  have := congrArg Complex.im this
  simp at this
  linarith

variable [CompactSpace X] {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **One end at a join or an odd shuffle.**  Let `e` carry the unknowns to parameters and
families, with the height component of the level as the value of `ℓ`, let `ℓ` make the derivative
of the equation `Φ` in them bijective, and let `T` be continuous on the zeros and give at the
zeros without merging curves with the old chords, at the matched ones glued curves with the new
chords, and every map of these near `v₀`.  Then the orbits near `v₀` are one end. -/
theorem exists_isEndAt (h : IsSimpleCurve H Js x y ρ' Pm Pp E u v) (hne : ρ' ≠ ρs)
    (hindex : H.embeddedIndex x y n ρs ≠ 0) (hindex' : H.embeddedIndex x y n ρ' ≠ 0)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : v₀ ∈ tautMaps H Js x y n ρ')
    (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤) {c₀ : κ}
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I)
    {e : W → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (he : ContDiff ℝ 1 e) {w₀ : W} (he0 : (e w₀).1 = M.base) {ℓ : W →L[ℝ] ℝ}
    (hℓe : ∀ w, (e w).1.2.2 c₀ = ℓ (w - w₀))
    {Φ : (ℝ × ℝ) × W → L} (hΦ : ContDiffAt ℝ 1 Φ (0, w₀)) (hΦ0 : Φ (0, w₀) = 0)
    (hbij : Function.Bijective ((fderiv ℝ Φ (0, w₀) ∘L .inr ℝ (ℝ × ℝ) W).prod ℓ))
    (hzero : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), Φ a = 0 ↔ D.SolvesEquations hv hbd a.1 (e a.2))
    {T : (ℝ × ℝ) × W → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {O : Set ((ℝ × ℝ) × W)} (hO : O ∈ 𝓝 ((0 : ℝ × ℝ), w₀))
    (hT : ContinuousOn T (O ∩ {a | (a.1, e a.2) ∈ D.zeroSet hv hbd}))
    (hT0 : T (0, w₀) = v₀)
    (hrest : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), a.1 = 0 → Φ a = 0 →
      let U := M.curve (e a.2).2
      let w := M.data.deform (e a.2).1.2
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C Js x y ρ' Pm Pp E U w ∧
        H.IsDomain U n ∧ IsTautological H Pm Pp U w (T a))
    (hglued : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), D.IsMatchedZero hv hbd a.1 (e a.2) →
      ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X')
        (_ : ChartedSpace (EuclideanHalfSpace 2) X') (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued (e a.2).1.2 β a.1 f i j ∧
        H.IsEmbeddedCurve Js x y ρs (i '' Pm) (i '' Pp) (D.gluedEast a.1 i j)
          (D.gluedCurve a.1 (e a.2).2 i j) (gluedProj f) ∧
        H.IsDomain (D.gluedCurve a.1 (e a.2).2 i j) n ∧
        IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 (e a.2).2 i j) (gluedProj f) (T a))
    (hnear : ∀ U ∈ 𝓝 ((0 : ℝ × ℝ), w₀), ∀ᶠ w' in 𝓝 v₀, w' ∈ tautMaps H Js x y n ρs →
      ∃ a ∈ U, D.IsMatchedZero hv hbd a.1 (e a.2) ∧ T a = w') :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H Js x y n ρs) v₀ N L := by
  have := secondCountableTopology_symmetricProduct (H := H)
  obtain ⟨r, ⟨hr0, hr1⟩, hfull⟩ := M.data.exists_eventually_fibre_full h
  obtain ⟨ε, hε, happart⟩ := exists_eventually_height_apart (M := M) h hsep hc₀
  have hg : 0 < H.genus := by
    obtain ⟨hfin, hline, -⟩ := h.fibre_bounds
    rw [← hline (1 + t₀ * Complex.I) (.inr (by simp)), ncard_pos (hfin _ (by simp)).1]
    exact ⟨D.puncture true, fun hP => disjoint_left.1 h.punctures.2.2.2 hP
      (D.spec true).puncture.1, (D.spec true).puncture.2.2⟩
  -- what holds near the reference
  have hb0 : Tendsto (fun a : (ℝ × ℝ) × W => (e a.2).1.2) (𝓝 (0, w₀)) (𝓝 0) :=
    ((continuous_snd.comp (continuous_fst.comp he.continuous)).comp continuous_snd).tendsto'
      _ _ (by show (e w₀).1.2 = 0; rw [he0]; rfl)
  have hdom : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), (e a.2).1 ∈ M.domain :=
    ((continuous_fst.comp he.continuous).comp continuous_snd).continuousAt.preimage_mem_nhds
      (M.isOpen_domain.1.mem_nhds (by show (e w₀).1 ∈ _; rw [he0]; exact M.isOpen_domain.2))
  have hr8 : (0 : ℝ) < D.gluingRadius / 8 := by linarith [D.gluingRadius_spec.1]
  have hsmall : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀),
      a.1.1 < D.gluingRadius / 8 ∧ a.1.2 < D.gluingRadius / 8 :=
    ((continuous_fst.comp continuous_fst).tendsto' ((0 : ℝ × ℝ), w₀) 0 rfl |>.eventually
      (gt_mem_nhds hr8)).and ((continuous_snd.comp continuous_fst).tendsto' ((0 : ℝ × ℝ), w₀) 0
        rfl |>.eventually (gt_mem_nhds hr8))
  have hτ : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), |(e a.2).1.2.2 c₀| < ε :=
    (((continuous_apply c₀).comp continuous_snd).abs.tendsto' (0 : M.data.Parameter) 0
      (by simp)).comp hb0 |>.eventually (gt_mem_nhds hε)
  have hgap : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), 2 * Real.sqrt (a.1.1 * a.1.2) < r :=
    ((by fun_prop : Continuous fun a : (ℝ × ℝ) × W => 2 * Real.sqrt (a.1.1 * a.1.2)).tendsto'
      _ 0 (by simp)).eventually (gt_mem_nhds hr0)
  have hgood := (hb0.eventually hfull).and ((hb0.eventually happart).and
    ((hb0.eventually M.data.eventually_regular).and
    ((hb0.eventually (M.data.eventually_re_deform_mem_Ioo hv)).and
    (hdom.and (hsmall.and (hτ.and (hgap.and (hzero.and (hrest.and (hglued.and
    (show ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), a ∈ O from hO)))))))))))
  -- the slab
  have hαβ := D.exponents.2.2
  obtain ⟨η₁, hη₁, a₁, ha₁, G, hG, hG00, hGi, hGpos, hGrest, hGℓ, hGall⟩ :=
    exists_double_slab hΦ hΦ0 hbij (M := fun a => D.matchValue (e a.2).2)
      (((D.contDiff_matchValue hp hp').comp
        ((contDiff_snd.comp he).comp contDiff_snd)).contDiffAt) hαβ
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc 0 η₁ ×ˢ Icc (-a₁) a₁ :=
    ⟨left_mem_Icc.2 hη₁.le, by simp [ha₁.le]⟩
  have htend : Tendsto G (𝓝[Icc 0 η₁ ×ˢ Icc (-a₁) a₁] (0, 0)) (𝓝 (0, w₀)) := hG00 ▸ hG _ h00
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 (htend hgood)
  set η := min η₁ (δ / 2)
  set a' := min a₁ (δ / 2)
  have hη : 0 < η := lt_min hη₁ (half_pos hδ)
  have ha : 0 < a' := lt_min ha₁ (half_pos hδ)
  have hK : Icc 0 η ×ˢ Icc (-a') a' ⊆ Icc 0 η₁ ×ˢ Icc (-a₁) a₁ :=
    prod_mono (Icc_subset_Icc le_rfl (min_le_left _ _))
      (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hK' := fun (z : ℝ × ℝ) (hz : z ∈ Icc 0 η ×ˢ Icc (-a') a') => hδsub
    (show z ∈ ball ((0 : ℝ), (0 : ℝ)) δ ∩ (Icc 0 η₁ ×ˢ Icc (-a₁) a₁) from ⟨by
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_lt (by rw [abs_of_nonneg hz.1.1]; linarith [hz.1.2, min_le_right η₁ (δ / 2)])
      (abs_lt.2 ⟨by linarith [hz.2.1, min_le_right a₁ (δ / 2)],
        by linarith [hz.2.2, min_le_right a₁ (δ / 2)]⟩), hK hz⟩)
  -- the matched zeros of the slab
  have hmat : ∀ z ∈ Ioc 0 η ×ˢ Icc (-a') a', D.IsMatchedZero hv hbd (G z).1 (e (G z).2) := by
    rintro ⟨d, τ⟩ ⟨hd, hτ'⟩
    obtain ⟨-, -, hreg, hre, hdm, hsm, -, -, hz, -⟩ :=
      hK' (d, τ) ⟨Ioc_subset_Icc_self hd, hτ'⟩
    obtain ⟨hp1, hq1, hz0, hM, -⟩ := hGpos d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩ τ
      (hK ⟨Ioc_subset_Icc_self hd, hτ'⟩).2
    exact ⟨⟨hp1, hq1, by linarith [hsm.1], by linarith [hsm.2]⟩, ⟨hdm, hreg⟩, hre, hM, hz.1 hz0⟩
  -- what the tautological map shows
  have hread : ∀ z ∈ Ioc 0 η ×ˢ Icc (-a') a',
      T (G z) ∈ tautMaps H Js x y n ρs ∧ stripGap H (T (G z)) = z.1 ∧
      (t₀ + z.2 ∈ eastHeights H (T (G z)) ∧ ∀ t ∈ eastHeights H (T (G z)),
        |t - t₀| < ε → t = t₀ + z.2) := by
    rintro ⟨d, τ⟩ hdτ
    obtain ⟨hd, hτ'⟩ := hdτ
    obtain ⟨hf, hap, -, -, -, -, hbτ, hgr, -, -, hgl, -⟩ :=
      hK' (d, τ) ⟨Ioc_subset_Icc_self hd, hτ'⟩
    obtain ⟨β, X', _, _, f, i, j, hgd, hc, hn, hw⟩ := hgl (hmat _ ⟨hd, hτ'⟩)
    have hdeq := (hGpos d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩ τ
      (hK ⟨Ioc_subset_Icc_self hd, hτ'⟩).2).2.2.2.2
    have hβ : β = τ := by
      rw [hgd.shift_eq hv hsep hc₀, hℓe, hGℓ _ (hK ⟨Ioc_subset_Icc_self hd, hτ'⟩)]
    refine ⟨⟨X', _, _, _, _, _, _, _, hc, hn, hw⟩,
      (hgd.stripGap_eq hr1.le hf hgr hg hc hw).trans hdeq, ?_, fun t ht ht' => ?_⟩
    · have hpz : ((G (d, τ)).1.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hgd.small.1.ne'
      have hp0 : doubleCover (G (d, τ)).1.1 (G (d, τ)).1.2 ((G (d, τ)).1.1 : ℂ) = 0 :=
        (doubleCover_eq_zero_iff hpz).2 (.inl rfl)
      have hz := IsGlued.root_mem_piece (D := D) (s := (G (d, τ)).1)
        (mem_ball_self D.gluingRadius_spec.1) (by simp) hpz hp0
      refine (mem_eastHeights_iff hc hw).2 ⟨j ((G (d, τ)).1.1 : ℂ), .inr ⟨_, .inl rfl, rfl⟩, ?_⟩
      rw [hgd.gluedProj_right hz, hp0, hβ]
      simp [eastPoint]
    · obtain ⟨q, hq, hvq⟩ := (mem_eastHeights_iff hc hw).1 ht
      rcases hq with ⟨q₁, ⟨hqE, hqo⟩, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [hgd.gluedProj_left hqo
          fun hP => disjoint_left.1 h.punctures.2.2.2 hP hqE] at hvq
        rcases hap q₁ hqE with he' | hfar
        · have := congrArg Complex.im (he'.symm.trans hvq)
          simp [hℓe, hGℓ _ (hK ⟨Ioc_subset_Icc_self hd, hτ'⟩)] at this
          linarith
        · simp [hvq] at hfar
          linarith
      · have hz0 : doubleCover (G (d, τ)).1.1 (G (d, τ)).1.2 z = 0 ∧ 0 ≤ z.im ∧ z ≠ 0 := by
          rcases hz with rfl | ⟨-, rfl⟩
          · have := Complex.ofReal_ne_zero.2 hgd.small.1.ne'
            exact ⟨(doubleCover_eq_zero_iff this).2 (.inl rfl), by simp, this⟩
          · have := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hgd.small.2.1.ne')
            exact ⟨(doubleCover_eq_zero_iff this).2 (.inr rfl), by simp, this⟩
        rw [hgd.gluedProj_right (IsGlued.root_mem_piece (D := D)
          (mem_ball_self D.gluingRadius_spec.1) hz0.2.1 hz0.2.2 hz0.1), hz0.1, hβ] at hvq
        have := congrArg Complex.im hvq
        simp at this
        linarith
  have hread0 : ∀ τ ∈ Icc (-a') a', T (G (0, τ)) ∈ tautMaps H Js x y n ρ' ∧
      (t₀ + τ ∈ eastHeights H (T (G (0, τ))) ∧ ∀ t ∈ eastHeights H (T (G (0, τ))),
        |t - t₀| < ε → t = t₀ + τ) := by
    intro τ hτ'
    have hmem : ((0 : ℝ), τ) ∈ Icc 0 η ×ˢ Icc (-a') a' := ⟨left_mem_Icc.2 hη.le, hτ'⟩
    obtain ⟨-, hap, -, -, -, -, -, -, -, hrs, -, -⟩ := hK' (0, τ) hmem
    obtain ⟨hs0, hz0⟩ := hGrest τ (hK hmem).2
    have hℓτ : (e (G (0, τ)).2).1.2.2 c₀ = τ := (hℓe _).trans (hGℓ _ (hK hmem))
    have hτε : |τ| < ε := hℓτ ▸ (hK' (0, τ) hmem).2.2.2.2.2.2.1
    set w := M.data.deform (e (G (0, τ)).2).1.2
    have hfar : ∀ q ∈ E, ∀ t : ℝ, |t - t₀| < ε → w q = 1 + t * Complex.I → t = t₀ + τ := by
      intro q hq t ht hwq
      rcases hap q hq with he' | hfar
      · have := congrArg Complex.im (hwq.symm.trans he')
        simp [hℓτ] at this
        linarith
      · simp [hwq] at hfar
        linarith
    have hpE : D.puncture true ∈ E := (D.spec true).puncture.1
    have hwp : w (D.puncture true) = 1 + ((t₀ + τ : ℝ) : ℂ) * Complex.I := by
      simp only [w]
      rw [M.data.deform_of_mem_boundary _ (h.punctures.2.1 (.inr hpE)),
        (D.spec true).puncture.2.2, heightShift_centre M.data hsep hc₀, hℓτ]
    obtain ⟨C, hc, hn, hw⟩ := hrs hs0 hz0
    have hlev := fun t => @mem_eastHeights_iff _ _ _ X _ C _ _ _ _ _ _ _ _ _ _ hc hw t
    refine ⟨⟨X, _, C, _, _, _, _, _, hc, hn, hw⟩, (hlev _).2 ⟨_, hpE, hwp⟩, fun t ht ht' => ?_⟩
    obtain ⟨q, hq, hvq⟩ := (hlev _).1 ht
    exact hfar q hq t ht' hvq
  -- the slab of maps
  have habs : ∀ z ∈ Icc 0 η ×ˢ Icc (-a') a', |z.2| < ε := fun z hz => by
    rw [← hGℓ z (hK hz), ← hℓe]
    exact (hK' z hz).2.2.2.2.2.2.1
  have hinj : InjOn (fun z => T (G z)) (Icc 0 η ×ˢ Icc (-a') a') := by
    have hlevel : ∀ z ∈ Icc 0 η ×ˢ Icc (-a') a', t₀ + z.2 ∈ eastHeights H (T (G z)) ∧
        ∀ t ∈ eastHeights H (T (G z)), |t - t₀| < ε → t = t₀ + z.2 := by
      rintro ⟨d, τ⟩ ⟨hd, hτ'⟩
      rcases hd.1.eq_or_lt with rfl | hpos
      exacts [(hread0 τ hτ').2, (hread (d, τ) ⟨⟨hpos, hd.2⟩, hτ'⟩).2.2]
    have hmixed : ∀ τ ∈ Icc (-a') a', ∀ z ∈ Ioc 0 η ×ˢ Icc (-a') a',
        T (G (0, τ)) ≠ T (G z) := fun τ hτ' z hz he => by
      refine translate_ne_of_ne (hread0 τ hτ').1 (hread z hz).1 (fun he' => hne ?_) 0
        (by rwa [Orbits.translate_zero])
      exact congrArg Prod.fst he'
    rintro ⟨d, τ⟩ hz ⟨d', τ'⟩ hz' hTe
    simp only at hTe
    obtain rfl : τ = τ' := by
      have h1 := (hlevel _ hz').2 (t₀ + τ) (hTe ▸ (hlevel _ hz).1)
        (by simpa using habs _ hz)
      linarith
    rcases hz.1.1.eq_or_lt with h0 | hpos <;> rcases hz'.1.1.eq_or_lt with h0' | hpos'
    · exact Prod.ext (h0.symm.trans h0') rfl
    · subst h0
      exact absurd hTe (hmixed τ hz.2 _ ⟨⟨hpos', hz'.1.2⟩, hz'.2⟩)
    · subst h0'
      exact absurd hTe.symm (hmixed τ hz.2 _ ⟨⟨hpos, hz.1.2⟩, hz.2⟩)
    · exact Prod.ext ((hread (d, τ) ⟨⟨hpos, hz.1.2⟩, hz.2⟩).2.1.symm.trans
        ((congrArg (stripGap H) hTe).trans (hread (d', τ) ⟨⟨hpos', hz'.1.2⟩, hz'.2⟩).2.1)) rfl
  have hc : ContinuousOn (fun z => T (G z)) (Icc 0 η ×ˢ Icc (-a') a') := by
    refine hT.comp (hG.mono hK) fun z hz => ⟨(hK' z hz).2.2.2.2.2.2.2.2.2.2.2, ?_⟩
    obtain ⟨d, τ⟩ := z
    rcases hz.1.1.eq_or_lt with h0 | hpos
    · subst h0
      exact .inl (hGrest τ (hK hz).2).1
    · exact .inr (hmat (d, τ) ⟨⟨hpos, hz.1.2⟩, hz.2⟩)
  -- the maps near the merged curve are on it
  have hcoord : Continuous fun a : (ℝ × ℝ) × W =>
      (2 * Real.sqrt (a.1.1 * a.1.2), ℓ (a.2 - w₀)) := by fun_prop
  have hU : {a : (ℝ × ℝ) × W | (2 * Real.sqrt (a.1.1 * a.1.2), ℓ (a.2 - w₀)) ∈
      Iio η ×ˢ Ioo (-a') a'} ∈ 𝓝 ((0 : ℝ × ℝ), w₀) :=
    hcoord.continuousAt.preimage_mem_nhds
      (by simpa using prod_mem_nhds (Iio_mem_nhds hη) (Ioo_mem_nhds (neg_lt_zero.2 ha) ha))
  have hnear' : ∀ᶠ w' in 𝓝 v₀, w' ∈ tautMaps H Js x y n ρs →
      ∃ z ∈ Ioc 0 η ×ˢ Icc (-a') a', T (G z) = w' := by
    refine (hnear _ (inter_mem hU (hGall.and hzero))).mono fun w' hw' hM => ?_
    obtain ⟨a, ⟨haU, hall, hz⟩, hma, rfl⟩ := hw' hM
    obtain ⟨z, hz1, rfl⟩ := hall hma.small.1 hma.small.2.1 (hz.2 hma.solves) hma.matched
    obtain ⟨h1, h2⟩ := haU
    rw [(hGpos z.1 hz1.1 z.2 hz1.2).2.2.2.2] at h1
    rw [hGℓ z ⟨Ioc_subset_Icc_self hz1.1, hz1.2⟩] at h2
    exact ⟨z, ⟨⟨hz1.1.1, le_of_lt h1⟩, ⟨h2.1.le, h2.2.le⟩⟩, rfl⟩
  have hM : ∀ w ∈ tautMaps H Js x y n ρs, ∃ z z', w z ≠ w z' := fun w hw =>
    exists_ne_of_mem_tautMaps hindex hw
  have hv₀M : ∀ r, FloerAnalysis.translate r v₀ ∉ tautMaps H Js x y n ρs := fun r hr' => by
    refine translate_ne_of_ne hv₀ hr' (fun he' => hne ?_) r rfl
    exact congrArg Prod.fst he'
  obtain ⟨U, L', ε₀, hε₀, hUo, hmono, hbasis, -, hcont, hlarge, hgl, huniq, hlim⟩ :=
    Orbits.exists_end_of_slab translate_mem_tautMaps hM
      (gap := stripGap H) (fun τ w _ => stripGap_translate τ w)
      (exists_ne_of_mem_tautMaps hindex' hv₀) hv₀M hη ha hc (by rw [hG00, hT0]) hinj
      (fun d hd τ hτ' => ⟨(hread (d, τ) ⟨hd, hτ'⟩).1, (hread (d, τ) ⟨hd, hτ'⟩).2.1⟩) hnear'
  exact ⟨_, L', Orbits.isEndAt_of_nhds translate_mem_tautMaps hε₀ hUo hmono hbasis hcont hlarge
    hgl huniq hlim⟩

end BorderedFloer.Strips.East.DoublePair
