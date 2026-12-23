/-
The normalisation of a level.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.KernelCurve
import Canon.Lemmas.BorderedFloer.Strips.Generic.ZeroTautological
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LevelClock
import Canon.Lemmas.BorderedFloer.Strips.Gluing.TranslateMotion
import Canon.Lemmas.BorderedFloer.Strips.Gluing.TranslateTime

/-!
# The normalisation of a level

At a regular zero of index one whose nearby zeros are translates of the curve of the zero, the
kernel is the velocity of the translates, and a clock of the curve sees them move.  So the clock
completes the derivative to an isomorphism, as gluing asks of a level, and it does not see
sections beyond some height at the ends.

## Main results

* `BorderedFloer.Strips.exists_completion_of_kernel`: a functional not zero on the kernel.
* `BorderedFloer.Strips.CurveModel.exists_normalisation`: **the normalisation of a level**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

/-- A functional that is not zero on the line of the kernel completes a map onto. -/
theorem exists_completion_of_kernel {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {D : W →L[ℝ] Y}
    (hD : Surjective D) {L : W →L[ℝ] ℝ} {k : W} (hk : ∀ x, D x = 0 → ∃ r : ℝ, r • k = x)
    (hk0 : D k = 0) (hLk : L k ≠ 0) : ∃ e : W ≃L[ℝ] Y × ℝ, ∀ x, e x = (D x, L x) := by
  have hinj : (D.prod L).ker = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (show (D x, L x) = (0, 0) from hx)
    obtain ⟨r, rfl⟩ := hk x h1
    have : r * L k = 0 := by simpa using h2
    rw [(mul_eq_zero.1 this).resolve_right hLk, zero_smul]
  have hsurj : (D.prod L).range = ⊤ := eq_top_iff.2 fun ⟨y, a⟩ _ => by
    obtain ⟨x, rfl⟩ := hD y
    refine ⟨x + ((a - L x) / L k) • k, ?_⟩
    show (D _, L _) = (D x, a)
    simp [hk0, div_mul_cancel₀ _ hLk]
  exact ⟨.ofBijective (D.prod L) hinj hsurj, fun x => rfl⟩

/-- **Completion by a functional that sees paths of zeros move.**  At a zero with derivative onto
and one-dimensional kernel a functional that vanishes on no velocity of a path of zeros but zero
completes the derivative to an isomorphism. -/
theorem exists_completion_of_zero_paths {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : W → Y}
    {D : W →L[ℝ] Y} {w₀ : W} (hF : HasStrictFDerivAt F D w₀) (h0 : F w₀ = 0) (hD : Surjective D)
    (hker : Module.finrank ℝ D.ker = 1) {L : W →L[ℝ] ℝ}
    (hpath : ∀ (z : ℝ → W) (k : W), z 0 = w₀ → HasDerivAt z k 0 → (∀ᶠ s in 𝓝 0, F (z s) = 0) →
      L k = 0 → k = 0) : ∃ e : W ≃L[ℝ] Y × ℝ, ∀ x, e x = (D x, L x) := by
  have : FiniteDimensional ℝ D.ker := Module.finite_of_finrank_eq_succ hker
  obtain ⟨⟨k, hk⟩, hk0, hspan⟩ := finrank_eq_one_iff'.1 hker
  obtain ⟨z, hz0, hz, hzz⟩ := exists_zeros_of_ker hF hD h0 (v := k) hk
  exact exists_completion_of_kernel hD
    (fun x hx => (hspan ⟨x, hx⟩).imp fun r hr => congrArg Subtype.val hr) hk
    fun hLk => hk0 (Subtype.ext (hpath z k hz0 hz hzz hLk))

/-- The velocities of the two components of a path in a product with a submodule. -/
theorem hasDerivAt_components {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {S : Submodule ℝ W₂} {z : ℝ → W₁ × S}
    {k : W₁ × S} (hz : HasDerivAt z k 0) :
    HasDerivAt (fun s => (z s).1) k.1 0 ∧ HasDerivAt (fun s => ((z s).2 : W₂)) k.2.1 0 :=
  ⟨(ContinuousLinearMap.fst ℝ W₁ S).hasFDerivAt.comp_hasDerivAt 0 hz,
    (S.subtypeL.comp (ContinuousLinearMap.snd ℝ W₁ S)).hasFDerivAt.comp_hasDerivAt 0 hz⟩

namespace CurveModel

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ)
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hv : IsStripMap v Pm Pp) (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  (hp : 2 < p) (hp' : p ≠ ⊤)

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {η : ℝ → Fin M.cover.size → TR.StripSections 1 p} {bp : ℝ → M.data.Parameter}

include hp hp' in
/-- The times of the translates tend to zero. -/
theorem exists_translate_times (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hcδ : c < δ) {ξ : Fin M.cover.size → TR.StripSections 1 p}
    (hu : M.curve ξ = u)
    (hrep : ∀ i z, ‖CR.rep (combine (M.cover.reading hv hL) p ξ i) z‖ ≤ c)
    (hw : IsTautological H Pm Pp u v w) (hwne : ∃ z z', w z ≠ w z')
    (hη : Tendsto η (𝓝 0) (𝓝 ξ)) (hbp : Tendsto bp (𝓝 0) (𝓝 0))
    (htr : ∀ᶠ s in 𝓝 (0 : ℝ),
      let U := M.curve (η s)
      let d := M.data.deform (bp s)
      ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
        (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
        @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
          IsTautological H Pm Pp U d (translate τ w)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ Tendsto τ (𝓝 0) (𝓝 0) ∧ ∀ᶠ s in 𝓝 (0 : ℝ),
      let U := M.curve (η s)
      let d := M.data.deform (bp s)
      IsTautological H Pm Pp U d (translate (τ s) w) ∧
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d := by
  classical
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hPm : Pm.ncard = H.genus := by
    rw [← hc.asymptotic.1.1.ncard_image, hc.asymptotic.1.2, CurveProjection.ncard_generator]
  obtain ⟨Wn, hWn, T, hT, hTt⟩ :=
    M.exists_continuousOn_tautological hv hc.boundary hPm hp hp' hδ hcδ hrep
  have hex : ∀ s, ∃ a : ℝ, (∃ a' : ℝ, IsTautological H Pm Pp (M.curve (η s))
      (M.data.deform (bp s)) (translate a' w)) →
      IsTautological H Pm Pp (M.curve (η s)) (M.data.deform (bp s)) (translate a w) := fun s => by
    by_cases h : ∃ a' : ℝ, IsTautological H Pm Pp (M.curve (η s))
      (M.data.deform (bp s)) (translate a' w)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose τ hτs using hex
  have hlim : Tendsto (fun s => (bp s, η s)) (𝓝 0) (𝓝 ((0 : M.data.Parameter), ξ)) :=
    hbp.prodMk_nhds hη
  have hT0 : T (0, ξ) = w := by
    refine IsTautological.unique ?_ hw
    have := hTt _ (mem_of_mem_nhds hWn)
    rwa [hu, M.data.deform_zero] at this
  have hlim' : Tendsto (fun s => translate (τ s) w) (𝓝 0) (𝓝 w) := by
    have h1 := ((hT _ (mem_of_mem_nhds hWn)).continuousAt hWn).tendsto.comp hlim
    rw [hT0] at h1
    refine h1.congr' ?_
    filter_upwards [htr, hlim.eventually hWn] with s h hs
    exact (hTt _ hs).unique (hτs s (let ⟨_, _, _, _, _, a, _, h2⟩ := h; ⟨a, h2⟩))
  have hτ := Orbits.tendsto_zero_of_tendsto_translate hwne hlim'
  refine ⟨τ, tendsto_nhds_unique (tendsto_pure_nhds τ 0) (hτ.mono_left (pure_le_nhds 0)), hτ,
    htr.mono fun s h => ⟨hτs s (let ⟨_, _, _, _, _, a, _, h2⟩ := h; ⟨a, h2⟩), ?_⟩⟩
  obtain ⟨C, J', x', y', ρs', -, h1, -⟩ := h
  exact ⟨C, J', x', y', ρs', h1⟩

variable {b' : M.data.Parameter} {τ : ℝ → ℝ}

include hp hp' in
/-- The values of a path near the curve with the tautological maps of translates move as they do. -/
theorem isLittleO_move (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hcδ : c < δ) {ξ : Fin M.cover.size → TR.StripSections 1 p}
    (hu : M.curve ξ = u) (hrep : ∀ i z, ‖CR.rep (combine (M.cover.reading hv hL) p ξ i) z‖ ≤ c)
    (hw : IsTautological H Pm Pp u v w) (hη : Tendsto η (𝓝 0) (𝓝 ξ))
    (hbp : HasDerivAt bp b' 0) (hbp0 : bp 0 = 0) (hτ : Tendsto τ (𝓝 0) (𝓝 0))
    (htau : ∀ᶠ s in 𝓝 (0 : ℝ),
      let U := M.curve (η s)
      let d := M.data.deform (bp s)
      IsTautological H Pm Pp U d (translate (τ s) w) ∧
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d)
    {c₁ : StripChart v} (hc₁ : Disjoint c₁.source (Pm ∪ Pp)) (hcv₁ : EqOn c₁.toFun v c₁.source)
    {r : X} (hr : r ∈ c₁.source) (hrb : r ∉ (𝓡∂ 2).boundary X) (φ : H.Surface → ℂ) :
    (fun s => φ (M.curve (η s) r) -
      φ (u (c₁.invFun (M.data.deform (bp s) r + τ s * Complex.I)))) =o[𝓝 0] fun s : ℝ => s := by
  have hd : Tendsto (fun s => M.data.deform (bp s) r) (𝓝 0) (𝓝 (v r)) := by
    have := (hasDerivAt_deform M.data hbp r).continuousAt.tendsto
    rwa [hbp0, M.data.deform_zero] at this
  have hU : Tendsto (fun s => M.curve (η s) r) (𝓝 0) (𝓝 (u r)) := by
    have := (M.continuousAt_curve hv hc.boundary hp hp' hδ hcδ hrep r).tendsto.comp
      (hη.prodMk_nhds (tendsto_const_nhds (x := r)))
    simpa only [hu, Function.comp_def] using this
  refine (Asymptotics.isLittleO_zero _ _).congr' ((eventually_eq_invFun_of_tautological hc hc₁
    hcv₁ hr hrb (U := fun s => M.curve (η s)) (d := fun s => M.data.deform (bp s)) hd hU hτ
    (htau.mono fun s h => ?_)).mono fun s e => by simp [e]) EventuallyEq.rfl
  obtain ⟨h1, C, J', x', y', ρs', h2⟩ := h
  exact ⟨C, J', x', y', ρs', translate (τ s) w, h2, h1, hw.translate (τ s)⟩

include hJ in
omit [CompactSpace X] in
/-- Inside, in some chart of the cover, a sheet of the curve moves with the time. -/
theorem exists_moving_point (hs : IsSimpleCurve H J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hne : ¬ ∀ᶠ r in 𝓝 q₀, u r = u q₀) :
    ∃ i, ∃ r ∈ (M.cover.chart i).source, r ∉ (𝓡∂ 2).boundary X ∧
      EqOn (M.cover.chart i).toFun v (M.cover.chart i).source ∧
      fderiv ℝ (fun z => M.cover.readingChart i (u ((M.cover.chart i).invFun z))) (v r)
        Complex.I ≠ 0 := by
  obtain ⟨i, hqi⟩ := mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ q₀))
  have hnb := M.cover.insert_source_mem_nhds (p := q₀) (.inl hq₀) hqi
  have hcv : EqOn (M.cover.chart i).toFun v (M.cover.chart i).source :=
    M.cover.coord_eq i ⟨q₀, hqi, hs.punctures.2.1 (.inl (.inl hq₀))⟩
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hψ : M.cover.readingChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    (M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn
      (M.cover.contMDiffOn_readingChart i).1 (M.cover.contMDiffOn_readingChart i).2
  obtain ⟨s₁, hs₁, t, -, htgt, -, hder⟩ := hs.exists_moving_low hJ hq₀ (M.cover.chart i)
    (M.cover.disjoint_source i) hcv hnb hψ (M.cover.mapsTo_readingChart i hqi) hne 0
  set r := (M.cover.chart i).invFun (windowPoint s₁ t)
  have hr : r ∈ (M.cover.chart i).source := (M.cover.chart i).map_target' htgt
  have hvr : (M.cover.chart i).toFun r = windowPoint s₁ t := (M.cover.chart i).right_inv' htgt
  have hrb : r ∉ (𝓡∂ 2).boundary X := fun hb => ((M.cover.chart i).mem_boundary_iff _ hr).1 hb
    (by rw [hvr]; simpa [StripCover.openStrip] using hs₁)
  refine ⟨i, r, hr, hrb, hcv, ?_⟩
  rw [← hcv hr, hvr]
  have hd := contDiffAt_reading hJ hs (M.cover.disjoint_source i) hr hrb hψ
    (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd hr))
  rw [hvr] at hd
  have hwp : HasDerivAt (windowPoint s₁) Complex.I t := by
    unfold windowPoint
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (s₁ : ℂ)
  rwa [← ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hwp).deriv]



include hJ hp hp' in
/-- **The velocity of translates is seen by the clock.**  Along a path of families near the zero of
an embedded curve whose maps are curves with the tautological maps of its translates, the clock
of the level moves unless the path stands still. -/
theorem exists_clock_rate (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hne : ¬ ∀ᶠ r in 𝓝 q₀, u r = u q₀)
    (hlevel : ∀ l, ∃ q ∈ E, v q = M.data.centre l)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (himm : ∀ i, 2 ≤ M.data.order i →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.data.disc i).symm) 0))
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ) {ξ : (M.cover.system hv hL).sections p}
    (hu : M.curve ξ.1 = u)
    (hrep : ∀ i z, ‖CR.rep (combine (M.cover.reading hv hL) p ξ.1 i) z‖ ≤ c)
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < δ)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hwne : ∃ z z', w z ≠ w z') :
    ∃ (G G' : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → ℝ) (s₀ : I) (a b : ℝ)
      (l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] ℝ) (W : Set (H.Surface × H.Surface)),
      Orbits.IsClock w G G' ∧ (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ IsOpen W ∧ (∀ z, (z, z) ∈ W) ∧
      (∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ (η : Fin M.cover.size → TR.StripSections 1 p)
        (f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus)),
        (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
          ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
            M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
        (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
          (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
          (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
          SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
        G f = l η - l ξ.1) ∧
      (∃ R : ℝ, ∀ η : Fin M.cover.size → TR.StripSections 1 p,
        (∀ j, η j = 0 ∨ ((M.cover.nbhd j ∩ (Pm ∪ Pp)).Nonempty ∧
          ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l η = 0) ∧
      ∀ (η : ℝ → Fin M.cover.size → TR.StripSections 1 p) (bp : ℝ → M.data.Parameter)
        (η' : (M.cover.system hv hL).sections p) (b' : M.data.Parameter),
        η 0 = ξ.1 → bp 0 = 0 → HasDerivAt η η'.1 0 → HasDerivAt bp b' 0 →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          let U := M.curve (η s)
          let d := M.data.deform (bp s)
          ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
            IsTautological H Pm Pp U d (translate τ w)) →
        l η'.1 = 0 → b' = 0 ∧ η' = 0 := by
  classical
  have hs := isSimpleCurve_of_isCurve hc
  have hbd := hc.boundary
  have hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius ∧
        M.curve ξ.1 q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) :=
    fun i q hq => ⟨(hsmall i q hq).trans_le hδ.le_radius,
      (M.curve_eq_of_rep hv hbd hp' hδ hcδ hrep i hq).1⟩
  obtain ⟨G, G', s₀, a, b, l, W, hG, hs₀, hW, hWd, hid, hvan⟩ :=
    M.exists_levelClock hJ hs hξ hu hq₀ hne hp hp' hw
  refine ⟨G, G', s₀, a, b, l, W, hG, hs₀, hW, hWd, hid, hvan,
    fun η bp η' b' hη0 hbp0 hη hbp htr hlk => ?_⟩
  have hηlim : Tendsto η (𝓝 0) (𝓝 ξ.1) := hη0 ▸ hη.continuousAt.tendsto
  have hbplim : Tendsto bp (𝓝 0) (𝓝 0) := by simpa only [hbp0] using hbp.continuousAt.tendsto
  obtain ⟨τ, hτ0, hτlim, htau⟩ :=
    M.exists_translate_times hv hL hp hp' hc hδ hcδ hu hrep hw hwne hηlim hbplim htr
  obtain ⟨c', hc', hc'δ⟩ := exists_between (max_lt hcδ hδ.pos)
  have hrep' := hηlim.eventually
    (M.eventually_rep_le hv hbd hp hp' (le_max_right c 0) hc'
      fun i x => (hrep i x).trans (le_max_left c 0))
  have hcurve : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.curve (η s) q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) (η s) i q) :=
    hrep'.mono fun s h i q hq => (M.curve_eq_of_rep hv hbd hp' hδ hc'δ h i hq).1
  have hu0 : M.curve (η 0) = u := by rw [hη0, hu]
  have hτc : ContinuousAt τ 0 := by
    rw [ContinuousAt, hτ0]
    exact hτlim
  obtain ⟨i, r, hr, hrb, hcv, hI⟩ := M.exists_moving_point hJ hs hq₀ hne
  obtain ⟨θ, hθ, hθ0⟩ := M.exists_speed hp hp' hη hcurve
    (fun i q hq => by rw [hη0]; exact (hξ i q hq).1) hJ hs hbp hbp0 hu0 hτ0
    (fun c₁ hc₁ hcv₁ r hr hrb φ _ _ => M.isLittleO_move hv hL hp hp' hc hδ hcδ hu hrep hw hηlim
      hbp hbp0 hτlim htau hc₁ hcv₁ hr hrb φ)
    hlevel hsep himm hτc (M.cover.disjoint_source i) hcv hr hrb hr hI
  by_cases hθz : θ = 0
  · obtain ⟨hb', hpatch⟩ := hθ0 hθz
    exact ⟨hb', M.cover.section_eq_zero_of_patch hv hL hp hp' hpatch⟩
  exfalso
  -- the clock moves
  have hWev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r, (u r, M.curve (η s) r) ∈ W := by
    have h1 : ∀ᶠ η' in 𝓝 ξ.1, ∀ r ∈ (univ : Set X), (u r, M.curve η' r) ∈ W := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun r _ => ?_
      have hcont := (hs.continuous.1.continuousAt.comp (x := (ξ.1, r)) continuousAt_snd).prodMk
        (M.continuousAt_curve hv hbd hp hp' hδ hcδ hrep r)
      exact hcont.eventually (hW.mem_nhds (by simp only [comp_apply, hu]; exact hWd _))
    exact (hηlim.eventually h1).mono fun s h r => h r trivial
  have hkey : ∀ᶠ s in 𝓝 (0 : ℝ),
      G (Orbits.arcForm (translate (τ s) w)) = l (η s) - l ξ.1 := by
    filter_upwards [hbplim.eventually hid, hrep', htau, hWev] with s hid hrs ht hWs
    obtain ⟨⟨B, hB, hBw⟩, -⟩ := ht
    refine hid (η s) _ (fun i q hq hψ => ?_) ⟨(fun t => ((s₀ : ℝ), t)) ⁻¹' B,
      hB.preimage fun t _ t' _ e => congrArg Prod.snd e, fun t ht => ?_⟩
    · obtain ⟨h1, h2⟩ := M.curve_eq_of_rep hv hbd hp' hδ hc'δ hrs i hq
      exact ⟨(h2 hψ).trans_le hδ.le_radius, h1⟩
    · obtain ⟨S, hS, hpts⟩ := hBw ((s₀ : ℝ), t) ht.2 hs₀
      refine ⟨S, hS, fun r _ => hWs r, ?_⟩
      exact (congrArg _ (GLUB.apply_stripPointIn (translate (τ s) w) s₀ t)).trans hpts
  have hd1 := hG.hasDerivAt_translate hθ hτ0
  have hd2 : HasDerivAt (fun s => l (η s) - l ξ.1) (l η'.1) 0 :=
    (l.hasFDerivAt.comp_hasDerivAt 0 hη).sub_const _
  have := (hd2.congr_of_eventuallyEq hkey).unique hd1
  rw [hlk] at this
  exact mul_ne_zero hG.rate_ne_zero hθz this.symm

include hp hp' in
/-- A functional that sees paths of families with the tautological maps of translates move
completes the derivative at a zero with nearby zeros of that kind. -/
theorem exists_iso_of_rate {ξ : (M.cover.system hv hL).sections p}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] ℝ}
    (hrate : ∀ (η : ℝ → Fin M.cover.size → TR.StripSections 1 p) (bp : ℝ → M.data.Parameter)
      (η' : (M.cover.system hv hL).sections p) (b' : M.data.Parameter),
      η 0 = ξ.1 → bp 0 = 0 → HasDerivAt η η'.1 0 → HasDerivAt bp b' 0 →
      (∀ᶠ s in 𝓝 (0 : ℝ),
        let U := M.curve (η s)
        let d := M.data.deform (bp s)
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
        (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
        @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
          IsTautological H Pm Pp U d (translate τ w)) →
      l η'.1 = 0 → b' = 0 ∧ η' = 0)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : M.data.Parameter × (M.cover.system hv hL).sections p → Y}
    {D : M.data.Parameter × (M.cover.system hv hL).sections p →L[ℝ] Y}
    (hF : HasStrictFDerivAt F D (0, ξ)) (h0 : F (0, ξ) = 0) (hsurj : Surjective D)
    (hker : Module.finrank ℝ D.ker = 1)
    (hzero : ∀ᶠ zb in 𝓝 ((0 : M.data.Parameter), ξ),
      F zb = 0 →
        let U := M.curve zb.2.1
        let d := M.data.deform zb.1
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
            IsTautological H Pm Pp U d (translate τ w)) :
    ∃ e : (M.data.Parameter × (M.cover.system hv hL).sections p) ≃L[ℝ] Y × ℝ,
      ∀ zb, e zb = (D zb, l zb.2.1) := by
  have : CompleteSpace ((M.cover.system hv hL).sections p) :=
    (M.cover.system hv hL).completeSpace_sections hp hp'
  refine exists_completion_of_zero_paths hF h0 hsurj hker
    (L := l.comp (((M.cover.system hv hL).sections p).subtypeL.comp
      (ContinuousLinearMap.snd ℝ M.data.Parameter _))) fun z kz hz0 hz hzz hlk => ?_
  obtain ⟨hfst, hsnd⟩ := hasDerivAt_components hz
  have hzb := (hz.continuousAt.tendsto.eventually (hz0.symm ▸ hzero))
  obtain ⟨h1, h2⟩ := hrate (fun s => (z s).2.1) (fun s => (z s).1) kz.2 kz.1
    (congrArg (fun a => a.2.1) hz0) (congrArg Prod.fst hz0) hsnd hfst
    ((hzz.and hzb).mono fun s h => h.2 h.1) hlk
  exact Prod.ext h1 h2

include hJ hp hp' in
/-- **The normalisation of a level.**  At a zero of an embedded curve with derivative onto and
one-dimensional kernel whose nearby zeros are translates, the clock of the level completes the
derivative to an isomorphism. -/
theorem exists_normalisation (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hne : ¬ ∀ᶠ r in 𝓝 q₀, u r = u q₀)
    (hlevel : ∀ l, ∃ q ∈ E, v q = M.data.centre l)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (himm : ∀ i, 2 ≤ M.data.order i →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (M.data.disc i).symm) 0))
    {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ) {ξ : (M.cover.system hv hL).sections p}
    (hu : M.curve ξ.1 = u)
    (hrep : ∀ i z, ‖CR.rep (combine (M.cover.reading hv hL) p ξ.1 i) z‖ ≤ c)
    (hsmall : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < δ)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) (hwne : ∃ z z', w z ≠ w z')
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {F : M.data.Parameter × (M.cover.system hv hL).sections p → Y}
    {D : M.data.Parameter × (M.cover.system hv hL).sections p →L[ℝ] Y}
    (hF : HasStrictFDerivAt F D (0, ξ)) (h0 : F (0, ξ) = 0) (hsurj : Surjective D)
    (hker : Module.finrank ℝ D.ker = 1)
    (hzero : ∀ᶠ zb in 𝓝 ((0 : M.data.Parameter), ξ),
      F zb = 0 →
        let U := M.curve zb.2.1
        let d := M.data.deform zb.1
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
            IsTautological H Pm Pp U d (translate τ w)) :
    ∃ (G G' : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → ℝ) (s₀ : I) (a b : ℝ)
      (l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] ℝ) (W : Set (H.Surface × H.Surface)),
      Orbits.IsClock w G G' ∧ (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ IsOpen W ∧ (∀ z, (z, z) ∈ W) ∧
      (∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ (η : Fin M.cover.size → TR.StripSections 1 p)
        (f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus)),
        (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
          ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
            M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
        (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
          (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
          (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
          SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
        G f = l η - l ξ.1) ∧
      (∃ R : ℝ, ∀ η : Fin M.cover.size → TR.StripSections 1 p,
        (∀ j, η j = 0 ∨ ((M.cover.nbhd j ∩ (Pm ∪ Pp)).Nonempty ∧
          ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l η = 0) ∧
      ∃ e : (M.data.Parameter × (M.cover.system hv hL).sections p) ≃L[ℝ] Y × ℝ,
        ∀ zb, e zb = (D zb, l zb.2.1) := by
  have key := M.exists_clock_rate hJ hv hL hp hp' hc hq₀ hne hlevel hsep himm hδ hcδ hu hrep
    hsmall hw hwne
  exact key.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ => .imp fun l =>
    .imp fun _ => .imp_right <| .imp_right <| .imp_right <| .imp_right <| .imp_right <|
      .imp_right fun hrate => M.exists_iso_of_rate hv hL hp hp' hrate hF h0 hsurj hker hzero

end CurveModel

end BorderedFloer.Strips
