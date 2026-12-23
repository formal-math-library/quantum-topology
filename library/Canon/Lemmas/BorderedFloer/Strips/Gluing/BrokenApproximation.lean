/-
Curves whose tuples are near a broken pair approximate its two levels.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Translation
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.OpenCount

/-!
# Near a broken pair

Maps of the disc that along the strip are uniformly near a map moved below and another moved
above, far apart, tend to either when moved back, away from its inner end, and are near the common
value of the inner ends far from the two.  For tautological maps of curves this says that the
translated curves approximate the two levels on the disc but one end and that over the long neck
they have values near every crossing of the generator at which the levels meet.

## Main results

* `FloerAnalysis.StripPath.tendsto_translate_of_near_below`, `tendsto_translate_of_near_above`:
  moved back they converge.
* `FloerAnalysis.StripPath.exists_radius_between`: the long neck.
* `BorderedFloer.Strips.isEmbeddedApproximationOn_translate`: the approximations.
* `BorderedFloer.Strips.exists_radius_crossings`: values near the crossings.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric

noncomputable section

namespace FloerAnalysis.StripPath

variable {X : Type*} [MetricSpace X] {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
  {v v' : C(closedBall (0 : ℂ) 1, X)} {c c' m : ℕ → ℝ}

/-- On an open set two maps of the disc are as near as at its points of the strip. -/
theorem dist_le_of_forall_stripPoint {f g : C(closedBall (0 : ℂ) 1, X)}
    {U : Set (closedBall (0 : ℂ) 1)} (hU : IsOpen U) {ε : ℝ}
    (h : ∀ p, stripPoint p ∈ U → dist (f (stripPoint p)) (g (stripPoint p)) ≤ ε)
    {z : closedBall (0 : ℂ) 1} (hz : z ∈ U) : dist (f z) (g z) ≤ ε := by
  refine closure_minimal ?_ (isClosed_le (f.continuous.dist g.continuous) continuous_const)
    (denseRange_stripPoint.open_subset_closure_inter hU hz)
  rintro _ ⟨hp, p, rfl⟩
  exact h p hp

/-- **Below.**  Maps near a moved map below heights far above the moves tend to it, moved back,
off the upper end. -/
theorem tendsto_translate_of_near_below (hm : Tendsto (fun n => m n - c n) atTop atTop)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), t ≤ m n →
      dist (u n (stripPoint (t, s))) (v (stripPoint (t - c n, s))) ≤ ε)
    {z : closedBall (0 : ℂ) 1} (hz : z ≠ topPoint) :
    Tendsto (fun a : ℕ × closedBall (0 : ℂ) 1 => translate (c a.1) (u a.1) a.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (v z)) := by
  obtain ⟨R, hR⟩ : ∃ R, z ∉ insert topPoint (stripPoint '' (Ici R ×ˢ univ)) := by
    rcases eq_or_mem_range z with h | h | ⟨⟨t, s⟩, rfl⟩
    · exact ⟨0, fun h' => h'.elim hz fun ⟨p, _, hp⟩ =>
        stripPoint_ne_bottomPoint p (hp.trans h)⟩
    · exact absurd h hz
    · refine ⟨t + 1, fun h' => h'.elim hz fun ⟨p, hp, hpz⟩ => ?_⟩
      have := mem_Ici.1 hp.1
      rw [stripPoint_injective hpz] at this
      linarith
  have hU := (isClosed_above R).isOpen_compl
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [tendsto_fst.eventually ((h _ (half_pos hε)).and (hm.eventually_ge_atTop R)),
    tendsto_snd.eventually (hU.mem_nhds hR),
    tendsto_snd.eventually (Metric.tendsto_nhds.1 (v.continuous.tendsto z) _ (half_pos hε))]
    with a ⟨ha, hma⟩ haU hv
  refine (dist_triangle _ (v a.2) _).trans_lt ?_
  refine (add_lt_add_of_le_of_lt (dist_le_of_forall_stripPoint hU (ε := ε / 2) ?_ haU) hv).trans_eq
    (add_halves ε)
  rintro ⟨t, s⟩ hp
  have ht : t < R := not_le.1 fun h' => hp (.inr ⟨(t, s), ⟨h', mem_univ _⟩, rfl⟩)
  have h1 := ha s (t + c a.1) (by linarith)
  rw [add_sub_cancel_right] at h1
  show dist (translate (c a.1) (u a.1) (GLUB.stripPointIn s t)) _ ≤ _
  rwa [GLUB.translate_stripPointIn]

/-- **Above.**  Maps near a moved map above heights far below the moves tend to it, moved back,
off the lower end. -/
theorem tendsto_translate_of_near_above (hm : Tendsto (fun n => c n - m n) atTop atTop)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), m n ≤ t →
      dist (u n (stripPoint (t, s))) (v (stripPoint (t - c n, s))) ≤ ε)
    {z : closedBall (0 : ℂ) 1} (hz : z ≠ bottomPoint) :
    Tendsto (fun a : ℕ × closedBall (0 : ℂ) 1 => translate (c a.1) (u a.1) a.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (v z)) := by
  obtain ⟨R, hR⟩ : ∃ R, z ∉ insert bottomPoint (stripPoint '' (Iic R ×ˢ univ)) := by
    rcases eq_or_mem_range z with h | h | ⟨⟨t, s⟩, rfl⟩
    · exact absurd h hz
    · exact ⟨0, fun h' => h'.elim hz fun ⟨p, _, hp⟩ => stripPoint_ne_topPoint p (hp.trans h)⟩
    · refine ⟨t - 1, fun h' => h'.elim hz fun ⟨p, hp, hpz⟩ => ?_⟩
      have := mem_Iic.1 hp.1
      rw [stripPoint_injective hpz] at this
      linarith
  have hU := (isClosed_below R).isOpen_compl
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [tendsto_fst.eventually ((h _ (half_pos hε)).and (hm.eventually_ge_atTop (-R))),
    tendsto_snd.eventually (hU.mem_nhds hR),
    tendsto_snd.eventually (Metric.tendsto_nhds.1 (v.continuous.tendsto z) _ (half_pos hε))]
    with a ⟨ha, hma⟩ haU hv
  refine (dist_triangle _ (v a.2) _).trans_lt ?_
  refine (add_lt_add_of_le_of_lt (dist_le_of_forall_stripPoint hU (ε := ε / 2) ?_ haU) hv).trans_eq
    (add_halves ε)
  rintro ⟨t, s⟩ hp
  have ht : R < t := not_le.1 fun h' => hp (.inr ⟨(t, s), ⟨h', mem_univ _⟩, rfl⟩)
  have h1 := ha s (t + c a.1) (by linarith)
  rw [add_sub_cancel_right] at h1
  show dist (translate (c a.1) (u a.1) (GLUB.stripPointIn s t)) _ ≤ _
  rwa [GLUB.translate_stripPointIn]

/-- **Between.**  Maps near one moved map below some heights and near another above them are,
far from both moves, near the value at the ends facing each other, if these agree. -/
theorem exists_radius_between (hv : v topPoint = v' bottomPoint)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), t ≤ m n →
      dist (u n (stripPoint (t, s))) (v (stripPoint (t - c n, s))) ≤ ε)
    (h' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), m n ≤ t →
      dist (u n (stripPoint (t, s))) (v' (stripPoint (t - c' n, s))) ≤ ε)
    {O : Set X} (hO : O ∈ 𝓝 (v topPoint)) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), c n + R ≤ t → t ≤ c' n - R →
      u n (stripPoint (t, s)) ∈ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨R, hR⟩ :=
    exists_forall_mem_top (v.continuous.continuousAt (ball_mem_nhds (v topPoint) (half_pos hε)))
  obtain ⟨R', hR'⟩ := exists_forall_mem_bottom
    (v'.continuous.continuousAt (ball_mem_nhds (v' bottomPoint) (half_pos hε)))
  refine ⟨max R (-R'), ?_⟩
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with n hn hn' s t h1 h2
  refine hεO (mem_ball.2 ((?_ : _ < ε / 2 + ε / 2).trans_eq (add_halves ε)))
  rcases le_total t (m n) with ht | ht
  · exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt (hn s t ht)
      (mem_ball.1 (hR (t - c n, s) (by linarith [le_max_left R (-R')]))))
  · rw [hv]
    exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt (hn' s t ht)
      (mem_ball.1 (hR' (t - c' n, s) (by linarith [le_max_right R (-R')]))))

end FloerAnalysis.StripPath

namespace BorderedFloer.Strips

open HeegaardFloer FloerAnalysis

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y z x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **The approximations.**  If the tautological maps of embedded curves, moved back by `c`,
converge at the points of part of the disc to that of an embedded curve, the translated curves
approximate it there. -/
theorem isEmbeddedApproximationOn_translate (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w)
    (hn : ∀ n, H.IsEmbeddedCurve (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hJ : Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) Jn atTop (𝓝 J)) (c : ℕ → ℝ)
    {O : Set ℂ} (hO : O ⊆ closedBall 0 1)
    (hlim : ∀ p : closedBall (0 : ℂ) 1, Complex.I * p ∈ O →
      Tendsto (fun a : ℕ × closedBall (0 : ℂ) 1 => FloerAnalysis.translate (c a.1) (wn a.1) a.2)
        (atTop ×ˢ 𝓝 p) (𝓝 (w p))) :
    IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un
      fun n q => vn n q - c n * Complex.I := by
  have he : (fun n q => vn n q - c n * Complex.I) =
      fun n q => vn n q + ((-c n : ℝ) : ℂ) * Complex.I := by
    funext n q
    push_cast
    ring
  rw [he]
  classical
  refine ⟨⟨isSimpleCurve_of_isCurve h, hw, fun n => isSimpleCurve_of_isCurve ((hn n).translate _),
    fun n => FloerAnalysis.translate (c n) (wn n), fun n => (hwn n).translate _, fun ζ hζ => ?_⟩,
    h, fun n => (hn n).translate _, hJ⟩
  have hmem : ∀ e : ℂ, e ∈ closedBall (0 : ℂ) 1 → -(Complex.I * e) ∈ closedBall (0 : ℂ) 1 :=
    fun e he => by simpa using he
  set P : ℂ → closedBall (0 : ℂ) 1 := fun e =>
    if he : e ∈ closedBall (0 : ℂ) 1 then ⟨_, hmem e he⟩ else ⟨_, hmem ζ (hO hζ)⟩
  have hP : Tendsto P (𝓝[closedBall 0 1] ζ) (𝓝 (P ζ)) := by
    refine tendsto_subtype_rng.2 ((show Tendsto (fun e : ℂ => -(Complex.I * e))
      (𝓝[closedBall 0 1] ζ) (𝓝 (P ζ : ℂ)) from ?_).congr' ?_)
    · simp only [P, dif_pos (hO hζ)]
      exact ((continuous_const.mul continuous_id).neg.tendsto ζ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      simp only [P, dif_pos he]
  have hval : ∀ (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (e : ℂ),
      e ∈ closedBall (0 : ℂ) 1 → fibreValues H f e = f (P e) := fun f e he => by
    rw [fibreValues, StripDisc.diskExtension_apply (hmem e he)]
    simp only [P, dif_pos he]
  have hl := (hlim (P ζ) (by
    simp only [P, dif_pos (hO hζ), mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
    exact hζ)).comp (tendsto_fst.prodMk (hP.comp (tendsto_snd (f := (atTop : Filter ℕ)))))
  rw [hval w ζ (hO hζ)]
  refine hl.congr' ?_
  filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with a ha
  exact (hval _ _ ha).symm

/-- Two tautological maps have at facing ends the tuple of the generator at which the curves
meet. -/
theorem apply_topPoint_eq_bottomPoint {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 2) X'] {J' : H.StructureFamily} {Pm' Pp' E' : Set X'}
    {u' : X' → H.Surface} {v' : X' → ℂ}
    {w' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : IsSimpleCurve H J x z ρs Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (h' : IsSimpleCurve H J' z y ρs' Pm' Pp' E' u' v') (hw' : IsTautological H Pm' Pp' u' v' w') :
    w StripPath.topPoint = w' StripPath.bottomPoint ∧
      ∀ a, a ∈ SymmetricProductSpace.points (w StripPath.topPoint) ↔ a ∈ z.1 := by
  have := h.source.2
  have := h'.source.2
  obtain ⟨w₀, hw₀, -, -, -, htn, ht⟩ := h.exists_isTautological
  obtain ⟨w₀', hw₀', -, -, ⟨hbn, hb⟩, -⟩ := h'.exists_isTautological
  rw [← hw.unique hw₀, StripDisc.diskExtension_apply (by simp : Complex.I ∈ closedBall (0 : ℂ) 1)]
    at htn ht
  rw [← hw'.unique hw₀',
    StripDisc.diskExtension_apply (by simp : -Complex.I ∈ closedBall (0 : ℂ) 1)] at hbn hb
  exact ⟨SymmetricProductSpace.ext ((htn.ext hbn).2 fun a => (ht a).trans (hb a).symm), ht⟩

/-- **Values near the crossings.**  Curves whose tuples in a long interval of heights are near a
tuple of the crossings of a generator have there a value near each of them. -/
theorem exists_radius_crossings
    (hn : ∀ n, IsSimpleCurve H (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological H (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    {Q : SymmetricProductSpace H.Surface H.genus}
    (hQ : ∀ a, a ∈ SymmetricProductSpace.points Q ↔ a ∈ z.1) {c₁ c₂ : ℕ → ℝ}
    (hmid : ∀ O ∈ 𝓝 Q, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ (s : I) (t : ℝ), c₁ n + R ≤ t → t ≤ c₂ n - R →
      wn n (StripPath.stripPoint (t, s)) ∈ O)
    (O : H.Surface → Set H.Surface) (hO : ∀ a ∈ z.1, O a ∈ 𝓝 a) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c₁ n + R ≤ c.im → c.im ≤ c₂ n - R →
      ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q = c ∧ un n q ∈ O a := by
  obtain ⟨R, hR⟩ := hmid _ (((CurvePunctures.finite_generator z).isOpen_biInter fun a _ =>
    Bubble.isOpen_setOf_exists_mem (d := H.genus) (isOpen_interior (s := O a))).mem_nhds
      (mem_iInter₂.2 fun a ha => ⟨a, (hQ a).2 ha, mem_interior_iff_mem_nhds.2 (hO a ha)⟩))
  refine ⟨R, hR.mono fun n h c hc h1 h2 a ha => ?_⟩
  have := (hn n).source.2
  obtain ⟨w₀, hw₀, hpts, -⟩ := (hn n).exists_isTautological
  obtain ⟨b, hb, hbO⟩ := mem_iInter₂.1 (h ⟨c.re, hc⟩ c.im h1 h2) a ha
  rw [show wn n (StripPath.stripPoint (c.im, ⟨c.re, hc⟩)) = stripForm (wn n) (c.re, c.im) from
    GLUB.apply_stripPointIn (wn n) ⟨c.re, hc⟩ c.im, (hwn n).unique hw₀, hpts _ hc] at hb
  obtain ⟨q, hq, hv, rfl⟩ := hb
  exact ⟨q, hq, hv.trans (Complex.re_add_im c), interior_subset hbO⟩

end BorderedFloer.Strips
