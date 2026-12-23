/-
Rectangles near a rectangle with a disc at an infinite end, as glued sections.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.TranslationNonzero
import Canon.Lemmas.FloerAnalysis.GLUB.ChartCentre
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexNeck

/-!
# Rectangles spliced at an infinite end

A rectangle and a disc at one of the infinite ends of its strip are the zeros of two pieces.  In
the frame of the rectangle small changes of the translation in the band and of the spliced
section give rectangles uniformly near the splice, and a rectangle near the splice is a zero of
the band equation in the glued family with values near the spliced section.  Its centre, read with
the disc above, vanishes exactly when the increment satisfies the normalisation of the disc
(Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerAnalysis.IsJoinedRectangleVertex.exists_dist_frameSections_le`: sections give maps near
  the splice.
* `FloerAnalysis.IsJoinedRectangleVertex.exists_reading_of_near`: maps near the splice are read
  near the spliced section.
* `FloerAnalysis.IsJoinedRectangleVertex.exists_frameSection_of_reading`: rectangles read in the
  glued family are zeros of the band equation.
* `FloerAnalysis.IsJoinedRectangleVertex.exists_frameCentre`,
  `FloerAnalysis.IsJoinedRectangleVertex.exists_frameCentre_iff`: the centre and the normalisation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip diskExtension IsWhitneyDisk)

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (stripPointIn)

/-- The velocity in a chart read through the move of the strip. -/
theorem chartVelocity_frameMove {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Bool)
    (Ψ : (ℝ × ℝ) × X → V) (f : ℝ × ℝ → X) (q : ℝ × ℝ) :
    GLUB.chartVelocity (fun a => Ψ (frameMove j a.1, a.2)) (fun x => f (frameMove j x)) q =
      (bif j then (-1 : ℝ) else 1) • GLUB.chartVelocity Ψ f (frameMove j q) := by
  cases j
  · simp [GLUB.chartVelocity, frameMove]
  · simp only [GLUB.chartVelocity, frameMove, cond_true, StripTurn.turn_apply, neg_smul, one_smul]
    exact deriv_comp_neg (f := fun τ => Ψ ((1 - q.1, -q.2), f (1 - q.1, τ))) (x := q.2)

namespace IsJoinedRectangleVertex

variable {j : Bool} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [MetricSpace X]
  [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X} {h ρ R r c₀ T : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {U D : C(closedBall (0 : ℂ) 1, X)}
  (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (hr : r < ρ)
  (hCj : C j = {0, h}) (hC₀ : C (!j) = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
  (hU : ∀ q ∈ rectangleStrip h, stripForm U (bandPoint h c₀ q) = Φ j (q, rep (P j).sol q))
  (hD : ∀ q ∈ strip, stripForm D q = Φ (!j) (q, rep (P !j).sol q))

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The spliced section in the frame is the spliced map of the zeros of the pieces. -/
theorem _root_.FloerAnalysis.rep_frameSections_gluedSection_add (hCj : C j = {0, h})
    (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T) (η : PuncturedSections d (hN.isSpaced hC) p)
    {q : ℝ × ℝ} (hq : q ∈ rectangleStrip h) :
    rep (frameSections hC hC₀ hN (gluedSection P hN + η)) q =
      GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -GLUA.pieceShift T j)) +
        rep η (q + (0, glueShift T j)) := by
  rw [map_add, map_add, Pi.add_apply, rep_frameSections_gluedSection P hC₀ hN
    (show q ∈ puncturedStrip (C j) by rwa [hCj, ← rectangleStrip_eq]), rep_frameSections]
  congr 1
  cases j
  · simp [spliceCut, glueShift, GLUA.preSection, GLUA.pieceShift, discMove, sub_eq_add_neg,
      add_assoc, two_mul, Prod.mk_zero_zero]
    rfl
  · simp [spliceCut, glueShift, GLUA.preSection, GLUA.pieceShift, discMove, sub_eq_add_neg,
      add_assoc, two_mul, Prod.mk_zero_zero]
    exact add_comm _ _

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The spliced zeros of the pieces are bounded by half the radius. -/
theorem _root_.FloerAnalysis.norm_vertexSplice_rep_le (hrad : ∀ k, (P k).coeff.radius = r)
    (q : ℝ × ℝ) : ‖vertexSplice j T (rep (P j).sol) (rep (P !j).sol) q‖ ≤ r / 2 := by
  by_cases h : q.2 ∈ bif j then Ici (-T) else Iic T
  · rw [vertexSplice_of_mem h]; exact norm_rep_sol_le hrad j q
  · rw [vertexSplice_of_notMem h]; exact norm_rep_sol_le hrad (!j) _

omit [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- For long necks the spliced section is uniformly near the spliced zeros. -/
theorem _root_.FloerAnalysis.exists_norm_preSection_rep_sub_le
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)) (hp : 2 < p) (hp' : p ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀, ∀ T > T₀, ∀ q ∈ strip,
      ‖GLUA.preSection T (rep (P false).sol) (rep (P true).sol) (q + (0, -GLUA.pieceShift T j)) -
        vertexSplice j T (rep (P j).sol) (rep (P !j).sol) q‖ ≤ δ :=
  exists_norm_preSection_sub_vertexSplice_le (ξ := fun k => rep (P k).sol)
    (fun δ hδ => (exists_norm_rep_le_of_end hp hp' (P false).sol hδ).imp fun R' h q _ hqR => by
      by_cases hq : q ∈ puncturedStrip (C false)
      · exact h q hq (Or.inl (hqR.trans (le_abs_self _)))
      · rw [rep_of_notMem _ hq, norm_zero]; exact hδ.le)
    (fun δ hδ => (exists_norm_rep_le_of_end hp hp' (P true).sol hδ).imp fun R' h q _ hqR => by
      by_cases hq : q ∈ puncturedStrip (C true)
      · exact h q hq (Or.inl (by linarith [neg_le_abs q.2]))
      · rw [rep_of_notMem _ hq, norm_zero]; exact hδ.le) hδ

include H hU hD in
/-- The spliced points of the pieces are near the splice read through a near translation. -/
theorem dist_vertexSplice_pieces_le {δ e : ℝ} (hδ : |δ| < bandRadius h) (he : 0 ≤ e)
    (hT : 4 * h ≤ T) (hband : ∀ q ∈ strip,
      dist (stripForm U (bandPoint h δ q)) (stripForm U (bandPoint h c₀ q)) ≤ e)
    {q : ℝ × ℝ} (hq : q ∈ rectangleStrip h) :
    dist (vertexSplice j T (fun q => Φ j (q, rep (P j).sol q))
        (fun q => Φ (!j) (q, rep (P !j).sol q)) q)
      (vertexSplice j T (stripForm U) (stripForm D) (bandPoint h δ q)) ≤ e := by
  rw [vertexSplice_bandPoint H.rectangle.height_pos hδ hT]
  by_cases h : q.2 ∈ bif j then Ici (-T) else Iic T
  · rw [vertexSplice_of_mem h, vertexSplice_of_mem h, ← hU q hq, dist_comm]
    exact hband q hq.1
  · rw [vertexSplice_of_notMem h, vertexSplice_of_notMem h, ← hD _ (discMove_mem_strip hq.1),
      dist_self]
    exact he

include H hr hCj hrad hU hD in
/-- **Sections near the spliced one give maps near the splice.** -/
theorem exists_dist_frameSections_le (hp : 2 < p) (hp' : p ≠ ⊤) (hc : |c₀| < bandRadius h)
    {e : ℝ} (he : 0 < e) :
    ∃ m > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (δ : ℝ)
      (η : PuncturedSections d (hN.isSpaced hC) p), |δ - c₀| ≤ m → (∀ q, ‖rep η q‖ ≤ m) →
      (∀ q, ‖rep (frameSections hC hC₀ hN (gluedSection P hN + η)) q‖ ≤ r) ∧
      ∀ u' : C(closedBall (0 : ℂ) 1, X),
        (∀ q ∈ rectangleStrip h, stripForm u' (bandPoint h δ q) = glueVertex j T Φ
          (q, rep (frameSections hC hC₀ hN (gluedSection P hN + η)) q)) →
        ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u' (stripPointIn s t))
          (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
            (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨m₁, hm₁, hglue⟩ := H.exists_dist_glueVertex_le hr (half_pos he)
  obtain ⟨m₂, hm₂, hband⟩ := exists_dist_band_le hh hc U (half_pos he)
  obtain ⟨T₀, hpre⟩ := exists_norm_preSection_rep_sub_le (j := j) P hp hp' (half_pos hm₁)
  refine ⟨min (m₁ / 2) (min m₂ (r / 2)), lt_min (half_pos hm₁) (lt_min hm₂ (half_pos hr0)), ?_⟩
  filter_upwards [eventually_gt_atTop T₀, eventually_gt_atTop R,
    eventually_ge_atTop (4 * h)] with T hT₀ hRT hT4 hN δ η hδ hη
  obtain ⟨hδr, hb⟩ := hband δ (hδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη₁ := fun q => (hη q).trans (min_le_left _ _)
  have hη₂ := fun q => (hη q).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hball : ∀ q, ‖rep (frameSections hC hC₀ hN (gluedSection P hN + η)) q‖ ≤ r := fun q => by
    by_cases hq : q ∈ rectangleStrip h
    · rw [rep_frameSections_gluedSection_add hCj hC₀ hN η hq]
      refine (norm_add_le _ _).trans ?_
      linarith [(norm_preSection_le_vertexSplice (j := j) (T := T)
        (ξ := fun k => rep (P k).sol) q).trans (norm_vertexSplice_rep_le hrad q),
        hη₂ (q + (0, glueShift T j))]
    · rw [rep_of_notMem _ (by rwa [hCj, ← rectangleStrip_eq]), norm_zero]
      exact hr0.le
  refine ⟨hball, fun u' hu' => (forall_dist_splice_le_iff U D u').2
    (forall_dist_le_of_bandPoint hh hδr hT4 fun q hq => ?_)⟩
  rw [hu' q hq]
  have h₁ := hglue T hRT q hq (rep (P j).sol) (rep (P !j).sol) _ (hball q)
    ((norm_vertexSplice_rep_le hrad q).trans (by linarith)) (by
      rw [rep_frameSections_gluedSection_add hCj hC₀ hN η hq, add_sub_right_comm]
      exact (norm_add_le _ _).trans
        (by linarith [hpre T hT₀ q hq.1, hη₁ (q + (0, glueShift T j))]))
  exact (dist_triangle _ _ _).trans ((add_le_add h₁
    (dist_vertexSplice_pieces_le H hU hD hδr (half_pos he).le hT4 hb hq)).trans
      (add_halves e).le)

include H hr hCj hrad hU hD in
/-- **A map near the splice is read in the glued family near the spliced section.** -/
theorem exists_reading_of_near (hp : 2 < p) (hp' : p ≠ ⊤) (hc : |c₀| < bandRadius h) {m : ℝ}
    (hm : 0 < m) :
    ∃ e > 0, ∃ T₀, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (ℓ : ℝ) (u' : C(closedBall (0 : ℂ) 1, X)),
      |ℓ - (h + c₀)| ≤ e →
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j u' (stripPointIn s t))
        (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      |ℓ - h| < bandRadius h ∧ ∀ q ∈ rectangleStrip h,
        (q, stripForm u' (bandPoint h (ℓ - h) q)) ∈ glueVertexSet j T R W ∧
        ‖glueVertex j T Ψ (q, stripForm u' (bandPoint h (ℓ - h) q))‖ ≤ r ∧
        ‖glueVertex j T Ψ (q, stripForm u' (bandPoint h (ℓ - h) q)) -
          rep (frameSections hC hC₀ hN (gluedSection P hN)) q‖ ≤ m := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  have hm' : 0 < min m (r / 2) / 2 := half_pos (lt_min hm (half_pos hr0))
  obtain ⟨e₁, he₁, hinv⟩ := H.exists_dist_inverse_le hr hm'
  obtain ⟨m₂, hm₂, hband⟩ := exists_dist_band_le hh hc U (half_pos he₁)
  obtain ⟨T₀, hpre⟩ := exists_norm_preSection_rep_sub_le (j := j) P hp hp' hm'
  refine ⟨min (e₁ / 2) m₂, lt_min (half_pos he₁) hm₂, max T₀ (max R (4 * h)),
    fun T hT hN ℓ u' hℓ hclose => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨hT₀, hRT, hT4⟩ := hT
  obtain ⟨hδr, hb⟩ := hband (ℓ - h) (by
    rw [show ℓ - h - c₀ = ℓ - (h + c₀) by ring]; exact hℓ.trans (min_le_right _ _))
  refine ⟨hδr, fun q hq => ?_⟩
  have hd : dist (stripForm u' (bandPoint h (ℓ - h) q))
      (vertexSplice j T (fun q => Φ j (q, rep (P j).sol q))
        (fun q => Φ (!j) (q, rep (P !j).sol q)) q) ≤ e₁ :=
    (dist_triangle _ _ _).trans ((add_le_add
      (((forall_dist_splice_le_iff U D u').1 hclose (bandPoint h (ℓ - h) q)
        ⟨hq.1.1, mem_univ _⟩).trans
        (min_le_left _ _))
      ((dist_comm _ _).trans_le (dist_vertexSplice_pieces_le H hU hD hδr (half_pos he₁).le
        hT4.le hb hq))).trans (add_halves e₁).le)
  obtain ⟨hW, hle⟩ := hinv T hRT q hq _ _ _
    ((norm_vertexSplice_rep_le hrad q).trans (by linarith)) hd
  have hs : rep (frameSections hC hC₀ hN (gluedSection P hN)) q =
      GLUA.preSection T (rep (P false).sol) (rep (P true).sol)
        (q + (0, -GLUA.pieceShift T j)) := by
    simpa using rep_frameSections_gluedSection_add hCj hC₀ hN (0 : PuncturedSections d _ p) hq
  set a := glueVertex j T Ψ (q, stripForm u' (bandPoint h (ℓ - h) q))
  set b := vertexSplice j T (rep (P j).sol) (rep (P !j).sol) q
  have hmm := min_le_left m (r / 2)
  have hmr := min_le_right m (r / 2)
  refine ⟨hW, ?_, ?_⟩
  · linarith [norm_le_norm_add_norm_sub' a b, norm_vertexSplice_rep_le (j := j) (T := T) hrad q]
  · rw [hs]
    refine (norm_sub_le_norm_sub_add_norm_sub a b _).trans ?_
    rw [norm_sub_rev b]
    linarith [hpre T hT₀ q hq.1]

include H hCj in
/-- **A rectangle read in the glued family is a zero of the band equation there.** -/
theorem exists_frameSection_of_reading [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T₀ T₁ : Set X} {e : X → E}
    (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e) (hp' : p ≠ ⊤) (hr : r < ρ)
    (hT : |h| + R + 1 ≤ T)
    {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {ℓ : ℝ} {u : C(closedBall (0 : ℂ) 1, X)} (hℓ : |ℓ - h| < bandRadius h)
    (hf : IsHolomorphicRectangle Ta Tb Tc Td ℓ (fun ζ => J (ℓ, ζ)) (diskExtension u))
    (hx : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ a ∈ strip, a.2 ≤ -R₀ →
      dist (e (stripForm u a)) (e (bif j then w else x)) ≤ C₀ * Real.exp (η * a.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip a‖ ≤ C₀ * Real.exp (η * a.2))
    (hv : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ a ∈ strip, R₀ ≤ a.2 →
      dist (e (stripForm u a)) (e (bif j then v else w)) ≤ C₀ * Real.exp (-η * a.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip a‖ ≤ C₀ * Real.exp (-η * a.2))
    (hy : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ a ∈ strip, R₀ ≤ (-1) * a.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv 0) q)) strip a ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip a ∧
      dist (e (stripForm u (holoMap (cornerInv 0) a))) (e y) ≤
        C₀ * Real.exp (-η * ((-1) * a.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip a‖ ≤
        C₀ * Real.exp (-η * ((-1) * a.2)))
    (hz : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ a ∈ strip, R₀ ≤ (-1) * a.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv ℓ) q)) strip a ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv ℓ) q)) strip a ∧
      dist (e (stripForm u (holoMap (cornerInv ℓ) a))) (e z) ≤
        C₀ * Real.exp (-η * ((-1) * a.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv ℓ) q)) strip a‖ ≤
        C₀ * Real.exp (-η * ((-1) * a.2)))
    (hread : ∀ q ∈ rectangleStrip h,
      (q, stripForm u (bandPoint h (ℓ - h) q)) ∈ glueVertexSet j T R W ∧
        ‖glueVertex j T Ψ (q, stripForm u (bandPoint h (ℓ - h) q))‖ ≤ r) :
    ∃ ξ : PuncturedSections d (hC j) p,
      EqOn (rep ξ) (fun q => glueVertex j T Ψ (q, stripForm u (bandPoint h (ℓ - h) q)))
        (rectangleStrip h) ∧
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, ℓ - h), ξ) = 0 := by
  have key : ∀ {C' : Finset ℝ} (hC' : IsSpaced C'), C' = {0, h} →
      ∃ ξ : PuncturedSections d hC' p,
        EqOn (rep ξ) (fun q => glueVertex j T Ψ (q, stripForm u (bandPoint h (ℓ - h) q)))
          (rectangleStrip h) ∧
        rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, ℓ - h), ξ) = 0 := by
    rintro C' hC' rfl
    obtain ⟨δ, rfl⟩ : ∃ δ, ℓ = h + δ := ⟨ℓ - h, by ring⟩
    simp only [add_sub_cancel_left] at hℓ hread ⊢
    obtain ⟨ξ, hξ, hsec⟩ := (H.isRectangleChart_glue hT).exists_bandSection_of_bounds (hC := hC')
      hp' he hℓ hf hx hv hy hz hr hread
    exact ⟨ξ, hξ, (H.isRectangleChart_glue hT).rectangleEquation_eq_zero (c := 0) hf hsec⟩
  exact key (hC j) hCj

include H in
/-- **The centre of the disc in the frame:** a weight in a compact window with nonzero value on
the velocity of the disc, and a centre functional of the maps read with the disc above, which
near the disc is the weight on the difference of the coordinates. -/
theorem exists_frameCentre [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {S : Type*} [TopologicalSpace S]
    {ev : S → C(closedBall (0 : ℂ) 1, X)} (hev : Continuous ev)
    (hWD : IsWhitneyDisk Ta (bif j then Tb else Td) (bif j then w else v) (bif j then x else w) D)
    (hne : ∃ a, D a ≠ bif j then w else v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm D) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hDW : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, stripForm D q) ∈ W !j) :
    ∃ (ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ) (Rc ε : ℝ) (Φc : S → ℝ → ℝ), 0 < ε ∧
      (∀ q ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-Rc) Rc, ψ q = 0) ∧
      Integrable ψ (volume.restrict strip) ∧
      ∫ q in strip, ψ q (GLUB.chartVelocity (Ψ !j) (stripForm D) q) ≠ 0 ∧
      (∀ U₀ : C(closedBall (0 : ℂ) 1, X),
        GLUB.IsCentre (fun a s t => frameTurn j (ev a) (stripPointIn s t))
          (fun s t => frameTurn j U₀ (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) (fun _ b => b) Φc) ∧
      ∀ (a : S) (b : ℝ) (g : ℝ × ℝ → X),
        (∀ q ∈ strip, g q = stripForm (ev a) (frameMove j (frameMove j q + (0, b)))) →
        (∀ q ∈ strip, |q.2| ≤ Rc → dist (g q) (stripForm D q) < ε) →
        Φc a b = ∫ q in strip, ψ q (Ψ (!j) (q, g q) - Ψ (!j) (q, stripForm D q)) := by
  obtain ⟨p₁, hp₁, hk⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc H.disc hWD hne hsm hDW
  set μ := frameMove j with hμ
  have hμc : ContDiff ℝ ∞ μ := by
    cases j
    exacts [contDiff_id, StripTurn.contDiff_turn]
  have hμI : ∀ q : ℝ × ℝ, (μ q).1 ∈ Ioo (0 : ℝ) 1 ↔ q.1 ∈ Ioo (0 : ℝ) 1 := fun q => by
    cases j
    · rfl
    · simp only [hμ, frameMove, cond_true, StripTurn.turn_apply, mem_Ioo, sub_pos,
        sub_lt_self_iff]
      exact and_comm
  have hμp : MeasurePreserving μ (volume.restrict strip) (volume.restrict strip) := by
    cases j
    exacts [MeasurePreserving.id _, StripTurn.measurePreserving_turn]
  have hμe : MeasurableEmbedding μ := by
    cases j
    exacts [MeasurableEmbedding.id, StripTurn.turnHomeomorph.measurableEmbedding]
  set Ψ' : (ℝ × ℝ) × X → Fin d → ℂ := fun a => Ψ (!j) (μ a.1, a.2)
  have hW' : IsOpen ((fun a : (ℝ × ℝ) × X => (μ a.1, a.2)) ⁻¹' W !j) :=
    H.disc.isOpen_target.preimage ((hμc.continuous.comp continuous_fst).prodMk continuous_snd)
  have hΨ' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ'
      ((fun a : (ℝ × ℝ) × X => (μ a.1, a.2)) ⁻¹' W !j) :=
    H.disc.contMDiffOn_inverse.comp
      ((hμc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun _ ha => ha
  have hmove : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (s : Icc (0 : ℝ) 1) (t : ℝ),
      frameTurn j u (stripPointIn s t) = stripForm u (μ ((s : ℝ), t)) := fun u s t => by
    rw [GLUB.apply_stripPointIn, stripForm_frameTurn j u (q := ((s : ℝ), t)) ⟨s.2, mem_univ _⟩]
  have hUc : Continuous fun q : (S × ℝ) × unitInterval =>
      frameTurn j (ev q.1.1) (stripPointIn q.2 q.1.2) :=
    continuous_eval.comp ((((continuous_frameTurn j).comp hev).comp
      (continuous_fst.comp continuous_fst)).prodMk
      (GLUB.continuous_stripPointIn.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  obtain ⟨ψ, Rc, ε, Φc, hε, -, hsupp, hψ, hpos, -, hcen, hid⟩ := GLUB.exists_chartCentre
    (p₀ := μ p₁) (U := fun (a : S) s t => frameTurn j (ev a) (stripPointIn s t))
    (f := fun q => stripForm D (μ q)) hW' hΨ'
    (hsm.comp hμc.contMDiff.contMDiffOn fun q hq => ⟨(hμI q).2 hq.1, mem_univ _⟩)
    ((StripDisc.continuousOn_stripForm D).comp_continuous (hμc.continuous.comp (by fun_prop))
      fun q => frameMove_mem_strip_iff.2 ⟨q.2.2, mem_univ _⟩)
    (fun q hq => hDW _ ((hμI q).2 hq)) ((hμI p₁).2 hp₁) (by
      rw [chartVelocity_frameMove, frameMove_frameMove]
      exact smul_ne_zero (by cases j <;> simp) hk) hUc
  refine ⟨fun q => ψ (μ q), Rc, ε, Φc, hε, fun q hq => hsupp _ fun hm => hq ?_,
    (hμp.integrable_comp_emb hμe).2 hψ, ?_, fun U₀ => ?_, fun a b g hg hclose => ?_⟩
  · refine ⟨(hμI q).1 hm.1, ?_⟩
    have h2 := hm.2
    cases j
    · exact h2
    · simp only [hμ, frameMove, cond_true, StripTurn.turn_apply, mem_Icc] at h2
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · have e : ∀ q, ψ q (GLUB.chartVelocity Ψ' (fun q => stripForm D (μ q)) q) =
        (bif j then (-1 : ℝ) else 1) *
          ψ (μ (μ q)) (GLUB.chartVelocity (Ψ !j) (stripForm D) (μ q)) := fun q => by
      rw [chartVelocity_frameMove, map_smul, smul_eq_mul, hμ, frameMove_frameMove]
    have hpos' := hpos.ne'
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, hμp.integral_comp hμe fun q =>
      ψ (μ q) (GLUB.chartVelocity (Ψ !j) (stripForm D) q)] at hpos'
    exact right_ne_zero_of_mul hpos'
  · simpa only [hmove] using hcen fun s t => frameTurn j U₀ (stripPointIn s t)
  · rw [hid a b (fun q => g (μ q)) (fun s t => ?_) fun s t ht => ?_,
      ← hμp.integral_comp hμe fun q => ψ (μ q) (Ψ (!j) (q, g q) - Ψ (!j) (q, stripForm D q))]
    · simp only [Ψ', hμ, frameMove_frameMove]
    · rw [hg _ (frameMove_mem_strip_iff.2 ⟨s.2, mem_univ _⟩), hmove, hμ, frameMove_frameMove]
      simp
    · refine hclose _ (frameMove_mem_strip_iff.2 ⟨s.2, mem_univ _⟩) ?_
      cases j <;> simpa [hμ, frameMove, StripTurn.turn_apply] using ht

include H hr hCj hrad hD in
/-- **The centre is the normalisation of the disc:** for a long neck and a map near the splice
whose reading is the spliced section plus an increment. -/
theorem exists_frameCentre_iff {S : Type*} {ev : S → C(closedBall (0 : ℂ) 1, X)} {ℓ : S → ℝ}
    {Φc : S → ℝ → ℝ} {ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ} {Rc ε : ℝ} (hε : 0 < ε)
    (hsupp : ∀ q ∉ Ioo (0 : ℝ) 1 ×ˢ Icc (-Rc) Rc, ψ q = 0)
    (hid : ∀ (a : S) (b : ℝ) (g : ℝ × ℝ → X),
      (∀ q ∈ strip, g q = stripForm (ev a) (frameMove j (frameMove j q + (0, b)))) →
      (∀ q ∈ strip, |q.2| ≤ Rc → dist (g q) (stripForm D q) < ε) →
      Φc a b = ∫ q in strip, ψ q (Ψ (!j) (q, g q) - Ψ (!j) (q, stripForm D q)))
    (hfun : ∀ ξ, (P !j).functional ξ = 0 ↔ ∫ q in strip, ψ q (rep ξ q) = 0) :
    ∃ e > 0, ∃ T₀, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : S)
      (ζ : PuncturedSections d (hN.isSpaced hC) p),
      (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn j (ev a) (stripPointIn s t))
        (GLUB.splice (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) 0 (2 * T) s t) ≤ e) →
      EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)))
        (fun q => glueVertex j T Ψ (q, stripForm (ev a) (bandPoint h (ℓ a - h) q)))
        (rectangleStrip h) →
      (Φc a (2 * T) = 0 ↔ gluedFunctional P hN (!j) ζ = 0) := by
  have hh := H.rectangle.height_pos
  obtain ⟨e₂, he₂, hdisc⟩ := GLUA.exists_dist_inverse_le H.disc hr one_pos
  refine ⟨min (ε / 2) e₂, lt_min (half_pos hε) he₂,
    max (4 * |Rc|) (max (R + |Rc|) (4 * h + |Rc|)), fun T hT hN a ζ hclose hζ => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hT
  obtain ⟨hT₁, hT₂, hT₃⟩ := hT
  have hRc := le_abs_self Rc
  -- the window of the disc in the frame of the rectangle
  set move : ℝ × ℝ → ℝ × ℝ := fun q => q + (0, 2 * GLUA.pieceShift T j) with hmove
  have hback : ∀ q, discMove j T (move q) = q := fun q => by
    ext <;> simp [hmove, discMove]
  have hwin : ∀ q : ℝ × ℝ, |q.2| ≤ Rc → (move q).2 ∉ (bif j then Ici (-T) else Iic T) ∧
      ((move q).2 ≤ h / 4 ∨ 3 * h ≤ (move q).2) := fun q hq => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hq
    cases j <;> simp only [hmove, Prod.snd_add, GLUA.pieceShift, cond_false, cond_true, mem_Iic,
      mem_Ici, not_le]
    · exact ⟨by linarith, Or.inr (by linarith)⟩
    · exact ⟨by linarith, Or.inl (by linarith)⟩
  have hnear : ∀ q ∈ strip, |q.2| ≤ Rc →
      dist (stripForm (ev a) (move q)) (stripForm D q) ≤ min (ε / 2) e₂ := fun q hqs hq => by
    have hm : move q ∈ strip := ⟨by simpa [hmove] using hqs.1, mem_univ _⟩
    have h' := (forall_dist_splice_le_iff U D (ev a)).1 hclose _ hm
    rwa [vertexSplice_of_notMem (hwin q hq).1, hback] at h'
  rw [hid a (2 * T) (fun q => stripForm (ev a) (move q))
    (fun q _ => congrArg _ ?_) (fun q hqs hq => lt_of_le_of_lt
      ((hnear q hqs hq).trans (min_le_left _ _)) (half_lt_self hε)),
    gluedFunctional, ContinuousLinearMap.comp_apply, hfun]
  swap
  · cases j <;> simp [hmove, frameMove, GLUA.pieceShift, StripTurn.turn_apply, Prod.ext_iff]
    ring
  refine iff_of_eq (congrArg (fun c : ℝ => c = 0) (integral_congr_ae ?_))
  filter_upwards [(restrict_strip_absolutelyContinuous (C !j)).ae_le
    (rep_shiftSections_ae (hC' := hC !j) (hN.isShiftCut_res !j) ζ),
    ae_restrict_mem CR.measurableSet_strip] with q hq hqs
  by_cases hw : q ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-Rc) Rc
  swap
  · simp [hsupp q hw]
  congr 1
  have ht : |q.2| ≤ Rc := abs_le.2 hw.2
  obtain ⟨hnot, hoff⟩ := hwin q ht
  have hqr : move q ∈ rectangleStrip h :=
    ⟨⟨by simpa [hmove] using hqs.1, mem_univ _⟩, by simp [hmove, Prod.ext_iff, hw.1.1.ne']⟩
  obtain ⟨hW, -⟩ := hdisc q hqs (rep (P !j).sol q)
    (mem_closedBall_zero_iff.2 ((norm_rep_sol_le hrad (!j) q).trans (by
      linarith [hrad false ▸ (P false).coeff.radius_pos])))
    (stripForm (ev a) (move q)) (by
      rw [← hD q hqs]; exact (hnear q hqs ht).trans (min_le_right _ _))
  have hDq : Ψ (!j) (q, stripForm D q) = rep (P !j).sol q := by
    rw [hD q hqs]
    exact (H.disc.left_inv (q, _) (H.disc.subset_source
      ⟨hqs, mem_ball_zero_iff.2 ((norm_rep_sol_le hrad (!j) q).trans_lt (by
        linarith [hrad false ▸ (P false).coeff.radius_pos]))⟩)).2
  have hshift : (move q).2 + glueShift T j = q.2 + glueShift T !j := by
    cases j <;> simp [hmove, glueShift, GLUA.pieceShift]
  have hcuts := cuts_eq_of_abs_le hN.four_le (w := |q.2|) (t := q.2 + glueShift T !j) (j := !j)
    (by linarith) (by simp)
  have hg : glueVertex j T Ψ (move q, stripForm (ev a) (bandPoint h (ℓ a - h) (move q))) =
      Ψ (!j) (q, stripForm (ev a) (move q)) := by
    rw [show bandPoint h (ℓ a - h) (move q) = move q by
      simp [bandPoint, bandWeight_eq_zero hh hoff],
      glueVertex_disc (q := (move q, stripForm (ev a) (move q))) H.agree_inverse
        (isDiscSide_of_notMem (T := T) (by linarith [abs_nonneg Rc]) hnot)
        (by simpa only [hback] using hW), hback]
  have hsum : Ψ (!j) (q, stripForm (ev a) (move q)) =
      rep (P !j).sol q + rep ζ (moveTime (-glueShift T !j) q) := by
    rw [← hg]
    refine (hζ hqr).symm.trans ?_
    rw [map_add, map_add, Pi.add_apply, rep_frameSections_gluedSection P hC₀ hN
      (show move q ∈ puncturedStrip (C j) by rwa [hCj, ← rectangleStrip_eq]), rep_frameSections]
    simp only [hback, hshift, (hcuts j).2.2.2.2, (hcuts !j).2.2.2.2, Bool.eq_not_self, if_false,
      if_true, zero_smul, one_smul, zero_add]
    refine congrArg (_ + ·) (congrArg (rep ζ) ?_)
    ext
    · simp [hmove, moveTime]
    · simpa [moveTime] using hshift
  rw [hq, (hcuts !j).2.2.1, if_pos rfl, one_smul, hsum, hDq, add_sub_cancel_left]

end IsJoinedRectangleVertex

end FloerAnalysis
