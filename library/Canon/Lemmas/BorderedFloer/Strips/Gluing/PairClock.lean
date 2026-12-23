/-
The clock of a level on a map near a pair.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LevelClock
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveContinuity

/-!
# The clock of a level on a map near a pair

A map that has over the window of a level, moved by the centre, the values of a small family of
sections of the level has as clock the value of the functional of the level at the increment of the
family.  So on maps near a broken pair the clocks are linear in the increments.

## Main results

* `FloerAnalysis.Orbits.isNearPair_of_stripForm`: nearness read on the strip.
* `BorderedFloer.Strips.CurveModel.clock_shift_eq`: the clock.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerAnalysis.Orbits

/-- Nearness to a pair with centres `-a` and `a`, read on the strip. -/
theorem isNearPair_of_stripForm {X : Type*} [MetricSpace X] {v₁ v₂ u : C(closedBall (0 : ℂ) 1, X)}
    {a ε : ℝ}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (t ≤ 0 → dist (stripForm u (r, t)) (stripForm v₁ (r, t + a)) ≤ ε) ∧
      (0 ≤ t → dist (stripForm u (r, t)) (stripForm v₂ (r, t - a)) ≤ ε)) :
    IsNearPair v₁ v₂ (-a) a ε u := fun s t => by
  obtain ⟨h₁, h₂⟩ := h s s.2 t
  have e : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (t : ℝ),
      w (StripPath.stripPoint (t, s)) = stripForm w ((s : ℝ), t) := fun w t =>
    GLUB.apply_stripPointIn w s t
  rw [neg_add_cancel, zero_div, e, e, e, sub_neg_eq_add]
  exact ⟨h₁, h₂⟩

end FloerAnalysis.Orbits

namespace BorderedFloer.Strips.CurveModel

open Linear StripCover
open FloerAnalysis.Orbits (arcForm shiftForm)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The clock.**  If `w`, moved by `c₀`, has over the window the values of the small family
`η` on the source deformed by `β`, its clock is the increment of the functional. -/
theorem clock_shift_eq (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c)
    {G : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → ℝ} {s₀ : I} {a b r₀ : ℝ}
    (hs₀ : (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1)
    {W : Set (H.Surface × H.Surface)} {β : M.data.Parameter}
    (hid : ∀ f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus),
        (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
          ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
            M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
        (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
          (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
          (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
          SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
        G f = r₀)
    (hW : ∀ r, (u r, M.curve η r) ∈ W)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {c₀ : ℝ}
    {B : Set (ℝ × ℝ)} (hB : B.Finite)
    (hfib : ∀ q ∉ B, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 + c₀ ∈ Ioo a b →
      ∃ S : Finset X, (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧
          M.data.deform β r = q.1 + (q.2 + c₀ : ℝ) * Complex.I) ∧
        SymmetricProductSpace.points (stripForm w q) = S.val.map (M.curve η)) :
    G (shiftForm (-c₀) (arcForm w)) = r₀ := by
  refine hid _ (fun i q hq hψ => ?_) ⟨(fun q => q.2 + c₀) '' B, hB.image _, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := M.curve_eq_of_rep hv hbd hp' hδ hcδ hη i hq
    exact ⟨(h2 hψ).trans_le hδ.le_radius, h1⟩
  obtain ⟨S, hS, hpts⟩ := hfib ((s₀ : ℝ), t - c₀)
    (fun h => ht.2 ⟨_, h, sub_add_cancel t c₀⟩) hs₀ (by simpa using ht.1)
  refine ⟨S, fun r => ?_, fun r _ => hW r, ?_⟩
  · simpa [windowPoint] using hS r
  · rw [← hpts, FloerAnalysis.Orbits.shiftForm_apply, ← sub_eq_add_neg]
    exact congrArg _ (GLUB.apply_stripPointIn w s₀ (t - c₀))

end BorderedFloer.Strips.CurveModel
