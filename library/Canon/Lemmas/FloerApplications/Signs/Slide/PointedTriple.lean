/-
The triple of a thin slide of a pointed diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.MoveTriple
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCommon
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSplit
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# The triple of a thin slide of a pointed diagram

The lower circles, the circles before a slide and the thin family form for small displacements an
admissible triple, when the first two have a witness in the avoided set and the corners of the
slide are off the lower circles.

## Main results

* `FarFloer.Signs.eventually_isAdmissible_thinTriple`: the triple of a thin slide.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness IsDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram}

variable {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {ν η : ℝ} (P : IsThinParam B ν η)
  {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
  (hcore : IsDiagramFamily D B.coreCurve) (hc : IsDiagramFamily D (thinFamily B ν η))
  (hab : CurveFamily.Crosses a B.coreCurve)
  (hbc : CurveFamily.Crosses B.coreCurve (thinFamily B ν η))
  (hac : CurveFamily.Crosses a (thinFamily B ν η))
  (h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅)
include P

/-- **A nowhere negative multi-periodic domain of a thin slide is zero** when a witness of the
lower circles and the circles before the slide lies in the avoided set. -/
theorem eq_zero_of_nonneg_thinTriple {T : Set D.Surface} (hwK : range D.w ⊆ K) (hTK : T ⊆ K)
    (hwit : IsCircleWitness (range D.w) T a B.coreCurve) {φ : D.Surface → ℤ}
    (hφ : (moveTriple ha hcore hc hab hbc hac h3).IsMultiPeriodicDomain φ)
    (hpos : ∀ p ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r), 0 ≤ φ p)
    {p : D.Surface} (hp : p ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r)) :
    φ p = 0 := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨r, -⟩ := (ha.component p fun h => hp (mem_iUnion.2 ⟨0, h⟩)).exists
  have hall : ∀ q ∈ T, q ∉ ⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r) := by
    intro q hq h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact disjoint_left.1 hwit.1 (Or.inr hq) (Or.inl hi)
    · exact disjoint_left.1 hwit.1 (Or.inr hq) (Or.inr hi)
    · exact disjoint_left.1 (thinFamily_spec P).2 (hTK hq) hi
  obtain ⟨μ, n, hμ, hφn⟩ := exists_eq_sum_thinDomain P
    (Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint)
    ⟨_, mem_range_self r⟩ hwK hTK hwit
    (fun i _ hx => (moveTriple ha hcore hc hab hbc hac h3).exists_isCrossingChart i hx) h3 hφ
    fun q hq => hpos q (hall q hq)
  have hE : Dense (⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))ᶜ :=
    (moveTriple ha hcore hc hab hbc hac h3).dense_compl_curves
  have hn : n = 0 := eq_zero_of_thinDomain_sum_nonneg P n hE fun y hy =>
    hφn y hy ▸ mul_nonneg hμ.le (hpos y hy)
  simpa [hn, hμ.ne'] using hφn p hp

/-- **The triple of a thin slide is admissible.** -/
theorem isAdmissible_thinTriple {T : Set D.Surface} (hwK : range D.w ⊆ K) (hTK : T ⊆ K)
    (hwit : IsCircleWitness (range D.w) T a B.coreCurve) :
    (moveTriple ha hcore hc hab hbc hac h3).IsAdmissible := by
  intro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra hneg
    push Not at hneg
    exact hne (neg_eq_zero.1 (eq_zero_of_nonneg_thinTriple P ha hcore hc hab hbc hac h3 hwK hTK hwit
      hφ.neg (fun x hx => neg_nonneg.2 (hneg x hx)) hp))
  · by_contra hneg
    push Not at hneg
    exact hne (eq_zero_of_nonneg_thinTriple P ha hcore hc hab hbc hac h3 hwK hTK hwit hφ hneg hp)

omit P ha hcore hc hab hbc hac h3 in
/-- **The triple of a thin slide**: for a fixed slope and small displacements, if the corners of
the slide are off the lower circles, no point is on all three families, and the triple is
admissible with any witness in the avoided set. -/
theorem eventually_isAdmissible_thinTriple {a : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
    (hab : CurveFamily.Crosses a B.coreCurve) (hwK : range D.w ⊆ K) {T : Set D.Surface}
    (hTK : T ⊆ K) (hwit : IsCircleWitness (range D.w) T a B.coreCurve)
    (hfix : Disjoint (thinCorners B) (circleSet a)) (hν : 0 < ν) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (P : IsThinParam B ν η) (hc : IsDiagramFamily D (thinFamily B ν η))
      (hac : CurveFamily.Crosses a (thinFamily B ν η)),
      ∃ h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅,
        (moveTriple ha hcore hc hab (crosses_core_thinFamily P) hac h3).IsAdmissible := by
  have hX : (circleSet a ∩ circleSet B.coreCurve).Finite := finite_curves_inter
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint) hab
  filter_upwards [eventually_disjoint_thinFamily hX inter_subset_right
    (hfix.mono_right inter_subset_left) hν] with η hη P hc hac
  exact ⟨disjoint_iff_inter_eq_empty.1 (hη P),
    isAdmissible_thinTriple P ha hcore hc hab _ hac _ hwK hTK hwit⟩

end FarFloer.Signs

end
