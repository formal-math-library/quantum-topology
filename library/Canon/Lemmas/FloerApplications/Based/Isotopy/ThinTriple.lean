/-
The triple of a thin slide of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCommon
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinSplit

/-!
# The triple of a thin slide

A multi-periodic domain of the lower circles, the circles before a slide and the thin family is,
up to a multiple of each thin domain, a periodic domain of the first two families.  If it is
nowhere negative and these have a witness in the avoided set, where the thin domains vanish, it is
a combination of the thin domains, so trivial.  For small displacements no point is on all three
families, and they form an admissible triple.

## Main results

* `FarFloer.Based.Isotopy.withTriple`: the triple of three families.
* `FarFloer.Based.Isotopy.eventually_isAdmissible_thinTriple`: the triple of a thin slide.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based.Isotopy

open FloerAnalysis
open FloerAnalysis.Isotopy (IsCircleWitness)
open FarFloer.Signs (SlideFrame thinFamily thinDomain IsThinParam)

variable {D : BasedDiagram}

/-- **The triple of three families** on the surface of a based diagram. -/
abbrev withTriple {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅) : MultiDiagram 3 where
  two_le := by norm_num
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := ![a, b, c]
  w := D.w
  curve_isSmoothEmbedding i := by
    fin_cases i
    exacts [ha.isSmoothEmbedding, hb.isSmoothEmbedding, hc.isSmoothEmbedding]
  curve_disjoint i := by
    fin_cases i
    exacts [ha.disjoint, hb.disjoint, hc.disjoint]
  transverse i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hab
      | exact hbc
      | exact hac
      | exact FloerAnalysis.Isotopy.crosses_swap hab
      | exact FloerAnalysis.Isotopy.crosses_swap hbc
      | exact FloerAnalysis.Isotopy.crosses_swap hac
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨h1, h2⟩, h3'⟩ => ?_
    have key : ∀ r : Fin 3, x ∈ circleSet (![a, b, c] r) := fun r => by
      rcases (by omega : r = i ∨ r = j ∨ r = l) with rfl | rfl | rfl
      exacts [mem_iUnion.2 ⟨m, h1⟩, mem_iUnion.2 ⟨m', h2⟩, mem_iUnion.2 ⟨m'', h3'⟩]
    exact h3.le ⟨⟨key 0, key 1⟩, key 2⟩
  w_injective := D.w_injective
  w_notMem m i := by
    fin_cases i
    exacts [ha.w_notMem m, hb.w_notMem m, hc.w_notMem m]
  component i := by
    fin_cases i
    exacts [ha.component, hb.component, hc.component]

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
    (hφ : (withTriple ha hcore hc hab hbc hac h3).IsMultiPeriodicDomain φ)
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
    · exact disjoint_left.1 (Signs.thinFamily_spec P).2 (hTK hq) hi
  obtain ⟨μ, n, hμ, hφn⟩ := Signs.exists_eq_sum_thinDomain P
    (Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint)
    ⟨_, mem_range_self r⟩ hwK hTK hwit
    (fun i _ hx => (withTriple ha hcore hc hab hbc hac h3).exists_isCrossingChart i hx) h3 hφ
    fun q hq => hpos q (hall q hq)
  have hE : Dense (⋃ i, ⋃ r, range (![a, B.coreCurve, thinFamily B ν η] i r))ᶜ :=
    (withTriple ha hcore hc hab hbc hac h3).dense_compl_curves
  have hn : n = 0 := Signs.eq_zero_of_thinDomain_sum_nonneg P n hE fun y hy =>
    hφn y hy ▸ mul_nonneg hμ.le (hpos y hy)
  simpa [hn, hμ.ne'] using hφn p hp

/-- **The triple of a thin slide is admissible.** -/
theorem isAdmissible_thinTriple {T : Set D.Surface} (hwK : range D.w ⊆ K) (hTK : T ⊆ K)
    (hwit : IsCircleWitness (range D.w) T a B.coreCurve) :
    (withTriple ha hcore hc hab hbc hac h3).IsAdmissible := by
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
    (hfix : Disjoint (Signs.thinCorners B) (circleSet a)) (hν : 0 < ν) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (P : IsThinParam B ν η) (hc : IsDiagramFamily D (thinFamily B ν η))
      (hac : CurveFamily.Crosses a (thinFamily B ν η)),
      ∃ h3 : circleSet a ∩ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) = ∅,
        (withTriple ha hcore hc hab (Signs.crosses_core_thinFamily P) hac h3).IsAdmissible := by
  have hX : (circleSet a ∩ circleSet B.coreCurve).Finite := finite_curves_inter
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint)
    (Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint) hab
  filter_upwards [Signs.eventually_disjoint_thinFamily hX inter_subset_right
    (hfix.mono_right inter_subset_left) hν] with η hη P hc hac
  exact ⟨disjoint_iff_inter_eq_empty.1 (hη P),
    isAdmissible_thinTriple P ha hcore hc hab _ hac _ hwK hTK hwit⟩

end FarFloer.Based.Isotopy

end
