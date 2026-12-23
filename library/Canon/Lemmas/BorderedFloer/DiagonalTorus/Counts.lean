/-
The curves counted on the diagonal diagram of the solid torus.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.CurveOccupancy
import Canon.Lemmas.BorderedFloer.DomainCornerJumps
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.TriangleCurve

/-!
# The classes of curves on the diagonal diagram

The diagonal diagram of the solid torus has two generators and, besides the band of the basepoint,
two triangles.  For every almost complex structure split near the puncture a class of a curve is
given by the multiplicities `a`, `b` of the triangles: at a crossing `a + b` is the difference of
the generators, and at the puncture `a` and `b` are the numbers of the two short chords in the
sectors of the triangles.  So a counted curve has one chord and goes from the horizontal arc to the
vertical one.

## Main results

* `BorderedFloer.DiagonalCounts.generator_eq`: the generators.
* `BorderedFloer.DiagonalCounts.eq_of_curveCount_ne_zero`: the only counts that can be non-zero.
-/

noncomputable section

namespace BorderedFloer.DiagonalCounts

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer
open BorderedFloer.AnalyticDiagramTest
open BorderedFloer.TriangleCurve (start finish)

/-! ### Generators -/

/-- The two generators are all. -/
theorem generator_eq (x : diagonalTorus.Generator) : x = start ∨ x = finish := by
  obtain ⟨a, ⟨ha, -⟩, huniq⟩ := x.2.2.1 (0 : Fin 1)
  have hx : x.1 = {a} := by
    refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => huniq b ⟨hb, ?_⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (x.2.1 hb).2
    exact hj
  rcases TriangleCurve.mem_corners (x.2.1 ha).1.1 (x.2.1 ha).2 with h | h
  · exact Or.inl (Subtype.ext (hx.trans (congrArg ({·}) (mem_singleton_iff.1 h))))
  · exact Or.inr (Subtype.ext (hx.trans (congrArg ({·}) (mem_singleton_iff.1 h))))

/-- The two generators differ. -/
theorem start_ne_finish : start ≠ finish := fun h =>
  exp_pi_ne_one (congrArg Prod.fst (singleton_eq_singleton_iff.1 (congrArg Subtype.val h)))

/-- The first generator is on the horizontal arc, the second on the vertical one. -/
theorem occupied_eq :
    diagonalTorus.occupied start = ({0} : Finset (Fin 2)) ∧
      diagonalTorus.occupied finish = ({1} : Finset (Fin 2)) := by
  constructor <;> ext i <;>
    simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> constructor
  · rintro ⟨a, rfl, ha⟩
    fin_cases i
    · rfl
    · exact absurd ((Set.ext_iff.1 (range_vertical 1) _).1 ha) exp_pi_ne_one
  · rintro rfl
    exact ⟨_, rfl, Circle.exp π, rfl⟩
  · rintro ⟨a, rfl, ha⟩
    fin_cases i
    · exact absurd ((Set.ext_iff.1 (range_horizontal 1) _).1 ha) exp_pi_ne_one
    · rfl
  · rintro rfl
    exact ⟨_, rfl, Circle.exp π, rfl⟩

/-! ### Functions on the regions -/

/-- A point of the upper triangle. -/
def upperPoint : ℂ := ⟨1 / 8, π + 1 / 4⟩

/-- A point of the lower triangle. -/
def lowerPoint : ℂ := ⟨2 * π - 1 / 8, π - 1 / 4⟩

/-- The two points are in the triangles. -/
theorem points_mem : upperPoint ∈ upperTriangle ∧ lowerPoint ∈ lowerTriangle := by
  have hπ := Real.pi_gt_three
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num [upperPoint, lowerPoint] <;> linarith

variable {n : diagonalTorus.Surface → ℤ}
  (hn : ∀ a ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet,
    ∀ b ∈ connectedComponentIn (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)ᶜ a, n b = n a)
  (hbase : ∀ a ∈ diagonalTorus.baseRay, n a = 0)
include hn

/-- A function on the regions is constant on each of the three pieces. -/
theorem eq_on_piece {T : Set ℂ}
    (hT : T = upperTriangle ∨ T = middleBand ∨ T = lowerTriangle) {z w : ℂ} (hz : z ∈ T)
    (hw : w ∈ T) : n (proj z) = n (proj w) := by
  obtain ⟨hc, hsub⟩ := pieces_spec hT
  rw [← compl_eq_univ_sdiff] at hsub
  exact hn _ (hsub ⟨w, hw, rfl⟩) _
    ((hc.isPreconnected.image proj continuous_proj.continuousOn).subset_connectedComponentIn
      ⟨w, hw, rfl⟩ hsub ⟨z, hz, rfl⟩)

include hbase

/-- A function that vanishes at the basepoint vanishes on the band. -/
theorem eq_zero_of_band {z : ℂ} (hz : z ∈ middleBand) : n (proj z) = 0 := by
  have hπ := Real.pi_gt_three
  set b : diagonalTorus.Surface := diagonalTorus.endChart.symm (((1 / 4 : ℝ)) : ℂ) with hb
  obtain ⟨w, hw, hwb⟩ :=
    baseRay_subset_band ⟨(1 / 4 : ℝ), ⟨by norm_num, by norm_num⟩, hb.symm⟩
  rcases hw with hw | hw
  · rw [eq_on_piece hn (Or.inr (Or.inl rfl)) hz hw, hwb]
    exact hbase _ ⟨_, ⟨by norm_num, by norm_num⟩, hb.symm⟩
  · exfalso
    have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have h3 : 0 < √2 := Real.sqrt_pos.2 two_pos
    have hv : rotation.symm (((1 / 4 : ℝ)) : ℂ) = ⟨√2 / 8, √2 / 8⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        ring
    have e : proj w = proj (rotation.symm (((1 / 4 : ℝ)) : ℂ)) := by
      refine hwb.trans ?_
      change AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _) = _
      rw [one_mul, one_mul]
      rfl
    rw [hv] at e
    obtain ⟨h4, h5, h6⟩ := hw
    have e1 := (TriangleCurve.exp_eq_exp_iff (a := w.re) (b := √2 / 8)
      (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.fst e)
    linarith

/-- Near the puncture the upper triangle is the quarter of positive first and negative second
angle, the lower one the opposite quarter. -/
theorem value_near {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    n (proj ⟨x, y⟩) = if 0 < x ∧ y < 0 then n (proj upperPoint)
      else if x < 0 ∧ 0 < y then n (proj lowerPoint) else 0 := by
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  have key : ∀ a b : ℝ, Circle.exp a = Circle.exp x → Circle.exp b = Circle.exp y →
      proj ⟨x, y⟩ = proj ⟨a, b⟩ := fun a b ha hb => Prod.ext ha.symm hb.symm
  rcases lt_or_gt_of_ne hx0 with hx' | hx' <;> rcases lt_or_gt_of_ne hy0 with hy' | hy'
  · rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.2]),
      key _ _ (Circle.periodic_exp x) (Circle.periodic_exp y)]
    exact eq_zero_of_band hn hbase ⟨by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith⟩
  · rw [if_neg (fun h => by linarith [h.1]), if_pos ⟨hx', hy'⟩,
      key _ _ (Circle.periodic_exp x) rfl]
    exact eq_on_piece hn (Or.inr (Or.inr rfl))
      ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩ points_mem.2
  · rw [if_pos ⟨hx', hy'⟩, key _ _ rfl (Circle.periodic_exp y)]
    exact eq_on_piece hn (Or.inl rfl)
      ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩ points_mem.1
  · rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.1])]
    exact eq_zero_of_band hn hbase ⟨by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith⟩

/-- The values in the three middle sectors at the puncture. -/
theorem value_sector :
    n (diagonalTorus.endChart.symm
        (((1 / 2 : ℝ) : ℂ) * Complex.exp ((-(π / 2) : ℝ) * Complex.I))) = n (proj upperPoint) ∧
      n (diagonalTorus.endChart.symm
        (((1 / 2 : ℝ) : ℂ) * Complex.exp ((-π : ℝ) * Complex.I))) = 0 ∧
      n (diagonalTorus.endChart.symm
        (((1 / 2 : ℝ) : ℂ) * Complex.exp ((-(3 * π / 2) : ℝ) * Complex.I))) =
          n (proj lowerPoint) := by
  have hπ := Real.pi_pos
  have key : ∀ t : ℝ, Real.cos (t + π / 4) ≠ 0 → Real.sin (t + π / 4) ≠ 0 →
      n (diagonalTorus.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        if 0 < Real.cos (t + π / 4) ∧ Real.sin (t + π / 4) < 0 then n (proj upperPoint)
        else if Real.cos (t + π / 4) < 0 ∧ 0 < Real.sin (t + π / 4) then n (proj lowerPoint)
        else 0 := by
    intro t hc hs
    have hw : rotation.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        ⟨Real.cos (t + π / 4) / 2, Real.sin (t + π / 4) / 2⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, mul_left_comm, ← Complex.exp_add,
        show -((((-(π / 4) : ℝ)) : ℂ) * Complex.I) + (t : ℂ) * Complex.I =
          ((t + π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
      apply Complex.ext <;>
        simp [-Complex.ofReal_add, -Complex.ofReal_div, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im] <;> ring
    have hp : diagonalTorus.endChart.symm
        (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          proj ⟨Real.cos (t + π / 4) / 2, Real.sin (t + π / 4) / 2⟩ := by
      rw [← hw]
      change AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _) = _
      rw [one_mul, one_mul]
      rfl
    rw [hp, value_near hn hbase
      (by rw [abs_div, abs_two]; linarith [Real.abs_cos_le_one (t + π / 4)])
      (by rw [abs_div, abs_two]; linarith [Real.abs_sin_le_one (t + π / 4)])
      (by simpa using hc) (by simpa using hs)]
    have h2 : (0 : ℝ) < 2 := by norm_num
    simp only [div_pos_iff_of_pos_right h2, div_lt_iff₀ h2, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · have e : -(π / 2) + π / 4 = -(π / 4) := by ring
    have h := key (-(π / 2)) (by rw [e, Real.cos_neg, Real.cos_pi_div_four]; positivity)
      (by rw [e, Real.sin_neg, Real.sin_pi_div_four]; simp)
    rwa [e, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      if_pos ⟨by positivity, by simp⟩] at h
  · have e : -π + π / 4 = -(π - π / 4) := by ring
    have h := key (-π)
      (by rw [e, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]; simp)
      (by rw [e, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_four]; simp)
    rw [e, Real.cos_neg, Real.cos_pi_sub, Real.sin_neg, Real.sin_pi_sub, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    have : 0 < √2 / 2 := by positivity
    rwa [if_neg (fun h' => by linarith [h'.1]), if_neg (fun h' => by linarith [h'.2])] at h
  · have e : -(3 * π / 2) + π / 4 = (π - π / 4) - 2 * π := by ring
    have h := key (-(3 * π / 2))
      (by rw [e, Real.cos_sub_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four]; simp)
      (by rw [e, Real.sin_sub_two_pi, Real.sin_pi_sub, Real.sin_pi_div_four]; simp)
    rw [e, Real.cos_sub_two_pi, Real.cos_pi_sub, Real.sin_sub_two_pi, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four] at h
    have : 0 < √2 / 2 := by positivity
    rwa [if_neg (fun h' => by linarith [h'.1]), if_pos ⟨by linarith, by linarith⟩] at h

omit hbase in
/-- The quarters at the crossing on the vertical arc: the two triangles are opposite. -/
theorem alternatingSum_finish (hband : ∀ z ∈ middleBand, n (proj z) = 0) :
    ∃ c, Manifold3.IsCrossingChart univ diagonalTorus.alphaSet diagonalTorus.betaSet
        (AngleTorus.mk 1 (Circle.exp π)) c ∧
      FloerAnalysis.CornerChart.alternatingSum n c =
        n (proj upperPoint) + n (proj lowerPoint) := by
  have hπ := Real.pi_gt_three
  obtain ⟨c, hc, hval⟩ := exists_crossingChart
  refine ⟨c, hc, ?_⟩
  have key : ∀ (j : ZMod 4) (w : ℂ), ‖w‖ < 1 → 0 < (w * (-Complex.I) ^ j.val).re →
      0 < (w * (-Complex.I) ^ j.val).im →
      n (FloerAnalysis.quadrantPoint c j) = n (proj ⟨w.im / 2, π + (w.re + w.im) / 2⟩) := by
    intro j w h1 h2 h3
    rw [← FloerAnalysis.CornerChart.apply_eq_quadrantPoint hn hc (z := w) ⟨h1, h2, h3⟩,
      hval w (mem_ball_zero_iff.2 h1)]
  have hnorm : ∀ x y : ℝ, |x| = 1 / 4 → |y| = 1 / 4 → ‖(⟨x, y⟩ : ℂ)‖ < 1 := fun x y hx hy =>
    (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp only [hx, hy]; norm_num)
  rw [FloerAnalysis.CornerChart.alternatingSum,
    key 0 ⟨1 / 4, 1 / 4⟩ (hnorm _ _ (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num),
    key 1 ⟨-(1 / 4), 1 / 4⟩ (hnorm _ _ (by norm_num) (by norm_num))
      (by norm_num [show (1 : ZMod 4).val = 1 from rfl])
      (by norm_num [show (1 : ZMod 4).val = 1 from rfl]),
    key 2 ⟨-(1 / 4), -(1 / 4)⟩ (hnorm _ _ (by norm_num) (by norm_num))
      (by norm_num [show (2 : ZMod 4).val = 2 from rfl, pow_succ])
      (by norm_num [show (2 : ZMod 4).val = 2 from rfl, pow_succ]),
    key 3 ⟨1 / 4, -(1 / 4)⟩ (hnorm _ _ (by norm_num) (by norm_num))
      (by norm_num [show (3 : ZMod 4).val = 3 from rfl, pow_succ])
      (by norm_num [show (3 : ZMod 4).val = 3 from rfl, pow_succ])]
  have e0 : n (proj ⟨1 / 4 / 2, π + (1 / 4 + 1 / 4) / 2⟩) = n (proj upperPoint) := by
    congr 2; apply Complex.ext <;> norm_num [upperPoint]
  have e1 : n (proj ⟨1 / 4 / 2, π + (-(1 / 4) + 1 / 4) / 2⟩) = 0 :=
    hband _ ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  have e2 : n (proj ⟨-(1 / 4) / 2, π + (-(1 / 4) + -(1 / 4)) / 2⟩) = n (proj lowerPoint) := by
    congr 1
    simp only [proj, lowerPoint]; congr 1
    · rw [← Circle.periodic_exp]; congr 1; ring
    · congr 1; ring
  have e3 : n (proj ⟨-(1 / 4) / 2, π + (1 / 4 + -(1 / 4)) / 2⟩) = 0 := by
    rw [show proj (⟨-(1 / 4) / 2, π + (1 / 4 + -(1 / 4)) / 2⟩ : ℂ) =
      proj ⟨2 * π - 1 / 8, π⟩ by
        simp only [proj]; congr 1
        · rw [← Circle.periodic_exp]; congr 1; ring
        · congr 1; ring]
    exact hband _ ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  rw [e0, e1, e2, e3]
  ring

omit hn hbase

/-! ### Classes -/

variable {J : diagonalTorus.StructureFamily} {V : Set diagonalTorus.Surface}

/-- A structure split over a set is a positive path that is the complex one there. -/
theorem split_spec (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈
      diagonalTorus.structuresSplitOver V) :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) J ∧ DomainCount.IsPositive J ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w :=
  ⟨hJ.1, fun s hs => (hJ.2 s hs).1, fun s hs a ha w => (hJ.2 s hs).2 a ha w⟩

/-- The ends of arcs below each of the three middle sectors. -/
theorem directions_le (j : Fin 4) :
    (directions j ≤ -(π / 2) ↔ 1 ≤ j) ∧ (directions j ≤ -π ↔ 2 ≤ j) ∧
      (directions j ≤ -(3 * π / 2) ↔ 3 ≤ j) := by
  have := Real.pi_pos
  fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact iff_of_true (by simp [directions]; linarith) (by decide)
    | exact iff_of_false (by simp [directions]; linarith) (by decide)

/-- The ends of arcs above each of the three middle sectors. -/
theorem le_directions (j : Fin 4) :
    (-(π / 2) ≤ directions j ↔ j ≤ 0) ∧ (-π ≤ directions j ↔ j ≤ 1) ∧
      (-(3 * π / 2) ≤ directions j ↔ j ≤ 2) := by
  have := Real.pi_pos
  fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact iff_of_true (by simp [directions]; linarith) (by decide)
    | exact iff_of_false (by simp [directions]; linarith) (by decide)

/-- Sums of the sizes of parts of two sequences with no overlap. -/
theorem sum_card_eq {α : Type*} [DecidableEq α] (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] : ∀ l : List (Finset α), (∀ s ∈ l, ∀ a ∈ s, p a ↔ ¬ q a) →
      (l.map fun s => s.card).sum =
        (l.map fun s => (s.filter p).card).sum + (l.map fun s => (s.filter q).card).sum
  | [], _ => rfl
  | s :: l, h => by
    have ht := sum_card_eq p q l fun t ht => h t (List.mem_cons_of_mem _ ht)
    have hs : (s.filter p).card + (s.filter q).card = s.card := by
      rw [show s.filter q = s.filter fun a => ¬ p a from
        Finset.filter_congr fun a ha => by rw [h s List.mem_cons_self a ha, not_not]]
      exact Finset.card_filter_add_card_filter_not _
    simp only [List.map_cons, List.sum_cons, ht, ← hs]
    omega

/-- The chords of a curve are short, and each of the two short ones occurs as often as the
multiplicity of the triangle in its sector says. -/
theorem chordCounts_of_curve {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x y : diagonalTorus.Generator}
    {ρs : List (Finset (Fin 4 × Fin 4))} {Pm Pp E : Set X} {u : X → diagonalTorus.Surface}
    {v : X → ℂ} (hV : V ∈ 𝓝 diagonalTorus.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈
      diagonalTorus.structuresSplitOver V)
    (hc : diagonalTorus.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : diagonalTorus.IsDomain u n) :
    (∀ ρ ∈ ρs, ∀ c ∈ ρ, c = ((0 : Fin 4), 1) ∨ c = (2, 3)) ∧
      (((ρs.map fun ρ => (ρ.filter fun c => c = (0, 1)).card).sum : ℕ) : ℤ) =
        n (proj upperPoint) ∧
      (((ρs.map fun ρ => (ρ.filter fun c => c = (2, 3)).card).sum : ℕ) : ℤ) =
        n (proj lowerPoint) := by
  classical
  obtain ⟨-, -, hsplit⟩ := split_spec hJ
  have := hc.source.1
  have := hc.source.2
  have hbase : ∀ a ∈ diagonalTorus.baseRay, n a = 0 := fun a ha =>
    DomainCorners.domain_baseRay hc hn ha
  set a := n (proj upperPoint) with ha
  set b := n (proj lowerPoint) with hb
  obtain ⟨hs1, hs2, hs3⟩ := value_sector hn.1 hbase
  have hπ := Real.pi_pos
  have hcount : ∀ t : ℝ, t ∈ Ioc (-(2 * π)) 0 → (∀ p, t ≠ diagonalTorus.angle p) →
      n (diagonalTorus.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) =
        EastInfinity.chordCount diagonalTorus ρs t := fun t ht hoff =>
    EastInfinity.domain_eq_chordCount hc hV hsplit hn ⟨by norm_num, by norm_num⟩ ht hoff
  have hoff : ∀ t, t = -(π / 2) ∨ t = -π ∨ t = -(3 * π / 2) →
      ∀ p : Fin 4, t ≠ directions p := by
    intro t ht p
    fin_cases p <;> simp only [directions] <;> rcases ht with rfl | rfl | rfl <;>
      norm_num <;> intro e <;> linarith
  have h1 := (hcount (-(π / 2)) ⟨by linarith, by linarith⟩ (hoff _ (Or.inl rfl))).symm.trans hs1
  have h2 := (hcount (-π) ⟨by linarith, by linarith⟩ (hoff _ (Or.inr (Or.inl rfl)))).symm.trans hs2
  have h3 := (hcount (-(3 * π / 2)) ⟨by linarith, by linarith⟩
    (hoff _ (Or.inr (Or.inr rfl)))).symm.trans hs3
  have hpass : ∀ c : Fin 4 × Fin 4,
      ((directions c.2 ≤ -π ∧ -π ≤ directions c.1) ↔ c.1 ≤ 1 ∧ 2 ≤ c.2) ∧
      ((directions c.2 ≤ -(π / 2) ∧ -(π / 2) ≤ directions c.1) ↔ c.1 ≤ 0 ∧ 1 ≤ c.2) ∧
      ((directions c.2 ≤ -(3 * π / 2) ∧ -(3 * π / 2) ≤ directions c.1) ↔
        c.1 ≤ 2 ∧ 3 ≤ c.2) := fun c => by
    obtain ⟨q1, q2, q3⟩ := directions_le c.2
    obtain ⟨r1, r2, r3⟩ := le_directions c.1
    exact ⟨and_congr q2 r2 |>.trans and_comm, and_congr q1 r1 |>.trans and_comm,
      and_congr q3 r3 |>.trans and_comm⟩
  have hlt : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2 := fun ρ hρ c hcρ => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    obtain ⟨t, lab, -, hlab, hchord⟩ := hc.chords
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (⟨i, hi⟩, c) ∈ {l : Fin ρs.length ×
      (Fin (4 * 1) × Fin (4 * 1)) | l.2 ∈ ρs[(l.1 : ℕ)]} from hcρ)
    have := (hchord q).2.1
    rwa [hq] at this
  have hshort : ∀ ρ ∈ ρs, ∀ c ∈ ρ, c = (0, 1) ∨ c = (2, 3) := by
    intro ρ hρ c hcρ
    have hlt' := hlt ρ hρ c hcρ
    have hno : ¬ (c.1 ≤ 1 ∧ 2 ≤ c.2) := fun hmid => by
      have h0 : EastInfinity.chordCount diagonalTorus ρs (-π) = 0 := by exact_mod_cast h2
      rw [EastInfinity.chordCount, List.sum_eq_zero_iff] at h0
      have := h0 _ (List.mem_map.2 ⟨ρ, hρ, rfl⟩)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this hcρ ((hpass c).1.2 hmid)
    revert hlt' hno
    clear hcρ
    revert c
    decide
  have ha' : (((ρs.map fun ρ => (ρ.filter fun c => c = (0, 1)).card).sum : ℕ) : ℤ) = a := by
    rw [ha, ← h1, EastInfinity.chordCount]
    congr 2
    refine List.map_congr_left fun ρ hρ =>
      congrArg Finset.card (Finset.filter_congr fun c hc' => ?_)
    rw [show (diagonalTorus.angle : Fin 4 → ℝ) = directions from rfl,
      (hpass c).2.1]
    rcases hshort ρ hρ c hc' with rfl | rfl <;> decide
  have hb' : (((ρs.map fun ρ => (ρ.filter fun c => c = (2, 3)).card).sum : ℕ) : ℤ) = b := by
    rw [hb, ← h3, EastInfinity.chordCount]
    congr 2
    refine List.map_congr_left fun ρ hρ =>
      congrArg Finset.card (Finset.filter_congr fun c hc' => ?_)
    rw [show (diagonalTorus.angle : Fin 4 → ℝ) = directions from rfl,
      (hpass c).2.2]
    rcases hshort ρ hρ c hc' with rfl | rfl <;> decide
  exact ⟨hshort, ha', hb'⟩

/-- The chords of a curve are short and as many as the sum of the two multiplicities. -/
theorem chords_of_curve {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {x y : diagonalTorus.Generator} {ρs : List (Finset (Fin 4 × Fin 4))} {Pm Pp E : Set X}
    {u : X → diagonalTorus.Surface} {v : X → ℂ} (hV : V ∈ 𝓝 diagonalTorus.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈
      diagonalTorus.structuresSplitOver V)
    (hc : diagonalTorus.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : diagonalTorus.IsDomain u n) :
    (∀ ρ ∈ ρs, ∀ c ∈ ρ, c = ((0 : Fin 4), 1) ∨ c = (2, 3)) ∧
      (((ρs.map fun ρ => ρ.card).sum : ℕ) : ℤ) = n (proj upperPoint) + n (proj lowerPoint) := by
  obtain ⟨hshort, ha, hb⟩ := chordCounts_of_curve hV hJ hc hn
  refine ⟨hshort, ?_⟩
  rw [← ha, ← hb, ← Nat.cast_add, ← sum_card_eq _ _ ρs fun ρ hρ c hc' => by
    rcases hshort ρ hρ c hc' with rfl | rfl <;> simp]

/-- At the crossing on the vertical arc the two multiplicities sum to the jump between the two
generators. -/
theorem jump_of_curve {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    {x y : diagonalTorus.Generator} {ρs : List (Finset (Fin 4 × Fin 4))} {Pm Pp E : Set X}
    {u : X → diagonalTorus.Surface} {v : X → ℂ}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈
      diagonalTorus.structuresSplitOver V)
    (hc : diagonalTorus.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hn : diagonalTorus.IsDomain u n) :
    |n (proj upperPoint) + n (proj lowerPoint)| =
      |x.1.indicator (1 : diagonalTorus.Surface → ℤ) (AngleTorus.mk 1 (Circle.exp π)) -
        y.1.indicator 1 (AngleTorus.mk 1 (Circle.exp π))| := by
  obtain ⟨hac, hpos, -⟩ := split_spec hJ
  have := hc.source.1
  have := hc.source.2
  have hbase : ∀ a ∈ diagonalTorus.baseRay, n a = 0 := fun a ha =>
    DomainCorners.domain_baseRay hc hn ha
  have hband : ∀ z ∈ middleBand, n (proj z) = 0 := fun z hz => eq_zero_of_band hn.1 hbase hz
  obtain ⟨Ψ, hΨ, hax, hjump⟩ := DomainCorners.hasCornerJumps
    (Strips.isSimpleCurve_of_isCurve hc) hac hpos hn _
    (show AngleTorus.mk 1 (Circle.exp π) ∈ diagonalTorus.alphaSet ∩ diagonalTorus.betaSet from
      ⟨((finish).2.1 rfl).1.1, ((finish).2.1 rfl).2⟩)
  obtain ⟨c, hcc, hsum⟩ := alternatingSum_finish hn.1 hband
  rw [← hjump, ← hsum]
  exact (abs_eq_abs.2 (FloerAnalysis.CornerChart.alternatingSum_eq_or_neg hn.1
    (FloerAnalysis.CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)
    hcc)).symm

/-- **The counts that can be non-zero.**  For a structure split near the puncture a non-zero count
is between the two generators in their order and has one of the two short chords in the sectors of
the triangles. -/
theorem eq_of_curveCount_ne_zero (hV : V ∈ 𝓝 diagonalTorus.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) diagonalTorus.Surface) ∈
      diagonalTorus.structuresSplitOver V)
    {x y : diagonalTorus.Generator} {ρs : List (Finset (Fin 4 × Fin 4))}
    (h : diagonalTorus.curveCount J x y ρs ≠ 0) :
    x = start ∧ y = finish ∧ (ρs = [{(0, 1)}] ∨ ρs = [{(2, 3)}]) := by
  classical
  obtain ⟨-, -, hsplit⟩ := split_spec hJ
  obtain ⟨O, n, hind, C, ⟨X, iT, iC, Pm, Pp, E, u, v, hc, hn, -⟩, -⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h0 =>
      (AnalyticBorderedDiagram.imageCount_ne_zero_of_curveCount_ne_zero h).2 (by
        rw [AnalyticBorderedDiagram.imageCount, h0, Nat.cast_zero])
  have := hc.source.1
  have := hc.source.2
  have hbase : ∀ a ∈ diagonalTorus.baseRay, n a = 0 := fun a ha =>
    DomainCorners.domain_baseRay hc hn ha
  have hband : ∀ z ∈ middleBand, n (proj z) = 0 := fun z hz => eq_zero_of_band hn.1 hbase hz
  have hoffp : ∀ {T : Set ℂ}, (T = upperTriangle ∨ T = middleBand ∨ T = lowerTriangle) →
      ∀ {z : ℂ}, z ∈ T → proj z ∉ diagonalTorus.alphaSet ∪ diagonalTorus.betaSet :=
    fun hT z hz => ((pieces_spec hT).2 ⟨z, hz, rfl⟩).2
  set a := n (proj upperPoint) with ha
  set b := n (proj lowerPoint) with hb
  have ha0 : 0 ≤ a := DomainCorners.domain_nonneg hn (hoffp (Or.inl rfl) points_mem.1)
  have hb0 : 0 ≤ b := DomainCorners.domain_nonneg hn (hoffp (Or.inr (Or.inr rfl)) points_mem.2)
  obtain ⟨hshort, htotal⟩ := chords_of_curve hV hJ hc hn
  have habs := jump_of_curve hJ hc hn
  rw [← ha, ← hb] at htotal habs
  rw [abs_of_nonneg (add_nonneg ha0 hb0)] at habs
  have hocc := CurveOccupancy.occupiedAfter_eq hc hV hsplit
  match ρs, hc.nonempty_chords, htotal, hshort, hocc, hind with
  | [], _, htotal, _, _, hind =>
    exfalso
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero] at htotal
    rw [AnalyticBorderedDiagram.embeddedIndex_eq_of_eq_zero diagonalTorus (fun z hz => ?_)] at hind
    · norm_num [twiceIotaSequence] at hind
    · obtain ⟨w, rfl, hw | hw | hw⟩ := exists_piece hz
      · rw [eq_on_piece hn.1 (Or.inl rfl) hw points_mem.1, ← ha]; omega
      · exact hband w hw
      · rw [eq_on_piece hn.1 (Or.inr (Or.inr rfl)) hw points_mem.2, ← hb]; omega
  | ρ :: rest, hne, htotal, hshort, hocc, _ =>
    have hρ := (hne ρ List.mem_cons_self).card_pos
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at htotal
    have hf : (finish : diagonalTorus.Generator).1.indicator (1 : diagonalTorus.Surface → ℤ)
        (AngleTorus.mk 1 (Circle.exp π)) = 1 := indicator_of_mem rfl _
    have hs : (start : diagonalTorus.Generator).1.indicator (1 : diagonalTorus.Surface → ℤ)
        (AngleTorus.mk 1 (Circle.exp π)) = 0 :=
      indicator_of_notMem (s := ({AngleTorus.mk (Circle.exp π) 1} : Set diagonalTorus.Surface))
        (fun e => exp_pi_ne_one (congrArg Prod.snd (mem_singleton_iff.1 e))) _
    have hab : a + b ≤ 1 ∧ x ≠ y := by
      refine ⟨?_, fun e => ?_⟩
      · rcases generator_eq x with rfl | rfl <;> rcases generator_eq y with rfl | rfl <;>
          simp only [hf, hs] at habs <;> norm_num at habs <;> omega
      · rw [e, sub_self, abs_zero] at habs
        omega
    have hrest : rest = [] := List.eq_nil_iff_forall_not_mem.2 fun σ hσ => by
      have h5 := List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map.2 ⟨σ, hσ, rfl⟩ : σ.card ∈ rest.map fun ρ => ρ.card)
      have h6 := (hne σ (List.mem_cons_of_mem _ hσ)).card_pos
      omega
    subst hrest
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero] at htotal
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 (show ρ.card = 1 by omega)
    have hcase := hshort _ List.mem_cons_self c (Finset.mem_singleton_self c)
    have hy : y = finish := by
      rcases generator_eq y with rfl | rfl
      · exfalso
        rcases generator_eq x with rfl | rfl
        · exact hab.2 rfl
        · rw [occupied_eq.1, occupied_eq.2] at hocc
          rcases hcase with rfl | rfl <;> exact absurd hocc (by decide)
      · rfl
    refine ⟨(generator_eq x).resolve_right fun e => hab.2 (e.trans hy.symm), hy, ?_⟩
    rcases hcase with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end BorderedFloer.DiagonalCounts

end
