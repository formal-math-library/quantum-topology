import Canon.BorderedFloer.AnalyticDiagram
import Canon.BorderedFloer.AnalyticDiagram.Witnesses.DoubleCrossing
import Canon.BorderedFloer.AnalyticDiagram.Witnesses.OtherMeridian
import Canon.BorderedFloer.BorderedManifold.Sanity
import Canon.BorderedFloer.Models.CliffordTorus
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.DiagramModels
import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.BorderedFloer.Gluing.Neck
import Canon.Lemmas.BorderedFloer.ParallelCircles
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.RiemannSurface.AngleTorusSquare
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Represents
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Tests for bordered diagrams with a complex structure

* The standard diagram of the solid torus, on the torus of two angles, with the puncture at
  `(1, 1)`, the two coordinate circles as arcs and the circle `v = -1` as `β`.  It represents
  the solid torus `D² × S¹`, bordered over the pointed matched circle of the torus; with `β` parallel
  to the other arc it does not.
* The diagram of the solid torus with a diagonal meridian, which is admissible.
* Three diagrams with empty boundary circle: an admissible one, with crossing circles, which
  represents the closed three-ball, one that is not even provincially admissible, with parallel
  circles, and one that is, with circles that cross twice, though it has a periodic domain away from
  the puncture.  Parallel circles never represent the ball.
* A turn of the boundary circle meets each direction at the puncture once.
* In every diagram neither family of curves separates the surface, no circle bounds a disc, there
  are finitely many crossings, and the chart at the puncture belongs to the complex structure.
-/

namespace BorderedFloer.AnalyticDiagramTest

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer

/-- The generators of the solid torus: the one crossing, on the second arc. -/
theorem solidTorus_generator_iff (x : Set AngleTorus) :
    solidTorus.IsGenerator x ↔ x = {AngleTorus.mk 1 (Circle.exp π)} := by
  have hπ : Circle.exp π ≠ 1 := exp_pi_ne_one
  have hset : ∀ a : AngleTorus, a ∈ (solidTorus.alphaSet \ {solidTorus.puncture}) ∩ solidTorus.betaSet ↔
      a = AngleTorus.mk 1 (Circle.exp π) := fun a => by
    constructor
    · rintro ⟨⟨((hp | ha) | ha), hne⟩, hb⟩
      · exact absurd hp hne
      · obtain ⟨i, -⟩ := mem_iUnion.1 ha
        exact i.elim0
      · obtain ⟨j, hb⟩ := mem_iUnion.1 hb
        obtain ⟨i, hi⟩ := mem_iUnion.1 ha
        have hb' : a.2 = Circle.exp π := (Set.ext_iff.1 (range_horizontal _) a).1 hb
        fin_cases i
        · have hi' : a.2 = 1 := (Set.ext_iff.1 (range_horizontal 1) a).1 hi
          exact absurd (hb'.symm.trans hi') hπ
        · have hi' : a.1 = 1 := (Set.ext_iff.1 (range_vertical 1) a).1 hi
          exact Prod.ext hi' hb'
    · rintro rfl
      refine ⟨⟨Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), ?_⟩), fun h => hπ (congrArg Prod.snd h)⟩,
        mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩⟩
      · exact ⟨Circle.exp π, rfl⟩
      · exact ⟨1, rfl⟩
  constructor
  · rintro ⟨hsub, hb, -, -⟩
    obtain ⟨a, ⟨ha, -⟩, -⟩ := hb (0 : Fin 1)
    exact Set.eq_singleton_iff_unique_mem.2 ⟨(hset a).1 (hsub ha) ▸ ha,
      fun b hb' => (hset b).1 (hsub hb')⟩
  · rintro rfl
    refine ⟨fun a ha => (hset a).2 ha, fun j => ⟨_, ⟨rfl, 1, rfl⟩, fun b hb => hb.1⟩,
      fun i => i.elim0, fun i => ?_⟩
    exact subsingleton_singleton.anti inter_subset_left

/-- The generator occupies the second arc only. -/
theorem solidTorus_occupied (x : solidTorus.Generator) : solidTorus.occupied x = {1} := by
  have hx := (solidTorus_generator_iff x.1).1 x.2
  ext i
  simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, hx]
  constructor
  · rintro ⟨a, rfl, ha⟩
    fin_cases i
    · have h : Circle.exp π = 1 := (Set.ext_iff.1 (range_horizontal 1) _).1 ha
      exact absurd h exp_pi_ne_one
    · rfl
  · rintro rfl
    exact ⟨_, rfl, Circle.exp π, rfl⟩

/-! ### Admissibility -/

/-- A point of the chart at a puncture, at angles a quarter radian away. -/
theorem mem_source_of_small (p : AngleTorus) {x y : ℝ} (hx : |x| ≤ 1 / 4) (hy : |y| ≤ 1 / 4) :
    AngleTorus.mk (p.1 * Circle.exp x) (p.2 * Circle.exp y) ∈ (endChart p).source := by
  rw [abs_le] at hx hy
  have := Real.pi_gt_three
  have hz : (⟨x, y⟩ : ℂ) ∈ (AngleTorus.chart p).target :=
    ⟨⟨by change -π < x; linarith, by change x < π; linarith⟩,
      ⟨by change -π < y; linarith, by change y < π; linarith⟩⟩
  have e : AngleTorus.mk (p.1 * Circle.exp x) (p.2 * Circle.exp y) =
      (AngleTorus.chart p).symm ⟨x, y⟩ := (AngleTorus.chart_symm_apply p ⟨x, y⟩).symm
  rw [e]
  refine (mem_endChart_source p _).2 ⟨(AngleTorus.chart p).map_target hz, ?_⟩
  rw [(AngleTorus.chart p).right_inv hz]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  change |x| + |y| < 1
  have : |x| ≤ 1 / 4 := abs_le.2 hx
  have : |y| ≤ 1 / 4 := abs_le.2 hy
  linarith

/-- An angle strictly between `0` and a full turn, other than half a turn, is neither `1` nor
`-1` on the circle. -/
theorem exp_ne (t : ℝ) (h0 : 0 < t) (h2 : t < 2 * π) :
    Circle.exp t ≠ 1 ∧ (t ≠ π → Circle.exp t ≠ Circle.exp π) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h3 : (0 : ℝ) < m := by nlinarith [Real.pi_pos]
    have : m < 1 := by exact_mod_cast h1
    have : 0 < m := by exact_mod_cast h3
    omega
  · intro hne h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h3 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h3
    have hm0 : m = 0 := by omega
    exact hne (by simpa [hm0] using hm)

/-- Every point of the torus has angles in `[0, 2π)`. -/
theorem exists_angles (q : AngleTorus) : ∃ x ∈ Ico (0 : ℝ) (2 * π), ∃ y ∈ Ico (0 : ℝ) (2 * π),
    q = AngleTorus.mk (Circle.exp x) (Circle.exp y) := by
  have key : ∀ u : Circle, ∃ x ∈ Ico (0 : ℝ) (2 * π), u = Circle.exp x := fun u => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    refine ⟨toIcoMod Real.two_pi_pos 0 x, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq]
  obtain ⟨x, hx, hx'⟩ := key q.1
  obtain ⟨y, hy, hy'⟩ := key q.2
  exact ⟨x, hx, y, hy, Prod.ext hx' hy'⟩

/-- Off the angles `0` and `π` the points lie in the regions of the solid torus. -/
theorem solidTorus_off {a b : ℝ} (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π)) (hbπ : b ≠ π) :
    AngleTorus.mk (Circle.exp a) (Circle.exp b) ∉ solidTorus.alphaSet ∪ solidTorus.betaSet := by
  rintro (((h | h) | h) | h)
  · exact (exp_ne a ha.1 ha.2).1 (congrArg Prod.fst h)
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact (exp_ne b hb.1 hb.2).1 ((Set.ext_iff.1 (range_horizontal 1) _).1 hi)
    · exact (exp_ne a ha.1 ha.2).1 ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (exp_ne b hb.1 hb.2).2 hbπ ((Set.ext_iff.1 (range_horizontal _) _).1 hj)

/-- Every region of the solid torus contains a point near the puncture. -/
theorem solidTorus_touches {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) (hyπ : y ≠ π) {x : ℝ}
    (hx : x ∈ Ioo 0 (2 * π)) :
    ∃ w, w ∈ solidTorus.endChart.source \ solidTorus.alphaSet ∧
      w ∈ univ \ (solidTorus.alphaSet ∪ solidTorus.betaSet) ∧
      AngleTorus.mk (Circle.exp x) (Circle.exp y) ∈
        connectedComponentIn (univ \ (solidTorus.alphaSet ∪ solidTorus.betaSet)) w := by
  have hπ := Real.pi_gt_three
  obtain ⟨J, hJ, hyJ, b, hbJ, hb, hb'⟩ : ∃ J : Set ℝ, IsConnected J ∧ y ∈ J ∧ ∃ b, b ∈ J ∧
      (∀ c ∈ J, c ∈ Ioo 0 (2 * π) ∧ c ≠ π) ∧ ∃ t, |t| ≤ 1 / 4 ∧ Circle.exp b = Circle.exp t := by
    rcases lt_or_gt_of_ne hyπ with h | h
    · exact ⟨Ioo 0 π, isConnected_Ioo Real.pi_pos, ⟨hy.1, h⟩, 1 / 4,
        ⟨by norm_num, by linarith⟩, fun c hc => ⟨⟨hc.1, by linarith [hc.2]⟩, hc.2.ne⟩,
        1 / 4, by norm_num, rfl⟩
    · refine ⟨Ioo π (2 * π), isConnected_Ioo (by linarith), ⟨h, hy.2⟩, 2 * π - 1 / 4,
        ⟨by linarith, by linarith⟩, fun c hc => ⟨⟨by linarith [hc.1], hc.2⟩, hc.1.ne'⟩,
        -(1 / 4), by norm_num, ?_⟩
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul]
  let f : ℝ × ℝ → AngleTorus := fun t => AngleTorus.mk (Circle.exp t.1) (Circle.exp t.2)
  have hf : Continuous f := continuous_mk (Circle.exp.continuous.comp continuous_fst)
    (Circle.exp.continuous.comp continuous_snd)
  have hsub : f '' (Ioo 0 (2 * π) ×ˢ J) ⊆ univ \ (solidTorus.alphaSet ∪ solidTorus.betaSet) := by
    rintro _ ⟨⟨a, c⟩, ⟨ha, hc⟩, rfl⟩
    exact ⟨mem_univ _, solidTorus_off ha (hb c hc).1 (hb c hc).2⟩
  have hw : f (1 / 4, b) ∈ f '' (Ioo 0 (2 * π) ×ˢ J) :=
    ⟨_, ⟨⟨by norm_num, by linarith⟩, hbJ⟩, rfl⟩
  refine ⟨f (1 / 4, b), ⟨?_, fun h => (hsub hw).2 (Or.inl h)⟩, hsub hw,
    (((isConnected_Ioo Real.two_pi_pos).prod hJ).image f
      hf.continuousOn).isPreconnected.subset_connectedComponentIn hw hsub
        ⟨(x, y), ⟨hx, hyJ⟩, rfl⟩⟩
  obtain ⟨t, ht, e⟩ := hb'
  have e1 : f (1 / 4, b) =
      AngleTorus.mk ((1 : Circle) * Circle.exp (1 / 4)) ((1 : Circle) * Circle.exp t) := by
    rw [one_mul, one_mul, ← e]
  rw [e1]
  exact mem_source_of_small (AngleTorus.mk 1 1) (by norm_num) ht

/-- The solid torus is provincially admissible: both regions touch the puncture. -/
theorem solidTorus_provinciallyAdmissible : solidTorus.IsProvinciallyAdmissible := by
  intro n hn hzero _ q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_angles q
  have hπ := Real.pi_gt_three
  have hx0 : x ≠ 0 := fun h => hq (Or.inl (Or.inr (mem_iUnion.2 ⟨(1 : Fin 2),
    Circle.exp y, by subst h; exact Prod.ext Circle.exp_zero.symm rfl⟩)))
  have hy0 : y ≠ 0 := fun h => hq (Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 2),
    Circle.exp x, by subst h; exact Prod.ext rfl Circle.exp_zero.symm⟩)))
  have hyπ : y ≠ π := fun h => hq (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1),
    Circle.exp x, by subst h; rfl⟩))
  obtain ⟨w, hw, hw', hmem⟩ := solidTorus_touches ⟨hy.1.lt_of_ne' hy0, hy.2⟩ hyπ
    ⟨hx.1.lt_of_ne' hx0, hx.2⟩
  exact (hn.1 w hw' _ hmem).trans (hzero w hw)

/-- The crossing diagram is admissible: its one region is that of the basepoint. -/
theorem crossing_admissible : crossing.IsAdmissible := by
  intro n hn _ q hq
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_angles q
  let f : ℝ × ℝ → AngleTorus := fun t => AngleTorus.mk (Circle.exp t.1) (Circle.exp t.2)
  have hf : Continuous f := continuous_mk (Circle.exp.continuous.comp continuous_fst)
    (Circle.exp.continuous.comp continuous_snd)
  let I : Set ℝ := Ioo 0 (2 * π)
  let T : Set (ℝ × ℝ) := Ioo 0 π ×ˢ I ∪ I ×ˢ Ioo 0 π ∪ (Ioo π (2 * π) ×ˢ I ∪ I ×ˢ Ioo π (2 * π))
  have hπ := Real.pi_gt_three
  have hI : IsConnected I := isConnected_Ioo Real.two_pi_pos
  have h1 : IsConnected (Ioo (0 : ℝ) π) := isConnected_Ioo Real.pi_pos
  have h2 : IsConnected (Ioo π (2 * π)) := isConnected_Ioo (by linarith)
  have hT : IsConnected T := by
    refine IsConnected.union ⟨(1, 4), Or.inl ?_, Or.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
      (IsConnected.union ⟨(1, 1), ?_, ?_⟩ (h1.prod hI) (hI.prod h1))
      (IsConnected.union ⟨(4, 4), ?_, ?_⟩ (h2.prod hI) (hI.prod h2))
    all_goals
      have := Real.pi_lt_four
      simp only [I, mem_prod, mem_Ioo]
      repeat' apply And.intro
      all_goals linarith
  have hsub : f '' T ⊆ univ \ (crossing.alphaSet ∪ crossing.betaSet) := by
    rintro _ ⟨⟨a, b⟩, ht, rfl⟩
    have hab : a ∈ I ∧ b ∈ I ∧ (a ≠ π ∨ b ≠ π) := by
      rcases ht with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · exact ⟨⟨ha.1, by linarith [ha.2]⟩, hb, Or.inl ha.2.ne⟩
      · exact ⟨ha, ⟨hb.1, by linarith [hb.2]⟩, Or.inr hb.2.ne⟩
      · exact ⟨⟨by linarith [ha.1], ha.2⟩, hb, Or.inl ha.1.ne'⟩
      · exact ⟨ha, ⟨by linarith [hb.1], hb.2⟩, Or.inr hb.1.ne'⟩
    refine ⟨mem_univ _, ?_⟩
    rintro (((h | h) | h) | h)
    · rcases hab.2.2 with hne | hne
      · exact (exp_ne a hab.1.1 hab.1.2).2 hne (congrArg Prod.fst h)
      · exact (exp_ne b hab.2.1.1 hab.2.1.2).2 hne (congrArg Prod.snd h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (exp_ne a hab.1.1 hab.1.2).1 ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (exp_ne b hab.2.1.1 hab.2.1.2).1 ((Set.ext_iff.1 (range_horizontal 1) _).1 hj)
  have hcover : ∀ a b : ℝ, a ∈ Ico 0 (2 * π) → b ∈ Ico 0 (2 * π) →
      f (a, b) ∉ crossing.alphaSet ∪ crossing.betaSet → f (a, b) ∈ f '' T := by
    intro a b ha hb hab
    have ha0 : a ≠ 0 := fun h => hab (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1),
      Circle.exp b, by subst h; exact Prod.ext Circle.exp_zero.symm rfl⟩))))
    have hb0 : b ≠ 0 := fun h => hab (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1),
      Circle.exp a, by subst h; exact Prod.ext rfl Circle.exp_zero.symm⟩))
    have ha' : a ∈ I := ⟨ha.1.lt_of_ne' ha0, ha.2⟩
    have hb' : b ∈ I := ⟨hb.1.lt_of_ne' hb0, hb.2⟩
    refine ⟨(a, b), ?_, rfl⟩
    rcases lt_trichotomy a π with h | h | h
    · exact Or.inl (Or.inl ⟨⟨ha'.1, h⟩, hb'⟩)
    · rcases lt_trichotomy b π with h' | h' | h'
      · exact Or.inl (Or.inr ⟨ha', hb'.1, h'⟩)
      · exact absurd (Or.inl (Or.inl (Or.inl (by subst h; subst h'; rfl)))) hab
      · exact Or.inr (Or.inr ⟨ha', h', hb'.2⟩)
    · exact Or.inr (Or.inl ⟨⟨h, ha'.2⟩, hb'⟩)
  have hray : (crossing.endChart.symm ((1 / 4 : ℝ) : ℂ)) ∈ crossing.baseRay :=
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hs : ((1 / 4 : ℝ) : ℂ) ∈ crossing.endChart.target := by
    rw [crossing.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_real]
    norm_num
  have hoff : crossing.endChart.symm ((1 / 4 : ℝ) : ℂ) ∉ crossing.alphaSet ∪ crossing.betaSet := by
    have hm := crossing.endChart.map_target hs
    rintro (((h | h) | h) | h)
    · have e := congrArg crossing.endChart h
      rw [crossing.endChart.right_inv hs, crossing.endChart_spec.2.1] at e
      norm_num at e
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (crossing.circle_spec.2.1 i).2 hi hm
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (crossing.circle_spec.1 j).2 hj hm
  obtain ⟨a, ha, b, hb, e⟩ := exists_angles (crossing.endChart.symm ((1 / 4 : ℝ) : ℂ))
  have hm : crossing.endChart.symm ((1 / 4 : ℝ) : ℂ) ∈ f '' T := by
    rw [e] at hoff
    exact e ▸ hcover a b ha hb hoff
  exact (hn.1 _ (hsub hm) _ ((hT.image f hf.continuousOn).isPreconnected.subset_connectedComponentIn
    hm hsub (hcover x y hx hy hq))).trans (hn.2.1 _ hray)

/-- A diagram of genus one with empty boundary circle and parallel circles: that of `S² × S¹`
without a ball. -/
noncomputable def parallel : AnalyticBorderedDiagram emptyCircle where
  Surface := AngleTorus
  alphaCount := 1
  genus_spec := torus_genus_one
  puncture := AngleTorus.mk (Circle.exp (π / 2)) 1
  endChart := endChart (AngleTorus.mk (Circle.exp (π / 2)) 1)
  endChart_spec := endChart_spec _
  angle q := q.elim0
  angle_spec := ⟨fun q => q.elim0, fun q => q.elim0⟩
  beta _ := vertical (Circle.exp π)
  alpha _ := vertical 1
  arc i := i.elim0
  circle_spec := by
    have h : ∀ q ∈ (endChart (AngleTorus.mk (Circle.exp (π / 2)) 1)).source,
        q.1 ≠ Circle.exp π ∧ q.1 ≠ 1 := fun q hq => by
      obtain ⟨x, y, hx, -, e, -⟩ := near_puncture hq
      change q.1 = Circle.exp (π / 2) * Circle.exp x at e
      rw [← Circle.exp_add] at e
      rw [abs_lt] at hx
      have := Real.pi_gt_three
      obtain ⟨h1, h2⟩ := exp_ne (π / 2 + x) (by linarith) (by linarith)
      exact ⟨e ▸ h2 (by intro; linarith), e ▸ h1⟩
    exact ⟨fun _ => ⟨(isSmoothEmbedding_circles _).2, Set.disjoint_left.2 fun q hq hs =>
        (h q hs).1 ((Set.ext_iff.1 (range_vertical _) q).1 hq)⟩,
      fun _ => ⟨(isSmoothEmbedding_circles _).2, Set.disjoint_left.2 fun q hq hs =>
        (h q hs).2 ((Set.ext_iff.1 (range_vertical 1) q).1 hq)⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩
  arc_spec := ⟨fun i => i.elim0, fun i => i.elim0⟩
  arc_rays i := i.elim0
  transverse := ⟨fun _ _ s t h => absurd (congrArg Prod.fst h) exp_pi_ne_one.symm,
    fun i => i.elim0⟩
  connected := by
    constructor
    · have e0 : ∀ f : Fin (2 * 0) → Set AngleTorus, ⋃ i, f i = ∅ := fun f =>
        iUnion_eq_empty.2 fun i => i.elim0
      simp only [iUnion_const, e0, union_empty, range_vertical]
      exact isConnected_compl_vertical (π / 2) (AngleTorus.mk (Circle.exp (π / 2)) 1)
        (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) 1 (one_mul _).symm
    · rw [iUnion_const, range_vertical]
      exact isConnected_compl_vertical (3 * π / 2) (AngleTorus.mk (Circle.exp (π / 2)) 1)
        (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) _ (by
          change Circle.exp (π / 2) = Circle.exp π * Circle.exp (3 * π / 2)
          rw [← Circle.exp_add, show π + 3 * π / 2 = π / 2 + 2 * π by ring,
            Circle.periodic_exp (π / 2)])

open Classical in
/-- The annulus away from the puncture is a periodic domain without negative multiplicity, so
parallel circles are not provincially admissible, hence not admissible. -/
theorem parallel_not_admissible : ¬ parallel.IsProvinciallyAdmissible ∧ ¬ parallel.IsAdmissible := by
  let n : AngleTorus → ℤ := fun q => if (q.1 : ℂ).im < 0 then 1 else 0
  have him : ∀ q : AngleTorus, q ∉ parallel.alphaSet ∪ parallel.betaSet → (q.1 : ℂ).im ≠ 0 := by
    intro q hq h
    have h' : (q.1 : ℂ).re * (q.1 : ℂ).re + (q.1 : ℂ).im * (q.1 : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [h, mul_zero, add_zero] at h'
    rcases mul_self_eq_one_iff.1 h' with hr | hr
    · exact hq (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q.2, Prod.ext
        (Circle.ext (Complex.ext (by change ((1 : Circle) : ℂ).re = _; simp [hr])
          (by change ((1 : Circle) : ℂ).im = _; simp [h]))) rfl⟩))))
    · exact hq (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q.2, Prod.ext
        (Circle.ext (Complex.ext (by change ((Circle.exp π : Circle) : ℂ).re = _; simp [Circle.coe_exp, hr])
          (by change ((Circle.exp π : Circle) : ℂ).im = _; simp [Circle.coe_exp, h]))) rfl⟩))
  have hnear : ∀ q ∈ parallel.endChart.source, n q = 0 := fun q hq => by
    obtain ⟨x, y, hx, -, e, -⟩ := near_puncture hq
    change q.1 = Circle.exp (π / 2) * Circle.exp x at e
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (by
      rw [abs_lt] at hx
      constructor <;> linarith [Real.pi_gt_three])
    refine if_neg (not_lt.2 ?_)
    rw [e, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      add_comm, Real.sin_add_pi_div_two]
    exact hc.le
  have hper : parallel.IsPeriodicDomain n := by
    refine ⟨fun q hq r hr => ?_, fun q hq => hnear q ?_, fun q hq => absurd hq.2 fun hb => ?_⟩
    · have hc : IsPreconnected ((fun r : AngleTorus => (r.1 : ℂ).im) ''
          connectedComponentIn (univ \ (parallel.alphaSet ∪ parallel.betaSet)) q) :=
        isPreconnected_connectedComponentIn.image _ (Complex.continuous_im.comp
          (continuous_subtype_val.comp AngleTorus.continuous_fst)).continuousOn
      have h0 : (0 : ℝ) ∉ ((fun r : AngleTorus => (r.1 : ℂ).im) ''
          connectedComponentIn (univ \ (parallel.alphaSet ∪ parallel.betaSet)) q) := by
        rintro ⟨s, hs, hs'⟩
        exact him s (connectedComponentIn_subset _ _ hs).2 hs'
      have hmq : (q.1 : ℂ).im ∈ (fun r : AngleTorus => (r.1 : ℂ).im) ''
          connectedComponentIn (univ \ (parallel.alphaSet ∪ parallel.betaSet)) q :=
        ⟨q, mem_connectedComponentIn hq, rfl⟩
      have hmr : (r.1 : ℂ).im ∈ (fun r : AngleTorus => (r.1 : ℂ).im) ''
          connectedComponentIn (univ \ (parallel.alphaSet ∪ parallel.betaSet)) q := ⟨r, hr, rfl⟩
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · by_contra h'
        exact h0 (hc.ordConnected.out hmr hmq ⟨h.le, not_lt.1 h'⟩)
      · by_contra h'
        exact h0 (hc.ordConnected.out hmq hmr ⟨h.le, not_lt.1 h'⟩)
    · obtain ⟨t, ht, rfl⟩ := hq
      refine parallel.endChart.map_target ?_
      rw [parallel.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
      exact ht.2
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hb
      have hj' : q.1 = Circle.exp π := (Set.ext_iff.1 (range_vertical _) q).1 hj
      rcases hq.1 with (h | h) | h
      · refine (exp_ne (π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).2
          (by intro; linarith [Real.pi_pos]) ?_
        exact (congrArg Prod.fst h).symm.trans hj'
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact exp_pi_ne_one (hj'.symm.trans ((Set.ext_iff.1 (range_vertical 1) q).1 hi))
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim0
  let w : AngleTorus := AngleTorus.mk (Circle.exp (3 * π / 2)) 1
  have hw : w ∉ parallel.alphaSet ∪ parallel.betaSet := by
    obtain ⟨h1, h2⟩ := exp_ne (3 * π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rintro (((h | h) | h) | h)
    · have h' : Circle.exp (3 * π / 2) = Circle.exp (π / 2) := congrArg Prod.fst h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
      have h2m : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
      have : 2 * m = 1 := by exact_mod_cast h2m
      omega
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact h1 ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact h2 (by intro; linarith [Real.pi_pos]) ((Set.ext_iff.1 (range_vertical _) _).1 hj)
  have hwn : n w = 1 := if_pos (by
    change ((Circle.exp (3 * π / 2) : Circle) : ℂ).im < 0
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num)
  have hpos : ∀ y ∉ parallel.alphaSet ∪ parallel.betaSet, 0 ≤ n y := fun y _ => by
    simp only [n]
    split_ifs <;> norm_num
  constructor
  · intro h
    exact one_ne_zero (hwn.symm.trans (h n hper (fun y hy => hnear y hy.1) hpos w hw))
  · intro h
    exact one_ne_zero (hwn.symm.trans (h n hper hpos w hw))

/-- Without a point on the circle `β` the empty set is not a generator. -/
theorem exists_empty_not_generator : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z), H.alphaCount = 0 ∧ ¬ H.IsGenerator ∅ :=
  ⟨1, _, solidTorus, rfl, fun h => Set.singleton_ne_empty _ ((solidTorus_generator_iff ∅).1 h).symm⟩

/-- A generator on one arc occupies that arc. -/
theorem exists_occupied_arc : ∃ (Z : PointedMatchedCircle 1) (H : AnalyticBorderedDiagram Z)
    (x : H.Generator) (i : Fin (2 * 1)),
    x.1 ⊆ range (H.arc i) ∧ H.occupied x = {i} :=
  ⟨_, solidTorus, ⟨_, (solidTorus_generator_iff _).2 rfl⟩, 1,
    singleton_subset_iff.2 ⟨Circle.exp π, rfl⟩, solidTorus_occupied _⟩

open Classical in
/-- The half of the torus without the basepoint is a periodic domain that reaches the puncture. -/
theorem solidTorus_periodic : ∃ n : AngleTorus → ℤ, solidTorus.IsPeriodicDomain n ∧
    (∀ y, 0 ≤ n y) ∧ ∃ y ∈ solidTorus.endChart.source,
      y ∉ solidTorus.alphaSet ∪ solidTorus.betaSet ∧ n y = 1 := by
  let n : AngleTorus → ℤ := fun q => if (q.2 : ℂ).im < 0 then 1 else 0
  have hg : Continuous fun q : AngleTorus => (q.2 : ℂ).im :=
    Complex.continuous_im.comp (continuous_subtype_val.comp AngleTorus.continuous_snd)
  have hconst : ∀ C : Set AngleTorus, IsPreconnected C → (∀ q ∈ C, (q.2 : ℂ).im ≠ 0) →
      ∀ a ∈ C, ∀ b ∈ C, n a = n b := by
    intro C hC h0 a ha b hb
    have hc := hC.image (fun q : AngleTorus => (q.2 : ℂ).im) hg.continuousOn
    have hz : (0 : ℝ) ∉ (fun q : AngleTorus => (q.2 : ℂ).im) '' C := fun ⟨q, hq, e⟩ => h0 q hq e
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · by_contra h'
      exact hz (hc.ordConnected.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨h.le, not_lt.1 h'⟩)
    · by_contra h'
      exact hz (hc.ordConnected.out ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ⟨h.le, not_lt.1 h'⟩)
  have hzero : ∀ q : AngleTorus, (q.2 : ℂ).im = 0 → q.2 = 1 ∨ q.2 = Circle.exp π := by
    intro q h
    have h' : (q.2 : ℂ).re * (q.2 : ℂ).re + (q.2 : ℂ).im * (q.2 : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [h, mul_zero, add_zero] at h'
    rcases mul_self_eq_one_iff.1 h' with hr | hr
    · exact Or.inl (Circle.ext (Complex.ext (by simp [hr]) (by simp [h])))
    · exact Or.inr (Circle.ext (Complex.ext (by simp [Circle.coe_exp, hr])
        (by simp [Circle.coe_exp, h])))
  have hbeta : ∀ q : AngleTorus, q.2 = Circle.exp π → q ∈ solidTorus.betaSet := fun q h =>
    mem_iUnion.2 ⟨(0 : Fin 1), q.1, Prod.ext rfl h.symm⟩
  have halpha : ∀ q : AngleTorus, q.2 = 1 → q ∈ solidTorus.alphaSet := fun q h =>
    Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), q.1, Prod.ext rfl h.symm⟩)
  have hoff : ∀ q ∉ solidTorus.alphaSet ∪ solidTorus.betaSet, (q.2 : ℂ).im ≠ 0 := fun q hq h =>
    (hzero q h).elim (fun e => hq (Or.inl (halpha q e))) fun e => hq (Or.inr (hbeta q e))
  have hper : solidTorus.IsPeriodicDomain n := by
    refine ⟨fun q hq r hr => hconst _ isPreconnected_connectedComponentIn
      (fun s hs => hoff s (connectedComponentIn_subset _ _ hs).2) r hr q
      (mem_connectedComponentIn hq), ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine if_neg (not_lt.2 ?_)
      change 0 ≤ (((1 : Circle) * Circle.exp (rotation.symm (t : ℂ)).im : Circle) : ℂ).im
      have h0 : 0 ≤ (rotation.symm (t : ℂ)).im := by
        change 0 ≤ ((Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * (t : ℂ)).im
        rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg, Complex.im_mul_ofReal,
          Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
        exact mul_nonneg (by positivity) ht.1.le
      have h1 : (rotation.symm (t : ℂ)).im ≤ π := by
        have h := Complex.abs_im_le_norm (rotation.symm (t : ℂ))
        rw [← norm_rotation, rotation.apply_symm_apply, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le, abs_le] at h
        linarith [h.2, ht.2, Real.pi_gt_three]
      rw [one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    · intro p hp c hc q hq
      let F : ℂ → solidTorus.Surface := fun z => (c.symm z).1
      have hF : ContinuousOn F (Metric.ball 0 1) := by
        rw [← hc.1]
        exact continuous_subtype_val.comp_continuousOn c.continuousOn_symm
      have hp2 : p.2 = Circle.exp π := by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
        exact (Set.ext_iff.1 (range_horizontal _) p).1 hj
      have hsec : ∀ j, IsPreconnected (sector j) ∧ sector j ⊆ Metric.ball 0 1 ∧
          ∀ z ∈ sector j, z.re ≠ 0 ∧ z.im ≠ 0 := by
        intro j
        refine ⟨Convex.isPreconnected ?_, fun z hz => mem_ball_zero_iff.2 hz.1, ?_⟩
        · intro z hz w hw a b ha hb hab
          refine ⟨mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 hz.1)
            (mem_ball_zero_iff.2 hw.1) ha hb hab), ?_, ?_⟩
          · simp only [add_mul, smul_mul_assoc, Complex.add_re, Complex.smul_re, smul_eq_mul]
            exact (convex_Ioi (0 : ℝ)) hz.2.1 hw.2.1 ha hb hab
          · simp only [add_mul, smul_mul_assoc, Complex.add_im, Complex.smul_im, smul_eq_mul]
            exact (convex_Ioi (0 : ℝ)) hz.2.2 hw.2.2 ha hb hab
        · rintro z ⟨-, h1, h2⟩
          fin_cases j <;> simp [ZMod.val, pow_succ, Complex.mul_re, Complex.mul_im] at h1 h2 <;>
            constructor <;> intro h <;> linarith
      have hsame : ∀ j, ∀ z ∈ sector j, n (q j) = n (F z) := by
        intro j z hz
        obtain ⟨w, hw, e⟩ := hq j
        rw [← e]
        refine hconst (F '' sector j) ((hsec j).1.image F (hF.mono (hsec j).2.1)) ?_ _
          ⟨w, hw, rfl⟩ _ ⟨z, hz, rfl⟩
        rintro _ ⟨v, hv, rfl⟩
        refine hoff _ fun hv' => ?_
        obtain ⟨hA, hB⟩ := hc.2.2 v ((hsec j).2.1 hv)
        exact hv'.elim (fun h => ((hsec j).2.2 v hv).2 (hA.1 h))
          fun h => ((hsec j).2.2 v hv).1 (hB.1 h)
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ z ∈ Metric.ball (0 : ℂ) δ, z ∈ Metric.ball (0 : ℂ) 1 ∧
          (F z).2 ≠ 1 := by
        have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
        have hne : (F 0).2 ≠ 1 := by
          rw [show F 0 = p from hc.2.1, hp2]
          exact exp_pi_ne_one
        have := (AngleTorus.continuous_snd.continuousAt.comp
          (hF.continuousAt (Metric.isOpen_ball.mem_nhds h0))).eventually_ne hne
        obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (this.and (Metric.isOpen_ball.mem_nhds h0))
        exact ⟨δ, hδ, fun z hz => ⟨(h hz).2, (h hz).1⟩⟩
      have hhalf : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ Metric.ball (0 : ℂ) δ, ∀ w ∈ Metric.ball (0 : ℂ) δ,
          0 < s * z.re → 0 < s * w.re → n (F z) = n (F w) := by
        intro s hs z hz w hw h1 h2
        let C := Metric.ball (0 : ℂ) δ ∩ {v : ℂ | 0 < s * v.re}
        have hC : Convex ℝ C := (convex_ball _ _).inter
          (convex_halfSpace_gt ((LinearMap.lsmul ℝ ℝ s).comp Complex.reLm).isLinear 0)
        refine hconst (F '' C) (hC.isPreconnected.image F (hF.mono fun v hv => (hδ' v hv.1).1)) ?_ _
          ⟨z, ⟨hz, h1⟩, rfl⟩ _ ⟨w, ⟨hw, h2⟩, rfl⟩
        rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩ h
        refine (hzero _ h).elim (hδ' v hv).2 fun e => ?_
        exact (show 0 < s * v.re from hv').ne'
          (by rw [(hc.2.2 v (hδ' v hv).1).2.1 (hbeta _ e), mul_zero])
      obtain ⟨r, hr, hr1, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ 2 * r < 1 ∧ 2 * r < δ :=
        ⟨min (δ / 3) (1 / 3), by positivity, by linarith [min_le_right (δ / 3) (1 / 3 : ℝ)],
          by linarith [min_le_left (δ / 3) (1 / 3 : ℝ)]⟩
      have hmem : ∀ a b : ℝ, |a| = r → |b| = r →
          ‖(⟨a, b⟩ : ℂ)‖ < 1 ∧ (⟨a, b⟩ : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
        intro a b ha hb
        have := Complex.norm_le_abs_re_add_abs_im (⟨a, b⟩ : ℂ)
        simp only [ha, hb] at this
        exact ⟨by linarith, mem_ball_zero_iff.2 (by linarith)⟩
      have hp := abs_of_pos hr
      have hn := (abs_neg r).trans hp
      obtain ⟨a0, b0⟩ := hmem r r hp hp
      obtain ⟨a1, b1⟩ := hmem (-r) r hn hp
      obtain ⟨a2, b2⟩ := hmem (-r) (-r) hn hn
      obtain ⟨a3, b3⟩ := hmem r (-r) hp hn
      have e0 := hsame 0 ⟨r, r⟩ ⟨a0, by simp [hr], by simp [hr]⟩
      have e1 := hsame 1 ⟨-r, r⟩
        ⟨a1, by simp [show (1 : ZMod 4).val = 1 from rfl, hr],
          by simp [show (1 : ZMod 4).val = 1 from rfl, hr]⟩
      have e2 := hsame 2 ⟨-r, -r⟩
        ⟨a2, by simp [show (2 : ZMod 4).val = 2 from rfl, pow_succ, hr],
          by simp [show (2 : ZMod 4).val = 2 from rfl, pow_succ, hr]⟩
      have e3 := hsame 3 ⟨r, -r⟩
        ⟨a3, by simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ, hr],
          by simp [show (3 : ZMod 4).val = 3 from rfl, pow_succ, hr]⟩
      have e03 := hhalf 1 one_ne_zero _ b0 _ b3 (by simpa using hr) (by simpa using hr)
      have e12 := hhalf (-1) (by norm_num) _ b1 _ b2 (by simpa using hr) (by simpa using hr)
      rw [show (∑ j : ZMod 4, (-1) ^ j.val * n (q j)) = n (q 0) - n (q 1) + n (q 2) - n (q 3) by
        change (∑ j : Fin 4, _) = _
        simp [Fin.sum_univ_four, ZMod.val, pow_succ, ← sub_eq_add_neg]
        rfl, e0, e1, e2, e3, e03, e12]
      ring
  refine ⟨n, hper, fun y => by simp only [n]; split_ifs <;> norm_num,
    AngleTorus.mk ((1 : Circle) * Circle.exp (1 / 4)) ((1 : Circle) * Circle.exp (-(1 / 4))),
    mem_source_of_small (AngleTorus.mk 1 1) (by norm_num) (by norm_num), ?_, if_pos ?_⟩
  · have e : ((1 : Circle) * Circle.exp (-(1 / 4))) = Circle.exp (2 * π - 1 / 4) := by
      rw [one_mul, sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul]
    rw [one_mul, e]
    exact solidTorus_off ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith⟩ (by linarith [Real.pi_gt_three])
  · change ((((1 : Circle) * Circle.exp (-(1 / 4))) : Circle) : ℂ).im < 0
    rw [one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

/-- A periodic domain may reach the puncture. -/
theorem exists_periodic_at_puncture : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) (n : H.Surface → ℤ),
    H.IsPeriodicDomain n ∧ ∃ y ∈ H.endChart.source, y ∉ H.alphaSet ∧ n y ≠ 0 := by
  obtain ⟨n, hn, -, y, hy, hoff, h1⟩ := solidTorus_periodic
  exact ⟨1, _, solidTorus, n, hn, y, hy, fun h => hoff (Or.inl h), by rw [h1]; norm_num⟩

/-- The solid torus is provincially admissible but not admissible. -/
theorem exists_provincial_not_admissible : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z), H.IsProvinciallyAdmissible ∧ ¬ H.IsAdmissible := by
  obtain ⟨n, hn, hpos, y, -, hoff, h1⟩ := solidTorus_periodic
  exact ⟨1, _, solidTorus, solidTorus_provinciallyAdmissible,
    fun h => one_ne_zero (h1.symm.trans (h n hn (fun y _ => hpos y) y hoff))⟩

/-- The uniform turn fits four equally spread ends. -/
theorem isTurn_uniform : AnalyticBorderedDiagram.IsTurn
    ![-(π / 4), -(3 * π / 4), -(5 * π / 4), -(7 * π / 4)] fun t => -(2 * π) * t := by
  refine ⟨by fun_prop, fun s _ t _ h => ?_, by simp, by simp, fun q => ?_⟩
  · change -(2 * π) * t < -(2 * π) * s
    nlinarith [Real.pi_pos]
  · fin_cases q <;> norm_num <;> ring

/-- The uniform turn fits one end at half a turn. -/
theorem isTurn_one : AnalyticBorderedDiagram.IsTurn (n := 1) (fun _ => -π)
    fun t => -(2 * π) * t := by
  refine ⟨by fun_prop, fun s _ t _ h => ?_, by simp, by simp, fun q => ?_⟩
  · change -(2 * π) * t < -(2 * π) * s
    nlinarith [Real.pi_pos]
  · fin_cases q
    norm_num
    ring

/-- A turn of the boundary circle, from the basepoint back to it, meets each direction at the
puncture exactly once. -/
theorem isTurn_bijOn {n : ℕ} {a : Fin n → ℝ} {turn : ℝ → ℝ}
    (h : AnalyticBorderedDiagram.IsTurn a turn) :
    BijOn turn (Icc 0 1) (Icc (-(2 * π)) 0) := by
  obtain ⟨hc, hs, h0, h1, -⟩ := h
  refine ⟨fun t ht => ⟨?_, ?_⟩, hs.injOn, ?_⟩
  · exact h1.symm.trans_le (hs.antitoneOn ht (right_mem_Icc.2 zero_le_one) ht.2)
  · exact (hs.antitoneOn (left_mem_Icc.2 zero_le_one) ht ht.1).trans_eq h0
  · have := intermediate_value_Icc' zero_le_one hc
    rwa [h0, h1] at this

/-! ### The ends at the puncture -/

/-- The points in the direction of the basepoint accumulate at the puncture. -/
theorem puncture_mem_closure_baseRay {k : ℕ} (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) : H.puncture ∈ closure H.baseRay := by
  obtain ⟨hp, h0, ht, -, -⟩ := H.endChart_spec
  have hmem : (0 : ℂ) ∈ H.endChart.target := by rw [← h0]; exact H.endChart.map_source hp
  have hc : ContinuousAt (fun r : ℝ => H.endChart.symm (r : ℂ)) 0 :=
    (H.endChart.continuousAt_symm (by simpa using hmem)).comp
      Complex.continuous_ofReal.continuousAt
  have he : H.endChart.symm ((0 : ℝ) : ℂ) = H.puncture := by
    rw [Complex.ofReal_zero, ← h0, H.endChart.left_inv hp]
  have hT : Tendsto (fun r : ℝ => H.endChart.symm (r : ℂ)) (𝓝[>] 0) (𝓝 H.puncture) :=
    he ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hT (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun r hr => ⟨r, hr, rfl⟩)

/-- No curve passes through the points in the direction of the basepoint. -/
theorem baseRay_disjoint {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z) :
    Disjoint H.baseRay (H.alphaSet ∪ H.betaSet) := by
  obtain ⟨hp, h0, ht, -, -⟩ := H.endChart_spec
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨r, hr, rfl⟩ h
  have hb : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
  have ht' : (r : ℂ) ∈ H.endChart.target := ht ▸ hb
  have hm := H.endChart.map_target ht'
  rcases h with ((h | h) | h) | h
  · have e := congrArg H.endChart (mem_singleton_iff.1 h)
    rw [H.endChart.right_inv ht', h0] at e
    exact hr.1.ne' (Complex.ofReal_eq_zero.1 e)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact Set.disjoint_left.1 (H.circle_spec.2.1 i).2 hi hm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases (H.arc_rays i _ hb).1 hi with e | ⟨q, -, e⟩
    · exact hr.1.ne' (Complex.ofReal_eq_zero.1 e)
    · rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le] at e
      have e1 : Complex.exp ((H.angle q : ℂ) * Complex.I) = 1 :=
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') (e.symm.trans (mul_one _).symm)
      have e2 : Circle.exp (H.angle q) = 1 := Circle.ext (by rw [Circle.coe_exp, e1]; rfl)
      obtain ⟨m, hm'⟩ := Circle.exp_eq_one.1 e2
      obtain ⟨h1, h2⟩ := H.angle_spec.2 q
      have h3 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
      have h4 : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have : -1 < m := by exact_mod_cast h3
      have : m < 0 := by exact_mod_cast h4
      omega
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact Set.disjoint_left.1 (H.circle_spec.1 j).2 hj hm

/-- The β-circles do not separate the surface: none of them bounds a disc in it. -/
theorem isConnected_compl_betaSet {k : ℕ} (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) : IsConnected H.betaSetᶜ := by
  have hs : H.baseRay ⊆ ({H.puncture} ∪ H.betaSet)ᶜ := fun y hy h =>
    Set.disjoint_left.1 (baseRay_disjoint Z H) hy (h.imp (fun h => Or.inl (Or.inl h)) id)
  refine H.connected.2.subset_closure (fun x hx h => hx (Or.inr h)) fun x hx => ?_
  by_cases hxp : x = H.puncture
  · rw [hxp]
    exact closure_mono hs (puncture_mem_closure_baseRay Z H)
  · exact subset_closure fun h => h.elim hxp hx

/-- The α-circles and the arcs do not separate the surface: none of the α-circles bounds a disc in
it, and no two of them are parallel. -/
theorem isConnected_compl_alphaSet {k : ℕ} (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) : IsConnected H.alphaSetᶜ :=
  H.connected.1

/-- A circle around a disc separates a surface, also when a closed set that misses one of its points
is taken out too. -/
theorem not_isConnected_compl_circle {X : Type*} [TopologicalSpace X] [T2Space X]
    {e : OpenPartialHomeomorph X ℂ} {r : ℝ} (hr : 0 < r) (he : Metric.closedBall 0 r ⊆ e.target)
    {C : Set X} (hC : IsClosed C) (hp : e.symm (r : ℂ) ∉ C) :
    ¬ IsConnected (C ∪ e.symm '' Metric.sphere 0 r)ᶜ := fun hcon => by
  have hr' : (r : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by simp [abs_of_pos hr]
  have hev : ∀ᶠ z in 𝓝 (r : ℂ), z ∈ e.target ∧ e.symm z ∈ Cᶜ :=
    inter_mem (e.open_target.mem_nhds (he hr'))
      (e.continuousAt_symm (he hr') (hC.isOpen_compl.mem_nhds hp))
  have hoff : ∀ z ∈ e.target, e.symm z ∈ Cᶜ → ‖z‖ ≠ r →
      e.symm z ∈ (C ∪ e.symm '' Metric.sphere 0 r)ᶜ := by
    rintro z hz hzC hzr (h | ⟨w, hw, h⟩)
    · exact hzC h
    · rw [e.symm.injOn (he (Metric.sphere_subset_closedBall hw)) hz h] at hw
      exact hzr (mem_sphere_zero_iff_norm.1 hw)
  have hline : Tendsto (fun t : ℝ => ((r + t : ℝ) : ℂ)) (𝓝 0) (𝓝 (r : ℂ)) := by
    have : Continuous fun t : ℝ => ((r + t : ℝ) : ℂ) := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hline.eventually hev)
  obtain ⟨s, hs0, hs⟩ := exists_between (lt_min hδ hr)
  have hsr := hs.trans_le (min_le_right _ _)
  have hd : |s| < δ := by rw [abs_of_pos hs0]; exact hs.trans_le (min_le_left _ _)
  obtain ⟨ht1, hN1⟩ := hball (y := s) (by rwa [Real.dist_0_eq_abs])
  obtain ⟨ht2, hN2⟩ := hball (y := -s) (by rwa [Real.dist_0_eq_abs, abs_neg])
  have hn1 : ‖((r + s : ℝ) : ℂ)‖ = r + s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn2 : ‖((r + -s : ℝ) : ℂ)‖ = r + -s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hD : IsOpen (e.symm '' Metric.ball 0 r) :=
    e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (Metric.ball_subset_closedBall.trans he)
  have hK : IsClosed (e.symm '' Metric.closedBall 0 r) :=
    ((isCompact_closedBall 0 _).image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed
  have hcover : (C ∪ e.symm '' Metric.sphere 0 r)ᶜ ⊆
      e.symm '' Metric.ball 0 r ∪ (e.symm '' Metric.closedBall 0 r)ᶜ := by
    intro q hq
    by_cases hqK : q ∈ e.symm '' Metric.closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hqK
      exact Or.inl ⟨z, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz)
        fun hz' => hq (Or.inr ⟨z, mem_sphere_zero_iff_norm.2 hz', rfl⟩)), rfl⟩
    · exact Or.inr hqK
  obtain ⟨q, -, hqD, hqK⟩ := hcon.isPreconnected _ _ hD hK.isOpen_compl hcover
    ⟨_, hoff _ ht2 hN2 (by rw [hn2]; linarith),
      mem_image_of_mem _ (mem_ball_zero_iff.2 (by rw [hn2]; linarith))⟩
    ⟨_, hoff _ ht1 hN1 (by rw [hn1]; linarith), by
      rintro ⟨w, hw, h3⟩
      have := mem_closedBall_zero_iff.1 hw
      rw [e.symm.injOn (he hw) ht1 h3, hn1] at this
      linarith⟩
  exact hqK (image_mono Metric.ball_subset_closedBall hqD)

/-- No α-circle bounds a disc. -/
theorem range_alpha_ne_circle {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (i : Fin H.alphaCount) (e : OpenPartialHomeomorph H.Surface ℂ) (r : ℝ) (hr : 0 < r)
    (he : Metric.closedBall 0 r ⊆ e.target) : range (H.alpha i) ≠ e.symm '' Metric.sphere 0 r := by
  intro h
  let C : Set H.Surface :=
    {H.puncture} ∪ (⋃ j ∈ {j | j ≠ i}, range (H.alpha j)) ∪ ⋃ j, range (H.arc j)
  have hC : IsClosed C := (isClosed_singleton.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (H.circle_spec.2.1 j).1.contMDiff.continuous).isClosed)).union
    (isClosed_iUnion_of_finite fun j => (isCompact_range (H.arc_spec.1 j).1.continuous).isClosed)
  have hp : e.symm (r : ℂ) ∈ range (H.alpha i) :=
    h ▸ mem_image_of_mem _ (by simp [abs_of_pos hr])
  refine not_isConnected_compl_circle hr he hC ?_ ?_
  · rintro ((h1 | h1) | h1)
    · exact disjoint_left.1 (H.circle_spec.2.1 i).2 hp (mem_singleton_iff.1 h1 ▸ H.endChart_spec.1)
    · obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (H.circle_spec.2.2.2 hj) h1 hp
    · obtain ⟨j, h1⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 ((H.arc_spec.1 j).2.2.2 i) h1 hp
  · rw [← h]
    refine (congrArg (fun S => IsConnected Sᶜ) (Set.ext fun q => ⟨?_, ?_⟩)).mpr H.connected.1
    · rintro (((h1 | h1) | h1) | h1)
      · exact Or.inl (Or.inl h1)
      · obtain ⟨j, -, h1⟩ := mem_iUnion₂.1 h1
        exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, h1⟩))
      · exact Or.inr h1
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, h1⟩))
    · rintro ((h1 | h1) | h1)
      · exact Or.inl (Or.inl (Or.inl h1))
      · obtain ⟨j, h1⟩ := mem_iUnion.1 h1
        by_cases hj : j = i
        · exact Or.inr (hj ▸ h1)
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, h1⟩)))
      · exact Or.inl (Or.inr h1)

/-- No β-circle bounds a disc. -/
theorem range_beta_ne_circle {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (i : Fin H.genus) (e : OpenPartialHomeomorph H.Surface ℂ) (r : ℝ) (hr : 0 < r)
    (he : Metric.closedBall 0 r ⊆ e.target) : range (H.beta i) ≠ e.symm '' Metric.sphere 0 r := by
  intro h
  let C : Set H.Surface := {H.puncture} ∪ ⋃ j ∈ {j | j ≠ i}, range (H.beta j)
  have hC : IsClosed C := isClosed_singleton.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (H.circle_spec.1 j).1.contMDiff.continuous).isClosed)
  have hp : e.symm (r : ℂ) ∈ range (H.beta i) :=
    h ▸ mem_image_of_mem _ (by simp [abs_of_pos hr])
  refine not_isConnected_compl_circle hr he hC ?_ ?_
  · rintro (h1 | h1)
    · exact disjoint_left.1 (H.circle_spec.1 i).2 hp (mem_singleton_iff.1 h1 ▸ H.endChart_spec.1)
    · obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (H.circle_spec.2.2.1 hj) h1 hp
  · rw [← h]
    refine (congrArg (fun S => IsConnected Sᶜ) (Set.ext fun q => ⟨?_, ?_⟩)).mpr H.connected.2
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · obtain ⟨j, -, h1⟩ := mem_iUnion₂.1 h1
        exact Or.inr (mem_iUnion.2 ⟨j, h1⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, h1⟩)
    · rintro (h1 | h1)
      · exact Or.inl (Or.inl h1)
      · obtain ⟨j, h1⟩ := mem_iUnion.1 h1
        by_cases hj : j = i
        · exact Or.inr (hj ▸ h1)
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, h1⟩))

/-- The curves cross transversely, so there are only finitely many crossings and generators. -/
theorem finite_crossings_and_generators {k : ℕ} (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) : (H.alphaSet ∩ H.betaSet).Finite ∧ Finite H.Generator :=
  ⟨finite_crossings H, finite_generators H⟩

/-- The chart at the puncture is one of the complex structure; so it keeps the orientation of the
surface, for which the ends of the arcs are numbered. -/
theorem endChart_mem_maximalAtlas {k : ℕ} (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) : H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface :=
  Gluing.endChart_mem_maximalAtlas H

/-- The first end leaves along the arc of the first point, here not that of the last point. -/
theorem exists_first_end : ∃ (Z : PointedMatchedCircle 1) (H : AnalyticBorderedDiagram Z),
    Z.matching 0 ≠ Z.matching 3 ∧
      H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((H.angle 0 : ℂ) * Complex.I)) ∈
        range (H.arc (Z.matching 0)) := by
  refine ⟨torusCircle, solidTorus, by decide, ?_⟩
  have hn : ‖((1 / 2 : ℝ) : ℂ) * Complex.exp ((solidTorus.angle 0 : ℂ) * Complex.I)‖ = 1 / 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; norm_num
  exact (solidTorus.arc_rays _ _ (mem_ball_zero_iff.2 (by rw [hn]; norm_num))).2
    (Or.inr ⟨0, rfl, by rw [hn]⟩)

/-- There is a diagram of the torus whose ends are those of a turn of the boundary circle. -/
theorem exists_isTurn : ∃ (Z : PointedMatchedCircle 1) (H : AnalyticBorderedDiagram Z)
    (turn : ℝ → ℝ), AnalyticBorderedDiagram.IsTurn H.angle turn :=
  ⟨_, solidTorus, _, isTurn_uniform⟩

/-- A generator occupies exactly `k` of the `2k` arcs. -/
theorem occupied_card {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (x : H.Generator) : (H.occupied x).card = k := by
  classical
  obtain ⟨hsub, hb, ha, hc⟩ := x.2
  choose pb hpb hpb' using hb
  choose pa hpa hpa' using ha
  have hocc : ∀ i : H.occupied x, (x.1 ∩ range (H.arc i)).Nonempty := fun i =>
    (Finset.mem_filter.1 i.2).2
  choose pc hpc using hocc
  let pac : Fin H.alphaCount ⊕ H.occupied x → H.Surface := Sum.elim pa pc
  have hne : ∀ a ∈ x.1, a ≠ H.puncture := fun a h => (hsub h).1.2
  have hbx : range pb = x.1 := by
    refine subset_antisymm (range_subset_iff.2 fun j => (hpb j).1) fun a h => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub h).2
    exact ⟨j, (hpb' j a ⟨h, hj⟩).symm⟩
  have hbi : Function.Injective pb := fun j j' e => by_contra fun h =>
    Set.disjoint_left.1 (H.circle_spec.2.2.1 h) (hpb j).2 (e ▸ (hpb j').2)
  have hax : range pac = x.1 := by
    refine subset_antisymm (range_subset_iff.2 ?_) fun a h => ?_
    · rintro (i | i)
      exacts [(hpa i).1, (hpc i).1]
    · rcases (hsub h).1.1 with (h' | h') | h'
      · exact absurd h' (hne a h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact ⟨.inl i, (hpa' i a ⟨h, hi⟩).symm⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        let i' : H.occupied x := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, h, hi⟩⟩⟩
        exact ⟨.inr i', hc i (hpc i') ⟨h, hi⟩⟩
  have hai : Function.Injective pac := by
    rintro (i | i) (i' | i') e
    · change pa i = pa i' at e
      exact congrArg Sum.inl (by_contra fun h =>
        Set.disjoint_left.1 (H.circle_spec.2.2.2 h) (hpa i).2 (e ▸ (hpa i').2))
    · change pa i = pc i' at e
      exact absurd (e ▸ (hpa i).2) (Set.disjoint_left.1 ((H.arc_spec.1 i').2.2.2 i) (hpc i').2)
    · change pc i = pa i' at e
      exact absurd (e ▸ (hpa i').2) (Set.disjoint_left.1 ((H.arc_spec.1 i).2.2.2 i') (hpc i).2)
    · change pc i = pc i' at e
      refine congrArg Sum.inr (Subtype.ext (by_contra fun h => hne _ (hpc i).1 ?_))
      exact (H.arc_spec.2 _ _ h).subset ⟨(hpc i).2, e ▸ (hpc i').2⟩
  have hcard := (Set.ncard_range_of_injective hbi).symm.trans
    ((congrArg Set.ncard (hbx.trans hax.symm)).trans (Set.ncard_range_of_injective hai))
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_coe] at hcard
  omega

/-! ### Periodic domains -/

/-- The zero function is a periodic domain, and so are negatives and differences. -/
theorem periodicDomain_group {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z) :
    H.IsPeriodicDomain (fun _ => 0) ∧ ∀ n m : H.Surface → ℤ, H.IsPeriodicDomain n →
      H.IsPeriodicDomain m → H.IsPeriodicDomain (fun y => -n y) ∧
        H.IsPeriodicDomain (fun y => n y - m y) := by
  refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩, fun n m hn hm => ?_⟩
  refine ⟨⟨fun x hx y hy => congrArg Neg.neg (hn.1 x hx y hy), fun y hy => by simp [hn.2.1 y hy],
      fun p hp c hc q hq => ?_⟩,
    ⟨fun x hx y hy => congrArg₂ (· - ·) (hn.1 x hx y hy) (hm.1 x hx y hy),
      fun y hy => by simp [hn.2.1 y hy, hm.2.1 y hy], fun p hp c hc q hq => ?_⟩⟩
  · simp only [mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
    exact hn.2.2 p hp c hc q hq
  · simp only [mul_sub, Finset.sum_sub_distrib, hn.2.2 p hp c hc q hq, hm.2.2 p hp c hc q hq,
      sub_zero]

/-- A function constant on the regions and zero at the basepoint need not be a periodic domain. -/
theorem exists_not_periodic : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z) (n : H.Surface → ℤ),
    (∀ x ∈ univ \ (H.alphaSet ∪ H.betaSet),
      ∀ y ∈ connectedComponentIn (univ \ (H.alphaSet ∪ H.betaSet)) x, n y = n x) ∧
    (∀ y ∈ H.baseRay, n y = 0) ∧ ¬ H.IsPeriodicDomain n := by
  obtain ⟨n, h⟩ := exists_triangle_function
  exact ⟨1, _, diagonalTorus, n, h⟩

/-- The solid torus with a diagonal meridian is admissible. -/
theorem exists_admissible_without_alpha : ∃ (Z : PointedMatchedCircle 1)
    (H : AnalyticBorderedDiagram Z), H.alphaCount = 0 ∧ H.IsAdmissible :=
  ⟨_, diagonalTorus, rfl, diagonalTorus_admissible⟩

/-- A provincially admissible diagram may have a periodic domain that vanishes at the puncture and
has a positive multiplicity: then another one is negative. -/
theorem exists_provincially_admissible_domain : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z), H.IsProvinciallyAdmissible ∧ ∃ n, H.IsPeriodicDomain n ∧
      (∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0) ∧ ∃ y ∉ H.alphaSet ∪ H.betaSet, n y = 1 :=
  ⟨0, _, doubleCrossing, doubleCrossing_provinciallyAdmissible, bigons, doubleCrossing_bigons.1,
    fun y hy => doubleCrossing_bigons.2.1 y hy.1, doubleCrossing_bigons.2.2⟩

/-- Without arcs there is one region at the puncture, that of the basepoint, so every periodic
domain vanishes there. -/
theorem eq_zero_at_puncture {Z : PointedMatchedCircle 0} (H : AnalyticBorderedDiagram Z)
    {n : H.Surface → ℤ} (hn : H.IsPeriodicDomain n) {y : H.Surface}
    (hy : y ∈ H.endChart.source \ H.alphaSet) : n y = 0 := by
  obtain ⟨-, h0, ht, -, -⟩ := H.endChart_spec
  let f : ℝ × ℝ → ℂ := fun x => x.1 * Complex.exp (x.2 * Complex.I)
  have hf : ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), f x ∈ H.endChart.target ∧ f x ≠ 0 := by
    rintro x ⟨hx, -⟩
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hx.1.ne') (Complex.exp_ne_zero _)⟩
    rw [ht, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx.1.le]
    exact hx.2
  have hsub : (fun x => H.endChart.symm (f x)) '' (Ioo (0 : ℝ) 1 ×ˢ univ) ⊆
      univ \ (H.alphaSet ∪ H.betaSet) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hf x hx
    have hm := H.endChart.map_target h1
    refine ⟨mem_univ _, ?_⟩
    rintro (((h | h) | h) | h)
    · have e := congrArg H.endChart (mem_singleton_iff.1 h)
      rw [H.endChart.right_inv h1, h0] at e
      exact h2 e
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (H.circle_spec.2.1 i).2 hi hm
    · exact (mem_iUnion.1 h).elim fun i => i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (H.circle_spec.1 j).2 hj hm
  have hc : IsPreconnected ((fun x => H.endChart.symm (f x)) '' (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image _
      (H.endChart.continuousOn_symm.comp (by fun_prop) fun x hx => (hf x hx).1)
  have hr : H.endChart.symm (f (1 / 2, 0)) ∈ H.baseRay :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [f]⟩
  have hy' : y ∈ (fun x => H.endChart.symm (f x)) '' (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    have h1 := H.endChart.map_source hy.1
    have h2 : H.endChart y ≠ 0 := fun h => hy.2 (Or.inl (Or.inl (by
      rw [mem_singleton_iff, ← H.endChart.left_inv hy.1, h, ← h0,
        H.endChart.left_inv H.endChart_spec.1])))
    rw [ht, mem_ball_zero_iff] at h1
    refine ⟨(‖H.endChart y‖, (H.endChart y).arg), ⟨⟨norm_pos_iff.2 h2, h1⟩, trivial⟩, ?_⟩
    simp only [f, Complex.norm_mul_exp_arg_mul_I, H.endChart.left_inv hy.1]
  have hr' : H.endChart.symm (f (1 / 2, 0)) ∈
      (fun x => H.endChart.symm (f x)) '' (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    ⟨_, ⟨⟨by norm_num, by norm_num⟩, trivial⟩, rfl⟩
  exact (hn.1 _ (hsub hr') y (hc.subset_connectedComponentIn hr' hsub hy')).trans (hn.2.1 _ hr)

/-- An admissible diagram may have a periodic domain that vanishes at the puncture and has a
positive multiplicity: then another one is negative. -/
theorem exists_admissible_domain : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z), H.IsAdmissible ∧ ∃ n, H.IsPeriodicDomain n ∧
      (∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0) ∧ ∃ y ∉ H.alphaSet ∪ H.betaSet, n y = 1 :=
  ⟨0, _, doubleCrossing, fun n hn => doubleCrossing_provinciallyAdmissible n hn fun _ =>
    eq_zero_at_puncture _ hn, bigons, doubleCrossing_bigons.1,
    fun y hy => doubleCrossing_bigons.2.1 y hy.1, doubleCrossing_bigons.2.2⟩

/-- The regions may be several. -/
theorem exists_disconnected_regions : ∃ (k : ℕ) (Z : PointedMatchedCircle k)
    (H : AnalyticBorderedDiagram Z), ¬ IsConnected (univ \ (H.alphaSet ∪ H.betaSet)) := by
  obtain ⟨n, hn, -, y, -, hy, h1⟩ := solidTorus_periodic
  refine ⟨1, _, solidTorus, fun h => ?_⟩
  have hr : solidTorus.endChart.symm ((1 / 4 : ℝ) : ℂ) ∈ solidTorus.baseRay :=
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have e := hn.1 y ⟨mem_univ y, hy⟩ _ (h.isPreconnected.subset_connectedComponentIn ⟨mem_univ y, hy⟩
    subset_rfl ⟨mem_univ _, Set.disjoint_left.1 (baseRay_disjoint _ _) hr⟩)
  rw [hn.2.1 _ hr, h1] at e
  exact zero_ne_one e

/-- The periodic domains of the solid torus are the multiples of one of them, as its second
homology relative to the boundary is infinite cyclic. -/
theorem exists_periodic_generator : ∃ (Z : PointedMatchedCircle 1)
    (H : AnalyticBorderedDiagram Z) (n₀ : H.Surface → ℤ),
    H.IsPeriodicDomain n₀ ∧ (∃ y ∉ H.alphaSet ∪ H.betaSet, n₀ y = 1) ∧
      ∀ n, H.IsPeriodicDomain n → ∃ a : ℤ, ∀ y ∉ H.alphaSet ∪ H.betaSet, n y = a * n₀ y := by
  obtain ⟨n₀, h₀, -, y₁, -, hy₁, h₁⟩ := solidTorus_periodic
  refine ⟨_, solidTorus, n₀, h₀, ⟨y₁, hy₁, h₁⟩, fun n hn => ⟨n y₁, fun y hy => ?_⟩⟩
  have hπ := Real.pi_gt_three
  let f : ℝ × ℝ → AngleTorus := fun t => AngleTorus.mk (Circle.exp t.1) (Circle.exp t.2)
  have hf : Continuous f := continuous_mk (Circle.exp.continuous.comp continuous_fst)
    (Circle.exp.continuous.comp continuous_snd)
  have hpos : ∀ y ∉ solidTorus.alphaSet ∪ solidTorus.betaSet,
      ∃ t ∈ Ioo 0 (2 * π) ×ˢ (Ioo 0 π ∪ Ioo π (2 * π)), f t = y := fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_angles y
    have ha0 : a ≠ 0 := fun h => hy (Or.inl (Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), Circle.exp b,
      by subst h; exact Prod.ext Circle.exp_zero.symm rfl⟩)))
    have hb0 : b ≠ 0 := fun h => hy (Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), Circle.exp a,
      by subst h; exact Prod.ext rfl Circle.exp_zero.symm⟩)))
    have hbπ : b ≠ π := fun h => hy (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), Circle.exp a,
      by subst h; rfl⟩))
    refine ⟨(a, b), ⟨⟨ha.1.lt_of_ne' ha0, ha.2⟩, ?_⟩, rfl⟩
    rcases lt_or_gt_of_ne hbπ with h | h
    · exact Or.inl ⟨hb.1.lt_of_ne' hb0, h⟩
    · exact Or.inr ⟨h, hb.2⟩
  have hsame : ∀ J, (J = Ioo 0 π ∨ J = Ioo π (2 * π)) → ∀ s ∈ Ioo 0 (2 * π) ×ˢ J,
      ∀ t ∈ Ioo 0 (2 * π) ×ˢ J, ∀ m, solidTorus.IsPeriodicDomain m → m (f s) = m (f t) := by
    intro J hJ s hs t ht m hm
    have hsub : f '' (Ioo 0 (2 * π) ×ˢ J) ⊆ univ \ (solidTorus.alphaSet ∪ solidTorus.betaSet) := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      rcases hJ with rfl | rfl
      · exact ⟨mem_univ _, solidTorus_off ha ⟨hb.1, by linarith [hb.2]⟩ hb.2.ne⟩
      · exact ⟨mem_univ _, solidTorus_off ha ⟨by linarith [hb.1], hb.2⟩ hb.1.ne'⟩
    have hc : IsPreconnected J := by rcases hJ with rfl | rfl <;> exact isPreconnected_Ioo
    exact hm.1 _ (hsub ⟨t, ht, rfl⟩) _ ((((isPreconnected_Ioo).prod hc).image f
      hf.continuousOn).subset_connectedComponentIn ⟨t, ht, rfl⟩ hsub ⟨s, hs, rfl⟩)
  have hlow : ∀ m, solidTorus.IsPeriodicDomain m → ∀ s ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 π, m (f s) = 0 := by
    intro m hm s hs
    let w : ℂ := rotation.symm ((1 / 4 : ℝ) : ℂ)
    have hw : w = ⟨√2 / 8, √2 / 8⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        ring
    have hs2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have hs2' : 0 < √2 := Real.sqrt_pos.2 two_pos
    have hw' : (w.re, w.im) ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 π := by
      rw [hw]
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩,
        ⟨by simp only; linarith, by simp only; linarith⟩⟩
    rw [hsame _ (Or.inl rfl) s hs _ hw' m hm]
    refine hm.2.1 _ ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    change AngleTorus.mk ((1 : Circle) * Circle.exp w.re) ((1 : Circle) * Circle.exp w.im) = _
    rw [one_mul, one_mul]
  obtain ⟨t, ⟨hta, htb⟩, rfl⟩ := hpos y hy
  obtain ⟨t₁, ⟨hta₁, htb₁⟩, rfl⟩ := hpos y₁ hy₁
  rcases htb₁ with h | h
  · exact absurd ((hlow n₀ h₀ t₁ ⟨hta₁, h⟩).symm.trans h₁) zero_ne_one
  rcases htb with h' | h'
  · rw [hlow n hn t ⟨hta, h'⟩, hlow n₀ h₀ t ⟨hta, h'⟩, mul_zero]
  · rw [hsame _ (Or.inr rfl) t ⟨hta, h'⟩ t₁ ⟨hta₁, h⟩ n hn,
      hsame _ (Or.inr rfl) t ⟨hta, h'⟩ t₁ ⟨hta₁, h⟩ n₀ h₀, h₁, mul_one]

/-- The zero function is a periodic domain, a non-zero constant is not. -/
theorem periodicDomain_constant (n : ℤ) : crossing.IsPeriodicDomain (fun _ => n) ↔ n = 0 := by
  refine ⟨fun h => h.2.1 _ ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rintro rfl
  exact ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩

/-- The genus is at least that of the boundary and counts the circles `β`. -/
theorem genus_values : solidTorus.genus = 1 ∧ crossing.genus = 1 ∧ parallel.genus = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The genus is that of the surface: it is a sphere in genus zero. -/
theorem genus_zero_surface {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (h : H.genus = 0) :
    Nonempty (H.Surface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := H.genus_spec
  rw [show k + H.alphaCount = 0 from h] at e
  exact Manifold3.nonempty_homeomorph_frontier_handlebody_zero.map e.trans

/-- A marked point lies on the core of the handle of its pair. -/
theorem markedPoint_mem_handleCore {k : ℕ} (Z : PointedMatchedCircle k) (q : Fin (4 * k)) :
    PointedMatchedCircle.Surface.markedCircle Z (((q : ℝ) + 1 / 2) / (4 * k)) ∈
      PointedMatchedCircle.Surface.handleCore Z (Z.matching q) :=
  ⟨q, 1 / 2, rfl, ⟨le_rfl, by norm_num⟩, rfl⟩

/-! ### The three-ball -/

open Canon.Models.RiemannSphereOnePoint BorderedFloer.BallModel BorderedFloer.BorderedManifoldTest
  BorderedFloer.DiagramModels Module Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The diagram of genus zero: the sphere, the puncture at infinity. -/
noncomputable def sphereDiagram : AnalyticBorderedDiagram PointedMatchedCircleTest.sphere where
  Surface := OnePoint ℂ
  alphaCount := 0
  genus_spec := sphere_genus_zero
  puncture := OnePoint.infty
  endChart := discChart chartInfty
  endChart_spec := sphere_endChart_spec
  angle q := q.elim0
  angle_spec := ⟨fun q => q.elim0, fun q => q.elim0⟩
  beta j := j.elim0
  alpha i := i.elim0
  arc i := i.elim0
  circle_spec := ⟨fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  arc_spec := ⟨fun i => i.elim0, fun i => i.elim0⟩
  arc_rays i := i.elim0
  transverse := ⟨fun i => i.elim0, fun i => i.elim0⟩
  connected := by constructor <;> simp [isConnected_compl_infty]

/-- The plane inside three-space. -/
noncomputable def planeMap : ℂ →L[ℝ] E3 :=
  ⟨{ toFun := fun z => vec 0 z.re z.im
     map_add' := fun z w => by ext i; fin_cases i <;> simp [vec]
     map_smul' := fun c z => by ext i; fin_cases i <;> simp [vec] },
    (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)⟩

/-- The value of the plane map. -/
theorem planeMap_apply (z : ℂ) : planeMap z = vec 0 z.re z.im := rfl

/-- The inclusion of the diagram as the equatorial disc. -/
noncomputable def equatorMap (x : OnePoint ℂ) : ClosedBall 3 :=
  x.elim (capPoint ((1 / 2 : ℝ) : ℂ)) fun z => ballPoint (planeMap z)

/-- The first coordinate on the open ball. -/
theorem ballPoint_zero (w : E3) : (ballPoint w).val 0 = factor w * w 0 := rfl

/-- The equatorial disc. -/
theorem equator_eq :
    equatorMap '' {OnePoint.infty}ᶜ ∪ (range fun t => ballBoundary
        (PointedMatchedCircle.Surface.markedCircle PointedMatchedCircleTest.sphere t)) =
      {x : ClosedBall 3 | x.val 0 = 0} := by
  ext x
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨t, rfl⟩)
    · induction p using OnePoint.rec with
      | infty => exact absurd rfl hp
      | coe z =>
        change (ballPoint (planeMap z)).val 0 = 0
        simp [ballPoint_zero, planeMap_apply]
    · simp only [PointedMatchedCircle.Surface.markedCircle, ballBoundary_polar
        (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1), mem_ofPred_eq]
      have h : ‖(((1 / 2 : ℝ) : ℂ)) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
        norm_num
      exact le_antisymm ((capVec_zero_nonpos_iff _).2 h.ge) ((capVec_zero_nonneg_iff _).2 h.le)
  · intro h0
    change x.val 0 = 0 at h0
    rcases (ClosedBall.norm_val_le x).lt_or_eq with h | h
    · let w : E3 := (Real.sqrt (1 - ‖x.val‖ ^ 2))⁻¹ • x.val
      refine Or.inl ⟨((⟨w 1, w 2⟩ : ℂ) : OnePoint ℂ), OnePoint.coe_ne_infty _, ?_⟩
      change ballPoint (planeMap ⟨w 1, w 2⟩) = x
      rw [show planeMap ⟨w 1, w 2⟩ = w by
        ext i; fin_cases i <;> simp [planeMap_apply, vec, w, h0]]
      exact ballPoint_grow h
    · obtain ⟨z, hz, e⟩ := exists_capVec_eq h
      have hr : ‖z‖ = 1 / 2 :=
        le_antisymm ((capVec_zero_nonneg_iff z).1 (e ▸ h0.ge)) ((capVec_zero_nonpos_iff z).1 (e ▸ h0.le))
      refine Or.inr ⟨Complex.arg z / (2 * π), ?_⟩
      simp only [PointedMatchedCircle.Surface.markedCircle, ballBoundary_polar
        (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
      rw [show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by field_simp, ← hr,
        Complex.norm_mul_exp_arg_mul_I]
      exact ClosedBall.ext e

/-- The two pieces of the boundary sphere. -/
theorem sphere_pieces :
    {x : ClosedBall 3 | 0 ≤ (-1 : ℝ) * x.val 0} ∩ range ballBoundary =
        ballBoundary '' PointedMatchedCircle.Surface.markedComplement PointedMatchedCircleTest.sphere ∧
      {x : ClosedBall 3 | 0 ≤ (1 : ℝ) * x.val 0} ∩ range ballBoundary =
        ballBoundary '' PointedMatchedCircle.Surface.markedDisc PointedMatchedCircleTest.sphere := by
  have key : ∀ (J : Set ℝ), J ⊆ Icc (0 : ℝ) 1 → ∀ x, x ∈ ballBoundary ''
      {y | ∃ r t, r ∈ J ∧ y = PointedMatchedCircle.Surface.polar PointedMatchedCircleTest.sphere r t} ↔
      ∃ z : ℂ, ‖z‖ ∈ J ∧ capPoint z = x := by
    intro J hJ x
    constructor
    · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
      refine ⟨_, ?_, (ballBoundary_polar (hJ hr) t).symm⟩
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (hJ hr).1]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨_, ⟨‖z‖, Complex.arg z / (2 * π), hz, rfl⟩, ?_⟩
      rw [ballBoundary_polar (hJ hz), show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by
        field_simp, Complex.norm_mul_exp_arg_mul_I]
  have hrange : ∀ x, x ∈ range ballBoundary ↔ ∃ z : ℂ, ‖z‖ ≤ 1 ∧ capPoint z = x := fun x => by
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Quot.ind with
      | mk u => exact ⟨u, mem_closedBall_zero_iff.1 u.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨PointedMatchedCircle.Surface.mk (discPoint z hz), rfl⟩
  constructor
  · ext x
    rw [mem_inter_iff, hrange, PointedMatchedCircle.Surface.markedComplement,
      key _ (Icc_subset_Icc (by norm_num) le_rfl)]
    constructor
    · rintro ⟨h0, z, hz, rfl⟩
      have h0' : 0 ≤ (-1 : ℝ) * capVec z 0 := h0
      exact ⟨z, ⟨(capVec_zero_nonpos_iff z).1 (by linarith), hz⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, z, hz.2, rfl⟩
      change 0 ≤ (-1 : ℝ) * capVec z 0
      linarith [(capVec_zero_nonpos_iff z).2 hz.1]
  · ext x
    rw [mem_inter_iff, hrange, PointedMatchedCircle.Surface.markedDisc,
      key _ (Icc_subset_Icc le_rfl (by norm_num))]
    constructor
    · rintro ⟨h0, z, hz, rfl⟩
      have h0' : 0 ≤ (1 : ℝ) * capVec z 0 := h0
      exact ⟨z, ⟨norm_nonneg z, (capVec_zero_nonneg_iff z).1 (by linarith)⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, z, le_trans hz.2 (by norm_num), rfl⟩
      change 0 ≤ (1 : ℝ) * capVec z 0
      linarith [(capVec_zero_nonneg_iff z).2 hz.2]

/-- Near a point of the plane the inclusion is the parametrisation of the open ball. -/
theorem equatorMap_eventuallyEq (z : ℂ) :
    equatorMap =ᶠ[𝓝 (z : OnePoint ℂ)] fun x => ballPoint (planeMap (chartZero x)) := by
  filter_upwards [OnePoint.isOpen_range_coe.mem_nhds (mem_range_self z)] with x hx
  obtain ⟨y, rfl⟩ := hx
  rw [chartZero_coe]
  rfl

/-- A map that factors through the plane near a finite point of the sphere is smooth there, with
the differential of that factorisation. -/
theorem smooth_through_plane {f : E3 → ClosedBall 3} (hf : ContMDiff 𝓘(ℝ, E3) (𝓡∂ 3) ∞ f)
    {e : OnePoint ℂ → ClosedBall 3} (z : ℂ)
    (he : e =ᶠ[𝓝 (z : OnePoint ℂ)] fun x => f (planeMap (chartZero x))) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e (z : OnePoint ℂ) ∧ ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e (z : OnePoint ℂ) v : E3) =
        mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) f (planeMap z) (planeMap v) := by
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartZero : OnePoint ℂ → ℂ) (z : OnePoint ℂ) :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := (z : OnePoint ℂ))
  have hp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun x => planeMap (chartZero x))
      (z : OnePoint ℂ) := planeMap.contMDiff.contMDiffAt.comp _ hc
  refine ⟨((hf _).comp _ hp).congr_of_eventuallyEq he,
    fun v => ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartZero : OnePoint ℂ → ℂ) (z : OnePoint ℂ) =
      ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, ℂ)) (x := (z : OnePoint ℂ))
  have h2 := ((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (z : OnePoint ℂ) ((planeMap.hasMFDerivAt (x := chartZero (z : OnePoint ℂ))).comp _
      (hd ▸ (hc.mdifferentiableAt (by simp)).hasMFDerivAt))
  rw [he.mfderiv_eq]
  change (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (f ∘ planeMap ∘ chartZero) (z : OnePoint ℂ) v : E3) = _
  rw [h2.mfderiv]
  change (mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) f (planeMap (chartZero (z : OnePoint ℂ))) (planeMap v) : E3) = _
  rw [chartZero_coe]

/-- The inclusion is smooth off infinity and its differential is that of the parametrisation. -/
theorem equatorMap_smooth (z : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ equatorMap (z : OnePoint ℂ) ∧ ∀ v : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) equatorMap (z : OnePoint ℂ) v : E3) =
        mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) ballPoint (planeMap z) (planeMap v) :=
  smooth_through_plane contMDiff_ballPoint z (equatorMap_eventuallyEq z)

/-- A line in three-space gives a curve in the ball with the image velocity. -/
theorem velocity_line {f : E3 → ClosedBall 3} (hf : ContMDiff 𝓘(ℝ, E3) (𝓡∂ 3) ∞ f) (w u : E3) :
    MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) (fun t : ℝ => f (w + t • u)) 0 ∧
      (mfderiv 𝓘(ℝ) (𝓡∂ 3) (fun t : ℝ => f (w + t • u)) 0 (1 : ℝ) : E3) =
        mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) f w u := by
  have hl : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add w
  have hb : MDifferentiableAt 𝓘(ℝ, E3) (𝓡∂ 3) f ((fun t : ℝ => w + t • u) 0) :=
    (hf _).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E3) (fun t : ℝ => w + t • u) 0 :=
    hl.differentiableAt.mdifferentiableAt
  refine ⟨hb.comp 0 hm, ?_⟩
  have h := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hb hm)
  refine h.trans ?_
  change (mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) f (w + (0 : ℝ) • u)
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, E3) (fun t : ℝ => w + t • u) 0 (1 : ℝ)) : E3) = _
  rw [zero_smul, add_zero, mfderiv_eq_fderiv]
  exact congrArg _ hl.deriv

/-- Three vectors of positive determinant are the images of a positive basis. -/
theorem exists_basis_of_det_pos (x : ClosedBall 3) {w : Fin 3 → E3}
    (hw : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w) :
    ∃ b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡∂ 3) x),
      b.orientation = (ClosedBall.orientation 3).toFun x ∧
      ∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
        (ClosedBall.derivEquiv x).symm (w i) := by
  obtain ⟨hli, hsp⟩ := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).2
    (isUnit_iff_ne_zero.2 hw.ne')
  let b : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡∂ 3) x) :=
    ((Basis.mk hli hsp.ge).reindex (finCongr finrank_euclideanSpace_fin.symm)).map
      (ClosedBall.derivEquiv x).symm.toLinearEquiv
  have hb : ∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
      (ClosedBall.derivEquiv x).symm (w i) := fun i => by
    change (ClosedBall.derivEquiv x).symm ((Basis.mk hli hsp.ge).reindex _
      (finCongr finrank_euclideanSpace_fin.symm i)) = _
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.mk_apply]
  refine ⟨b, (ClosedBall.orientation_eq_iff_det_pos x b).2 ?_, hb⟩
  convert hw using 2
  funext i
  exact (congrArg _ (hb i)).trans ((ClosedBall.derivEquiv x).apply_symm_apply (w i))

/-- The equatorial disc, followed by an upward vector, is positively oriented. -/
theorem sphereDiagram_cooriented :
    sphereDiagram.IsCooriented (ClosedBall.orientation 3) equatorMap
      {x : ClosedBall 3 | 0 ≤ (1 : ℝ) * x.val 0} := by
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z =>
    let w : E3 := planeMap z
    let f : ℝ := factor w
    let img : Fin 3 → E3 := fun i => f • ((EuclideanSpace.single i 1 : E3) -
      (f ^ 2 * inner ℝ w (EuclideanSpace.single i 1)) • w)
    let dirs : Fin 3 → E3 := ![img 1, img 2, img 0]
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det dirs := by
      have hf : f ^ 2 * (1 + (z.re ^ 2 + z.im ^ 2)) = 1 := by
        have hp : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
        have : f ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ := by
          simp only [f, factor, inv_pow, Real.sq_sqrt hp.le]
        rw [this, norm_sq_eq]
        simp only [w, planeMap_apply, vec_apply]
        field_simp
        ring
      have hval : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det dirs =
          f ^ 3 * (1 - f ^ 2 * (z.re ^ 2 + z.im ^ 2)) := by
        rw [Basis.det_apply, Matrix.det_fin_three]
        simp [Basis.toMatrix_apply, dirs, img, w, planeMap_apply, vec,
          EuclideanSpace.inner_single_right]
        ring
      have hfp : 0 < f := factor_pos w
      rw [hval]
      exact mul_pos (pow_pos hfp 3) (by nlinarith)
    obtain ⟨b, hbo, hb⟩ := exists_basis_of_det_pos (equatorMap (z : OnePoint ℂ)) hdet
    have key : ∀ v : E3, (mfderiv 𝓘(ℝ, E3) (𝓡∂ 3) ballPoint w v : E3) =
        (ClosedBall.derivEquiv (ballPoint w)).symm
          (f • (v - (f ^ 2 * inner ℝ w v) • w)) := fun v => by
      refine ((ClosedBall.derivEquiv (ballPoint w)).eq_symm_apply).2 ?_
      exact mvfderiv_val_mfderiv_ballPoint w v
    refine ⟨fun t => ballPoint (w + t • EuclideanSpace.single 0 1), b, ?_⟩
    intro c
    obtain ⟨hγ, hγd⟩ := velocity_line contMDiff_ballPoint w (EuclideanSpace.single 0 1)
    refine ⟨?_, ?_, hγ, ?_, ?_, ?_, hbo⟩
    · change ballPoint (w + (0 : ℝ) • EuclideanSpace.single 0 1) = ballPoint w
      simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 ≤ (1 : ℝ) * (ballPoint (w + t • EuclideanSpace.single 0 1)).val 0
      rw [ballPoint_zero]
      have : 0 ≤ (w + t • (EuclideanSpace.single 0 1 : E3)) 0 := by
        simpa [w, planeMap_apply, vec] using le_of_lt (show (0 : ℝ) < t from ht)
      nlinarith [mul_nonneg (factor_pos (w + t • EuclideanSpace.single 0 1)).le this]
    · exact (hb 2).trans ((key (EuclideanSpace.single 0 1)).symm.trans hγd.symm)
    · refine ((hb 0).trans (key (EuclideanSpace.single 1 1)).symm).trans ?_
      refine Eq.trans ?_ ((equatorMap_smooth z).2 1).symm
      rw [show planeMap 1 = EuclideanSpace.single 1 1 by
        ext i; fin_cases i <;> simp [planeMap_apply, vec]]
    · refine ((hb 1).trans (key (EuclideanSpace.single 2 1)).symm).trans ?_
      refine Eq.trans ?_ ((equatorMap_smooth z).2 Complex.I).symm
      rw [show planeMap Complex.I = EuclideanSpace.single 2 1 by
        ext i; fin_cases i <;> simp [planeMap_apply, vec]]

/-- With the opposite orientation the same data are not cooriented. -/
theorem sphereDiagram_not_cooriented_neg :
    ¬ sphereDiagram.IsCooriented (-(ClosedBall.orientation 3)) equatorMap
      {x : ClosedBall 3 | 0 ≤ (1 : ℝ) * x.val 0} := by
  intro h
  obtain ⟨γ, b, h0, hev, hγ, h2, h0', h1', ho⟩ := h (((0 : ℂ) : OnePoint ℂ)) (OnePoint.coe_ne_infty 0)
  have hp : equatorMap ((0 : ℂ) : OnePoint ℂ) = ballPoint 0 := by
    change ballPoint (planeMap 0) = _
    rw [map_zero]
  have hval : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) (ClosedBall.val : ClosedBall 3 → E3) (γ 0) :=
    (ClosedBall.contMDiff_val (γ 0)).mdifferentiableAt (by simp)
  have hg : HasDerivAt (fun t => (γ t).val 0)
      ((mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (γ 0)
        (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ))) 0) 0 := by
    let L : ℝ →L[ℝ] E3 := (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (ClosedBall.val : ClosedBall 3 → E3) (γ 0)).comp
      (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0)
    have hc : HasFDerivAt (fun t => (γ t).val) L 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hval.hasMFDerivAt.comp (0 : ℝ) hγ.hasMFDerivAt)
    exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      hc.hasDerivAt
  have hg0 : (γ 0).val 0 = 0 := by simp [h0, hp, ballPoint_zero]
  have hnonneg : 0 ≤ (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (γ 0)
      (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ))) 0 := by
    refine ge_of_tendsto (hg.tendsto_slope.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) fun t ht => (ne_of_gt (mem_Ioi.1 ht) : t ≠ 0))) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field, hg0, sub_zero, sub_zero]
    exact div_nonneg (by simpa using ht) (le_of_lt ht')
  have hne : b.orientation ≠ (ClosedBall.orientation 3).toFun (equatorMap ((0 : ℂ) : OnePoint ℂ)) := by
    rw [ho]
    exact fun e => Module.Ray.ne_neg_self _ e.symm
  refine hne ((ClosedBall.orientation_eq_iff_det_pos (equatorMap ((0 : ℂ) : OnePoint ℂ)) b).2 (lt_of_le_of_ne ?_ ?_))
  · have e0 : mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (equatorMap ((0 : ℂ) : OnePoint ℂ))
        (b (finCongr finrank_euclideanSpace_fin.symm 0)) = EuclideanSpace.single 1 1 := by
      refine (congrArg _ (h0'.trans ((equatorMap_smooth 0).2 1))).trans ?_
      refine (mvfderiv_val_mfderiv_ballPoint (planeMap 0) (planeMap 1)).trans ?_
      ext i; fin_cases i <;> simp [planeMap_apply, vec, factor]
    have e1 : mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (equatorMap ((0 : ℂ) : OnePoint ℂ))
        (b (finCongr finrank_euclideanSpace_fin.symm 1)) = EuclideanSpace.single 2 1 := by
      refine (congrArg _ (h1'.trans ((equatorMap_smooth 0).2 Complex.I))).trans ?_
      refine (mvfderiv_val_mfderiv_ballPoint (planeMap 0) (planeMap Complex.I)).trans ?_
      ext i; fin_cases i <;> simp [planeMap_apply, vec, factor]
    have e2 : mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (equatorMap ((0 : ℂ) : OnePoint ℂ))
        (b (finCongr finrank_euclideanSpace_fin.symm 2)) =
        mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3) (equatorMap ((0 : ℂ) : OnePoint ℂ))
          (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ)) := congrArg _ h2
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, e0, e1, e2]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      PiLp.single_apply]
    norm_num [Fin.ext_iff]
    rw [h0] at hnonneg
    exact hnonneg
  · intro hd
    have hb := (Basis.isUnit_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((b.map (ClosedBall.derivEquiv (equatorMap ((0 : ℂ) : OnePoint ℂ))).toLinearEquiv).reindex
        (finCongr finrank_euclideanSpace_fin))).ne_zero
    refine hb (Eq.trans ?_ hd.symm)
    congr 1
    funext i
    rw [Basis.reindex_apply]
    rfl

/-- Coorientation tells the two orientations apart. -/
theorem exists_cooriented_pair : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (e : H.Surface → Y) (Hβ : Set Y),
    H.IsCooriented o e Hβ ∧ ¬ H.IsCooriented (-o) e Hβ :=
  ⟨0, _, sphereDiagram, ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, _, sphereDiagram_cooriented, sphereDiagram_not_cooriented_neg⟩

/-- The diagram of genus zero represents the closed three-ball. -/
theorem sphereDiagram_represents_ball :
    sphereDiagram.Represents (ClosedBall.orientation 3) ballBoundary := by
  obtain ⟨hA, hB⟩ := sphere_pieces
  have hS := equator_eq
  refine ⟨isBorderedManifold_ball, equatorMap, {x | 0 ≤ (-1 : ℝ) * x.val 0},
    {x | 0 ≤ (1 : ℝ) * x.val 0}, fun t => -(2 * π) * t, ?_⟩
  intro S disc outside
  have hS' : S = {x : ClosedBall 3 | x.val 0 = 0} := hS
  refine ⟨fun x hx => ?_, ?_, ⟨by fun_prop, fun s _ t _ h => ?_, by simp, by simp, fun q => q.elim0⟩,
    ?_, ?_, ?_, ⟨hA, hB⟩, ?_, ?_, fun j => j.elim0, fun i => i.elim0, fun i => i.elim0,
    sphereDiagram_cooriented⟩
  · induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      refine ⟨(ClosedBall.isInteriorPoint_iff _).2 (norm_shrink_lt _), (equatorMap_smooth z).1,
        fun v v' h => ?_⟩
      have h := ((equatorMap_smooth z).2 v).symm.trans (h.trans ((equatorMap_smooth z).2 v'))
      have h' := congrArg (fun u : E3 => mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → E3)
        (ballPoint (planeMap z)) u) h
      simp only [mvfderiv_val_mfderiv_ballPoint] at h'
      have e := smul_right_injective _ (factor_pos (planeMap z)).ne' h'
      set w := planeMap z
      have hi := congrArg (fun u : E3 => inner ℝ w u) e
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hi
      have hf : factor w ^ 2 * ‖w‖ ^ 2 < 1 := by
        have := norm_shrink_lt w
        rw [shrink, norm_smul, Real.norm_of_nonneg (factor_pos w).le] at this
        nlinarith [mul_nonneg (factor_pos w).le (norm_nonneg w)]
      have hvv : inner ℝ w (planeMap v) = inner ℝ w (planeMap v') := by
        have : (inner ℝ w (planeMap v) - inner ℝ w (planeMap v')) *
            (1 - factor w ^ 2 * ‖w‖ ^ 2) = 0 := by linear_combination hi
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
      rw [hvv, sub_left_inj] at e
      exact Complex.ext (congrArg (fun u : E3 => u 1) e) (congrArg (fun u : E3 => u 2) e)
  · have hL : Topology.IsEmbedding planeMap :=
      (planeMap.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2
        fun a b h => Complex.ext (by simpa [planeMap_apply] using congrArg (fun u : E3 => u 1) h)
          (by simpa [planeMap_apply] using congrArg (fun u : E3 => u 2) h))).isEmbedding
    have hc : Topology.IsEmbedding (({OnePoint.infty}ᶜ : Set (OnePoint ℂ)).domRestrict chartZero) := by
      have := chartZero.isEmbedding_restrict
      rw [chartZero_source, ← OnePoint.compl_infty] at this
      exact this
    change Topology.IsEmbedding (({OnePoint.infty}ᶜ : Set (OnePoint ℂ)).domRestrict equatorMap)
    convert isEmbedding_ballPoint.comp (hL.comp hc) using 1
    funext x
    obtain ⟨x, hx⟩ := x
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      change ballPoint (planeMap z) = ballPoint (planeMap (chartZero (z : OnePoint ℂ)))
      rw [chartZero_coe]
  · change -(2 * π) * t < -(2 * π) * s
    nlinarith [Real.pi_pos]
  · let G : ℝ × ℝ → ClosedBall 3 := fun v => ClosedBall.mk
      (vec 0 (Real.cos (2 * π * v.1) / Real.sqrt (1 + v.2 ^ 2))
        (Real.sin (2 * π * v.1) / Real.sqrt (1 + v.2 ^ 2))) (by
        have hp : (0 : ℝ) < 1 + v.2 ^ 2 := by positivity
        refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
        rw [norm_sq_eq]
        simp only [vec_apply, div_pow, Real.sq_sqrt hp.le]
        rw [zero_pow two_ne_zero, zero_add, ← add_div, div_le_one hp, Real.cos_sq_add_sin_sq]
        nlinarith [sq_nonneg v.2])
    have hG : Continuous G := by
      refine Continuous.subtype_mk ?_ _
      refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      all_goals exact Continuous.div (by fun_prop) (by fun_prop) fun v => by positivity
    refine hG.continuousOn.congr fun v hv => ?_
    obtain ⟨⟨t, r⟩, rfl⟩ : ∃ u, u = v := ⟨v, rfl⟩
    dsimp only
    split_ifs with hr
    · subst hr
      simp only [PointedMatchedCircle.Surface.markedCircle, ballBoundary_polar
        (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1), G]
      refine ClosedBall.ext ?_
      have hn : ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; norm_num
      change capVec _ = vec _ _ _
      simp only [capVec, den, hn, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ext i
      fin_cases i <;> simp [vec] <;> ring
    · have hr0 : 0 < r := lt_of_le_of_ne hv.2.1 (Ne.symm hr)
      have hs : sphereDiagram.endChart.symm
          ((r : ℂ) * Complex.exp (((-(2 * π) * t : ℝ) : ℂ) * Complex.I)) =
          ((((r : ℂ) * Complex.exp (((-(2 * π) * t : ℝ) : ℂ) * Complex.I))⁻¹ : ℂ) : OnePoint ℂ) := by
        change chartInfty.symm _ = _
        rw [chartInfty_symm_apply]
        exact sphereInv_coe_of_ne (mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _))
      rw [hs, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← neg_mul, ← Complex.ofReal_neg,
        show -(-(2 * π) * t) = 2 * π * t by ring]
      change ballPoint (planeMap _) = _
      have hf : factor (planeMap (((r⁻¹ : ℝ) : ℂ) *
          Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I))) = r / Real.sqrt (1 + r ^ 2) := by
        have hp : (0 : ℝ) < 1 + r ^ 2 := by positivity
        rw [factor, norm_sq_eq]
        simp only [planeMap_apply, vec_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_pow]
        rw [zero_pow two_ne_zero, zero_add, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
          show 1 + r⁻¹ ^ 2 = (1 + r ^ 2) / r ^ 2 by field_simp; ring,
          Real.sqrt_div hp.le, Real.sqrt_sq hr0.le, inv_div]
      refine ClosedBall.ext ?_
      change factor _ • planeMap _ = vec _ _ _
      rw [hf]
      ext i
      fin_cases i <;> simp [planeMap_apply, vec,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_inv,
        -Complex.ofReal_mul] <;> field_simp
  · refine eq_univ_of_forall fun x => ?_
    rcases le_total 0 (x.val 0) with h | h
    · exact Or.inr (show 0 ≤ (1 : ℝ) * x.val 0 by linarith)
    · exact Or.inl (show 0 ≤ (-1 : ℝ) * x.val 0 by linarith)
  · rw [hS']
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨a, b⟩; linarith
    · intro h; rw [h]; simp
  · obtain ⟨f, hf⟩ := exists_half_homeomorph 1 (by norm_num)
    refine ⟨f, fun y => (?_ : _ ↔ _).trans (hf y)⟩
    have hy : 0 ≤ (1 : ℝ) * (y : ClosedBall 3).val 0 := y.2
    change (y : ClosedBall 3) ∈ S ∪ disc ↔ _
    rw [hS', show disc = {x : ClosedBall 3 | 0 ≤ (1 : ℝ) * x.val 0} ∩ range ballBoundary from hB.symm,
      ballBoundary_spec.2, ClosedBall.boundary_eq]
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, hy, true_and]
  · obtain ⟨f, hf⟩ := exists_half_homeomorph (-1) (by norm_num)
    refine ⟨f, fun y => (?_ : _ ↔ _).trans (hf y)⟩
    have hy : 0 ≤ (-1 : ℝ) * (y : ClosedBall 3).val 0 := y.2
    change (y : ClosedBall 3) ∈ S ∪ outside ↔ _
    rw [hS', show outside = {x : ClosedBall 3 | 0 ≤ (-1 : ℝ) * x.val 0} ∩ range ballBoundary from
      hA.symm, ballBoundary_spec.2, ClosedBall.boundary_eq]
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, hy, true_and]

section Crossing

open Manifold CliffordBall

/-- The torus in the ball, followed by a vector into the upper piece, is positively oriented. -/
theorem crossing_cooriented :
    crossing.IsCooriented (ClosedBall.orientation 3) torusPoint upper := by
  intro q hq
  have hX : nearMap q 0 = spacePoint (-(q.1 : ℂ)) (-(q.2 : ℂ)) := by simp [nearMap]
  have hs := (torusPoint_smooth hq).2
  have hup := eventually_mem_upper hq
  rw [hX] at hs hup
  set w := spacePoint (-(q.1 : ℂ)) (-(q.2 : ℂ)) with hw
  obtain ⟨b, hbo, hb⟩ := exists_basis_of_det_pos (torusPoint q)
    (det_shrink_pos w (det_velocity_pos hq))
  have hsymm : ∀ {v u : E3}, ClosedBall.derivEquiv (torusPoint q) v = u →
      (ClosedBall.derivEquiv (torusPoint q)).symm u = v := fun h =>
    h ▸ (ClosedBall.derivEquiv (torusPoint q)).symm_apply_apply _
  obtain ⟨hγ, hγd⟩ := velocity_line contMDiff_ballPoint w (normal q)
  refine ⟨fun t => ballPoint (w + t • normal q), b, ?_⟩
  intro c
  refine ⟨?_, hup, hγ, ?_, ?_, ?_, hbo⟩
  · change ballPoint (w + (0 : ℝ) • normal q) = ballPoint w
    rw [zero_smul, add_zero]
  · refine (hb 2).trans (hsymm ?_)
    rw [hγd]
    exact (mvfderiv_val_mfderiv_ballPoint w (normal q)).trans (fderiv_shrink w (normal q)).symm
  · refine (hb 0).trans (hsymm ((hs 1).trans ?_))
    simp
  · refine (hb 1).trans (hsymm ((hs Complex.I).trans ?_))
    simp

/-- The genus one diagram with crossing circles represents the closed three-ball. -/
theorem crossing_represents_ball :
    crossing.Represents (ClosedBall.orientation 3) ballBoundary := by
  have hrange : ∀ y : ClosedBall 3, y ∈ range ballBoundary ↔ ‖y.val‖ = 1 := fun y => by
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Quot.ind with
      | mk u => exact norm_capVec _
    · intro h
      obtain ⟨z, hz, e⟩ := exists_capVec_eq h
      exact ⟨PointedMatchedCircle.Surface.mk (discPoint z hz), ClosedBall.ext e⟩
  have hside : ∀ y : ClosedBall 3, ‖y.val‖ = 1 → side y = y.val 0 := fun y hy => by
    rw [side, depth_eq_zero.2 hy]
    ring
  obtain ⟨hA, hB⟩ := sphere_pieces
  have hS : torusPoint '' {hole}ᶜ ∪ (range fun t => ballBoundary
      (PointedMatchedCircle.Surface.markedCircle PointedMatchedCircleTest.sphere t)) =
      {y | side y = 0} := by
    ext y
    constructor
    · rintro (h | ⟨t, rfl⟩)
      · exact (image_torusPoint.subset h).2
      · exact (hside _ ((hrange _).1 (mem_range_self _))).trans
          (equator_eq.subset (Or.inr ⟨t, rfl⟩))
    · intro h
      by_cases hy : ‖y.val‖ < 1
      · exact Or.inl (image_torusPoint.superset ⟨hy, h⟩)
      · have hy1 : ‖y.val‖ = 1 := le_antisymm y.norm_val_le (not_lt.1 hy)
        rcases equator_eq.superset (show y.val 0 = 0 from (hside _ hy1).symm.trans h) with
          ⟨p, hp, rfl⟩ | h'
        · induction p using OnePoint.rec with
          | infty => exact absurd rfl hp
          | coe z => exact absurd hy1 (norm_shrink_lt _).ne
        · exact Or.inr h'
  refine ⟨isBorderedManifold_ball, torusPoint, lower, upper, fun t => -(2 * π) * t, ?_⟩
  intro S disc outside
  have hS' : S = {y : ClosedBall 3 | side y = 0} := hS
  have hdisc : upper ∩ range ballBoundary = disc := by
    refine (ext fun y => and_congr_left fun hy => ?_).trans hB
    change 0 ≤ side y ↔ 0 ≤ (1 : ℝ) * y.val 0
    rw [hside _ ((hrange y).1 hy), one_mul]
  have hout : lower ∩ range ballBoundary = outside := by
    refine (ext fun y => and_congr_left fun hy => ?_).trans hA
    change side y ≤ 0 ↔ 0 ≤ (-1 : ℝ) * y.val 0
    rw [hside _ ((hrange y).1 hy), neg_one_mul, neg_nonneg]
  have hup : ∀ y ∈ upper, (y ∈ S ∪ disc ↔ side y = 0 ∨ ‖y.val‖ = 1) := fun y hy => by
    rw [hS', ← hdisc, ← hrange]
    exact or_congr_right ⟨And.right, fun h => ⟨hy, h⟩⟩
  have hlow : ∀ y ∈ lower, (y ∈ S ∪ outside ↔ side y = 0 ∨ ‖y.val‖ = 1) := fun y hy => by
    rw [hS', ← hout, ← hrange]
    exact or_congr_right ⟨And.right, fun h => ⟨hy, h⟩⟩
  refine ⟨fun x hx => ⟨(ClosedBall.isInteriorPoint_iff _).2 (norm_torusPoint_lt x),
      (torusPoint_smooth hx).1, injective_mfderiv_torusPoint hx⟩, isEmbedding_torusPoint,
    ⟨by fun_prop, fun s _ t _ h => ?_, by simp, by simp, fun q => q.elim0⟩,
    ?_, ?_, ?_, ⟨hout, hdisc⟩, ?_, ?_, fun j => ?_, fun i => ?_,
    fun i => i.elim0, crossing_cooriented⟩
  · change -(2 * π) * t < -(2 * π) * s
    nlinarith [Real.pi_pos]
  · convert continuousOn_collar using 2
    rename_i v
    split_ifs with h0
    · exact ballBoundary_polar (by norm_num) v.1
    · rfl
  · exact eq_univ_of_forall fun y => le_total (side y) 0
  · rw [hS']
    exact ext fun y => ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  · obtain ⟨f, hf⟩ := exists_homeomorph_upper
    exact ⟨f, fun y => (hup y y.2).trans (hf y)⟩
  · obtain ⟨f, hf⟩ := exists_homeomorph_lower
    exact ⟨f, fun y => (hlow y y.2).trans (hf y)⟩
  · obtain ⟨F, h1, h2, h3, h4⟩ := exists_disc_upper
    refine ⟨F, h1, h2, fun z => (hup _ (h2 (mem_range_self z))).trans (h3 z), h4.trans ?_⟩
    exact congrArg _ (range_horizontal 1).symm
  · obtain ⟨F, h1, h2, h3, h4⟩ := exists_disc_lower
    refine ⟨F, h1, h2, fun z => (hlow _ (h2 (mem_range_self z))).trans (h3 z), h4.trans ?_⟩
    exact congrArg _ (range_vertical 1).symm

/-- On the torus, punctured at `(-1, -1)`, a meridian as α-circle and a longitude as β-circle, each
bounding a disc on its own side, represent the closed three-ball. -/
theorem exists_represents_crossing : ∃ (Z : PointedMatchedCircle 0) (H : AnalyticBorderedDiagram Z)
    (g : Circle × Circle ≃ₜ H.Surface) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
    (_ : ChartedSpace (EuclideanHalfSpace 3) Y) (_ : IsManifold (𝓡∂ 3) ∞ Y)
    (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
    H.alphaCount = 1 ∧ g (-1, -1) = H.puncture ∧ (∀ i, range (H.alpha i) = g '' {q | q.1 = 1}) ∧
      (∀ j, range (H.beta j) = g '' {q | q.2 = 1}) ∧
      Nonempty (Y ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ H.Represents o φ := by
  have h1 : (-1 : Circle) = Circle.exp π := Circle.ext coe_exp_pi.symm
  refine ⟨emptyCircle, crossing, (Homeomorph.refl _ : Circle × Circle ≃ₜ AngleTorus), ClosedBall 3,
    inferInstance, inferInstance, inferInstance, inferInstance, ClosedBall.orientation 3,
    ballBoundary, rfl, Prod.ext h1 h1, fun i => ?_, fun j => ?_, ⟨Homeomorph.refl _⟩,
    crossing_represents_ball⟩
  · exact (range_vertical 1).trans (image_id _).symm
  · exact (range_horizontal 1).trans (image_id _).symm

/-- On the same torus two parallel circles, the one as α-circle and the other as β-circle, do not
represent the closed three-ball: both would have to bound discs, each on its own side. -/
theorem not_exists_represents_parallel (a b : Circle) (ha : a ≠ -1) (hb : b ≠ -1) :
    ¬ ∃ (Z : PointedMatchedCircle 0) (H : AnalyticBorderedDiagram Z)
      (g : Circle × Circle ≃ₜ H.Surface) (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : ChartedSpace (EuclideanHalfSpace 3) Y) (_ : IsManifold (𝓡∂ 3) ∞ Y)
      (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
      H.alphaCount = 1 ∧ g (-1, -1) = H.puncture ∧ (∀ i, range (H.alpha i) = g '' {q | q.2 = a}) ∧
        (∀ j, range (H.beta j) = g '' {q | q.2 = b}) ∧
        Nonempty (Y ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ H.Represents o φ := by
  rintro ⟨Z, H, g, Y, _, _, _, _, o, φ, h1, hp, hα, hβ, ⟨f⟩, h⟩
  have hc := convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  have := f.contractibleSpace_iff.2 (hc.contractibleSpace ⟨0, by simp⟩)
  have := hc.locallyPathConnectedSpace
  have := f.isOpenEmbedding.locallyPathConnectedSpace
  exact H.not_represents_of_parallel h1 g hp ha.symm hb.symm hα hβ o φ h

end Crossing

/-- It does not represent the ball with the opposite orientation. -/
theorem sphereDiagram_not_represents_neg :
    ¬ sphereDiagram.Represents (-(ClosedBall.orientation 3)) ballBoundary :=
  fun h => not_isBorderedManifold_neg h.1

/-- Some diagram represents some bordered manifold. -/
theorem exists_represents : ∃ (k : ℕ) (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
    H.Represents o φ :=
  ⟨0, _, sphereDiagram, ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, sphereDiagram_represents_ball⟩

/-- In a represented bordered manifold each end of an arc runs to the point of its number on the
marked circle, which is on the core of the handle of its pair. -/
theorem arc_ends_tendsto {k : ℕ} (Z : PointedMatchedCircle k) (H : AnalyticBorderedDiagram Z)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y)
    (h : H.Represents o φ) :
    ∃ e : H.Surface → Y, Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e) ∧
      ∀ q : Fin (4 * k),
        let end_ := fun r : ℝ =>
          H.endChart.symm ((r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))
        let point := PointedMatchedCircle.Surface.markedCircle Z (((q : ℝ) + 1 / 2) / (4 * k))
        (∀ᶠ r in 𝓝[>] (0 : ℝ), end_ r ∈ range (H.arc (Z.matching q))) ∧
          Tendsto (fun r => e (end_ r)) (𝓝[>] 0) (𝓝 (φ point)) ∧
          φ point ∈ φ '' PointedMatchedCircle.Surface.handleCore Z (Z.matching q) := by
  obtain ⟨-, e, Hα, Hβ, turn, -, he, ht, hc, -⟩ := h
  refine ⟨e, he, fun q => ⟨?_, ?_, mem_image_of_mem φ (markedPoint_mem_handleCore Z q)⟩⟩
  · refine eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun r hr => ?_
    have hn : ‖(r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
    exact (H.arc_rays _ _ (mem_ball_zero_iff.2 (hn.symm ▸ hr.2))).2
      (Or.inr ⟨q, rfl, by rw [hn]⟩)
  · let t : ℝ := ((q : ℝ) + 1 / 2) / (4 * k)
    have hq : (q : ℝ) + 1 / 2 < 4 * k := by
      have : (q : ℝ) + 1 ≤ 4 * k := by exact_mod_cast q.2
      linarith
    have h4 : (0 : ℝ) < 4 * k := lt_of_le_of_lt (by positivity) hq
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h4).2 hq.le⟩
    have hturn : turn t = H.angle q := by
      rw [← ht.2.2.2.2 q]
      push_cast
      rfl
    have hm : Tendsto (fun r : ℝ => (t, r)) (𝓝[>] 0) (𝓝[Icc 0 1 ×ˢ Ico 0 1] (t, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto 0).mono_left
        nhdsWithin_le_nhds,
        eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun r hr => ⟨htI, hr.1.le, hr.2⟩⟩
    have h0 := ((hc (t, 0) ⟨htI, le_rfl, one_pos⟩).tendsto.comp hm)
    simp only [if_pos] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Function.comp, if_neg (ne_of_gt (mem_Ioi.1 hr)), hturn]

/-- The standard diagram of genus one represents the solid torus. -/
theorem solidTorus_represents_solidTorus :
    solidTorus.Represents SolidModel.orientation SolidModel.boundaryMap ∧
      Nonempty (SolidModel ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) :=
  ⟨SolidModel.solidTorus_represents,
    ⟨{  toFun := fun y => (⟨(SolidModel.coe y).1, by simpa using SolidModel.norm_fst y⟩,
          SolidModel.angle y)
        invFun := fun x => ⟨((x.1 : ℂ), (x.2 : ℂ)), by
          simpa using ⟨mem_closedBall_zero_iff.1 x.1.2, Circle.norm_coe x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (SolidModel.continuous_coe.fst.subtype_mk fun y =>
            mem_closedBall_zero_iff.2 (SolidModel.norm_fst y)).prodMk
          (SolidModel.continuous_coe.snd.subtype_mk fun y =>
            mem_sphere_zero_iff_norm.2 (SolidModel.norm_snd y))
        continuous_invFun := Continuous.subtype_mk (by fun_prop) fun x =>
          ⟨mem_closedBall_zero_iff.1 x.1.2, Circle.norm_coe x.2⟩ }⟩⟩

/-- A diagram with one handle and no α-circle represents some bordered manifold: the two arcs,
closed up by the cores of the handle, bound discs. -/
theorem exists_represents_one : ∃ (Z : PointedMatchedCircle 1) (H : AnalyticBorderedDiagram Z)
    (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanHalfSpace 3) Y)
    (_ : IsManifold (𝓡∂ 3) ∞ Y) (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y),
    H.alphaCount = 0 ∧ H.Represents o φ :=
  ⟨torusCircle, solidTorus, SolidModel, inferInstance, inferInstance, inferInstance, inferInstance,
    _, _, rfl, SolidModel.solidTorus_represents⟩

/-- The circle `β` matters: with the same arcs and a parallel of the other arc as `β` the diagram
does not represent the solid torus with that parametrisation, as a longitude bounds no disc. -/
theorem same_arcs_not_represents : otherMeridian.arc = solidTorus.arc ∧
    ¬ otherMeridian.Represents SolidModel.orientation SolidModel.boundaryMap :=
  ⟨rfl, not_represents_otherMeridian⟩

end BorderedFloer.AnalyticDiagramTest
