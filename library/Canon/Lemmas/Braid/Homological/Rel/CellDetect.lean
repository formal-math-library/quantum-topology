import Canon.Lemmas.Braid.Homological.Rel.BadSet
import Canon.Lemmas.Braid.Homological.Rel.StripSheet
import Canon.Lemmas.SingularHomology.SimplexDetect

/-!
# Cells of real pairs are not torsion

Let `P` be a finite set of marked points of the unit disc and let `a < a'` be real numbers such
that no marked point has its real part strictly between them.  Let `s` be a singular `2`-simplex
of the covering space `Braid.LKCover P` such that the pair of the real parts of the two points of
the configuration below `s l` is an affine function of the point `l` of the simplex, which maps
the simplex onto a non-degenerate triangle with vertices `(x, y)`, `a < x < y < a'`.  The main
result of this file says that the classes of the translates of `s` by the covering
transformations are linearly independent over `ℤ` in the relative homology of the covering space
modulo any set `U` that contains the faces of these translates and misses the points above the
pairs whose real parts are a certain interior point of the triangle.  In other words the class of
`s` is not a torsion element for the action of the group ring of the covering group.

## Main statements

* `Braid.LKCover.exists_forall_sum_ofSimplex_deck_eq_zero_imp`: the linear independence.
* `Braid.PairConfig.not_mem_badSet_of_le_reMin`: a pair whose real parts are far from each other
  and from the ends of a strip without marked points is outside the neighbourhood
  `Braid.PairConfig.badSet` of the ends of the configuration space, which may serve as `U`.
-/

open AlgebraicTopology Set Topology

namespace Braid

namespace PairConfig

/-- Let no marked point have its real part strictly between `a` and `a'`.  A pair of points whose
real parts lie between `a + 2 δ` and `a' - 2 δ` and differ by at least `δ` does not belong to the
neighbourhood `badSet P r δ` of the ends of the configuration space. -/
theorem not_mem_badSet_of_le_reMin {P : Finset (Metric.ball (0 : ℂ) 1)} {a a' r δ : ℝ}
    (hP : ∀ p ∈ P, (p : ℂ).re ≤ a ∨ a' ≤ (p : ℂ).re) {c : PairConfig P}
    (h1 : a + 2 * δ ≤ reMin P c) (h2 : reMax P c + 2 * δ ≤ a')
    (h3 : δ ≤ reMax P c - reMin P c) : c ∉ badSet P r δ := by
  induction c using Quotient.inductionOn with
  | _ w =>
    have h1' : a + 2 * δ ≤ min (w.1.1 : ℂ).re (w.1.2 : ℂ).re := h1
    have h2' : max (w.1.1 : ℂ).re (w.1.2 : ℂ).re + 2 * δ ≤ a' := h2
    have h3' : δ ≤ max (w.1.1 : ℂ).re (w.1.2 : ℂ).re - min (w.1.1 : ℂ).re (w.1.2 : ℂ).re := h3
    have far : ∀ z : ℂ, a + 2 * δ ≤ z.re → z.re + 2 * δ ≤ a' → ∀ p ∈ P,
        ¬ ‖z - (p : ℂ)‖ < 2 * δ := by
      intro z hz1 hz2 p hp hlt
      have hre := (abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm (z - (p : ℂ))) hlt))
      rw [Complex.sub_re] at hre
      rcases hP p hp with h | h <;> linarith [hre.1, hre.2]
    intro hc
    rcases exists_of_mk_mem_badSet hc with ⟨p, hp, h | h⟩ | ⟨h, -⟩
    · exact far _ (h1'.trans (min_le_left _ _)) ((add_le_add_left (le_max_left _ _) _).trans h2')
        p hp h
    · exact far _ (h1'.trans (min_le_right _ _))
        ((add_le_add_left (le_max_right _ _) _).trans h2') p hp h
    · have hre := lt_of_le_of_lt (Complex.abs_re_le_norm ((w.1.1 : ℂ) - (w.1.2 : ℂ))) h
      rw [Complex.sub_re, ← max_sub_min_eq_abs, max_comm, min_comm] at hre
      exact h3'.not_gt hre

end PairConfig

namespace LKCover

/-- The affine chart `l ↦ (l 1, l 2)` of the standard triangle. -/
def simplexChart : C(stdSimplex ℝ (Fin 3), Fin 2 → ℝ) where
  toFun l := ![l 1, l 2]
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
    · exact (continuous_apply (2 : Fin 3)).comp continuous_subtype_val

/-- The chart of the standard triangle is a topological embedding. -/
theorem isEmbedding_simplexChart : IsEmbedding simplexChart := by
  refine (simplexChart.continuous.isClosedEmbedding fun l l' h => ?_).isEmbedding
  have h1 : l 1 = l' 1 := congrFun h 0
  have h2 : l 2 = l' 2 := congrFun h 1
  have hl : l 0 + l 1 + l 2 = 1 := by
    have := l.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  have hl' : l' 0 + l' 1 + l' 2 = 1 := by
    have := l'.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  apply Subtype.ext
  funext i
  fin_cases i
  · show l 0 = l' 0
    linarith
  · exact h1
  · exact h2

/-- The image of the chart is a neighbourhood of the image of every point of the standard
triangle none of whose barycentric coordinates vanishes. -/
theorem range_simplexChart_mem_nhds {b : stdSimplex ℝ (Fin 3)} (hb : ∀ i, b i ≠ 0) :
    range simplexChart ∈ 𝓝 (simplexChart b) := by
  have hb0 : ∀ i, 0 < b i := fun i => lt_of_le_of_ne (b.2.1 i) (hb i).symm
  have hbs : b 0 + b 1 + b 2 = 1 := by
    have := b.2.2
    rw [Fin.sum_univ_three] at this
    exact this
  have hO : IsOpen {w : Fin 2 → ℝ | 0 < w 0 ∧ 0 < w 1 ∧ w 0 + w 1 < 1} :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  refine Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · refine ⟨hb0 1, hb0 2, ?_⟩
    show b 1 + b 2 < 1
    linarith [hb0 0]
  · rintro w ⟨h0, h1, h2⟩
    refine ⟨⟨![1 - w 0 - w 1, w 0, w 1], ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · show 0 ≤ 1 - w 0 - w 1
        exact sub_nonneg.2 (le_sub_iff_add_le'.2 h2.le)
      · exact h0.le
      · exact h1.le
    · rw [Fin.sum_univ_three]
      show 1 - w 0 - w 1 + w 0 + w 1 = 1
      ring
    · funext i
      fin_cases i <;> rfl

/-- Twice the signed area of the triangle with vertices `v 0`, `v 1`, `v 2`. -/
def triDet (v : Fin 3 → ℝ × ℝ) : ℝ :=
  ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) - ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)

/-- The barycentric coordinates with indices `1` and `2` of a point of the plane with respect to
the triangle with vertices `v 0`, `v 1`, `v 2`. -/
noncomputable def triCoord (v : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) : Fin 2 → ℝ :=
  ![((z.1 - (v 0).1) * ((v 2).2 - (v 0).2) - (z.2 - (v 0).2) * ((v 2).1 - (v 0).1)) / triDet v,
    (((v 1).1 - (v 0).1) * (z.2 - (v 0).2) - ((v 1).2 - (v 0).2) * (z.1 - (v 0).1)) / triDet v]

/-- The point of the plane with barycentric coordinates `l` with respect to the triangle with
vertices `v 0`, `v 1`, `v 2`. -/
def triPoint (v : Fin 3 → ℝ × ℝ) (l : Fin 3 → ℝ) : ℝ × ℝ :=
  (∑ i, l i * (v i).1, ∑ i, l i * (v i).2)

/-- The barycentric coordinates of the point with barycentric coordinates `l`. -/
theorem triCoord_triPoint {v : Fin 3 → ℝ × ℝ} (hv : triDet v ≠ 0) {l : Fin 3 → ℝ}
    (hl : ∑ i, l i = 1) : triCoord v (triPoint v l) = ![l 1, l 2] := by
  rw [Fin.sum_univ_three] at hl
  have hl0 : l 0 = 1 - l 1 - l 2 := by linarith
  funext i
  fin_cases i
  · show ((∑ i, l i * (v i).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      (∑ i, l i * (v i).2 - (v 0).2) * ((v 2).1 - (v 0).1)) / triDet v = l 1
    rw [div_eq_iff hv, Fin.sum_univ_three, Fin.sum_univ_three, hl0]
    unfold triDet
    ring
  · show (((v 1).1 - (v 0).1) * (∑ i, l i * (v i).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * (∑ i, l i * (v i).1 - (v 0).1)) / triDet v = l 2
    rw [div_eq_iff hv, Fin.sum_univ_three, Fin.sum_univ_three, hl0]
    unfold triDet
    ring

/-- A point of the plane is determined by its barycentric coordinates. -/
theorem eq_triPoint_of_triCoord_eq {v : Fin 3 → ℝ × ℝ} (hv : triDet v ≠ 0) {l : Fin 3 → ℝ}
    (hl : ∑ i, l i = 1) {z : ℝ × ℝ} (h : triCoord v z = ![l 1, l 2]) : z = triPoint v l := by
  rw [Fin.sum_univ_three] at hl
  have hl0 : l 0 = 1 - l 1 - l 2 := by linarith
  have h1 : ((z.1 - (v 0).1) * ((v 2).2 - (v 0).2) - (z.2 - (v 0).2) * ((v 2).1 - (v 0).1)) =
      l 1 * triDet v := (div_eq_iff hv).1 (congrFun h 0)
  have h2 : (((v 1).1 - (v 0).1) * (z.2 - (v 0).2) - ((v 1).2 - (v 0).2) * (z.1 - (v 0).1)) =
      l 2 * triDet v := (div_eq_iff hv).1 (congrFun h 1)
  refine Prod.ext ?_ ?_
  · show z.1 = ∑ i, l i * (v i).1
    rw [Fin.sum_univ_three, hl0]
    refine mul_left_cancel₀ hv ?_
    unfold triDet at h1 h2 ⊢
    linear_combination ((v 1).1 - (v 0).1) * h1 + ((v 2).1 - (v 0).1) * h2
  · show z.2 = ∑ i, l i * (v i).2
    rw [Fin.sum_univ_three, hl0]
    refine mul_left_cancel₀ hv ?_
    unfold triDet at h1 h2 ⊢
    linear_combination ((v 1).2 - (v 0).2) * h1 + ((v 2).2 - (v 0).2) * h2

/-- A pair whose real parts are the coordinates of a point of a triangle with vertices `(x, y)`,
`a < x < y < a'`, has distinct real parts strictly between `a` and `a'`. -/
theorem mem_stripPairs_of_eq_triPoint {P : Finset (Metric.ball (0 : ℂ) 1)} {a a' : ℝ}
    {v : Fin 3 → ℝ × ℝ} (hv : ∀ i, a < (v i).1 ∧ (v i).1 < (v i).2 ∧ (v i).2 < a')
    (l : stdSimplex ℝ (Fin 3)) {c : PairConfig P}
    (hc : (PairConfig.reMin P c, PairConfig.reMax P c) = triPoint v l) :
    c ∈ PairConfig.stripPairs P a a' := by
  have h1 : PairConfig.reMin P c = ∑ i, l i * (v i).1 := congrArg Prod.fst hc
  have h2 : PairConfig.reMax P c = ∑ i, l i * (v i).2 := congrArg Prod.snd hc
  have e1 : ∑ i, l i • (v i).1 ∈ Ioi a :=
    (convex_Ioi a).sum_mem (fun i _ => l.2.1 i) l.2.2 fun i _ => (hv i).1
  have e2 : ∑ i, l i • (v i).2 ∈ Iio a' :=
    (convex_Iio a').sum_mem (fun i _ => l.2.1 i) l.2.2 fun i _ => (hv i).2.2
  have e3 : ∑ i, l i • ((v i).2 - (v i).1) ∈ Ioi (0 : ℝ) :=
    (convex_Ioi (0 : ℝ)).sum_mem (fun i _ => l.2.1 i) l.2.2 fun i _ => sub_pos.2 (hv i).2.1
  simp only [smul_eq_mul, mem_Ioi, mem_Iio, mul_sub, Finset.sum_sub_distrib, sub_pos] at e1 e2 e3
  exact ⟨h1 ▸ e1, h2 ▸ e2, h1 ▸ h2 ▸ e3⟩

/-- **The class of a cell of real pairs is not torsion.**  The standard triangle has a point `b`,
none of whose barycentric coordinates vanishes, with the following property.  Let no marked point
have its real part strictly between `a` and `a'`, let `v 0`, `v 1`, `v 2` be the vertices of a
non-degenerate triangle of points `(x, y)` of the plane with `a < x < y < a'`, and let `s` be a
singular `2`-simplex of the covering space such that the smaller and the larger real part of the
two points of the configuration below `s l` are the coordinates of the point with barycentric
coordinates `l`.  Let `U` be a set of points of the covering space that contains the faces of all
the translates of `s` by covering transformations and no point above a pair whose real parts are
the coordinates of the point with barycentric coordinates `b`.  Then the classes modulo `U` of
the translates of `s` are linearly independent over `ℤ`: a finite integral combination of them
vanishes only if all its coefficients do. -/
theorem exists_forall_sum_ofSimplex_deck_eq_zero_imp :
    ∃ b : stdSimplex ℝ (Fin 3), (∀ i, b i ≠ 0) ∧
      ∀ (P : Finset (Metric.ball (0 : ℂ) 1)) (a a' : ℝ),
        (∀ p ∈ P, (p : ℂ).re ≤ a ∨ a' ≤ (p : ℂ).re) →
        ∀ v : Fin 3 → ℝ × ℝ, (∀ i, a < (v i).1 ∧ (v i).1 < (v i).2 ∧ (v i).2 < a') →
        triDet v ≠ 0 →
        ∀ s : C(stdSimplex ℝ (Fin 3), LKCover P),
        (∀ l, (PairConfig.reMin P (proj P (s l)), PairConfig.reMax P (proj P (s l))) =
          triPoint v l) →
        ∀ U : Set (LKCover P),
        (∀ (g : Multiplicative (ℤ × ℤ)) (i : Fin 3) (x : stdSimplex ℝ (Fin 2)),
          deck P g (s (stdFace i x)) ∈ U) →
        (∀ z ∈ U, (PairConfig.reMin P (proj P z), PairConfig.reMax P (proj P z)) ≠
          triPoint v b) →
        ∀ c : Multiplicative (ℤ × ℤ) →₀ ℤ,
        (c.sum fun g k => k • relativeHomology.ofSimplex ℤ univ U (subset_univ _) 2
          (((deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp s)) = 0 →
        c = 0 := by
  obtain ⟨b, hb, hdetect⟩ := relativeHomology.exists_linearMap_ofSimplex_eq_one.{0} 1
  refine ⟨b, hb, fun P a a' hP v hv hdet s hs U hface hU c hc => ?_⟩
  -- the simplex lies in one sheet above the strip
  have hW : ∀ l, proj P (s l) ∈ PairConfig.stripPairs P a a' := fun l =>
    mem_stripPairs_of_eq_triPoint hv l (hs l)
  obtain ⟨g₀, hg₀⟩ := exists_forall_mem_stripSheet hP s hW
  -- the map to the plane
  have hc1 : Continuous fun z : LKCover P => PairConfig.reMin P (proj P z) :=
    (PairConfig.continuous_reMin P).comp (continuous_proj P)
  have hc2 : Continuous fun z : LKCover P => PairConfig.reMax P (proj P z) :=
    (PairConfig.continuous_reMax P).comp (continuous_proj P)
  let f : C(LKCover P, Fin 2 → ℝ) :=
    ⟨fun z => triCoord v (PairConfig.reMin P (proj P z), PairConfig.reMax P (proj P z)), by
      refine continuous_pi fun i => ?_
      fin_cases i
      · show Continuous fun z : LKCover P =>
          ((PairConfig.reMin P (proj P z) - (v 0).1) * ((v 2).2 - (v 0).2) -
            (PairConfig.reMax P (proj P z) - (v 0).2) * ((v 2).1 - (v 0).1)) / triDet v
        fun_prop
      · show Continuous fun z : LKCover P =>
          (((v 1).1 - (v 0).1) * (PairConfig.reMax P (proj P z) - (v 0).2) -
            ((v 1).2 - (v 0).2) * (PairConfig.reMin P (proj P z) - (v 0).1)) / triDet v
        fun_prop⟩
  have hfib : ∀ z : LKCover P, f z = simplexChart b →
      (PairConfig.reMin P (proj P z), PairConfig.reMax P (proj P z)) = triPoint v b := fun z h =>
    eq_triPoint_of_triCoord_eq hdet b.2.2 h
  have hfs : ∀ (g : Multiplicative (ℤ × ℤ)) (l : stdSimplex ℝ (Fin 3)),
      f (deck P g (s l)) = simplexChart l := by
    intro g l
    show triCoord v (PairConfig.reMin P (proj P (s l)), PairConfig.reMax P (proj P (s l))) =
      ![l 1, l 2]
    rw [hs l]
    exact triCoord_triPoint hdet l.2.2
  -- the coefficients vanish
  refine Finsupp.ext fun h => ?_
  have hcomp : f.comp (((deck P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp s) =
      simplexChart := ContinuousMap.ext fun l => hfs h l
  have hpt : f ((((deck P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp s) b) =
      simplexChart b := hfs h b
  obtain ⟨F, hF1, hF0⟩ := hdetect
    (((deck P h : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp s) f
    (stripSheet P a a' (g₀ + Multiplicative.toAdd h)) U (isOpen_stripSheet hP _)
    (fun x => deck_mem_stripSheet h (hg₀ x))
    (by rw [hcomp]; exact isEmbedding_simplexChart)
    (by rw [hcomp, hpt]; exact range_simplexChart_mem_nhds hb)
    (by
      rw [hpt, inter_comm]
      exact isClosed_inter_stripSheet hP _ (isClosed_singleton.preimage f.continuous)
        fun z hz => mem_stripPairs_of_eq_triPoint hv b (hfib z hz))
    (by
      rw [hpt]
      exact Set.disjoint_left.2 fun z hzU hzN => hU z hzU (hfib z hzN.2))
    (hface h)
  have hval : ∀ g : Multiplicative (ℤ × ℤ),
      F (relativeHomology.ofSimplex ℤ univ U (subset_univ _) 2
        (((deck P g : LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)).comp s)) =
        if g = h then 1 else 0 := by
    intro g
    split_ifs with hgh
    · rw [hgh]
      exact hF1
    · refine hF0 _ (hface g) fun x hx => ?_
      refine Set.disjoint_left.1 (disjoint_stripSheet fun e => hgh ?_)
        (deck_mem_stripSheet g (hg₀ x)) hx.1
      exact Multiplicative.toAdd.injective (add_left_cancel e)
  have key := congrArg F hc
  rw [map_zero, Finsupp.sum, map_sum] at key
  have key' : ∑ g ∈ c.support, c g * (if g = h then (1 : ℤ) else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) key
    rw [← hval g]
    simp
  rw [Finsupp.zero_apply]
  by_cases hh : c h = 0
  · exact hh
  · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq,
      hh, not_false_eq_true, if_true] at key'

end LKCover

end Braid
