/-
Domains on the grid torus as two-chains on the cells.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Grid.DomainGrading
import Canon.Lemmas.FloerAnalysis.Grid.TorusCircles
import Canon.Lemmas.FurtherNotions.BoundaryCrossing
import Canon.Lemmas.SingularHomology.Betti
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Domains on the grid torus

A function on the torus that is constant on the open squares of the grid is recorded by its values
at their centres, a two-chain on the cells.  The crossings of the grid circles are the `n²`
lattice points; in any crossing chart at a lattice point the four quarters are the four squares
around it, one each.  So every square is a disc with four corners and has Euler measure zero, and
the point measure at a state is a quarter of the sum of the cell sums.

## Main results

* `FloerAnalysis.Grid.isCrossing_iff`: the crossings are the lattice points.
* `FloerAnalysis.Grid.exists_equiv_quarter`: the four quarters are the four adjacent squares.
* `FloerAnalysis.Grid.eulerMeasure_eq_zero`: the Euler measure of every domain is zero.
* `FloerAnalysis.Grid.pointMeasureAt_gridPoint`, `FloerAnalysis.Grid.pointMeasure_mk`.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer Metric
open scoped Topology

variable {n : ℕ}

/-- The value of a function at the centre of each cell. -/
def cellValue (n : ℕ) (f : AngleTorus → ℤ) (p : Fin n × Fin n) : ℤ :=
  f (gridPoint n ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2))

/-- The square that lies on the given sides of the lattice point `(i, j)`: `true` stands for left,
respectively below. -/
def sideSquare (i j : Fin n) (e : Bool × Bool) : Fin n × Fin n :=
  (if e.1 then prevCircle i else i, if e.2 then prevCircle j else j)

/-- The four squares around a lattice point are different. -/
theorem sideSquare_injective (hn : 2 ≤ n) (i j : Fin n) :
    Function.Injective (sideSquare i j) := by
  have hne : ∀ k : Fin n, prevCircle k ≠ k := fun k h => by
    have hv := coe_prevCircle k
    rw [h] at hv
    split_ifs at hv <;> omega
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [sideSquare, Prod.mk.injEq] at h
  cases a <;> cases a' <;> cases b <;> cases b' <;>
    simp_all [Ne.symm (hne _)]

/-- A cell sum is the sum over the four squares around the point. -/
theorem sum_sideSquare (D : Fin n × Fin n → ℤ) (i j : Fin n) :
    ∑ e, D (sideSquare i j e) = cellSum D i j := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sideSquare, cellSum, if_true, if_false,
    Bool.false_eq_true]
  ring

/-- Just before a circle the grid coordinate is in the cell before it. -/
theorem exists_mem_Ioo_gridAngle (hn : n ≠ 0) (i : Fin n) (b : Bool) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x ∈ Ioo ((if b then prevCircle i else i : Fin n) : ℝ)
        (((if b then prevCircle i else i : Fin n) : ℝ) + 1),
      gridAngle n x = gridAngle n (if b then (i : ℝ) - t else (i : ℝ) + t) := by
  intro t ht
  cases b
  · exact ⟨(i : ℝ) + t, ⟨by simpa using ht.1, by simpa using ht.2⟩, by simp⟩
  · refine ⟨((prevCircle i : Fin n) : ℝ) + 1 - t, ⟨by simp; linarith [ht.2], by
      simp; linarith [ht.1]⟩, ?_⟩
    simp only [if_true]
    rw [gridAngle_eq_iff hn]
    have hv := coe_prevCircle i
    by_cases h0 : (i : ℕ) = 0
    · rw [if_pos h0] at hv
      refine ⟨1, ?_⟩
      rw [hv, h0, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn)]
      push_cast
      ring
    · rw [if_neg h0] at hv
      refine ⟨0, ?_⟩
      rw [hv, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]
      push_cast
      ring

/-- A lattice point is in the closure of each of the four squares around it. -/
theorem gridPoint_mem_closure_sideSquare (hn : n ≠ 0) (i j : Fin n) (e : Bool × Bool) :
    gridPoint n (i, j) ∈
      closure (openSquare n (sideSquare i j e).1 (sideSquare i j e).2) := by
  let g : ℝ → ℝ × ℝ := fun t =>
    (if e.1 then (i : ℝ) - t else (i : ℝ) + t, if e.2 then (j : ℝ) - t else (j : ℝ) + t)
  have hg : Continuous fun t => gridPoint n (g t) := by
    refine continuous_gridPoint.comp ?_
    obtain ⟨a, b⟩ := e
    cases a <;> cases b <;> simp only [g, if_true, if_false, Bool.false_eq_true] <;> fun_prop
  have h0 : g 0 = ((i : ℝ), (j : ℝ)) := by simp [g]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (((hg.tendsto' 0 _ (congrArg _ h0))).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  obtain ⟨x, hx, hxe⟩ := exists_mem_Ioo_gridAngle hn i e.1 t ht
  obtain ⟨y, hy, hye⟩ := exists_mem_Ioo_gridAngle hn j e.2 t ht
  refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
  simp only [gridPoint, g, hxe, hye]

/-- The square of side one about a lattice point gives a crossing chart. -/
theorem exists_isCrossingChart_gridPoint (i j : Fin n) :
    ∃ c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ,
      Manifold3.IsCrossingChart univ (curveUnion fun k => range (horizontal n k))
        (curveUnion fun k => range (vertical n k)) (gridPoint n (i, j)) c := by
  have hn : n ≠ 0 := fun h => (h ▸ i).elim0
  let F : ℂ → (univ : Set AngleTorus) := fun z =>
    ⟨gridPoint n ((i : ℝ) + z.re / 2, (j : ℝ) + z.im / 2), mem_univ _⟩
  have hsmall : ∀ z ∈ ball (0 : ℂ) 1, |z.re / 2| < 1 / 2 ∧ |z.im / 2| < 1 / 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    refine ⟨?_, ?_⟩ <;> rw [abs_div, abs_two]
    · linarith [Complex.abs_re_le_norm z]
    · linarith [Complex.abs_im_le_norm z]
  have hinj : InjOn F (ball (0 : ℂ) 1) := by
    intro z hz w hw h
    have h' := congrArg Subtype.val h
    have key : ∀ {u v : ℝ} (k : Fin n), |u| < 1 / 2 → |v| < 1 / 2 →
        gridAngle n ((k : ℝ) + u) = gridAngle n ((k : ℝ) + v) → u = v := by
      intro u v k hu hv huv
      obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 huv
      have : m = 0 := by
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        have h2 : (m : ℝ) < 1 := by nlinarith [(abs_lt.1 hu).2, (abs_lt.1 hv).1]
        have h3 : (-1 : ℝ) < m := by nlinarith [(abs_lt.1 hu).1, (abs_lt.1 hv).2]
        have h2' : m < 1 := by exact_mod_cast h2
        have h3' : -1 < m := by exact_mod_cast h3
        omega
      subst this
      simpa using hm
    obtain ⟨hz1, hz2⟩ := hsmall z hz
    obtain ⟨hw1, hw2⟩ := hsmall w hw
    have e1 := key i hz1 hw1 (congrArg Prod.fst h')
    have e2 := key j hz2 hw2 (congrArg Prod.snd h')
    exact Complex.ext (by linarith) (by linarith)
  have hcont : Continuous F :=
    (continuous_gridPoint.comp (by fun_prop)).subtype_mk _
  have hopen : IsOpenMap F := by
    have h1 : IsOpenMap fun z : ℂ => ((i : ℝ) + z.re / 2, (j : ℝ) + z.im / 2) :=
      IsOpenMap.of_inverse (f' := fun q : ℝ × ℝ => ⟨2 * (q.1 - i), 2 * (q.2 - j)⟩)
        (Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun q : ℝ × ℝ => (2 * (q.1 - i), 2 * (q.2 - j))) (by fun_prop))
        (fun q => by ext <;> simp)
        (fun z => Complex.ext (by simp; ring) (by simp; ring))
    intro U hU
    have := (isOpenMap_gridPoint hn).comp h1 U hU
    convert this.preimage continuous_subtype_val using 1
    ext ⟨p, hp⟩
    simp [F]
  let e := OpenPartialHomeomorph.ofContinuousOpen hinj.toPartialEquiv hcont.continuousOn hopen
    isOpen_ball
  refine ⟨e.symm, rfl, ?_, fun z hz => ?_⟩
  · change gridPoint n ((i : ℝ) + (0 : ℂ).re / 2, (j : ℝ) + (0 : ℂ).im / 2) = _
    simp
  · obtain ⟨h1, h2⟩ := hsmall z hz
    have key : ∀ {u : ℝ} (k : Fin n), |u / 2| < 1 / 2 →
        ((∃ l : Fin n, gridAngle n ((k : ℝ) + u / 2) = gridAngle n (l : ℝ)) ↔ u = 0) := by
      intro u k hu
      constructor
      · rintro ⟨l, hl⟩
        obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 hl
        have h3 : ((((l : ℕ) : ℤ) + m * n - (k : ℕ) : ℤ) : ℝ) = u / 2 := by
          push_cast
          linarith
        have h4 : (((l : ℕ) : ℤ) + m * n - (k : ℕ)) = 0 := by
          rw [← h3, ← Int.cast_abs] at hu
          have h5 : |((l : ℕ) : ℤ) + m * n - (k : ℕ)| < 1 :=
            Int.cast_lt.1 (hu.trans (by norm_num : (1 / 2 : ℝ) < ((1 : ℤ) : ℝ)))
          exact Int.abs_lt_one_iff.1 h5
        rw [h4] at h3
        simp at h3
        linarith
      · rintro rfl
        exact ⟨k, by simp⟩
    have hF : ((e z : (univ : Set AngleTorus)) : AngleTorus) =
        gridPoint n ((i : ℝ) + z.re / 2, (j : ℝ) + z.im / 2) := rfl
    rw [OpenPartialHomeomorph.symm_symm, hF]
    refine ⟨?_, ?_⟩
    · rw [← key j h2, curveUnion, mem_iUnion]
      exact exists_congr fun k => mem_range_horizontal
    · rw [← key i h1, curveUnion, mem_iUnion]
      exact exists_congr fun k => mem_range_vertical

/-- The points of the two families of grid circles. -/
theorem offCurves_eq (n : ℕ) : offCurves (fun j => range (horizontal n j))
    (fun i => range (vertical n i)) =
      (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n))ᶜ :=
  rfl

/-- A point common to the two families is a lattice point. -/
theorem exists_eq_gridPoint {p : AngleTorus}
    (ha : p ∈ curveUnion fun j => range (horizontal n j))
    (hb : p ∈ curveUnion fun i => range (vertical n i)) :
    ∃ i j : Fin n, p = gridPoint n (i, j) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 ha
  obtain ⟨i, hi⟩ := mem_iUnion.1 hb
  exact ⟨i, j, Prod.ext (mem_range_vertical.1 hi) (mem_range_horizontal.1 hj)⟩

/-- **The crossings of the grid circles are the lattice points.** -/
theorem isCrossing_iff {p : AngleTorus} :
    IsCrossing (fun j => range (horizontal n j)) (fun i => range (vertical n i)) p ↔
      ∃ i j : Fin n, p = gridPoint n (i, j) := by
  constructor
  · rintro ⟨c, -, hp, hax⟩
    have h := hax 0 (mem_ball_self one_pos)
    rw [hp] at h
    exact exists_eq_gridPoint (h.1.2 Complex.zero_im) (h.2.2 Complex.zero_re)
  · rintro ⟨i, j, rfl⟩
    exact exists_isCrossingChart_gridPoint i j

/-- Every point of the unit disc off the axes is joined inside one quarter to the middle of that
quarter. -/
theorem exists_quadrant_preconnected {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hre : z.re ≠ 0)
    (him : z.im ≠ 0) :
    ∃ (j : ZMod 4) (C : Set ℂ), IsPreconnected C ∧ z ∈ C ∧
      (1 + Complex.I) / 2 * Complex.I ^ j.val ∈ C ∧
      C ⊆ ball (0 : ℂ) 1 ∩ {w | w.re ≠ 0 ∧ w.im ≠ 0} := by
  have hmid : ∀ w : ℂ, w.re ^ 2 = 1 / 4 → w.im ^ 2 = 1 / 4 → w ∈ ball (0 : ℂ) 1 := by
    intro w h1 h2
    rw [mem_ball_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' one_pos, h1, h2]
    norm_num
  rcases lt_or_gt_of_ne hre with h1 | h1 <;> rcases lt_or_gt_of_ne him with h2 | h2
  · refine ⟨2, ball 0 1 ∩ {w | w.re < 0} ∩ {w | w.im < 0},
      (((convex_ball _ _).inter (convex_halfSpace_re_lt 0)).inter
        (convex_halfSpace_im_lt 0)).isPreconnected, ⟨⟨hz, h1⟩, h2⟩, ?_,
      fun w hw => ⟨hw.1.1, ne_of_lt hw.1.2, ne_of_lt hw.2⟩⟩
    have e : (1 + Complex.I) / 2 * Complex.I ^ (2 : ZMod 4).val = ⟨-1 / 2, -1 / 2⟩ := by
      rw [show (2 : ZMod 4).val = 2 from rfl]
      simp [Complex.ext_iff, pow_succ]
      norm_num
    rw [e]
    exact ⟨⟨hmid _ (by norm_num) (by norm_num), show ((-1 : ℝ) / 2) < 0 by norm_num⟩,
      show ((-1 : ℝ) / 2) < 0 by norm_num⟩
  · refine ⟨1, ball 0 1 ∩ {w | w.re < 0} ∩ {w | 0 < w.im},
      (((convex_ball _ _).inter (convex_halfSpace_re_lt 0)).inter
        (convex_halfSpace_im_gt 0)).isPreconnected, ⟨⟨hz, h1⟩, h2⟩, ?_,
      fun w hw => ⟨hw.1.1, ne_of_lt hw.1.2, ne_of_gt hw.2⟩⟩
    have e : (1 + Complex.I) / 2 * Complex.I ^ (1 : ZMod 4).val = ⟨-1 / 2, 1 / 2⟩ := by
      rw [show (1 : ZMod 4).val = 1 from rfl]
      simp [Complex.ext_iff, pow_succ]
      norm_num
    rw [e]
    exact ⟨⟨hmid _ (by norm_num) (by norm_num), show ((-1 : ℝ) / 2) < 0 by norm_num⟩,
      show (0 : ℝ) < 1 / 2 by norm_num⟩
  · refine ⟨3, ball 0 1 ∩ {w | 0 < w.re} ∩ {w | w.im < 0},
      (((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).inter
        (convex_halfSpace_im_lt 0)).isPreconnected, ⟨⟨hz, h1⟩, h2⟩, ?_,
      fun w hw => ⟨hw.1.1, ne_of_gt hw.1.2, ne_of_lt hw.2⟩⟩
    have e : (1 + Complex.I) / 2 * Complex.I ^ (3 : ZMod 4).val = ⟨1 / 2, -1 / 2⟩ := by
      rw [show (3 : ZMod 4).val = 3 from rfl]
      simp [Complex.ext_iff, pow_succ]
      norm_num
    rw [e]
    exact ⟨⟨hmid _ (by norm_num) (by norm_num), show (0 : ℝ) < 1 / 2 by norm_num⟩,
      show ((-1 : ℝ) / 2) < 0 by norm_num⟩
  · refine ⟨0, ball 0 1 ∩ {w | 0 < w.re} ∩ {w | 0 < w.im},
      (((convex_ball _ _).inter (convex_halfSpace_re_gt 0)).inter
        (convex_halfSpace_im_gt 0)).isPreconnected, ⟨⟨hz, h1⟩, h2⟩, ?_,
      fun w hw => ⟨hw.1.1, ne_of_gt hw.1.2, ne_of_gt hw.2⟩⟩
    have e : (1 + Complex.I) / 2 * Complex.I ^ (0 : ZMod 4).val = ⟨1 / 2, 1 / 2⟩ := by
      rw [show (0 : ZMod 4).val = 0 from rfl]
      simp [Complex.ext_iff]
    rw [e]
    exact ⟨⟨hmid _ (by norm_num) (by norm_num), show (0 : ℝ) < 1 / 2 by norm_num⟩,
      show (0 : ℝ) < 1 / 2 by norm_num⟩

/-- **The four quarters of a crossing chart at a lattice point are the four squares around it.**
-/
theorem exists_equiv_quarter (hn : 2 ≤ n) (i j : Fin n)
    {c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ}
    (hc : Manifold3.IsCrossingChart univ (curveUnion fun k => range (horizontal n k))
      (curveUnion fun k => range (vertical n k)) (gridPoint n (i, j)) c) :
    ∃ g : Bool × Bool ≃ ZMod 4, ∀ e, quadrantPoint c (g e) ∈
      openSquare n (sideSquare i j e).1 (sideSquare i j e).2 := by
  obtain ⟨htgt, hp, hax⟩ := hc
  have hn0 : n ≠ 0 := by omega
  have h0 : (0 : ℂ) ∈ c.target := htgt ▸ mem_ball_self one_pos
  have key : ∀ e, ∃ k : ZMod 4, quadrantPoint c k ∈
      openSquare n (sideSquare i j e).1 (sideSquare i j e).2 := by
    intro e
    have hW : IsOpen (Subtype.val '' c.source) :=
      isOpen_univ.isOpenMap_subtype_val _ c.open_source
    have hpW : gridPoint n (i, j) ∈ Subtype.val '' c.source :=
      ⟨c.symm 0, c.map_target h0, hp⟩
    obtain ⟨_, ⟨q, hq, rfl⟩, hqQ⟩ :=
      mem_closure_iff.1 (gridPoint_mem_closure_sideSquare hn0 i j e) _ hW hpW
    have hoff := openSquare_subset_compl _ _ hqQ
    have hz : c q ∈ ball (0 : ℂ) 1 := htgt ▸ c.map_source hq
    have hz' := hax _ hz
    rw [c.left_inv hq] at hz'
    have him : (c q).im ≠ 0 := fun h => hoff (Or.inl (hz'.1.2 h))
    have hre : (c q).re ≠ 0 := fun h => hoff (Or.inr (hz'.2.2 h))
    obtain ⟨k, C, hC, hqC, hkC, hsub⟩ := exists_quadrant_preconnected hz hre him
    refine ⟨k, ?_⟩
    rw [← connectedComponentIn_eq_openSquare hn0 hqQ]
    have himage : IsPreconnected ((fun z => ((c.symm z : (univ : Set AngleTorus)) : AngleTorus)) ''
        C) :=
      hC.image _ (continuous_subtype_val.comp_continuousOn
        (c.symm.continuousOn.mono fun w hw => by
          rw [c.symm_source, htgt]
          exact (hsub hw).1))
    refine himage.subset_connectedComponentIn ⟨c q, hqC, congrArg Subtype.val (c.left_inv hq)⟩ ?_
      (mem_image_of_mem _ hkC)
    rintro _ ⟨w, hw, rfl⟩ (hA | hB)
    · exact (hsub hw).2.2 ((hax w (hsub hw).1).1.1 hA)
    · exact (hsub hw).2.1 ((hax w (hsub hw).1).2.1 hB)
  choose g hg using key
  have hinj : Function.Injective g := by
    intro e e' h
    have := eq_of_mem_openSquare (hg e) (h ▸ hg e')
    exact sideSquare_injective hn i j (Prod.ext this.1 this.2)
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, by simp⟩
  exact ⟨Equiv.ofBijective g hbij, hg⟩

/-- The point measure at a lattice point is a quarter of the cell sum. -/
theorem pointMeasureAt_gridPoint (hn : 2 ≤ n) {f : AngleTorus → ℤ}
    (hf : ∀ a b, ∀ q ∈ openSquare n a b, f q = cellValue n f (a, b)) (i j : Fin n) :
    pointMeasureAt (fun k => range (horizontal n k)) (fun k => range (vertical n k)) f
        (gridPoint n (i, j)) = (cellSum (cellValue n f) i j : ℚ) / 4 := by
  have h : IsCrossing (fun k => range (horizontal n k)) (fun k => range (vertical n k))
      (gridPoint n (i, j)) := isCrossing_iff.2 ⟨i, j, rfl⟩
  rw [pointMeasureAt, dif_pos h, ← sum_sideSquare]
  obtain ⟨g, hg⟩ := exists_equiv_quarter hn i j (Classical.choose_spec h)
  rw [← g.sum_comp fun k => (f (quadrantPoint (crossingChart h) k) : ℚ), Int.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun e _ => congrArg Int.cast (hf _ _ _ (hg e))

/-- The point measure at the tuple of a state is a quarter of its point sum. -/
theorem pointMeasure_mk (hn : 2 ≤ n) {f : AngleTorus → ℤ}
    (hf : ∀ a b, ∀ q ∈ openSquare n a b, f q = cellValue n f (a, b))
    (x : Equiv.Perm (Fin n)) :
    pointMeasure (fun k => range (horizontal n k)) (fun k => range (vertical n k)) f
        (SymmetricProductSpace.mk fun i : Fin n => gridPoint n (i, x i)) =
      (pointSum (cellValue n f) x : ℚ) / 4 := by
  rw [pointMeasure, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn, pointSum, Int.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => pointMeasureAt_gridPoint hn hf i (x i)

/-- The open squares are contractible. -/
theorem contractibleSpace_openSquare (hn : n ≠ 0) (i j : Fin n) :
    ContractibleSpace (openSquare n i j) := by
  have hsub : Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1) ⊆
      Ico 0 (n : ℝ) ×ˢ Ico 0 (n : ℝ) := by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨⟨(Nat.cast_nonneg _).trans ha.1.le, ha.2.trans_le hi⟩,
      ⟨(Nat.cast_nonneg _).trans hb.1.le, hb.2.trans_le hj⟩⟩
  have : ContractibleSpace ↥(Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1)) :=
    Convex.contractibleSpace (s := Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1))
      ((convex_Ioo _ _).prod (convex_Ioo _ _))
      ⟨((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 2),
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hemb : Topology.IsOpenEmbedding
      ((Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1)).domRestrict (gridPoint n)) :=
    .of_continuous_injective_isOpenMap
      (continuous_gridPoint.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (gridPoint_injOn (hsub a.2) (hsub b.2) h))
      ((isOpenMap_gridPoint hn).comp (isOpen_Ioo.prod isOpen_Ioo).isOpenMap_subtype_val)
  exact (hemb.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict]; rfl))).symm.contractibleSpace

/-- Every open square has exactly four corners. -/
theorem cornerCount_openSquare (hn : 2 ≤ n) (a b : Fin n) :
    cornerCount (fun k => range (horizontal n k)) (fun k => range (vertical n k))
      (openSquare n a b) = 4 := by
  have hX : ∀ i j : Fin n, IsCrossing (fun k => range (horizontal n k))
      (fun k => range (vertical n k)) (gridPoint n (i, j)) := fun i j =>
    isCrossing_iff.2 ⟨i, j, rfl⟩
  let P : Bool × Bool → Fin n × Fin n := fun e =>
    (if e.1 then finRotate n a else a, if e.2 then finRotate n b else b)
  have hP : ∀ e, sideSquare (P e).1 (P e).2 e = (a, b) := by
    rintro ⟨u, v⟩
    cases u <;> cases v <;>
      simp only [P, sideSquare, prevCircle, Equiv.symm_apply_apply, if_true, if_false,
        Bool.false_eq_true]
  choose G hG using fun q : Fin n × Fin n => exists_equiv_quarter hn q.1 q.2
    (Classical.choose_spec (hX q.1 q.2))
  have hinjP : Function.Injective P := by
    have h1 : finRotate n a ≠ a := Grid.finRotate_ne_self hn
    have h2 : finRotate n b ≠ b := Grid.finRotate_ne_self hn
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [P, Prod.mk.injEq] at h
    cases u <;> cases u' <;> cases v <;> cases v' <;>
      simp only [if_true, if_false, Bool.false_eq_true] at h <;>
      first
        | rfl
        | exact absurd h.1 h1
        | exact absurd h.1.symm h1
        | exact absurd h.2 h2
        | exact absurd h.2.symm h2
  let Φ : Bool × Bool → {p // IsCrossing (fun k => range (horizontal n k))
      (fun k => range (vertical n k)) p} × ZMod 4 := fun e =>
    (⟨gridPoint n ((P e).1, (P e).2), hX _ _⟩, G (P e) e)
  have hΦ : Function.Injective Φ := fun e e' h => hinjP <| by
    have h' : gridPoint n (((P e).1 : ℝ), ((P e).2 : ℝ)) =
        gridPoint n (((P e').1 : ℝ), ((P e').2 : ℝ)) := congrArg Subtype.val (congrArg Prod.fst h)
    exact Prod.ext (gridAngle_natCast_injective (congrArg Prod.fst h'))
      (gridAngle_natCast_injective (congrArg Prod.snd h'))
  have hset : {e : {p // IsCrossing (fun k => range (horizontal n k))
      (fun k => range (vertical n k)) p} × ZMod 4 |
      quadrantPoint (crossingChart e.1.2) e.2 ∈ openSquare n a b} = range Φ := by
    ext ⟨⟨p, hp⟩, k⟩
    constructor
    · intro hk
      obtain ⟨i, j, rfl⟩ := isCrossing_iff.1 hp
      obtain ⟨e, rfl⟩ := (G (i, j)).surjective k
      obtain ⟨ha, hb⟩ := eq_of_mem_openSquare (hG (i, j) e) hk
      have he : P e = (i, j) := by
        obtain ⟨u, v⟩ := e
        cases u <;> cases v <;>
          simp only [sideSquare, if_true, if_false, Bool.false_eq_true] at ha hb <;>
          simp only [P, ← ha, ← hb, prevCircle, Equiv.apply_symm_apply, if_true, if_false,
            Bool.false_eq_true]
      exact ⟨e, Prod.ext (Subtype.ext (by simp only [Φ, he])) (by simp only [Φ, he])⟩
    · rintro ⟨e, he⟩
      rw [← he]
      have h := hG (P e) e
      rw [hP] at h
      exact h
  rw [FurtherNotions.cornerCount_eq_ncard_crossings, hset, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective hΦ]
  simp

/-- **On a grid the Euler measure of every function is zero**: every region is a square. -/
theorem eulerMeasure_eq_zero (hn : 2 ≤ n) (f : AngleTorus → ℤ) :
    eulerMeasure (fun k => range (horizontal n k)) (fun k => range (vertical n k)) f = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun R => ?_
  by_cases hR : R ∈ regions (fun k => range (horizontal n k)) (fun k => range (vertical n k))
  swap
  · rw [finsum_eq_if, if_neg hR]
  rw [finsum_eq_if, if_pos hR]
  obtain ⟨p, hp, rfl⟩ := hR
  rw [offCurves_eq] at hp ⊢
  obtain ⟨a, b, hab⟩ := exists_mem_openSquare (by omega) hp
  rw [connectedComponentIn_eq_openSquare (by omega) hab, cornerCount_openSquare hn]
  have := contractibleSpace_openSquare (n := n) (by omega) a b
  have hχ : AlgebraicTopology.eulerCharacteristic (openSquare n a b) = 1 := by
    unfold AlgebraicTopology.eulerCharacteristic
    rw [finsum_eq_single _ 0 fun m hm => by
      rw [AlgebraicTopology.bettiNumber_of_contractibleSpace hm]; simp,
      AlgebraicTopology.bettiNumber_zero_of_pathConnectedSpace]
    simp
  rw [hχ]
  simp

end FloerAnalysis.Grid
