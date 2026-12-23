/-
The speeds of a frame of the push forward against the zeros of a field of the line.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.PushLocalOrder
import Canon.Lemmas.BorderedFloer.Strips.Index.RectangleOrder

/-!
# The degree of the push forward

The argument of the square of the determinant of a frame of the push forward against a field of the
line is followed round a long rectangle.  On the edges it changes against the phases of the field,
at the ends with the speeds of the frame and the changes of the field, and inside it turns at the
branch values and under the zeros.  So the speeds are fixed by the zeros of the field, the
branching and the changes of the field at the ends and along the edges.

## Main results

* `BorderedFloer.Strips.Index.PushFrame.sum_speed_eq`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM ofPair boundaryIncrement logIncrement logIncrement_eq)

noncomputable section

namespace BorderedFloer.Strips.Index

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ}
  {S S' : Linear.GluingSystem ι 1} {D : BranchedSystem X g S S'} [CompactSpace X]

namespace PushFrame

variable (F : PushFrame D) (v : LineField D)

/-- Over a point at which charts `E` single out the sheets and the frame turns with the speeds `φ`,
the square of the determinant is a constant times the turns over the field. -/
theorem fibreDet_end {E : Fin g → ι} (hE : Injective E) (hun : ∀ i, E i ∉ D.branched) {y : ℝ × ℝ}
    (hy : y ∈ strip) (hrow : ∀ i n, y ∈ D.toBranchedCharts.dom (E i) ∧
      D.row (E i) y n = if n.1 = E i then 1 else 0)
    (hbr : ∀ k ∈ D.branched, equivRealProdCLM.symm y ≠ D.value k)
    {φ : Fin g → ℝ} {B : Matrix D.Column (Fin g) ℂ}
    (hframe : ∀ n j, F.frame y n j =
      Complex.exp (((y.1 * (φ j - D.angle) : ℝ) : ℂ) * Complex.I) * B n j) :
    F.fibreDet v (equivRealProdCLM.symm y) =
      (Matrix.of fun i => B ⟨E i, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).det ^ 2 *
        (∏ j, Complex.exp (((y.1 * (φ j - D.angle) : ℝ) : ℂ) * Complex.I)) ^ 2 /
        (∏ i, v.value (E i) (equivRealProdCLM.symm y)) ^ 2 := by
  have hd : ∀ i, y ∈ D.toBranchedCharts.dom (E i) := fun i =>
    (hrow i ⟨E i, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).1
  have hread : ∀ i, holoMap (D.toBranchedCharts.read (E i)) y = y := fun i => by
    rw [holoMap, BranchedCharts.read, if_neg (hun i), id, ContinuousLinearEquiv.apply_symm_apply]
  have hinj : Injective fun i => D.toBranchedCharts.point (E i) y := fun a b h => by
    by_contra hne
    have h1 := (hrow a ⟨E a, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).2
    have hsrc : D.toBranchedCharts.point (E a) y ∈ (D.chart (E b)).source := by
      rw [show D.toBranchedCharts.point (E a) y = D.toBranchedCharts.point (E b) y from h]
      exact D.toBranchedCharts.point_mem_source (hd b)
    rw [D.row_eq_factor_mul (hd a) hsrc,
      show D.toBranchedCharts.point (E a) y = D.toBranchedCharts.point (E b) y from h,
      D.toBranchedCharts.coords_point (hd b), (hrow b _).2, if_pos rfl,
      if_neg fun e => hne (hE e), mul_zero] at h1
    exact zero_ne_one h1
  have hran : range (fun i => D.toBranchedCharts.point (E i) y) =
      D.toBranchedCharts.fibre (equivRealProdCLM.symm y) := by
    have hcard : (D.toBranchedCharts.fibre (equivRealProdCLM.symm y)).ncard = g :=
      D.ncard_fibre _ (BranchedCharts.symm_mem_closedStrip hy) hbr
    obtain ⟨d, -, -, hfin, -⟩ := D.isStripMap.exists_degree
    refine Set.eq_of_subset_of_ncard_le (range_subset_iff.2 fun i => ?_) ?_
      (hfin _ (BranchedCharts.symm_mem_closedStrip hy)).1
    · have h := D.toBranchedCharts.point_mem_fibre (hd i)
      rwa [hread i] at h
    · rw [hcard, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [F.fibreDet_eq v (Equiv.refl _) E (fun _ => y) hd hinj hran]
  congr 1
  rw [← mul_pow, mul_comm (Matrix.det _), ← Matrix.det_mul_row]
  congr 2
  ext i j
  simp only [Equiv.refl_apply, Matrix.of_apply, valueRow, Matrix.vecMul, dotProduct, hread i]
  rw [Finset.sum_eq_single ⟨E i, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩ (fun n _ hn => ?_) (by simp),
    (hrow i _).2, if_pos rfl, one_mul, hframe]
  rw [(hrow i n).2, if_neg fun h => hn ?_, zero_mul]
  obtain ⟨k, l⟩ := n
  obtain rfl : k = E i := h
  exact congrArg (Sigma.mk (E i))
    (Fin.ext (D.toBranchedCharts.column_val_eq_zero (n := ⟨E i, l⟩) (hun i)))

/-- At an end the argument changes with the speeds and against the field. -/
theorem im_logIncrement_end {E : Fin g → ι} (hE : Injective E) (hun : ∀ i, E i ∉ D.branched)
    {t : ℝ} (hrow : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i n, (s, t) ∈ D.toBranchedCharts.dom (E i) ∧
      D.row (E i) (s, t) n = if n.1 = E i then 1 else 0)
    (hbr : ∀ k ∈ D.branched, (D.value k).im ≠ t) (hz : ∀ q ∈ v.zeros, (D.proj q).im ≠ t)
    {φ : Fin g → ℝ} {B : Matrix D.Column (Fin g) ℂ}
    (hframe : ∀ s ∈ Icc (0 : ℝ) 1, ∀ n j, F.frame (s, t) n j =
      Complex.exp (((s * (φ j - D.angle) : ℝ) : ℂ) * Complex.I) * B n j)
    {a : Fin g → ℝ} (hv : ∀ j, ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, v.value (E j) (equivRealProdCLM.symm (s, t)) = Complex.exp (L s)) ∧
      (L 1).im - (L 0).im = a j) :
    (logIncrement (fun s => F.fibreDet v (ofPair (s, t))) 0 1).im =
      2 * (∑ j, (φ j - D.angle) - ∑ j, a j) := by
  choose L hL hLe hLa using hv
  set K : ℂ := (Matrix.of fun i => B ⟨E i, ⟨0, D.toBranchedCharts.mult_pos _⟩⟩).det ^ 2
  have hpair : ∀ s : ℝ, ofPair (s, t) = equivRealProdCLM.symm (s, t) := fun s =>
    (Complex.equivRealProdCLM_symm_apply (s, t)).symm
  have hne : ∀ s : ℝ, (∀ k ∈ D.branched, equivRealProdCLM.symm (s, t) ≠ D.value k) ∧
      ∀ q ∈ v.zeros, equivRealProdCLM.symm (s, t) ≠ D.proj q := fun s =>
    ⟨fun k hk e => hbr k hk (by rw [← e]; simp [Complex.equivRealProdCLM_symm_apply]),
      fun q hq e => hz q hq (by rw [← e]; simp [Complex.equivRealProdCLM_symm_apply])⟩
  have hform : ∀ s ∈ Icc (0 : ℝ) 1, F.fibreDet v (ofPair (s, t)) =
      K * (∏ j, Complex.exp (((s * (φ j - D.angle) : ℝ) : ℂ) * Complex.I)) ^ 2 /
        (∏ j, Complex.exp (L j s)) ^ 2 := fun s hs => by
    rw [hpair, F.fibreDet_end v hE hun (y := (s, t)) ⟨hs, trivial⟩ (hrow s hs) (hne s).1
      (hframe s hs), Finset.prod_congr rfl fun j _ => hLe j s hs]
  have hK : K ≠ 0 := fun h0 => by
    have h := (F.fibreDet_regular v (w := equivRealProdCLM.symm (0, t))
      (BranchedCharts.symm_mem_closedStrip ⟨left_mem_Icc.2 zero_le_one, trivial⟩)
      (hne 0).1 (hne 0).2).2.1
    rw [← hpair, hform 0 (left_mem_Icc.2 zero_le_one), h0, zero_mul, zero_div] at h
    exact h rfl
  rw [logIncrement_eq (L := fun s => Complex.log K +
      2 * ∑ j, ((((s * (φ j - D.angle) : ℝ) : ℂ) * Complex.I) - L j s)) zero_le_one
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      (Continuous.continuousOn (by fun_prop)).sub (hL j)))) fun s hs => ?_]
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.im_sum, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, one_mul, ← hLa, Finset.sum_sub_distrib,
      Finset.sum_const_zero]
    ring
  · rw [hform s hs, Complex.exp_add, Complex.exp_log hK, two_mul, ← two_mul,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_sum]
    simp only [Complex.exp_sub, Finset.prod_div_distrib, div_pow, mul_div_assoc]

/-- **The speeds of the frame:** twice the zeros of the field less the branching, plus the changes
of the field at the ends and along the two edges. -/
theorem sum_speed_eq {left right : ℝ}
    (hchange : ∀ T, v.time ≤ T → ∀ e r : ℝ, (e = 0 ∧ r = left) ∨ (e = 1 ∧ r = right) →
      ∃ L : ℝ → ℂ, ContinuousOn L (Icc (-T) T) ∧
        (∀ t ∈ Icc (-T) T, v.edgeSquare (ofPair (e, t)) = Complex.exp (L t)) ∧
        (L T).im - (L (-T)).im = 2 * r) :
    (∑ j, (F.speedTop j - F.speedBot j)) / Real.pi =
      2 * (∑ q ∈ v.zeros, (v.order q : ℝ)) - ∑ k ∈ D.branched, ((D.order k : ℝ) - 1) +
        (∑ j, (v.angleTop j - v.angleBot j) + left - right) / Real.pi := by
  classical
  set bad : Finset ℂ := D.branched.image D.value ∪ v.zeros.image D.proj with hbad
  obtain ⟨T₁, hT₁⟩ := (bad.image fun c => |c.im|).exists_le
  set T := max (max F.time v.time) (max T₁ 0) + 1 with hT
  have hTt : F.time ≤ T ∧ v.time ≤ T ∧ D.height ≤ T ∧ 0 < T ∧ ∀ c ∈ bad, |c.im| < T := by
    have h1 := le_max_left F.time v.time
    have h2 := le_max_right F.time v.time
    have h3 := le_max_left T₁ 0
    have h4 := le_max_right T₁ 0
    have h5 := le_max_left (max F.time v.time) (max T₁ 0)
    have h6 := le_max_right (max F.time v.time) (max T₁ 0)
    have h7 := F.height_lt
    exact ⟨by linarith, by linarith, by linarith, by linarith, fun c hc =>
      (hT₁ _ (Finset.mem_image_of_mem _ hc)).trans_lt (by linarith)⟩
  obtain ⟨hTF, hTv, hTD, hT0, hTb⟩ := hTt
  have hbadre : ∀ c ∈ bad, c.re ∈ Ioo (0 : ℝ) 1 := fun c hc => by
    rcases Finset.mem_union.1 hc with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      exact D.value_mem k hk
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      exact (v.zero_mem q hq).2
  have hreg : ∀ w, w ∉ bad → (∀ k ∈ D.branched, w ≠ D.value k) ∧ ∀ q ∈ v.zeros, w ≠ D.proj q :=
    fun w hw => ⟨fun k hk e => hw (Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, hk, e.symm⟩)),
      fun q hq e => hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, hq, e.symm⟩))⟩
  set m : ℂ → ℤ := fun c =>
    ∑ k ∈ D.branched.filter (fun k => D.value k = c), ((D.order k : ℤ) - 1) -
      2 * ∑ q ∈ v.zeros.filter (fun q => D.proj q = c), v.order q with hm
  have hmem : ∀ z ∈ (Icc (0 : ℝ) 1 ×ℂ Icc (-T) T) \ (bad : Set ℂ), z ∈ closedStrip := fun z hz =>
    (Complex.mem_reProdIm.1 hz.1).1
  have key := boundaryIncrement_eq_sum_order (F := F.fibreDet v) zero_le_one
    (show -T ≤ T by linarith) bad m
    (fun c hc => ⟨hbadre c hc, abs_lt.1 (hTb c hc)⟩)
    (fun z hz => (F.fibreDet_regular v (hmem z hz) (hreg z hz.2).1 (hreg z hz.2).2).1.mono
      fun z' hz' => hmem z' hz')
    (fun z hz => (F.fibreDet_regular v (hmem z hz) (hreg z hz.2).1 (hreg z hz.2).2).2.1)
    (fun c hc => F.hasOrder_fibreDet v (hbadre c hc))
  -- the edges
  have hedge : ∀ e r : ℝ, (e = 0 ∧ r = left) ∨ (e = 1 ∧ r = right) →
      (logIncrement (fun t => F.fibreDet v (ofPair (e, t))) (-T) T).im = -(2 * r) := by
    intro e r her
    obtain ⟨L, hL, hLe, hLr⟩ := hchange T hTv e r her
    have he : e = 0 ∨ e = 1 := her.imp And.left And.left
    have hcs : ∀ t : ℝ, ofPair (e, t) ∈ closedStrip ∧
      (∀ k ∈ D.branched, ofPair (e, t) ≠ D.value k) ∧
        (∀ q ∈ v.zeros, ofPair (e, t) ≠ D.proj q) ∧
        ((ofPair (e, t)).re = 0 ∨ (ofPair (e, t)).re = 1) := fun t => by
      have hre : (ofPair (e, t)).re = e := by simp
      have hnb : ofPair (e, t) ∉ bad := fun h => by
        have := hbadre _ h
        rw [hre] at this
        rcases he with rfl | rfl <;> linarith [this.1, this.2]
      refine ⟨?_, (hreg _ hnb).1, (hreg _ hnb).2, by rwa [hre]⟩
      rcases he with rfl | rfl <;> simp [closedStrip]
    have hfac := fun t => F.fibreDet_regular v (hcs t).1 (hcs t).2.1 (hcs t).2.2.1
    set f : ℝ → ℂ := fun t => F.fibreDet v (ofPair (e, t)) * Complex.exp (L t)
    have hpos : ∀ t ∈ Icc (-T) T, (f t).im = 0 ∧ 0 < (f t).re := fun t ht => by
      simp only [f, ← hLe t ht]
      exact (hfac t).2.2 (hcs t).2.2.2
    have hcon : Continuous fun t : ℝ =>
      F.fibreDet v (ofPair (e, t)) := continuous_iff_continuousAt.2
      fun t => ((hfac t).1.comp (f := fun t : ℝ => ofPair (e, t)) (s := univ)
        (by fun_prop : Continuous fun t : ℝ => ofPair (e, t)).continuousWithinAt
        fun t' _ => (hcs t').1).continuousAt univ_mem
    have hslit : ∀ t ∈ Icc (-T) T, f t ∈ Complex.slitPlane := fun t ht =>
      Complex.mem_slitPlane_iff.2 (Or.inl (hpos t ht).2)
    rw [logIncrement_eq (L := fun t => Complex.log (f t) - L t) (by linarith)
      (((hcon.continuousOn.mul hL.cexp).clog hslit).sub hL) fun t ht => by
        rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht)),
          mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]]
    simp only [Complex.sub_im, Complex.log_im]
    have harg : ∀ t ∈ Icc (-T) T, (f t).arg = 0 := fun t ht =>
      Complex.arg_eq_zero_iff.2 ⟨(hpos t ht).2.le, (hpos t ht).1⟩
    rw [harg T (right_mem_Icc.2 (by linarith)), harg (-T) (left_mem_Icc.2 (by linarith))]
    linarith
  -- the ends
  have hvne : ∀ t : ℝ, T ≤ |t| → ∀ c ∈ bad, c.im ≠ t := fun t ht c hc e => by
    have := hTb c hc
    rw [e] at this
    linarith
  have hb1 : ∀ k ∈ D.branched, D.value k ∈ bad := fun k hk =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk)
  have hb2 : ∀ q ∈ v.zeros, D.proj q ∈ bad := fun q hq =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have hTabs : T ≤ |T| ∧ T ≤ |(-T)| := by rw [abs_neg]; exact ⟨le_abs_self T, le_abs_self T⟩
  have htop := F.im_logIncrement_end v D.end_injective.1 (fun i => (D.end_unbranched i).1)
    (t := T) (fun s hs i n => D.row_endTop ⟨hs, trivial⟩ hTD n)
    (fun k hk => hvne T hTabs.1 _ (hb1 k hk)) (fun q hq => hvne T hTabs.1 _ (hb2 q hq))
    (φ := F.speedTop) (B := F.top) (fun s hs n j => F.frame_top (s, T) ⟨hs, trivial⟩ hTF n j)
    (a := v.angleTop) fun j => v.change_top j T hTv
  have hbot := F.im_logIncrement_end v D.end_injective.2 (fun i => (D.end_unbranched i).2)
    (t := -T) (fun s hs i n => D.row_endBot ⟨hs, trivial⟩ (by simp; linarith) n)
    (fun k hk => hvne (-T) hTabs.2 _ (hb1 k hk)) (fun q hq => hvne (-T) hTabs.2 _ (hb2 q hq))
    (φ := F.speedBot) (B := F.bot)
    (fun s hs n j => F.frame_bot (s, -T) ⟨hs, trivial⟩ (by simp; linarith) n j)
    (a := v.angleBot) fun j => v.change_bot j (-T) (by linarith)
  have him := congrArg Complex.im key
  simp only [boundaryIncrement, Complex.sub_im, Complex.add_im,
    hedge 0 left (Or.inl ⟨rfl, rfl⟩), hedge 1 right (Or.inr ⟨rfl, rfl⟩), htop, hbot] at him
  -- the sum of the orders
  have hsum : ∑ c ∈ bad, m c =
      ∑ k ∈ D.branched, ((D.order k : ℤ) - 1) - 2 * ∑ q ∈ v.zeros, v.order q := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_fiberwise_of_maps_to hb1, Finset.sum_fiberwise_of_maps_to hb2]
  rw [hsum] at him
  simp [Complex.mul_im] at him
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at him ⊢
  have hπ := Real.pi_ne_zero
  field_simp
  linarith

end PushFrame

end BorderedFloer.Strips.Index
