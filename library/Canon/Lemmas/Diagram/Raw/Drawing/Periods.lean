/-
The arcs of a drawn code cut each curve through a crossing into a period.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Arcs and periods

Following a curve of a drawing from one crossing to the next runs through every arc on the curve
once and returns after exactly one period.

* `Diagram.RawPD.ComplexDrawing.sum_integral_arcs`: the integrals of a periodic function over the
  arcs of a curve add up to the integral over a period.
-/

open Set Function

namespace Diagram

namespace RawPD

namespace ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} (A : P.ComplexDrawing o k)

/-- **The arcs on a curve through a crossing make up one period.** -/
theorem sum_integral_arcs {i : Fin k} (hi : ∃ d, A.comp d = i) {g : ℝ → ℂ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    (∑ d, if o.out d = true ∧ A.comp d = i then ∫ t in A.par d..A.par d + A.step d, g t else 0) =
      ∫ t in (0 : ℝ)..2 * Real.pi, g t := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- an arc that starts on the curve
  obtain ⟨d₀, hd₀, hi₀⟩ : ∃ d, o.out d = true ∧ A.comp d = i := by
    obtain ⟨d, hd⟩ := hi
    by_cases h : o.out d = true
    · exact ⟨d, h, hd⟩
    · exact ⟨P.opp d, by rw [o.out_opp]; simpa using h, (A.comp_opp d).trans hd⟩
  let next : P.Dart → P.Dart := fun d => P.opp (P.edge d)
  have hnext : Injective next := by
    intro a b h
    have h' : P.edge a = P.edge b :=
      Prod.ext (congrArg Prod.fst h :) (add_left_injective _ (congrArg Prod.snd h :))
    simpa [P.edge_edge] using congrArg P.edge h'
  have hout : ∀ j, o.out (next^[j] d₀) = true := by
    intro j
    induction j with
    | zero => exact hd₀
    | succ j ih =>
      rw [iterate_succ_apply', o.out_opp, o.out_edge, ih]
      rfl
  let e : ℕ → P.Dart := fun j => next^[j] d₀
  let p : ℕ → ℝ := fun j => A.par d₀ + ∑ m ∈ Finset.range j, A.step (e m)
  have hp : ∀ j, p (j + 1) = p j + A.step (e j) := fun j => by
    simp only [p, Finset.sum_range_succ]
    ring
  have hpos : ∀ j, p j < p (j + 1) := fun j => by
    rw [hp]
    linarith [A.step_pos _ (hout j)]
  have hmono : StrictMono p := strictMono_nat_of_lt_succ hpos
  have hat : ∀ j, SameParam (A.comp (e j)) i (A.par (e j)) (p j) := by
    intro j
    induction j with
    | zero => exact ⟨hi₀, 0, by simp [e, p]⟩
    | succ j ih =>
      obtain ⟨hc, m, hm⟩ := A.sameParam_edge _ (hout j)
      obtain ⟨hc', m', hm'⟩ := ih
      refine ⟨?_, m + m', ?_⟩
      · simp only [e, iterate_succ_apply']
        rw [A.comp_opp, hc]
        exact hc'
      · simp only [e, iterate_succ_apply', next]
        rw [A.par_opp, hp]
        push_cast
        simp only [e, next] at hm hm' ⊢
        linarith
  -- no point of a crossing strictly inside an arc
  have hfree : ∀ j, ∀ x ∈ Ioo (p j) (p (j + 1)), A.IsSimple i x := by
    intro j x hx
    obtain ⟨hc, m, hm⟩ := hat j
    rw [hp] at hx
    refine IsSimple.of_sameParam (A.isSimple_of_mem (hout j)
      (θ := x - p j) ⟨by linarith [hx.1], by linarith [hx.2]⟩) ⟨hc.symm, -m, ?_⟩
    simp only [e] at hm ⊢
    push_cast
    linarith
  have hlocate : ∀ N x, p 0 ≤ x → x < p N → ∃ j < N, p j ≤ x ∧ x < p (j + 1) := by
    intro N
    induction N with
    | zero => intro x h h'; exact absurd h (not_le.2 h')
    | succ N ih =>
      intro x h h'
      by_cases hx : x < p N
      · obtain ⟨j, hj, hj'⟩ := ih x h hx
        exact ⟨j, hj.trans (Nat.lt_succ_self N), hj'⟩
      · exact ⟨N, Nat.lt_succ_self N, not_lt.1 hx, h'⟩
  have hhit : ∀ N x, p 0 ≤ x → x < p N → ¬ A.IsSimple i x → ∃ j < N, p j = x := by
    intro N x h h' hns
    obtain ⟨j, hj, hj₁, hj₂⟩ := hlocate N x h h'
    exact ⟨j, hj, hj₁.eq_or_lt.resolve_right fun hlt => hns (hfree j x ⟨hlt, hj₂⟩)⟩
  -- the walk returns after one period
  have hper₀ : d₀ ∈ periodicPts next := hnext.mem_periodicPts d₀
  set L := minimalPeriod next d₀
  have hL : 0 < L := minimalPeriod_pos_of_mem_periodicPts hper₀
  have heL : e L = d₀ := iterate_minimalPeriod
  have hinj : ∀ a < L, ∀ b < L, e a = e b → a = b := fun a ha b hb h =>
    iterate_injOn_Iio_minimalPeriod ha hb h
  obtain ⟨M, hM⟩ : ∃ M : ℤ, p L = p 0 + M * (2 * Real.pi) := by
    obtain ⟨-, m, hm⟩ := hat L
    rw [heL] at hm
    refine ⟨-m, ?_⟩
    simp only [p, Finset.range_zero, Finset.sum_empty, add_zero] at hm ⊢
    push_cast
    linarith
  have hM0 : 0 < M := by
    by_contra h
    have h' : (M : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
    nlinarith [hmono hL]
  have hM1 : M = 1 := by
    by_contra h
    have h2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    have hsame : SameParam (A.comp d₀) i (A.par d₀) (p 0 + 2 * Real.pi) :=
      ⟨hi₀, -1, by simp [p]⟩
    obtain ⟨j, hj, hje⟩ := hhit L (p 0 + 2 * Real.pi) (by linarith) (by rw [hM]; nlinarith)
      fun hs => A.not_isSimple_par d₀ (hs.of_sameParam hsame)
    have hd := A.eq_of_sameParam (e j) d₀ (hout j) hd₀ ((hje ▸ hat j).trans hsame.symm)
    obtain rfl := hinj j hj 0 hL hd
    linarith
  rw [hM1, Int.cast_one, one_mul] at hM
  -- the arcs on the curve are the arcs of the walk
  have hset : (Finset.univ.filter fun d => o.out d = true ∧ A.comp d = i) =
      (Finset.range L).image e := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨hd, hc⟩ => ?_, fun ⟨j, _, hje⟩ => hje ▸ ⟨hout j, (hat j).1⟩⟩
    obtain ⟨x, ⟨hx, hx'⟩, m, hm⟩ : ∃ x ∈ Ico (p 0) (p L),
        ∃ m : ℤ, A.par d - x = m * (2 * Real.pi) := by
      refine ⟨toIcoMod hpi (p 0) (A.par d), hM ▸ toIcoMod_mem_Ico hpi _ _,
        toIcoDiv hpi (p 0) (A.par d), ?_⟩
      rw [self_sub_toIcoMod, zsmul_eq_mul]
    have hsame : SameParam (A.comp d) i (A.par d) x := ⟨hc, m, hm⟩
    obtain ⟨j, hj, hje⟩ := hhit L x hx hx' fun hs => A.not_isSimple_par d (hs.of_sameParam hsame)
    exact ⟨j, hj, A.eq_of_sameParam _ _ (hout j) hd ((hje ▸ hat j).trans hsame.symm)⟩
  rw [← Finset.sum_filter, hset, Finset.sum_image fun a ha b hb h =>
    hinj a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb) h]
  calc ∑ j ∈ Finset.range L, ∫ t in A.par (e j)..A.par (e j) + A.step (e j), g t
      = ∑ j ∈ Finset.range L, ∫ t in p j..p (j + 1), g t := by
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨-, m, hm⟩ := hat j
        have hj := hp j
        rw [← intervalIntegral.integral_congr (f := fun t => g (t + (-m : ℤ) * (2 * Real.pi))) (g := g)
          fun t _ => hper.int_mul (-m) t, intervalIntegral.integral_comp_add_right]
        congr 1 <;> push_cast <;> linarith
    _ = ∫ t in p 0..p L, g t :=
        intervalIntegral.sum_integral_adjacent_intervals fun a _ => hg.intervalIntegrable _ _
    _ = _ := by rw [hM, hper.intervalIntegral_add_eq (p 0) 0, zero_add]

end ComplexDrawing

end RawPD

end Diagram
