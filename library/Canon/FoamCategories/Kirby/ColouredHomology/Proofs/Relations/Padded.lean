/-
Layers with straight pictures below and above.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Storeys

/-!
# Padded layers

A layer with straight pictures put below and above it has simple curves: of depth `D`, with the
layer between the levels `b` and `b + 1`.  Padding keeps the map of the layer.

## Main definitions and results

* `FoamCat.KirbyColour.paddedCurve`: the curves.
* `FoamCat.KirbyColour.IsLayer.isStacked_padded_below`, `IsLayer.isStacked_padded_above`: padding.
* `FoamCat.KirbyColour.IsLayer.exists_isPlanar_padded`: the picture and its map.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {p : Parallel m → ℝ → ℝ} {l y : ℝ → ℝ}

/-- The curves of a layer between the levels `b` and `b + 1` of a picture of depth `D` which is
straight elsewhere. -/
def paddedCurve (D b : ℝ) (j : ℕ) (p : Parallel m → ℝ → ℝ) (l y : ℝ → ℝ) :
    Option (Parallel m) → ℝ → ℝ × ℝ
  | some a => graphCurve D a.2 fun v => p a (v - b)
  | none => riseCurve j (fun w => b + l ((D - b) * w)) fun w => y ((D - b) * w)

/-- Without padding it is the layer. -/
theorem paddedCurve_layer : paddedCurve 1 0 j p l y = layerCurve j p l y := by
  funext α u
  rcases α with _ | a <;> simp [paddedCurve, graphCurve, riseCurve, layerCurve]

theorem contDiff_paddedCurve (h : IsLayer m i j p l y) (D b : ℝ) :
    ∀ α, ContDiff ℝ ∞ (paddedCurve D b j p l y α)
  | some a => contDiff_graphCurve ((h.contDiff_path a).comp (contDiff_id.sub contDiff_const))
  | none => contDiff_riseCurve
      (contDiff_const.add (h.contDiff_level.comp (contDiff_const.mul contDiff_id)))
      (h.contDiff_place.comp (contDiff_const.mul contDiff_id))

namespace IsLayer

variable (h : IsLayer m i j p l y) {D b e : ℝ}

include h

/-- **A straight picture below** moves the layer up. -/
theorem isStacked_padded_below (hb : 0 ≤ b) (hbD : b + 1 ≤ D) (he : 0 < e) :
    IsStacked e D (layerComp i) (Sigma.fst (β := fun k => Fin (m k))) (layerComp i)
      (paddedCurve (e + D) (e + b) j p l y) (straightCurve e) (paddedCurve D b j p l y) some
      (fun a => orientMap a.2 a.2 0 (e / (e + D))) id
      (fun α => α.elim (fun v => v) fun a => orientMap a.2 a.2 (e / (e + D)) (D / (e + D))) := by
  have hd : 0 < e + D := by linarith
  have q₁ : e / (e + D) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos he hd, (div_lt_one hd).2 (by linarith)⟩
  have q₂ : 0 < D / (e + D) := div_pos (by linarith) hd
  have qs : e / (e + D) + D / (e + D) = 1 := by rw [← add_div, div_self hd.ne']
  have hpos : ∀ (k : ℕ) (x : ℝ), 0 < x → 0 < parallelSign k * (x * parallelSign k) :=
    fun k x hx => by rw [mul_left_comm, parallelSign_mul_self, mul_one]; exact hx
  refine ⟨contDiff_paddedCurve h _ _, fun a => rfl, fun α => rfl,
    fun a v => (hasDerivAt_orientMap ..).differentiableAt, fun α => ?_,
    fun a => deriv_orientMap_pos (hpos _ _ q₁.1), fun α => ?_,
    fun a v hv => orientMap_mem (by simp) (by rw [zero_add]; exact Ioo_subset_Icc_self q₁) hv,
    fun α v hv => ?_, fun a v hv => ?_, fun α v hv => ?_, fun α u hu => ?_,
    fun a v hv ev => ?_, fun α v hv ev => ?_, fun a v hv ev => ?_, fun α v hv ev => ?_,
    fun a α v w hv hw hc ev ew eq => ?_⟩
  · rcases α with _ | a
    exacts [differentiable_id, fun v => (hasDerivAt_orientMap ..).differentiableAt]
  · rcases α with _ | a
    exacts [isParameterChange_id.deriv_pos, deriv_orientMap_pos (hpos _ _ q₂)]
  · rcases α with _ | a
    exacts [hv, orientMap_mem (Ioo_subset_Icc_self q₁) (by rw [qs]; simp) hv]
  · obtain ⟨h0, h1⟩ := orient_mem a.2 hv
    simp only [paddedCurve, graphCurve, straightCurve, orient_orientMap]
    rw [show (e + D) * (0 + e / (e + D) * orient a.2 v) = e * orient a.2 v by field_simp; ring,
      h.path_early a _ (by nlinarith)]
  · rcases α with _ | a
    · simp only [paddedCurve, riseCurve, Option.elim, id]
      rw [show e + D - (e + b) = D - b by ring, add_assoc]
    · simp only [paddedCurve, graphCurve, Option.elim, id, orient_orientMap]
      rw [show (e + D) * (e / (e + D) + D / (e + D) * orient a.2 v) = e + D * orient a.2 v by
        field_simp, show e + D * orient a.2 v - (e + b) = D * orient a.2 v - b by ring]
  · rcases α with _ | a
    · exact .inr ⟨none, u, hu, rfl, rfl⟩
    obtain ⟨h0, h1⟩ := orient_mem a.2 hu
    rcases le_or_gt ((e + D) * orient a.2 u) e with ho | ho
    · refine .inl ⟨a, orient a.2 ((e + D) * orient a.2 u / e),
        orient_mem _ ⟨by positivity, (div_le_one he).2 ho⟩, rfl, ?_⟩
      simp only [orientMap, orient_orient]
      conv_rhs => rw [← orient_orient a.2 u]
      congr 1
      field_simp
      ring
    · refine .inr ⟨some a, orient a.2 (((e + D) * orient a.2 u - e) / D), orient_mem _
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by nlinarith)⟩,
        rfl, ?_⟩
      simp only [Option.elim, orientMap, orient_orient]
      conv_rhs => rw [← orient_orient a.2 u]
      congr 1
      field_simp [show D ≠ 0 by linarith]
      ring
  · have : orient a.2 v = 0 := by simpa [straightCurve, he.ne'] using ev
    simp only [orientMap, this, mul_zero, add_zero]
    exact (eq_orient_of_orient_eq this).symm
  · rcases α with _ | a
    · rfl
    · have : orient a.2 v = 1 := by
        simpa [paddedCurve, graphCurve, show D ≠ 0 by linarith] using ev
      simp only [Option.elim, orientMap, this, mul_one, qs]
      exact (eq_orient_of_orient_eq this).symm
  · have : orient a.2 v = 1 := by simpa [straightCurve, he.ne'] using ev
    exact orient_mem_Ioo _ (by simpa [this] using q₁)
  · rcases α with _ | a
    · simp only [paddedCurve, riseCurve] at ev
      linarith [h.level_pos ((D - b) * arcParam j v)]
    · have : orient a.2 v = 0 := by
        simpa [paddedCurve, graphCurve, show D ≠ 0 by linarith] using ev
      exact orient_mem_Ioo _ (by simpa [this] using q₁)
  · rcases α with _ | a'
    · simp only [paddedCurve, riseCurve] at ew
      linarith [h.level_pos ((D - b) * arcParam j w)]
    have a1 : orient a.2 v = 1 := by simpa [straightCurve, he.ne'] using ev
    have a2 : orient a'.2 w = 0 := by
      simpa [paddedCurve, graphCurve, show D ≠ 0 by linarith] using ew
    simp only [straightCurve, paddedCurve, graphCurve, a2, mul_zero] at eq
    rw [h.path_early a' _ (by linarith)] at eq
    obtain rfl : a = a' := parallel_ext hc (Lasagna.Strand.copyRadius_injective eq)
    exact ⟨rfl, by simp [orientMap, a1, a2]⟩

open Classical in
/-- **A straight picture above** lengthens the arc. -/
theorem isStacked_padded_above (hb : 0 ≤ b) (hbD : b + 1 ≤ D) (he : 0 < e) :
    IsStacked D e (layerComp i) (layerComp i) (Sigma.fst (β := fun k => Fin (addPair m i k)))
      (paddedCurve (D + e) b j p l y) (paddedCurve D b j p l y) (straightCurve e) id
      (fun α => α.elim
        (orientMap (j + 1) (j + 1) (e / (2 * (D + e - b))) ((D - b) / (D + e - b)))
        fun a => orientMap a.2 a.2 0 (D / (D + e)))
      (fun x => (splitParallel h.le x).elim some fun _ => none)
      (fun x => (splitParallel h.le x).elim
        (fun a => orientMap x.2 a.2 (D / (D + e)) (e / (D + e)))
        fun t => if t then
          orientMap (j + 1) (j + 1) (1 - e / (2 * (D + e - b))) (e / (2 * (D + e - b)))
        else orientMap j (j + 1) (e / (2 * (D + e - b))) (-(e / (2 * (D + e - b))))) := by
  have hd : 0 < D + e := by linarith
  have hr : 0 < D + e - b := by linarith
  set q := e / (2 * (D + e - b)) with hqdef
  set ρ := (D - b) / (D + e - b) with hρdef
  have hq : 0 < q := div_pos he (by linarith)
  have hρ : 0 < ρ := div_pos (by linarith) hr
  have hqρ : 2 * q + ρ = 1 := by
    rw [hqdef, hρdef]
    field_simp
    ring
  have q₁ : D / (D + e) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  have q₂ : 0 < e / (D + e) := div_pos he hd
  have qs : D / (D + e) + e / (D + e) = 1 := by rw [← add_div, div_self hd.ne']
  have hpos : ∀ (k k' : ℕ) (x : ℝ), parallelSign k = parallelSign k' → 0 < x →
      0 < parallelSign k' * (x * parallelSign k) :=
    fun k k' x e hx => by rw [e, mul_left_comm, parallelSign_mul_self, mul_one]; exact hx
  have hnew : ∀ a : Parallel m, parallelSign (newParallel i j a).2 = parallelSign a.2 :=
    parallelSign_newNumber i j
  have hneg : ∀ v, 0 < deriv (orientMap j (j + 1) q (-q)) v := deriv_orientMap_pos (by
    rw [parallelSign_succ, show -parallelSign j * (-q * parallelSign j) =
      q * (parallelSign j * parallelSign j) by ring, parallelSign_mul_self, mul_one]
    exact hq)
  have hfar : ∀ (t : Bool) {s : ℝ}, 0 ≤ s →
      l ((if t then 1 else -1) * (D - b + e * s)) = D - b + e * s ∧
        y ((if t then 1 else -1) * (D - b + e * s)) = copyRadius (if t then j + 1 else j) := by
    intro t s hs
    have hge : 1 ≤ D - b + e * s := by nlinarith
    cases t <;> simp only [if_true, if_false, Bool.false_eq_true, one_mul, neg_one_mul]
    · exact ⟨(h.level_eq _ (by rw [abs_neg, abs_of_pos] <;> linarith)).trans
        (by rw [abs_neg, abs_of_pos]; linarith), h.place_left _ (by linarith)⟩
    · exact ⟨(h.level_eq _ (by rw [abs_of_pos] <;> linarith)).trans (abs_of_pos (by linarith)),
        h.place_right _ (by linarith)⟩
  refine ⟨contDiff_paddedCurve h _ _, fun α => rfl, fun x => ?_, fun α => ?_, fun x => ?_,
    fun α => ?_, fun x => ?_, fun α v hv => ?_, fun x v hv => ?_, fun α v hv => ?_,
    fun x v hv => ?_, fun α u hu => ?_, fun α v hv ev => ?_, fun x v hv ev => ?_,
    fun α v hv ev => ?_, fun x v hv ev => ?_, fun α x v w hv hw hc ev ew eq => ?_⟩
  · rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rw [splitParallel_new]; rfl
    · rw [splitParallel_pair]; rfl
  · rcases α with _ | a <;> exact fun v => (hasDerivAt_orientMap ..).differentiableAt
  · rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rw [splitParallel_new]
      exact fun v => (hasDerivAt_orientMap ..).differentiableAt
    · rw [splitParallel_pair]
      cases t <;> exact fun v => (hasDerivAt_orientMap ..).differentiableAt
  · rcases α with _ | a
    exacts [deriv_orientMap_pos (hpos _ _ _ rfl hρ), deriv_orientMap_pos (hpos _ _ _ rfl q₁.1)]
  · rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rw [splitParallel_new]
      exact deriv_orientMap_pos (hpos _ _ _ (hnew a) q₂)
    · rw [splitParallel_pair]
      cases t
      exacts [hneg, deriv_orientMap_pos (hpos _ _ _ rfl hq)]
  · rcases α with _ | a
    · exact orientMap_mem ⟨hq.le, by linarith⟩ ⟨by linarith, by linarith⟩ hv
    · exact orientMap_mem (by simp) (by rw [zero_add]; exact Ioo_subset_Icc_self q₁) hv
  · rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rw [splitParallel_new]
      exact orientMap_mem (Ioo_subset_Icc_self q₁) (by rw [qs]; simp) hv
    · rw [splitParallel_pair]
      cases t
      · exact orientMap_mem ⟨hq.le, by linarith⟩ (by simp) hv
      · exact orientMap_mem ⟨by linarith, by linarith⟩ (by simp) hv
  · rcases α with _ | a
    · simp only [id, Option.elim, paddedCurve, riseCurve, arcParam, orient_orientMap]
      rw [show (D + e - b) * (2 * (q + ρ * orient (j + 1) v) - 1) =
        (D - b) * (2 * orient (j + 1) v - 1) by
          rw [hqdef, hρdef]; field_simp; ring]
    · simp only [id, Option.elim, paddedCurve, graphCurve, orient_orientMap, zero_add]
      rw [show (D + e) * (D / (D + e) * orient a.2 v) = D * orient a.2 v by field_simp]
  · rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨h0, h1⟩ := orient_mem (newParallel i j a).2 hv
      simp only [splitParallel_new, Sum.elim_inl, paddedCurve, graphCurve, straightCurve,
        orient_orientMap]
      rw [show (D + e) * (D / (D + e) + e / (D + e) * orient (newParallel i j a).2 v) =
        D + e * orient (newParallel i j a).2 v by field_simp,
        h.path_late a _ (by nlinarith)]
      rfl
    · obtain ⟨h0, h1⟩ := orient_mem (pairParallel h.le t).2 hv
      have hw : (D + e - b) * arcParam j ((if t then orientMap (j + 1) (j + 1) (1 - q) q
          else orientMap j (j + 1) q (-q)) v) =
          (if t then 1 else -1) * (D - b + e * orient (pairParallel h.le t).2 v) := by
        cases t <;> simp only [if_true, if_false, Bool.false_eq_true, arcParam, orient_orientMap,
          pairParallel_val] <;> rw [hqdef] <;> field_simp <;> ring
      obtain ⟨el, ey⟩ := hfar t h0
      simp only [splitParallel_pair, Sum.elim_inr, paddedCurve, riseCurve, straightCurve, hw]
      rw [el, ey]
      simp only [pairParallel_val]
      exact Prod.ext (by simp only; ring) rfl
  · rcases α with _ | a
    · obtain ⟨h0, h1⟩ := orient_mem (j + 1) hu
      rcases lt_or_ge (orient (j + 1) u) q with ho | ho
      · refine .inr ⟨pairParallel h.le false, orient j ((q - orient (j + 1) u) / q), orient_mem _
          ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).2 (by linarith)⟩,
          by rw [splitParallel_pair]; rfl, ?_⟩
        simp only [splitParallel_pair, Sum.elim_inr, if_false, Bool.false_eq_true, orientMap,
          orient_orient]
        conv_rhs => rw [← orient_orient (j + 1) u]
        congr 1
        field_simp
        ring
      rcases lt_or_ge (1 - q) (orient (j + 1) u) with ho' | ho'
      · refine .inr ⟨pairParallel h.le true, orient (j + 1) ((orient (j + 1) u - (1 - q)) / q),
          orient_mem _ ⟨div_nonneg (by linarith) hq.le, (div_le_one hq).2 (by linarith)⟩,
          by rw [splitParallel_pair]; rfl, ?_⟩
        simp only [splitParallel_pair, Sum.elim_inr, if_true, orientMap, orient_orient]
        conv_rhs => rw [← orient_orient (j + 1) u]
        congr 1
        field_simp
        ring
      · refine .inl ⟨none, orient (j + 1) ((orient (j + 1) u - q) / ρ), orient_mem _
          ⟨div_nonneg (by linarith) hρ.le, (div_le_one hρ).2 (by linarith)⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        conv_rhs => rw [← orient_orient (j + 1) u]
        congr 1
        field_simp
        ring
    · obtain ⟨h0, h1⟩ := orient_mem a.2 hu
      rcases le_or_gt ((D + e) * orient a.2 u) D with ho | ho
      · refine .inl ⟨some a, orient a.2 ((D + e) * orient a.2 u / D),
          orient_mem _ ⟨div_nonneg (mul_nonneg hd.le h0) (by linarith),
            (div_le_one (by linarith)).2 ho⟩, rfl, ?_⟩
        simp only [Option.elim, orientMap, orient_orient]
        conv_rhs => rw [← orient_orient a.2 u]
        congr 1
        field_simp [show D ≠ 0 by linarith]
        ring
      · refine .inr ⟨newParallel i j a,
          orient (newParallel i j a).2 (((D + e) * orient a.2 u - D) / e), orient_mem _
          ⟨div_nonneg (by linarith) he.le, (div_le_one he).2 (by nlinarith)⟩,
          by rw [splitParallel_new]; rfl, ?_⟩
        simp only [splitParallel_new, Sum.elim_inl, orientMap, orient_orient]
        conv_rhs => rw [← orient_orient a.2 u]
        congr 1
        field_simp
        ring
  · rcases α with _ | a
    · simp only [paddedCurve, riseCurve] at ev
      linarith [h.level_pos ((D - b) * arcParam j v)]
    · have : orient a.2 v = 0 := by
        simpa [paddedCurve, graphCurve, show D ≠ 0 by linarith] using ev
      simp only [Option.elim, orientMap, this, mul_zero, add_zero]
      exact (eq_orient_of_orient_eq this).symm
  · have a1 : orient x.2 v = 1 := by simpa [straightCurve, he.ne'] using ev
    rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · simp only [splitParallel_new, Sum.elim_inl, orientMap, a1, mul_one, qs]
      rw [← orient_congr (hnew a)]
      exact (eq_orient_of_orient_eq a1).symm
    · simp only [splitParallel_pair, Sum.elim_inr]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at a1 <;>
        simp only [if_true, if_false, Bool.false_eq_true, orientMap, a1] <;> norm_num
      · rw [orient_succ, sub_zero]
        exact (eq_orient_of_orient_eq a1).symm
      · exact (eq_orient_of_orient_eq a1).symm
  · rcases α with _ | a
    · obtain ⟨h0, h1⟩ := orient_mem (j + 1) (show v ∈ Icc (0 : ℝ) 1 by
        rcases hv with rfl | rfl <;> simp)
      exact orient_mem_Ioo _ ⟨by nlinarith, by nlinarith⟩
    · have : orient a.2 v = 1 := by
        simpa [paddedCurve, graphCurve, show D ≠ 0 by linarith] using ev
      exact orient_mem_Ioo _ (by simpa [this] using q₁)
  · have a2 : orient x.2 v = 0 := by simpa [straightCurve, he.ne'] using ev
    rcases exists_old_or_pair h.le x with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · simp only [splitParallel_new, Sum.elim_inl, orientMap, a2, mul_zero, add_zero]
      exact orient_mem_Ioo _ q₁
    · simp only [splitParallel_pair, Sum.elim_inr]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at a2 <;>
        simp only [if_true, if_false, Bool.false_eq_true, orientMap, a2, mul_zero, add_zero] <;>
        exact orient_mem_Ioo _ ⟨by linarith, by linarith⟩
  · have a2 : orient x.2 w = 0 := by simpa [straightCurve, he.ne'] using ew
    simp only [straightCurve] at eq
    rcases α with _ | a
    · obtain ⟨t, ho, ht⟩ : ∃ t : Bool, orient (j + 1) v = (if t then 1 else 0) ∧
          y ((D - b) * arcParam j v) = copyRadius (if t then j + 1 else j) := by
        rcases arcParam_end j hv with ha | ha <;> rw [arcParam] at ha
        · refine ⟨false, by simp only [Bool.false_eq_true, if_false]; linarith, ?_⟩
          rw [arcParam, ha, ← (hfar false le_rfl).2]
          simp [mul_comm]
        · refine ⟨true, by simp only [if_true]; linarith, ?_⟩
          rw [arcParam, ha, ← (hfar true le_rfl).2]
          simp
      simp only [paddedCurve, riseCurve, ht] at eq
      have hx : x = pairParallel h.le t := parallel_ext hc.symm
        (Lasagna.Strand.copyRadius_injective eq).symm
      subst hx
      simp only [splitParallel_pair, Sum.elim_inr, id, Option.elim, true_and]
      cases t <;> simp only [pairParallel_val, if_true, if_false, Bool.false_eq_true] at a2 ho <;>
        simp only [if_true, if_false, Bool.false_eq_true, orientMap, a2, ho, mul_zero, mul_one,
          add_zero]
      all_goals (congr 1; linarith)
    · have a1 : orient a.2 v = 1 := by
        simpa [paddedCurve, graphCurve, show D ≠ 0 by linarith] using ev
      simp only [paddedCurve, graphCurve, a1, mul_one] at eq
      rw [h.path_late a _ (by linarith)] at eq
      have hx : x = newParallel i j a :=
        parallel_ext hc.symm (Lasagna.Strand.copyRadius_injective eq).symm
      subst hx
      simp only [splitParallel_new, Sum.elim_inl, id, Option.elim, orientMap, a1, a2, mul_one,
        mul_zero, zero_add, add_zero, true_and]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : Type} [CommRing R] {N : ℕ}
  (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L)

/-- **Padding keeps the map**: below by `b`, above by `a`. -/
theorem exists_isPlanar_padded {a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    (∃ (hP : IsPlanar (b + 1) m (addPair m i) (layerComp i)
        (paddedCurve (b + 1) (b + 0) j p l y)) (hd : 0 < b + 1),
      hP.map A T hd = birthMap A T h.le rfl ∧ hP.flip.map A T hd = deathMap A T h.le rfl) ∧
    ∃ (hP : IsPlanar (1 + a) m (addPair m i) (layerComp i) (paddedCurve (1 + a) 0 j p l y))
      (hd : 0 < 1 + a),
      hP.map A T hd = birthMap A T h.le rfl ∧ hP.flip.map A T hd = deathMap A T h.le rfl := by
  constructor
  · have hs := h.isStacked_padded_below (D := 1) (b := 0) le_rfl (by norm_num) hb
    rw [paddedCurve_layer] at hs
    have hS := isPlanar_straight (m := m) hb
    have hP := hs.isPlanar hS h.isPlanar hb one_pos
    refine ⟨hP, by linarith, ?_, ?_⟩
    · rw [hs.map_eq hS h.isPlanar A T hb one_pos, map_straight, LinearMap.comp_id]
      exact h.map_eq_birthMap A T rfl
    · have hd' : (0 : ℝ) < 1 + b := by linarith
      refine Eq.trans ?_ (h.map_flip_eq_deathMap A T rfl)
      have key := hs.flip.map_eq h.isPlanar_flip hS.flip A T one_pos hb
      rw [hS.map_congr A T hS.flip hb (by simp only [flipCurve_straightCurve]), map_straight,
        LinearMap.id_comp] at key
      refine Eq.trans ?_ key
      congr 1; exact add_comm _ _
  · have hs := h.isStacked_padded_above (D := 1) (b := 0) le_rfl (by norm_num) ha
    rw [paddedCurve_layer] at hs
    have hS := isPlanar_straight (m := addPair m i) ha
    have hP := hs.isPlanar h.isPlanar hS one_pos ha
    refine ⟨hP, by linarith, ?_, ?_⟩
    · rw [hs.map_eq h.isPlanar hS A T one_pos ha, map_straight, LinearMap.id_comp]
      exact h.map_eq_birthMap A T rfl
    · refine Eq.trans ?_ (h.map_flip_eq_deathMap A T rfl)
      have key := hs.flip.map_eq hS.flip h.isPlanar_flip A T ha one_pos
      rw [hS.map_congr A T hS.flip ha (by simp only [flipCurve_straightCurve]), map_straight,
        LinearMap.comp_id] at key
      refine Eq.trans ?_ key
      congr 1; exact add_comm _ _

end IsLayer

end FoamCat.KirbyColour

end
