import Canon.LMO.IotaCompleted
import Canon.LMO.Iota.Sanity
import Canon.LMO.Invariant.Sanity
import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.Jacobi.EpsilonWeight

/-!
# Tests for the map `ι_n` on formal series of chord diagrams

* The terms of the image: the term of degree `e`, a combination of graphs with `2e` trivalent
  vertices, is `ι_n` of the term with `nk + e` chords.
* It extends `ι_n`: on a series with finitely many terms, that is on an element `x` of the space
  of chord diagrams, the image is the series of the homogeneous parts of `ι_n(x)`; it has
  finitely many terms and their sum is `ι_n(x)`. Here the terms with fewer than `nk` chords,
  which the formula does not read, are killed by `ι_n`.
* It is continuous: the terms of the image of degree at most `e` depend only on the terms with
  at most `nk + e` chords. A linear map that agrees with `ι_n` on the finite series and is
  continuous in this sense is this map: the extension is unique.
* Link with the class `[ι_n(z)]` used for the invariants `Ω_n`: it is the class, modulo the
  graphs of degree greater than `n`, of the sum of the terms of degree at most `n` of the image.
* Values on one circle. For `n = 1` the term of degree zero of the image comes from the term
  with one chord, the diagram `Θ` going to `-2`, and the term of degree one, with two vertices,
  from the term with two chords, two chords side by side going to `1/6` and two crossing chords
  to `-1/3` of the theta graph. For `n = 2` the term of degree zero comes from the term with two
  chords, both diagrams going to `8`. On two circles, for `n = 1`, the term of degree zero comes
  from the term with two chords, two chords joining the circles going to `-2`.
* The modified Kontsevich integral of the unknot with framing `f`: its image under `ι_1` begins
  `-f + (f² + 2)/48 θ`; for `f = ±1` this is `∓1 + θ/16`, the value of the source.
* Non-examples: the image is not formed term by term without the shift of the degree, and for
  `n ≥ 1` the series `1`, the diagram without chords on one circle, goes to zero and not to the
  empty graph.
* `n = 0`, which the source excludes: the term of degree zero of the image of the diagram
  without chords is the empty graph. No circle, `k = 0`: the empty diagram goes to the empty
  graph for every `n`.
-/

noncomputable section

namespace LMO

namespace IotaCompletedSanity

open ChordDiagram

/-! ### The terms of the image -/

/-- Formula. The term of degree `e` of the image of a series is `ι_n` of its term with `nk + e`
chords. -/
theorem component_iotaCompleted (n k e : ℕ) (z : Space.Completed ℂ k) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) =
      iota ℂ n k (Space.Completed.term z (n * k + e)) :=
  PowerSeries.coeff_mk e fun e => iota ℂ n k (z (n * k + e))

/-- Property. The term of degree `e` of the image is a combination of graphs with `2e` trivalent
vertices: the index of a term is its degree, half the number of its vertices. -/
theorem component_mem_trivalentPart (n k e : ℕ) (z : Space.Completed ℂ k) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) ∈
      Jacobi.Space.trivalentPart ℂ Empty (2 * e) :=
  GradedCompletion.component_mem (𝒜 := Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z)

/-- The term of degree `d` of a series of chord diagrams is homogeneous of degree `d`. -/
theorem term_mem {k : ℕ} (z : Space.Completed ℂ k) (d : ℕ) :
    Space.Completed.term z d ∈ Space.degree ℂ k d :=
  (z d).2

/-- The part with `j` trivalent vertices of the image under `ι_n` of a homogeneous element with
`d` chords on `k` circles is the image itself when `d = nk + j/2`, and zero otherwise: the image
is zero when `d < nk` and has `2d - 2nk` trivalent vertices otherwise. -/
theorem vertexProj_iota (n k : ℕ) {d : ℕ} {x : Space ℂ k} (hx : x ∈ Space.degree ℂ k d) (j : ℕ) :
    Jacobi.Space.vertexProj ℂ Empty j (iota ℂ n k x) =
      if 2 * d = 2 * n * k + j then iota ℂ n k x else 0 := by
  have h2 : 2 * n * k = 2 * (n * k) := Nat.mul_assoc 2 n k
  by_cases hd : d < n * k
  · have h0 : iota ℂ n k x = 0 := iota_eq_zero_of_mem_degree_lt ℂ _ n k hd hx
    rw [h0, map_zero, ite_self]
  · have hm : iota ℂ n k x ∈ Jacobi.Space.trivalentPart ℂ Empty (2 * d - 2 * n * k) :=
      iota_mem_trivalentPart ℂ _ n k hx
    split_ifs with h
    · have he : 2 * d - 2 * n * k = j := by omega
      rw [he] at hm
      exact Jacobi.Space.vertexProj_of_mem ℂ j hm
    · exact Jacobi.Space.vertexProj_of_mem_ne ℂ (by omega) hm

/-! ### The extension of `ι_n` -/

/-- Property (it extends `ι_n`). On a series with finitely many terms, which stands for the
element of the space of chord diagrams that is the sum of its terms, the image is the series of
the homogeneous parts of the image under `ι_n` of that element: its term of degree `e` is the
part with `2e` trivalent vertices of `ι_n` of the sum. -/
theorem component_eq_vertexProj_of_finite (n k N : ℕ) (z : Space.Completed ℂ k)
    (hz : ∀ d, N ≤ d → Space.Completed.term z d = 0) (e : ℕ) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) =
      Jacobi.Space.vertexProj ℂ Empty (2 * e)
        (iota ℂ n k (∑ d ∈ Finset.range N, Space.Completed.term z d)) := by
  have h2 : 2 * n * k = 2 * (n * k) := Nat.mul_assoc 2 n k
  rw [map_sum, map_sum, component_iotaCompleted,
    Finset.sum_congr rfl fun d _ => vertexProj_iota n k (term_mem z d) (2 * e)]
  have hc : ∀ d, (2 * d = 2 * n * k + 2 * e) ↔ d = n * k + e := fun d => by omega
  simp only [hc]
  rw [Finset.sum_ite_eq']
  split_ifs with hN
  · rfl
  · rw [hz _ (by simpa using hN), map_zero]

/-- Property (the image has no other parts). The parts of `ι_n` of a finite sum of terms with an
odd number of trivalent vertices vanish, so that the series of its parts of degrees `0, 1, 2, …`
loses nothing. -/
theorem vertexProj_iota_sum_of_odd (n k N : ℕ) (z : Space.Completed ℂ k) {j : ℕ} (hj : Odd j) :
    Jacobi.Space.vertexProj ℂ Empty j
      (iota ℂ n k (∑ d ∈ Finset.range N, Space.Completed.term z d)) = 0 := by
  have h2 : 2 * n * k = 2 * (n * k) := Nat.mul_assoc 2 n k
  obtain ⟨i, rfl⟩ := hj
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [vertexProj_iota n k (term_mem z d), if_neg (by omega)]

/-- Property (it extends `ι_n`). The image of a series with finitely many terms, all of degree
less than `N`, has finitely many terms, and their sum is the image under `ι_n` of the sum of the
terms of the series. -/
theorem sum_component_of_finite (n k N : ℕ) (z : Space.Completed ℂ k)
    (hz : ∀ d, N ≤ d → Space.Completed.term z d = 0) :
    (∀ e, N ≤ e →
        GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) = 0) ∧
      ∑ e ∈ Finset.range N,
          GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) =
        iota ℂ n k (∑ d ∈ Finset.range N, Space.Completed.term z d) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rw [component_iotaCompleted, hz _ (by omega), map_zero]
  · rw [Finset.sum_congr rfl fun e _ => component_iotaCompleted n k e z, map_sum]
    have h1 : ∑ d ∈ Finset.range (n * k + N), iota ℂ n k (Space.Completed.term z d) =
        ∑ e ∈ Finset.range N, iota ℂ n k (Space.Completed.term z (n * k + e)) := by
      rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
      intro d hd
      exact iota_eq_zero_of_mem_degree_lt ℂ _ n k (Finset.mem_range.mp hd) (z d).2
    have h2 : ∑ d ∈ Finset.range N, iota ℂ n k (Space.Completed.term z d) =
        ∑ d ∈ Finset.range (n * k + N), iota ℂ n k (Space.Completed.term z d) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left _ _))
        fun d _ hd => ?_
      rw [hz d (by simpa using hd), map_zero]
    rw [h2, h1]

/-- Property (continuity). The term of degree `e` of the image depends only on the terms of the
series with at most `nk + e` chords. -/
theorem component_congr (n k e : ℕ) (z z' : Space.Completed ℂ k)
    (h : ∀ d, d ≤ n * k + e → Space.Completed.term z d = Space.Completed.term z' d) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) =
      GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z') := by
  rw [component_iotaCompleted, component_iotaCompleted, h _ le_rfl]

/-- Property (the extension is unique). A linear map from the series of chord diagrams on `k`
circles to the series of trivalent graphs is the map `ι_n` on the completions as soon as it
agrees with `ι_n` on the series with finitely many terms and is continuous: each term of the
image of a series vanishes when the terms of the series vanish up to some degree. -/
theorem eq_iotaCompleted_of_extends (n k : ℕ)
    (F : Space.Completed ℂ k →ₗ[ℂ] Jacobi.Space.Completed ℂ)
    (hfin : ∀ (N : ℕ) (z : Space.Completed ℂ k),
      (∀ d, N ≤ d → Space.Completed.term z d = 0) → ∀ e,
        GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (F z) =
          Jacobi.Space.vertexProj ℂ Empty (2 * e)
            (iota ℂ n k (∑ d ∈ Finset.range N, Space.Completed.term z d)))
    (hcont : ∀ e, ∃ M, ∀ z : Space.Completed ℂ k,
      (∀ d, d < M → Space.Completed.term z d = 0) →
        GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (F z) = 0) :
    F = iotaCompleted n k := by
  refine LinearMap.ext fun z => Subtype.ext (PowerSeries.ext fun e => ?_)
  change GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (F z) =
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z)
  obtain ⟨M, hM⟩ := hcont e
  obtain ⟨N, hNM, hNe⟩ : ∃ N, M ≤ N ∧ n * k + e < N :=
    ⟨max M (n * k + e + 1), le_max_left _ _,
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)⟩
  let z' : Space.Completed ℂ k := fun d => if d < N then z d else 0
  have hz' : ∀ d, N ≤ d → Space.Completed.term z' d = 0 := fun d hd => by
    change ((if d < N then z d else 0 : Space.degree ℂ k d) : Space ℂ k) = 0
    rw [if_neg (by omega)]
    rfl
  have hz : ∀ d, d < N → Space.Completed.term z' d = Space.Completed.term z d := fun d hd => by
    change ((if d < N then z d else 0 : Space.degree ℂ k d) : Space ℂ k) = _
    rw [if_pos hd]
    rfl
  have h1 : GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (F (z - z')) = 0 := by
    refine hM _ fun d hd => ?_
    change Space.Completed.term z d - Space.Completed.term z' d = 0
    rw [hz d (by omega), sub_self]
  have h2 : F z = F z' + F (z - z') := by rw [← map_add, add_sub_cancel]
  rw [h2, map_add, h1, add_zero, hfin N z' hz' e,
    ← component_eq_vertexProj_of_finite n k N z' hz' e]
  exact component_congr n k e _ _ fun d hd => hz d (by omega)

/-! ### The class used for the invariants `Ω_n` -/

/-- Link with `LMO.omega.iotaClass`. The class `[ι_n(z)]` of a series `z`, from which the
elements `Ω_n` are formed, is the class modulo the graphs of degree greater than `n` of the sum
of the terms of degree at most `n`, those with at most `2n` trivalent vertices, of the image of
`z` under the map `ι_n` on the completions. -/
theorem iotaClass_eq_mk_sum_component (n k : ℕ) (z : Space.Completed ℂ k) :
    omega.iotaClass ℂ n z = Jacobi.Space.Truncated.mk ℂ n
      (∑ e ∈ Finset.range (n + 1),
        GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z)) := by
  rw [Finset.sum_congr rfl fun e _ => component_iotaCompleted n k e z]
  unfold omega.iotaClass
  congr 1
  rw [show n * (k + 1) + 1 = n * k + (n + 1) by ring, Finset.sum_range_add, Finset.sum_eq_zero,
    zero_add]
  · rfl
  · intro d hd
    exact iota_eq_zero_of_mem_degree_lt ℂ _ n k (Finset.mem_range.mp hd) (z d).2

/-! ### Values -/

/-- Value (`n = 1`, one circle). The term of degree zero of the image comes from the term with
one chord: if that term is `c` times the diagram `Θ`, one circle with one chord, it is `-2c`
times the empty graph, the circle without vertices that replaces `Θ` being `-2`. -/
theorem component_zero_one (z : Space.Completed ℂ 1) (c : ℂ)
    (h : Space.Completed.term z 1 = c • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide))) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0 (iotaCompleted 1 1 z) =
      (-2 * c) • 1 := by
  have h0 := component_iotaCompleted 1 1 0 z
  rw [show 1 * 1 + 0 = 1 from rfl] at h0
  rw [h0, h, map_smul, IotaSanity.iota_theta, smul_smul, mul_comm]

/-- Value (`n = 1`, one circle). The term of degree one of the image, with two trivalent
vertices, comes from the term with two chords: if that term is `a` times the diagram of two
chords side by side plus `b` times the diagram of two crossing chords, it is `a/6 - b/3` times
the theta graph. -/
theorem component_one_one (z : Space.Completed ℂ 1) (a b : ℂ)
    (h : Space.Completed.term z 2 =
      a • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) +
        b • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 1 (iotaCompleted 1 1 z) =
      (a / 6 - b / 3) • Jacobi.Diagram.theta.cls ℂ := by
  have h0 := component_iotaCompleted 1 1 1 z
  rw [show 1 * 1 + 1 = 2 from rfl] at h0
  have ha : algebraMap ℚ ℂ (1 / 6) = (1 / 6 : ℂ) := by norm_num
  have hb : algebraMap ℚ ℂ (-1 / 3) = (-1 / 3 : ℂ) := by norm_num
  rw [h0, h, map_add, map_smul, map_smul, IotaSanity.iota_side, IotaSanity.iota_cross, ha, hb,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- Value (`n = 2`, one circle). The term of degree zero of the image comes from the term with
two chords, and both diagrams with two chords go to `8` times the empty graph. -/
theorem component_zero_two (z : Space.Completed ℂ 1) (a b : ℂ)
    (h : Space.Completed.term z 2 =
      a • Space.of ℂ (OnCircles.mk ![[0, 0, 1, 1]] (by decide)) +
        b • Space.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0 (iotaCompleted 2 1 z) =
      (8 * (a + b)) • 1 := by
  have h0 := component_iotaCompleted 2 1 0 z
  rw [show 2 * 1 + 0 = 2 from rfl] at h0
  rw [h0, h, map_add, map_smul, map_smul, IotaSanity.iota_two_side, IotaSanity.iota_two_cross,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- Value (`n = 1`, two circles). The term of degree zero of the image comes from the term
with two chords: if that term is `c` times the diagram of two chords joining the two circles, it
is `-2c` times the empty graph. The shift of the degree is `nk`, here `2`, not `n`. -/
theorem component_zero_two_circles (z : Space.Completed ℂ 2) (c : ℂ)
    (h : Space.Completed.term z 2 =
      c • Space.of ℂ (OnCircles.mk ![[0, 1], [0, 1]] (by decide))) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0 (iotaCompleted 1 2 z) =
      (-2 * c) • 1 := by
  have h0 := component_iotaCompleted 1 2 0 z
  rw [show 1 * 2 + 0 = 2 from rfl] at h0
  rw [h0, h, map_smul, IotaSanity.iota_two_circles_two_chords, smul_smul, mul_comm]

/-- Value (`n = 0`, which the source excludes). If the term without chords of a series is `c`
times the diagram without chords, the term of degree zero of its image is `c` times the empty
graph. -/
theorem component_zero_zero (k : ℕ) (z : Space.Completed ℂ k) (c : ℂ)
    (h : Space.Completed.term z 0 =
      c • Space.of ℂ (OnCircles.mk (fun _ : Fin k => []) isCode_empty)) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0 (iotaCompleted 0 k z) = c • 1 := by
  have h0 := component_iotaCompleted 0 k 0 z
  rw [show 0 * k + 0 = 0 by simp] at h0
  rw [h0, h, map_smul, iota_eq_withLoop, iota_zero_of_empty]

/-- Value (no circle). On the series of chord diagrams on no circles nothing is shifted: if the
term without chords is `c` times the empty diagram, the term of degree zero of the image is
`c` times the empty graph, for every `n`. -/
theorem component_zero_no_circles (n : ℕ) (z : Space.Completed ℂ 0) (c : ℂ)
    (h : Space.Completed.term z 0 =
      c • Space.of ℂ (OnCircles.mk (fun _ : Fin 0 => []) isCode_empty)) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0 (iotaCompleted n 0 z) = c • 1 := by
  have h0 := component_iotaCompleted n 0 0 z
  rw [show n * 0 + 0 = 0 from rfl] at h0
  rw [h0, h, map_smul, IotaSanity.iota_empty]

/-! ### The modified Kontsevich integral of the unknot -/

/-- Example (the source's use). The image under `ι_1` of the modified Kontsevich integral of the
unknot with framing `f`, drawn as the hump, begins with `-f` times the empty graph. -/
theorem component_zero_unknot (f : ℤ) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0
        (iotaCompleted 1 1 (modifiedIntegral (omega.unknot f))) = (-(f : ℂ)) • 1 := by
  rw [component_zero_one _ ((f : ℂ) / 2)
    (InvariantSanity.modifiedIntegral_knot_apply_one (omega.unknot f))]
  congr 1
  ring

/-- Example (the source's use). The term of degree one of the image under `ι_1` of the modified
Kontsevich integral of the unknot with framing `f` is `(f² + 2)/48` times the theta graph; for
`f = ±1` the image begins `∓1 + θ/16`, as in the source. -/
theorem component_one_unknot (f : ℤ) :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 1
        (iotaCompleted 1 1 (modifiedIntegral (omega.unknot f))) =
      (((f : ℂ) ^ 2 + 2) / 48) • Jacobi.Diagram.theta.cls ℂ := by
  have h := InvariantSanity.modifiedIntegral_unknot_apply_two f
  rw [sub_eq_add_neg, ← neg_smul] at h
  rw [component_one_one _ _ _ h]
  congr 1
  ring

/-- Example. The image of the modified Kontsevich integral of the unknot with framing `1` has a
term of degree one that is not zero: the image is a series, not a number. -/
theorem component_one_unknot_ne_zero :
    GradedCompletion.component (Jacobi.Space.degreePart ℂ) 1
        (iotaCompleted 1 1 (modifiedIntegral (omega.unknot 1))) ≠ 0 := by
  rw [component_one_unknot]
  exact smul_ne_zero (by norm_num) (Jacobi.cls_theta_ne_zero ℂ)

/-! ### Non-examples -/

/-- The series of chord diagrams whose only term is the homogeneous element `x`, in degree
`d`. -/
def single {k d : ℕ} (x : Space ℂ k) (hx : x ∈ Space.degree ℂ k d) : Space.Completed ℂ k :=
  fun e => ⟨if e = d then x else 0, by
    split_ifs with h
    · exact h ▸ hx
    · exact zero_mem _⟩

theorem term_single {k d : ℕ} (x : Space ℂ k) (hx : x ∈ Space.degree ℂ k d) (e : ℕ) :
    Space.Completed.term (single x hx) e = if e = d then x else 0 :=
  rfl

/-- The diagram `Θ`, one circle with one chord, is homogeneous of degree one. -/
theorem theta_mem_degree :
    Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ∈ Space.degree ℂ 1 1 :=
  Submodule.subset_span ⟨_, by decide, rfl⟩

/-- A nonzero multiple of the empty graph is not zero. -/
theorem smul_one_ne_zero {c : ℂ} (hc : c ≠ 0) : c • (1 : Jacobi.Space ℂ Empty) ≠ 0 := by
  intro h
  have h2 := congrArg (aug ℂ) h
  rw [map_smul, aug_one, smul_eq_mul, mul_one, map_zero] at h2
  exact hc h2

/-- Non-example. The image is not formed term by term without the shift of the degree: for
`n = 1` the term of degree zero of the image of the series `Θ` is `-2`, while `ι_1` kills the
term without chords of that series, which is zero. -/
theorem exists_component_zero_ne_iota_term_zero :
    ∃ z : Space.Completed ℂ 1,
      GradedCompletion.component (Jacobi.Space.degreePart ℂ) 0 (iotaCompleted 1 1 z) ≠
        iota ℂ 1 1 (Space.Completed.term z 0) := by
  refine ⟨single _ theta_mem_degree, ?_⟩
  rw [component_zero_one _ 1 (by rw [term_single, if_pos rfl, one_smul]), term_single,
    if_neg (by decide), map_zero]
  exact smul_one_ne_zero (by norm_num)

/-- Non-example. For `n ≥ 1` the map does not keep the units: the series `1`, the diagram
without chords on one circle, goes to zero, not to the empty graph. More generally every series
on `k` circles whose terms with at least `nk` chords vanish goes to zero. -/
theorem iotaCompleted_eq_zero_of_term_eq_zero (n k : ℕ) (z : Space.Completed ℂ k)
    (hz : ∀ d, n * k ≤ d → Space.Completed.term z d = 0) : iotaCompleted n k z = 0 := by
  refine Subtype.ext (PowerSeries.ext fun e => ?_)
  change GradedCompletion.component (Jacobi.Space.degreePart ℂ) e (iotaCompleted n k z) = 0
  rw [component_iotaCompleted, hz _ (Nat.le_add_right _ _), map_zero]

/-- The diagram without chords on one circle is homogeneous of degree zero. -/
theorem empty_mem_degree :
    Space.of ℂ (OnCircles.mk (fun _ : Fin 1 => []) isCode_empty) ∈ Space.degree ℂ 1 0 :=
  Submodule.subset_span ⟨_, by decide, rfl⟩

/-- Non-example. For `n ≥ 1` the series whose only term is the diagram without chords on one
circle goes to zero. -/
theorem iotaCompleted_single_empty (n : ℕ) :
    iotaCompleted (n + 1) 1 (single _ empty_mem_degree) = 0 := by
  refine iotaCompleted_eq_zero_of_term_eq_zero _ _ _ fun d hd => ?_
  rw [term_single, if_neg (by omega)]

end IotaCompletedSanity

end LMO

end
