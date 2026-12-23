/-
Cut-offs for potentials spliced from moved static ones.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting

/-!
# Splicings of static fields

A field is spliced from pieces at given centres when cut-offs of small slope, one near their own
centre and zero near the others, are supported where the field is the moved piece.  Two fields
constant and equal beyond a time at their inner ends, and three of them, moved far apart, are
spliced in this sense.

## Main definitions

* `FloerAnalysis.Orientation.IsSplicing`: spliced fields.

## Main results

* `FloerAnalysis.Orientation.eventually_exists_isSplicing`: two pieces.
* `FloerAnalysis.Orientation.exists_isSplicing_three`: three pieces.
-/

open scoped ContDiff Topology
open Set Filter
open FloerAnalysis.GLUA (IsCutoff upperCut)

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip)

variable {d : ℕ} {G : Type*} {R T : ℝ}

/-- Beyond the time `|R|` at their inner ends `S` and `S'` are one and the same at each point of
the interval: `S` at the right, `S'` at the left. -/
def IsMatched (R : ℝ) (S S' : ℝ × ℝ → G) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |R| ≤ t → t' ≤ -|R| → S (s, t) = S' (s, t')

/-- Static potentials with a common end are matched. -/
theorem IsStatic.isMatched {a b c : Fin d → ℝ}
    {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS : IsStatic a b R S)
    (hS' : IsStatic b c R S') : IsMatched R S S' := fun s _ t t' ht ht' =>
  ((hS s t).2 ((le_abs_self R).trans ht)).trans
    ((hS' s t').1 (ht'.trans (neg_le_neg (le_abs_self R)))).symm

variable {S S' : ℝ × ℝ → G}

/-- Before the time `T - |R|` the glued field is the first one moved back. -/
theorem glueField_eq_left (h : IsMatched R S S') {q : ℝ × ℝ} (hs : q ∈ strip)
    (hq : q.2 ≤ T - |R|) : glueField S S' T q = S (q.1, q.2 + T) := by
  unfold glueField
  split
  · rfl
  · exact (h q.1 hs.1 (q.2 + T) (q.2 - T) (by linarith [abs_nonneg R])
      (by linarith [abs_nonneg R])).symm

/-- After the time `|R| - T` the glued field is the second one moved on. -/
theorem glueField_eq_right (h : IsMatched R S S') {q : ℝ × ℝ} (hs : q ∈ strip)
    (hq : |R| - T ≤ q.2) : glueField S S' T q = S' (q.1, q.2 - T) := by
  unfold glueField
  split
  · exact h q.1 hs.1 (q.2 + T) (q.2 - T) (by linarith [abs_nonneg R]) (by linarith [abs_nonneg R])
  · rfl

/-- Gluing pairs is gluing each component. -/
theorem glueField_prodMk {H : Type*} (A A' : ℝ × ℝ → G) (B B' : ℝ × ℝ → H) (T : ℝ) :
    glueField (fun q => (A q, B q)) (fun q => (A' q, B' q)) T =
      fun q => (glueField A A' T q, glueField B B' T q) := by
  funext q
  unfold glueField
  split_ifs <;> rfl

/-- Gluing a constant field with itself gives it back. -/
theorem glueField_const (v : G) (T : ℝ) :
    glueField (fun _ : ℝ × ℝ => v) (fun _ => v) T = fun _ => v := by
  funext q
  unfold glueField
  split_ifs <;> rfl

/-- The cut-offs `χ`, `φ` splice the field `F` from the pieces `S` at the centres `x`: their
slopes are at most `η`, the `φ` are a partition of unity, `χ i` is one where `φ i` is not zero,
near the centre `i` up to the distance `w` the cut-offs of `i` are one and the others zero, and
where `χ i` is not zero `F` is the piece `i` moved to its centre. -/
structure IsSplicing {ι : Type*} [Fintype ι] (F : ℝ × ℝ → G) (S : ι → ℝ × ℝ → G)
    (x : ι → ℝ) (χ φ : ι → ℝ → ℝ)
    (η w : ℝ) : Prop where
  isCutoff : ∀ i, IsCutoff (χ i)
  isCutoff' : ∀ i, IsCutoff (φ i)
  slope : ∀ i t, |deriv (χ i) t| ≤ η ∧ |deriv (φ i) t| ≤ η
  mul_eq : ∀ i t, χ i t * φ i t = φ i t
  sum_eq : ∀ t, ∑ i, φ i t = 1
  near : ∀ i t, |t - x i| ≤ w → χ i t = 1 ∧ φ i t = 1 ∧ ∀ k, k ≠ i → χ k t = 0
  agree : ∀ i, ∀ q ∈ strip, χ i q.2 ≠ 0 → F q = S i (q.1, q.2 - x i)

/-- A splicing with the pieces in another order. -/
theorem IsSplicing.reindex {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {F : ℝ × ℝ → G} {S : ι → ℝ × ℝ → G} {x : ι → ℝ} {χ φ : ι → ℝ → ℝ} {η w : ℝ}
    (h : IsSplicing F S x χ φ η w) (e : ι' ≃ ι) :
    IsSplicing F (fun i => S (e i)) (fun i => x (e i)) (fun i => χ (e i)) (fun i => φ (e i))
      η w where
  isCutoff i := h.isCutoff (e i)
  isCutoff' i := h.isCutoff' (e i)
  slope i := h.slope (e i)
  mul_eq i := h.mul_eq (e i)
  sum_eq t := (e.sum_comp fun i => φ i t).trans (h.sum_eq t)
  near i t ht := ⟨(h.near (e i) t ht).1, (h.near (e i) t ht).2.1,
    fun k hk => (h.near (e i) t ht).2.2 (e k) (e.injective.ne hk)⟩
  agree i := h.agree (e i)

/-- The step from zero to one about the time `m` at the scale `L`. -/
def stepAt (m L : ℝ) : ℝ → ℝ :=
  upperCut (1 / 2 - 4 * m / L) L

/-- The step vanishes up to `m - L / 8`. -/
theorem stepAt_eq_zero {m L t : ℝ} (hL : 0 < L) (h : t ≤ m - L / 8) : stepAt m L t = 0 := by
  refine GLUA.upperCut_eq_zero ?_
  rw [show 4 * t / L + (1 / 2 - 4 * m / L) = (4 * (t - m) + L / 2) / L by field_simp; ring]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le

/-- The step is one from `m + L / 8` on. -/
theorem stepAt_eq_one {m L t : ℝ} (hL : 0 < L) (h : m + L / 8 ≤ t) : stepAt m L t = 1 := by
  refine GLUA.upperCut_eq_one ?_
  rw [show 4 * t / L + (1 / 2 - 4 * m / L) = (4 * (t - m) + L / 2) / L by field_simp; ring,
    le_div_iff₀ hL]
  linarith

/-- The step has values between zero and one. -/
theorem stepAt_mem (m L t : ℝ) : stepAt m L t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The slope of a step, of its complement and of a difference of two steps. -/
theorem exists_stepAt_slope : ∃ C, 0 ≤ C ∧ ∀ m m' L, 0 < L →
    (IsCutoff (stepAt m L) ∧ ∀ t, |deriv (stepAt m L) t| ≤ C / L) ∧
    (IsCutoff (fun t => 1 - stepAt m L t) ∧
      ∀ t, |deriv (fun t => 1 - stepAt m L t) t| ≤ C / L) ∧
    (IsCutoff (fun t => stepAt m L t - stepAt m' L t) ∧
      ∀ t, |deriv (fun t => stepAt m L t - stepAt m' L t) t| ≤ C / L) := by
  obtain ⟨C, hC, hb⟩ := GLUA.exists_slope_upperCut
  refine ⟨2 * C, by positivity, fun m m' L hL => ?_⟩
  have h1 : ∀ m t, |deriv (stepAt m L) t| ≤ C / L := fun m t => by
    simpa [stepAt, abs_of_pos hL] using hb (1 / 2 - 4 * m / L) L t
  have h2 : C / L ≤ 2 * C / L := div_le_div_of_nonneg_right (by linarith) hL.le
  have hd : ∀ m t, DifferentiableAt ℝ (stepAt m L) t := fun m t =>
    (GLUA.contDiff_upperCut _ L).differentiable (by simp) t
  have h3 : ∀ t, |deriv (fun t => stepAt m L t - stepAt m' L t) t| ≤ 2 * C / L := fun t => by
    rw [deriv_fun_sub (hd m t) (hd m' t), two_mul, add_div]
    exact (abs_sub _ _).trans (add_le_add (h1 m t) (h1 m' t))
  refine ⟨⟨GLUA.isCutoff_upperCut _ L, fun t => (h1 m t).trans h2⟩,
    ⟨GLUA.isCutoff_lowerCut _ L, fun t => ?_⟩,
    ⟨⟨(GLUA.contDiff_upperCut _ L).sub (GLUA.contDiff_upperCut _ L), fun t => ?_,
      2 * C / L, h3⟩, h3⟩⟩
  · rw [deriv_const_sub, abs_neg]
    exact (h1 m t).trans h2
  · exact abs_sub_le_of_nonneg_of_le (stepAt_mem m L t).1 (stepAt_mem m L t).2
      (stepAt_mem m' L t).1 (stepAt_mem m' L t).2

/-- **Two pieces.**  For late `T` any two matched fields are spliced in the
glued one, at the centres `-T` and `T`. -/
theorem eventually_exists_isSplicing (R : ℝ) {η : ℝ} (hη : 0 < η) (w : ℝ) :
    ∀ᶠ T in atTop, ∀ S S' : ℝ × ℝ → G, IsMatched R S S' →
      ∃ χ φ : Bool → ℝ → ℝ, IsSplicing (glueField S S' T) (fun i => bif i then S' else S)
        (fun i => bif i then T else -T) χ φ η w := by
  obtain ⟨C, hC, hC'⟩ := exists_stepAt_slope
  filter_upwards [eventually_ge_atTop (4 * (|R| + |w|) + 1),
    eventually_ge_atTop (C / (2 * η))] with T hT hTη S S' hS
  have hR := abs_nonneg R
  have hw := le_abs_self w
  have hw0 := abs_nonneg w
  set L := 2 * T with hLT
  have hL : 0 < L := by linarith
  have hs : C / L ≤ η := by
    rw [div_le_iff₀ hL]
    rw [div_le_iff₀ (by positivity)] at hTη
    nlinarith
  refine ⟨fun i => bif i then stepAt (-(L / 4)) L else fun t => 1 - stepAt (L / 4) L t,
    fun i => bif i then stepAt 0 L else fun t => 1 - stepAt 0 L t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    exacts [(hC' (L / 4) 0 L hL).2.1.1, (hC' (-(L / 4)) 0 L hL).1.1]
  · rintro (_ | _)
    exacts [(hC' 0 0 L hL).2.1.1, (hC' 0 0 L hL).1.1]
  · rintro (_ | _) t
    exacts [⟨((hC' (L / 4) 0 L hL).2.1.2 t).trans hs, ((hC' 0 0 L hL).2.1.2 t).trans hs⟩,
      ⟨((hC' (-(L / 4)) 0 L hL).1.2 t).trans hs, ((hC' 0 0 L hL).1.2 t).trans hs⟩]
  · rintro (_ | _) t <;> simp only [cond_true, cond_false]
    · by_cases h : t ≤ L / 4 - L / 8
      · rw [stepAt_eq_zero hL h, sub_zero, one_mul]
      · rw [stepAt_eq_one hL (show 0 + L / 8 ≤ t by linarith), sub_self, mul_zero]
    · by_cases h : -(L / 4) + L / 8 ≤ t
      · rw [stepAt_eq_one hL h, one_mul]
      · rw [stepAt_eq_zero hL (show t ≤ 0 - L / 8 by linarith), mul_zero]
  · intro t
    simp
  · rintro (_ | _) t ht <;> simp only [cond_true, cond_false] at ht ⊢ <;>
      obtain ⟨h1, h2⟩ := abs_le.1 ht
    · refine ⟨by rw [stepAt_eq_zero hL (by linarith), sub_zero],
        by rw [stepAt_eq_zero hL (by linarith), sub_zero], ?_⟩
      rintro (_ | _) hk
      · exact absurd rfl hk
      · exact stepAt_eq_zero hL (by linarith)
    · refine ⟨stepAt_eq_one hL (by linarith), stepAt_eq_one hL (by linarith), ?_⟩
      rintro (_ | _) hk
      · show 1 - stepAt (L / 4) L t = 0
        rw [stepAt_eq_one hL (by linarith), sub_self]
      · exact absurd rfl hk
  · rintro (_ | _) q hqs hq <;> simp only [cond_true, cond_false] at hq ⊢
    · rw [sub_neg_eq_add]
      refine glueField_eq_left hS hqs (le_of_lt ?_)
      by_contra h
      exact hq (by rw [stepAt_eq_one hL (by linarith), sub_self])
    · refine glueField_eq_right hS hqs (le_of_lt ?_)
      by_contra h
      exact hq (stepAt_eq_zero hL (by linarith))

/-- **Three pieces.**  When the centres are far enough apart, a field that is each of three
pieces up to the windows of the neighbouring ones is spliced from them. -/
theorem exists_isSplicing_three (R : ℝ) {η : ℝ} (hη : 0 < η) (w : ℝ) :
    ∃ L₀, ∀ (F : ℝ × ℝ → G) (S : Fin 3 → ℝ × ℝ → G) (x₀ x₁ x₂ : ℝ),
      L₀ ≤ x₁ - x₀ → L₀ ≤ x₂ - x₁ →
      (∀ q ∈ strip, q.2 ≤ x₁ - |R| → F q = S 0 (q.1, q.2 - x₀)) →
      (∀ q ∈ strip, x₀ + |R| ≤ q.2 → q.2 ≤ x₂ - |R| → F q = S 1 (q.1, q.2 - x₁)) →
      (∀ q ∈ strip, x₁ + |R| ≤ q.2 → F q = S 2 (q.1, q.2 - x₂)) →
      ∃ χ φ : Fin 3 → ℝ → ℝ, IsSplicing F S ![x₀, x₁, x₂] χ φ η w := by
  obtain ⟨C, hC, hC'⟩ := exists_stepAt_slope
  have hR0 := abs_nonneg R
  have hw := le_abs_self w
  have hw0 := abs_nonneg w
  set L := C / η + 8 * (|R| + |w| + 1) with hLdef
  have hCη : 0 ≤ C / η := div_nonneg hC hη.le
  have hL : 0 < L := by rw [hLdef]; linarith
  have hs : C / L ≤ η := by
    rw [div_le_iff₀ hL]
    calc C = η * (C / η) := by field_simp
      _ ≤ η * L := mul_le_mul_of_nonneg_left (by rw [hLdef]; linarith) hη.le
  refine ⟨L, fun F S x₀ x₁ x₂ h01 h12 h₀ h₁ h₂ => ?_⟩
  set m₁ := (x₀ + x₁) / 2 with hm₁
  set m₂ := (x₁ + x₂) / 2 with hm₂
  refine ⟨![fun t => 1 - stepAt (m₁ + L / 4) L t,
      fun t => stepAt (m₁ - L / 4) L t - stepAt (m₂ + L / 4) L t, stepAt (m₂ - L / 4) L],
    ![fun t => 1 - stepAt m₁ L t, fun t => stepAt m₁ L t - stepAt m₂ L t, stepAt m₂ L],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [(hC' _ 0 L hL).2.1.1, (hC' _ _ L hL).2.2.1, (hC' _ 0 L hL).1.1]
  · intro i
    fin_cases i
    exacts [(hC' _ 0 L hL).2.1.1, (hC' _ _ L hL).2.2.1, (hC' _ 0 L hL).1.1]
  · intro i t
    fin_cases i
    exacts [⟨((hC' _ 0 L hL).2.1.2 t).trans hs, ((hC' _ 0 L hL).2.1.2 t).trans hs⟩,
      ⟨((hC' _ _ L hL).2.2.2 t).trans hs, ((hC' _ _ L hL).2.2.2 t).trans hs⟩,
      ⟨((hC' _ 0 L hL).1.2 t).trans hs, ((hC' _ 0 L hL).1.2 t).trans hs⟩]
  · intro i t
    fin_cases i
    · show (1 - stepAt (m₁ + L / 4) L t) * (1 - stepAt m₁ L t) = 1 - stepAt m₁ L t
      by_cases h : t ≤ m₁ + L / 4 - L / 8
      · rw [stepAt_eq_zero hL h, sub_zero, one_mul]
      · rw [stepAt_eq_one (m := m₁) hL (by linarith), sub_self, mul_zero]
    · show (stepAt (m₁ - L / 4) L t - stepAt (m₂ + L / 4) L t) *
        (stepAt m₁ L t - stepAt m₂ L t) = stepAt m₁ L t - stepAt m₂ L t
      by_cases h : t ≤ m₁ - L / 8
      · rw [stepAt_eq_zero (m := m₁) hL h, stepAt_eq_zero (m := m₂) hL (by linarith), sub_self,
          mul_zero]
      by_cases h' : m₂ + L / 8 ≤ t
      · rw [stepAt_eq_one (m := m₁) hL (by linarith), stepAt_eq_one (m := m₂) hL h', sub_self,
          mul_zero]
      · rw [stepAt_eq_one (m := m₁ - L / 4) hL (by linarith),
          stepAt_eq_zero (m := m₂ + L / 4) hL (by linarith), sub_zero, one_mul]
    · show stepAt (m₂ - L / 4) L t * stepAt m₂ L t = stepAt m₂ L t
      by_cases h : m₂ - L / 4 + L / 8 ≤ t
      · rw [stepAt_eq_one hL h, one_mul]
      · rw [stepAt_eq_zero (m := m₂) hL (by linarith), mul_zero]
  · intro t
    simp [Fin.sum_univ_three]
  · intro i t ht
    fin_cases i
    · obtain ⟨h1, h2⟩ := abs_le.1 (show |t - x₀| ≤ w from ht)
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · show 1 - stepAt (m₁ + L / 4) L t = 1
        rw [stepAt_eq_zero hL (by linarith), sub_zero]
      · show 1 - stepAt m₁ L t = 1
        rw [stepAt_eq_zero hL (by linarith), sub_zero]
      fin_cases k
      · exact absurd rfl hk
      · show stepAt (m₁ - L / 4) L t - stepAt (m₂ + L / 4) L t = 0
        rw [stepAt_eq_zero hL (by linarith), stepAt_eq_zero hL (by linarith), sub_zero]
      · exact stepAt_eq_zero hL (by linarith)
    · obtain ⟨h1, h2⟩ := abs_le.1 (show |t - x₁| ≤ w from ht)
      refine ⟨?_, ?_, fun k hk => ?_⟩
      · show stepAt (m₁ - L / 4) L t - stepAt (m₂ + L / 4) L t = 1
        rw [stepAt_eq_one hL (by linarith), stepAt_eq_zero hL (by linarith), sub_zero]
      · show stepAt m₁ L t - stepAt m₂ L t = 1
        rw [stepAt_eq_one hL (by linarith), stepAt_eq_zero hL (by linarith), sub_zero]
      fin_cases k
      · show 1 - stepAt (m₁ + L / 4) L t = 0
        rw [stepAt_eq_one hL (by linarith), sub_self]
      · exact absurd rfl hk
      · exact stepAt_eq_zero hL (by linarith)
    · obtain ⟨h1, h2⟩ := abs_le.1 (show |t - x₂| ≤ w from ht)
      refine ⟨stepAt_eq_one hL (by linarith), stepAt_eq_one hL (by linarith), fun k hk => ?_⟩
      fin_cases k
      · show 1 - stepAt (m₁ + L / 4) L t = 0
        rw [stepAt_eq_one hL (by linarith), sub_self]
      · show stepAt (m₁ - L / 4) L t - stepAt (m₂ + L / 4) L t = 0
        rw [stepAt_eq_one hL (by linarith), stepAt_eq_one hL (by linarith), sub_self]
      · exact absurd rfl hk
  · intro i q hqs hq
    fin_cases i
    · replace hq : 1 - stepAt (m₁ + L / 4) L q.2 ≠ 0 := hq
      have h : q.2 < m₁ + L / 4 + L / 8 := by
        by_contra h
        exact hq (by rw [stepAt_eq_one hL (not_lt.1 h), sub_self])
      exact h₀ q hqs (by linarith)
    · replace hq : stepAt (m₁ - L / 4) L q.2 - stepAt (m₂ + L / 4) L q.2 ≠ 0 := hq
      have h : m₁ - L / 4 - L / 8 < q.2 := by
        by_contra h
        exact hq (by rw [stepAt_eq_zero hL (not_lt.1 h), stepAt_eq_zero hL (by linarith),
          sub_zero])
      have h' : q.2 < m₂ + L / 4 + L / 8 := by
        by_contra h'
        exact hq (by rw [stepAt_eq_one hL (by linarith), stepAt_eq_one hL (not_lt.1 h'),
          sub_self])
      exact h₁ q hqs (by linarith) (by linarith)
    · replace hq : stepAt (m₂ - L / 4) L q.2 ≠ 0 := hq
      have h : m₂ - L / 4 - L / 8 < q.2 := by
        by_contra h
        exact hq (stepAt_eq_zero hL (not_lt.1 h))
      exact h₂ q hqs (by linarith)

end FloerAnalysis.Orientation
