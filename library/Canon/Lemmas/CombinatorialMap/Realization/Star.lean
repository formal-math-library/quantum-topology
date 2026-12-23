/-
The stars of the corners in a space glued from triangles.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Surface
import Canon.Lemmas.Surface.PlanarPoint
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.GroupAction.Period

/-!
# Stars are planes

In a space glued from finitely many triangles that can be signed so that neighbours have different
signs, the triangles round a common corner follow each other like half steps of a circle.  So the
open star of the corner is a plane, and the space is a surface.  The space of a combinatorial map is
of this kind.

## Main results

* `FlagSpace.exists_isOpenEmbedding_star`: **stars are planes.**
* `FlagSpace.exists_chart`: the space is a surface.
* `CombinatorialMapB.exists_chart`, `CombinatorialMapB.isPlanarAt`: **the space of a combinatorial
  map is a surface.**
-/

open Set MulAction Topology Filter

noncomputable section

namespace FlagSpace

/-- Two involutions that change the sign of the triangles turn them round a common corner: the
triangles round the corner follow each other like the half steps of a circle of length `m`, and the
sides of the triangle `y` that end there are at the angles `A y` and `B y`. -/
private theorem exists_angles {Φ : Type*} [Finite Φ] {a b : Equiv.Perm Φ} (ha : ∀ y, a (a y) = y)
    (hb : ∀ y, b (b y) = y) {sgn : Φ → Bool} (has : ∀ y, sgn (a y) = !sgn y)
    (hbs : ∀ y, sgn (b y) = !sgn y) (x : Φ) :
    ∃ (m : ℕ) (A B : Φ → ℝ) (O : Set Φ), 0 < m ∧ x ∈ O ∧ (∀ y, a y ∈ O ↔ y ∈ O) ∧
      (∀ y, b y ∈ O ↔ y ∈ O) ∧ (∀ y ∈ O, ∃ s ∈ Subgroup.closure {a, b}, s x = y) ∧
      (∀ y ∈ O, ∃ l : ℤ, B (a y) = B y + m * l) ∧ (∀ y ∈ O, ∃ l : ℤ, A (b y) = A y + m * l) ∧
      (∀ y ∈ O, ∀ y' ∈ O, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ∀ l : ℤ,
        (1 - u) * A y + u * B y = (1 - u') * A y' + u' * B y' + m * l →
          y = y' ∧ u = u' ∨ y' = a y ∧ u = 1 ∧ u' = 1 ∨ y' = b y ∧ u = 0 ∧ u' = 0) ∧
      ∀ θ : ℝ, ∃ y ∈ O, ∃ u ∈ Icc (0 : ℝ) 1, ∃ l : ℤ, θ = (1 - u) * A y + u * B y + m * l := by
  classical
  set r : Equiv.Perm Φ := b * a with hr
  set m := period r x with hm
  have hm0 : 0 < m := period_pos_of_orderOf_pos (orderOf_pos r) x
  have hrs : ∀ (N : ℤ) y, sgn ((r ^ N) y) = sgn y := by
    intro N
    induction N using Int.induction_on with
    | zero => exact fun y => rfl
    | succ N ih =>
      intro y
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hr, Equiv.Perm.mul_apply, hbs, has, Bool.not_not]
    | pred N ih =>
      intro y
      have h : sgn (r (r⁻¹ y)) = sgn (r⁻¹ y) := by
        rw [hr, Equiv.Perm.mul_apply, hbs, has, Bool.not_not]
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← h]
      simp
  have hrN : ∀ N : ℤ, (r ^ (N + 1)) x = b (a ((r ^ N) x)) := fun N => by
    rw [add_comm, zpow_one_add]
    rfl
  have hdvd : ∀ N N' : ℤ, (r ^ N) x = (r ^ N') x → ∃ l : ℤ, N = N' + m * l := fun N N' h => by
    have h1 : r ^ (N - N') • x = x := by
      rw [Equiv.Perm.smul_def, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h,
        ← Equiv.Perm.mul_apply, ← zpow_add]
      simp
    obtain ⟨l, hl⟩ := zpow_smul_eq_iff_period_dvd.1 h1
    exact ⟨l, by linarith⟩
  have hper : ∀ N l : ℤ, (r ^ (N + m * l)) x = (r ^ N) x := fun N l => by
    have h : r ^ ((m : ℤ) * l) • x = x := zpow_smul_eq_iff_period_dvd.2 (dvd_mul_right _ _)
    rw [zpow_add, Equiv.Perm.mul_apply]
    exact congrArg _ h
  let A : Φ → ℝ := fun y => if h : ∃ N : ℤ, (r ^ N) x = y then (h.choose : ℝ) else
    if h : ∃ N : ℤ, a ((r ^ N) x) = y then (h.choose : ℝ) + 1 else 0
  let B : Φ → ℝ := fun y => if h : ∃ N : ℤ, (r ^ N) x = y then (h.choose : ℝ) + 1 / 2 else
    if h : ∃ N : ℤ, a ((r ^ N) x) = y then (h.choose : ℝ) + 1 / 2 else 0
  have h₀ : ∀ N : ℤ, ∃ l : ℤ, A ((r ^ N) x) = N + m * l ∧ B ((r ^ N) x) = N + 1 / 2 + m * l := by
    intro N
    have h : ∃ N' : ℤ, (r ^ N') x = (r ^ N) x := ⟨N, rfl⟩
    obtain ⟨l, hl⟩ := hdvd _ _ h.choose_spec
    have hl' : (h.choose : ℝ) = N + m * l := by exact_mod_cast hl
    refine ⟨l, ?_, ?_⟩
    · simp only [A, dif_pos h, hl']
    · simp only [B, dif_pos h, hl']
      ring
  have h₁ : ∀ N : ℤ, ∃ l : ℤ, A (a ((r ^ N) x)) = N + 1 + m * l ∧
      B (a ((r ^ N) x)) = N + 1 / 2 + m * l := by
    intro N
    have h : ∃ N' : ℤ, a ((r ^ N') x) = a ((r ^ N) x) := ⟨N, rfl⟩
    have h' : ¬∃ N' : ℤ, (r ^ N') x = a ((r ^ N) x) := by
      rintro ⟨N', h'⟩
      have := congrArg sgn h'
      rw [hrs, has, hrs] at this
      simp at this
    obtain ⟨l, hl⟩ := hdvd _ _ (a.injective h.choose_spec)
    have hl' : (h.choose : ℝ) = N + m * l := by exact_mod_cast hl
    refine ⟨l, ?_, ?_⟩
    · simp only [A, dif_neg h', dif_pos h, hl']
      ring
    · simp only [B, dif_neg h', dif_pos h, hl']
      ring
  let O : Set Φ := {y | (∃ N : ℤ, (r ^ N) x = y) ∨ ∃ N : ℤ, a ((r ^ N) x) = y}
  have haO : ∀ y ∈ O, a y ∈ O := by
    rintro _ (⟨N, rfl⟩ | ⟨N, rfl⟩)
    exacts [.inr ⟨N, rfl⟩, .inl ⟨N, (ha _).symm⟩]
  have hbN : ∀ N : ℤ, b ((r ^ N) x) = a ((r ^ (N - 1)) x) := fun N => by
    have := hrN (N - 1)
    rw [sub_add_cancel] at this
    rw [this, hb]
  have hbO : ∀ y ∈ O, b y ∈ O := by
    rintro _ (⟨N, rfl⟩ | ⟨N, rfl⟩)
    exacts [.inr ⟨N - 1, (hbN N).symm⟩, .inl ⟨N + 1, hrN N⟩]
  refine ⟨m, A, B, O, hm0, .inl ⟨0, rfl⟩, fun y => ⟨fun h => ha y ▸ haO _ h, haO y⟩,
    fun y => ⟨fun h => hb y ▸ hbO _ h, hbO y⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hmem : r ∈ Subgroup.closure {a, b} := mul_mem
      (Subgroup.subset_closure (mem_insert_of_mem _ rfl)) (Subgroup.subset_closure (mem_insert _ _))
    rintro _ (⟨N, rfl⟩ | ⟨N, rfl⟩)
    · exact ⟨r ^ N, zpow_mem hmem N, rfl⟩
    · exact ⟨a * r ^ N, mul_mem (Subgroup.subset_closure (mem_insert _ _)) (zpow_mem hmem N), rfl⟩
  · rintro _ (⟨N, rfl⟩ | ⟨N, rfl⟩)
    · obtain ⟨l, -, hl⟩ := h₀ N
      obtain ⟨l', -, hl'⟩ := h₁ N
      exact ⟨l' - l, by rw [hl, hl']; push_cast; ring⟩
    · obtain ⟨l, -, hl⟩ := h₀ N
      obtain ⟨l', -, hl'⟩ := h₁ N
      exact ⟨l - l', by rw [ha, hl, hl']; push_cast; ring⟩
  · rintro _ (⟨N, rfl⟩ | ⟨N, rfl⟩)
    · obtain ⟨l, hl, -⟩ := h₀ N
      obtain ⟨l', hl', -⟩ := h₁ (N - 1)
      exact ⟨l' - l, by rw [hbN, hl, hl']; push_cast; ring⟩
    · obtain ⟨l, hl, -⟩ := h₁ N
      obtain ⟨l', hl', -⟩ := h₀ (N + 1)
      exact ⟨l' - l, by rw [← hrN, hl, hl']; push_cast; ring⟩
  · have h0 : ∀ {c : ℝ} {n : ℤ}, c = n → -1 < c → c < 1 → c = 0 ∧ n = 0 := by
      intro c n hcn h1 h2
      rw [hcn] at h1 h2
      have h3 : n = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h2))
        (Int.le_of_sub_one_lt (by exact_mod_cast h1))
      exact ⟨by rw [hcn, h3, Int.cast_zero], h3⟩
    rintro _ (⟨N, rfl⟩ | ⟨N, rfl⟩) _ (⟨N', rfl⟩ | ⟨N', rfl⟩) u ⟨hu, hu1⟩ u' ⟨hu', hu1'⟩ l h
    · obtain ⟨l₁, h1, h2⟩ := h₀ N
      obtain ⟨l₂, h3, h4⟩ := h₀ N'
      rw [h1, h2, h3, h4] at h
      obtain ⟨h5, h6⟩ := h0 (c := (u - u') / 2) (n := N' + m * (l₂ + l - l₁) - N)
        (by push_cast; linear_combination h) (by linarith) (by linarith)
      exact .inl ⟨by rw [← sub_eq_zero.1 h6, hper], by linarith⟩
    · obtain ⟨l₁, h1, h2⟩ := h₀ N
      obtain ⟨l₂, h3, h4⟩ := h₁ N'
      rw [h1, h2, h3, h4] at h
      rcases (add_nonneg hu hu').eq_or_lt with h5 | h5
      · obtain ⟨-, h6⟩ := h0 (c := 0) (n := N' + 1 + m * (l₂ + l - l₁) - N)
          (by push_cast; linear_combination h + h5 / 2) (by norm_num) (by norm_num)
        exact .inr (.inr ⟨by rw [← sub_eq_zero.1 h6, hper, hrN, hb], by linarith, by linarith⟩)
      · obtain ⟨h7, h6⟩ := h0 (c := 1 - (u + u') / 2) (n := N - (N' + m * (l₂ + l - l₁)))
          (by push_cast; linear_combination -h) (by linarith) (by linarith)
        exact .inr (.inl ⟨by rw [sub_eq_zero.1 h6, hper], by linarith, by linarith⟩)
    · obtain ⟨l₁, h1, h2⟩ := h₁ N
      obtain ⟨l₂, h3, h4⟩ := h₀ N'
      rw [h1, h2, h3, h4] at h
      rcases (add_nonneg hu hu').eq_or_lt with h5 | h5
      · obtain ⟨-, h6⟩ := h0 (c := 0) (n := N + 1 - (N' + m * (l₂ + l - l₁)))
          (by push_cast; linear_combination -h + h5 / 2) (by norm_num) (by norm_num)
        exact .inr (.inr ⟨by rw [← hrN, sub_eq_zero.1 h6, hper], by linarith, by linarith⟩)
      · obtain ⟨h7, h6⟩ := h0 (c := 1 - (u + u') / 2) (n := N' + m * (l₂ + l - l₁) - N)
          (by push_cast; linear_combination h) (by linarith) (by linarith)
        exact .inr (.inl ⟨by rw [← sub_eq_zero.1 h6, hper, ha], by linarith, by linarith⟩)
    · obtain ⟨l₁, h1, h2⟩ := h₁ N
      obtain ⟨l₂, h3, h4⟩ := h₁ N'
      rw [h1, h2, h3, h4] at h
      obtain ⟨h5, h6⟩ := h0 (c := (u' - u) / 2) (n := N' + m * (l₂ + l - l₁) - N)
        (by push_cast; linear_combination h) (by linarith) (by linarith)
      exact .inl ⟨by rw [← sub_eq_zero.1 h6, hper], by linarith⟩
  · intro θ
    rcases lt_or_ge (Int.fract θ) (1 / 2) with h | h
    · obtain ⟨l, hl, hl'⟩ := h₀ ⌊θ⌋
      refine ⟨_, .inl ⟨⌊θ⌋, rfl⟩, 2 * Int.fract θ, ⟨by linarith [Int.fract_nonneg θ], by linarith⟩,
        -l, ?_⟩
      rw [hl, hl']
      have := Int.floor_add_fract θ
      push_cast
      linear_combination -this
    · obtain ⟨l, hl, hl'⟩ := h₁ ⌊θ⌋
      refine ⟨_, .inr ⟨⌊θ⌋, rfl⟩, 2 * (1 - Int.fract θ), ⟨by linarith [Int.fract_lt_one θ],
        by linarith⟩, -l, ?_⟩
      rw [hl, hl']
      have := Int.floor_add_fract θ
      push_cast
      linear_combination -this

/-- The point of the sector between the angles `A` and `B` of a circle of length `m` with the
coordinates `a` and `b`. -/
private def sector (m : ℕ) (A B a b : ℝ) : ℂ :=
  ((a + b : ℝ) : ℂ) * Complex.exp (((a * A + b * B) / (a + b) / m : ℝ) * (2 * Real.pi * Complex.I))

private theorem norm_exp (x : ℝ) : ‖Complex.exp (x * (2 * Real.pi * Complex.I))‖ = 1 := by
  rw [show (x : ℂ) * (2 * Real.pi * Complex.I) = ((x * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_sector {m : ℕ} {A B a b : ℝ} (ha : 0 ≤ a + b) :
    ‖sector m A B a b‖ = a + b := by
  rw [sector, norm_mul, norm_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg ha]

private theorem continuous_sector (m : ℕ) (A B : ℝ) :
    Continuous fun p : ℝ × ℝ => sector m A B p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 + p.2 = 0
  · have h0 : sector m A B p.1 p.2 = 0 := by simp [sector, hp]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun q : ℝ × ℝ => |q.1 + q.2|) (fun q => ?_) ?_
    · rw [sector, norm_mul, norm_exp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    · have : Continuous fun q : ℝ × ℝ => |q.1 + q.2| := by fun_prop
      simpa [hp] using this.tendsto p
  · have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.1 * A + q.2 * B) / (q.1 + q.2) / m) p :=
      ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => q.1 * A + q.2 * B) p).div
        (by fun_prop) hp).div_const _
    exact (by fun_prop : ContinuousAt (fun q : ℝ × ℝ => ((q.1 + q.2 : ℝ) : ℂ)) p).mul
      (((Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_const).cexp)

private theorem sector_eq_iff {m : ℕ} (hm : 0 < m) {A B A' B' a b a' b' : ℝ} (h0 : a + b ≠ 0)
    (hab : a + b = a' + b') : sector m A' B' a' b' = sector m A B a b ↔
      ∃ l : ℤ, (a' * A' + b' * B') / (a' + b') = (a * A + b * B) / (a + b) + m * l := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [sector, sector, hab, mul_right_inj' (by exact_mod_cast hab ▸ h0),
    Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun l => ?_
  rw [← add_mul, mul_left_inj' (by simp [Real.pi_ne_zero])]
  constructor
  · intro h
    have h' : (a' * A' + b' * B') / (a' + b') / m = (a * A + b * B) / (a' + b') / m + l := by
      exact_mod_cast h
    field_simp at h' ⊢
    linarith
  · intro h
    have h' : (a' * A' + b' * B') / (a' + b') / m = (a * A + b * B) / (a' + b') / m + l := by
      rw [h, add_div, mul_div_cancel_left₀ _ hm']
    exact_mod_cast h'

private theorem sector_zero_left {m : ℕ} (hm : 0 < m) {A B A' B' b : ℝ} {l : ℤ}
    (h : B' = B + m * l) : sector m A' B' 0 b = sector m A B 0 b := by
  by_cases hb : b = 0
  · simp [sector, hb]
  · refine (sector_eq_iff hm (by simpa using hb) rfl).2 ⟨l, ?_⟩
    simp only [zero_mul, zero_add, mul_div_cancel_left₀ _ hb, h]

private theorem sector_zero_right {m : ℕ} (hm : 0 < m) {A B A' B' a : ℝ} {l : ℤ}
    (h : A' = A + m * l) : sector m A' B' a 0 = sector m A B a 0 := by
  by_cases ha : a = 0
  · simp [sector, ha]
  · refine (sector_eq_iff hm (by simpa using ha) rfl).2 ⟨l, ?_⟩
    simp only [zero_mul, add_zero, mul_div_cancel_left₀ _ ha, h]

variable {Φ : Type*} {σ : Fin 3 → Equiv.Perm Φ}

private theorem add_add_eq_one (t : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    t.1 i + (t.1 (i + 1) + t.1 (i + 2)) = 1 := by
  have h := t.2.2
  rw [Fin.sum_univ_three] at h
  fin_cases i
  · exact (add_assoc _ _ _).symm.trans h
  · show t.1 1 + (t.1 2 + t.1 0) = 1
    linarith
  · show t.1 2 + (t.1 0 + t.1 1) = 1
    linarith

private theorem eq_or_eq_or_eq (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  decide +revert

private theorem exists_coord (i : Fin 3) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + (b + c) = 1) :
    ∃ t : stdSimplex ℝ (Fin 3), t.1 i = a ∧ t.1 (i + 1) = b ∧ t.1 (i + 2) = c := by
  fin_cases i
  · exact ⟨⟨![a, b, c], fun l => by fin_cases l <;> assumption, by
      simp [Fin.sum_univ_three]; linarith⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![c, a, b], fun l => by fin_cases l <;> assumption, by
      simp [Fin.sum_univ_three]; linarith⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![b, c, a], fun l => by fin_cases l <;> assumption, by
      simp [Fin.sum_univ_three]; linarith⟩, rfl, rfl, rfl⟩

/-- **Stars are planes**: the open star of the corner `i` of the triangle `x` is an embedded plane
whose origin is the corner. -/
theorem exists_isOpenEmbedding_star [Finite Φ] (hσ : ∀ i x, σ i (σ i x) = x) {sgn : Φ → Bool}
    (hs : ∀ i x, sgn (σ i x) = !sgn x) (i : Fin 3) (x : Φ) :
    ∃ f : ℂ → FlagSpace σ, IsOpenEmbedding f ∧ f 0 = mk σ x (stdSimplex.vertex i) ∧
      range f = {p | ∃ g ∈ Subgroup.closure (σ '' {j | j ≠ i}), ∃ t : stdSimplex ℝ (Fin 3),
        0 < t.1 i ∧ mk σ (g x) t = p} := by
  classical
  obtain ⟨m, A, B, O, hm, hxO, haO, hbO, hO, hB, hA, hinj, hsurj⟩ :=
    exists_angles (hσ (i + 1)) (hσ (i + 2)) (hs (i + 1)) (hs (i + 2)) x
  let e : Φ → stdSimplex ℝ (Fin 3) → ℂ × ℝ := fun y t => if y ∈ O then
    ((t.1 i : ℂ) * sector m (A y) (B y) (t.1 (i + 1)) (t.1 (i + 2)), t.1 i) else 0
  have he : ∀ l y t, t.1 l = 0 → e (σ l y) t = e y t := by
    intro l y t hl
    rcases eq_or_eq_or_eq i l with rfl | rfl | rfl
    · have h0 : ∀ w, e w t = 0 := fun w => by
        simp only [e, hl, Complex.ofReal_zero, zero_mul]
        split_ifs <;> rfl
      rw [h0, h0]
    · by_cases hy : y ∈ O
      · obtain ⟨n, hn⟩ := hB y hy
        simp only [e, if_pos hy, if_pos ((haO y).2 hy), hl]
        rw [sector_zero_left hm hn]
      · simp only [e, if_neg hy, if_neg fun h => hy ((haO y).1 h)]
    · by_cases hy : y ∈ O
      · obtain ⟨n, hn⟩ := hA y hy
        simp only [e, if_pos hy, if_pos ((hbO y).2 hy), hl]
        rw [sector_zero_right hm hn]
      · simp only [e, if_neg hy, if_neg fun h => hy ((hbO y).1 h)]
  let E : FlagSpace σ → ℂ × ℝ := desc e he
  have hE : Continuous E := by
    refine continuous_desc _ fun y => ?_
    have ht : ∀ j : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    by_cases hy : y ∈ O
    · simp only [e, if_pos hy]
      exact ((Complex.continuous_ofReal.comp (ht i)).mul ((continuous_sector m (A y) (B y)).comp
        ((ht (i + 1)).prodMk (ht (i + 2))))).prodMk (ht i)
    · simp only [e, if_neg hy]
      exact continuous_const
  have hEO : ∀ y ∈ O, ∀ t, E (mk σ y t) =
      ((t.1 i : ℂ) * sector m (A y) (B y) (t.1 (i + 1)) (t.1 (i + 2)), t.1 i) := fun y hy t =>
    if_pos hy
  have hvert : ∀ y ∈ O, ∀ t : stdSimplex ℝ (Fin 3), t.1 i = 1 → mk σ y t = mk σ x t := by
    intro y hy t ht
    obtain ⟨g, hg, rfl⟩ := hO y hy
    refine (mk_eq_mk.2 ⟨rfl, g, Subgroup.closure_mono ?_ hg, rfl⟩).symm
    have h := add_add_eq_one t i
    have h1 := t.2.1 (i + 1)
    have h2 := t.2.1 (i + 2)
    rintro _ (rfl | rfl)
    exacts [⟨_, show t.1 (i + 1) = 0 by linarith, rfl⟩, ⟨_, show t.1 (i + 2) = 0 by linarith, rfl⟩]
  -- the function separates the points of the star
  have hEinj : ∀ y ∈ O, ∀ y' ∈ O, ∀ t t' : stdSimplex ℝ (Fin 3), 0 < t.1 i →
      E (mk σ y t) = E (mk σ y' t') → mk σ y t = mk σ y' t' := by
    intro y hy y' hy' t t' ht h
    rw [hEO y hy, hEO y' hy'] at h
    have hi : t.1 i = t'.1 i := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    simp only [← hi] at h1
    have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') h1
    have ht1 := add_add_eq_one t i
    have ht1' := add_add_eq_one t' i
    have hext : t.1 (i + 1) = t'.1 (i + 1) → t = t' := fun h => by
      refine Subtype.ext (funext fun l => ?_)
      rcases eq_or_eq_or_eq i l with rfl | rfl | rfl
      exacts [hi, h, by linarith]
    rcases eq_or_ne (t.1 i) 1 with hi1 | hi1
    · have := hext (by linarith [t.2.1 (i + 1), t.2.1 (i + 2), t'.2.1 (i + 1), t'.2.1 (i + 2)])
      subst this
      rw [hvert y hy t hi1, hvert y' hy' t hi1]
    · have hc : t.1 (i + 1) + t.1 (i + 2) ≠ 0 := fun h => hi1 (by linarith)
      have hcc : t.1 (i + 1) + t.1 (i + 2) = t'.1 (i + 1) + t'.1 (i + 2) := by linarith
      have hc' : t'.1 (i + 1) + t'.1 (i + 2) ≠ 0 := hcc ▸ hc
      obtain ⟨l, hl⟩ := (sector_eq_iff hm hc hcc).1 h1.symm
      have hu : ∀ {s : stdSimplex ℝ (Fin 3)}, s.1 (i + 1) + s.1 (i + 2) ≠ 0 →
          s.1 (i + 2) / (s.1 (i + 1) + s.1 (i + 2)) ∈ Icc (0 : ℝ) 1 ∧ ∀ A B : ℝ,
            (1 - s.1 (i + 2) / (s.1 (i + 1) + s.1 (i + 2))) * A +
              s.1 (i + 2) / (s.1 (i + 1) + s.1 (i + 2)) * B =
                (s.1 (i + 1) * A + s.1 (i + 2) * B) / (s.1 (i + 1) + s.1 (i + 2)) := fun {s} h => by
        have h1 := s.2.1 (i + 1)
        have h2 := s.2.1 (i + 2)
        refine ⟨⟨div_nonneg h2 (add_nonneg h1 h2), div_le_one_of_le₀ (by linarith)
          (add_nonneg h1 h2)⟩, fun A B => ?_⟩
        field_simp
        ring
      rcases hinj y' hy' y hy _ (hu hc').1 _ (hu hc).1 l (by rw [(hu hc').2, (hu hc).2, hl]) with
        ⟨rfl, h2⟩ | ⟨rfl, h2, h3⟩ | ⟨rfl, h2, h3⟩
      · rw [← hcc, div_left_inj' hc] at h2
        rw [hext (by linarith)]
      · rw [div_eq_one_iff_eq hc'] at h2
        rw [div_eq_one_iff_eq hc] at h3
        rw [hext (by linarith)]
        exact mk_apply _ (by linarith)
      · rw [div_eq_zero_iff, or_iff_left hc'] at h2
        rw [div_eq_zero_iff, or_iff_left hc] at h3
        rw [hext (by linarith)]
        exact mk_apply _ h2
  -- the plane
  let q : ℂ → ℂ × ℝ := fun z => (z / ((1 + ‖z‖) ^ 2 : ℝ), (1 + ‖z‖)⁻¹)
  have hz : ∀ z : ℂ, 0 < 1 + ‖z‖ := fun z => by positivity
  have hq : Continuous q := by
    refine (continuous_id.div (by fun_prop) fun z => ?_).prodMk
      (Continuous.inv₀ (by fun_prop) fun z => (hz z).ne')
    exact_mod_cast (pow_pos (hz z) 2).ne'
  have hEsurj : ∀ z, ∃ y ∈ O, ∃ t : stdSimplex ℝ (Fin 3), 0 < t.1 i ∧ E (mk σ y t) = q z := by
    intro z
    obtain ⟨y, hy, u, hu, l, hl⟩ := hsurj (Complex.arg z / (2 * Real.pi) * m)
    have hz' := hz z
    have hc : 0 ≤ ‖z‖ * (1 + ‖z‖)⁻¹ := by positivity
    obtain ⟨t, h0, h1, h2⟩ := exists_coord i (a := (1 + ‖z‖)⁻¹)
      (b := (1 - u) * (‖z‖ * (1 + ‖z‖)⁻¹)) (c := u * (‖z‖ * (1 + ‖z‖)⁻¹)) (by positivity)
      (mul_nonneg (by linarith [hu.2]) hc) (mul_nonneg hu.1 hc) (by field_simp; ring)
    refine ⟨y, hy, t, by rw [h0]; positivity, ?_⟩
    rw [hEO y hy, h0, h1, h2]
    refine Prod.ext ?_ rfl
    have hc' : (1 - u) * (‖z‖ * (1 + ‖z‖)⁻¹) + u * (‖z‖ * (1 + ‖z‖)⁻¹) =
        ‖z‖ * (1 + ‖z‖)⁻¹ := by ring
    simp only [q, sector, hc']
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    have hn : ‖z‖ * (1 + ‖z‖)⁻¹ ≠ 0 := by positivity
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hang : ((1 - u) * (‖z‖ * (1 + ‖z‖)⁻¹) * A y + u * (‖z‖ * (1 + ‖z‖)⁻¹) * B y) /
        (‖z‖ * (1 + ‖z‖)⁻¹) / m = Complex.arg z / (2 * Real.pi) - l := by
      rw [show (1 - u) * (‖z‖ * (1 + ‖z‖)⁻¹) * A y + u * (‖z‖ * (1 + ‖z‖)⁻¹) * B y =
        ((1 - u) * A y + u * B y) * (‖z‖ * (1 + ‖z‖)⁻¹) by ring, mul_div_cancel_right₀ _ hn,
        div_eq_iff hm']
      linarith
    have hexp : Complex.exp (((Complex.arg z / (2 * Real.pi) - l : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I)) = Complex.exp (Complex.arg z * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-l, ?_⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [hang, hexp]
    have h3 : (1 + (‖z‖ : ℂ)) ≠ 0 := by exact_mod_cast hz'.ne'
    rw [eq_div_iff (by exact_mod_cast (pow_pos hz' 2).ne')]
    push_cast
    field_simp
    linear_combination Complex.norm_mul_exp_arg_mul_I z
  choose y hyO t ht hyt using hEsurj
  -- it is determined by the values of the function
  have hf : ∀ p z, E p = q z → p = mk σ (y z) (t z) := by
    intro p z hp
    obtain ⟨w, s, rfl⟩ := exists_mk p
    have hsnd : (E (mk σ w s)).2 = (1 + ‖z‖)⁻¹ := by rw [hp]
    by_cases hw : w ∈ O
    · refine hEinj w hw _ (hyO z) s (t z) ?_ (hp.trans (hyt z).symm)
      rw [hEO w hw] at hsnd
      exact (inv_pos.2 (hz z)).trans_eq hsnd.symm
    · have h0 : E (mk σ w s) = 0 := if_neg hw
      rw [h0] at hsnd
      exact absurd hsnd (inv_pos.2 (hz z)).ne
  have hqE : ∀ p, 0 < (E p).2 → E p = q ((E p).1 / (((E p).2 ^ 2 : ℝ) : ℂ)) := by
    intro p hp
    obtain ⟨w, s, rfl⟩ := exists_mk p
    by_cases hw : w ∈ O
    · rw [hEO w hw] at hp ⊢
      have hp : 0 < s.1 i := hp
      have hsum := add_add_eq_one s i
      have hn : ‖(s.1 i : ℂ) * sector m (A w) (B w) (s.1 (i + 1)) (s.1 (i + 2)) /
          ((s.1 i ^ 2 : ℝ) : ℂ)‖ = (1 - s.1 i) / s.1 i := by
        rw [norm_div, norm_mul, norm_sector (add_nonneg (s.2.1 _) (s.2.1 _)), Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (pow_pos hp 2).le,
          show s.1 (i + 1) + s.1 (i + 2) = 1 - s.1 i by linarith]
        field_simp
      have h1 : 1 + (1 - s.1 i) / s.1 i = (s.1 i)⁻¹ := by field_simp; ring
      have hne : (s.1 i : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [q, hn, h1, inv_inv]
      refine Prod.ext ?_ rfl
      push_cast
      field_simp
    · exact absurd (show (0 : ℝ) < (0 : ℂ × ℝ).2 from (if_neg hw : E (mk σ w s) = 0) ▸ hp)
        (lt_irrefl _)
  have hq' : ∀ z, 0 < (q z).2 ∧ (q z).1 / (((q z).2 ^ 2 : ℝ) : ℂ) = z := fun z => by
    have h1 : (1 + (‖z‖ : ℂ)) ≠ 0 := by exact_mod_cast (hz z).ne'
    refine ⟨inv_pos.2 (hz z), ?_⟩
    simp only [q]
    push_cast
    field_simp
  have hE0 : IsOpen {p | 0 < (E p).2} := isOpen_lt continuous_const (continuous_snd.comp hE)
  refine ⟨fun z => mk σ (y z) (t z), .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, ?_⟩
  · refine continuous_iff_isClosed.2 fun C hC => ?_
    have : (fun z => mk σ (y z) (t z)) ⁻¹' C = q ⁻¹' (E '' C) := by
      ext z
      exact ⟨fun h => ⟨_, h, hyt z⟩, fun ⟨p, hp, h⟩ => mem_preimage.2 (by rwa [← hf p z h])⟩
    rw [this]
    exact (hC.isCompact.image hE).isClosed.preimage hq
  · intro z z' h
    have h1 : q z = q z' := (hyt z).symm.trans ((congrArg E h).trans (hyt z'))
    rw [← (hq' z).2, h1, (hq' z').2]
  · intro U hU
    have : (fun z => mk σ (y z) (t z)) '' U =
        {p | 0 < (E p).2} ∩ (fun p => (E p).1 / (((E p).2 ^ 2 : ℝ) : ℂ)) ⁻¹' U := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, hyt, hq']
        exact ⟨trivial, hz⟩
      · rintro ⟨hp, hpU⟩
        exact ⟨_, hpU, (hf p _ (hqE p hp)).symm⟩
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun p hp => ?_) hE0 hU
    exact_mod_cast (pow_pos (show 0 < (E p).2 from hp) 2).ne'
  · refine (hf _ _ ?_).symm
    rw [hEO x hxO]
    refine Prod.ext ?_ ?_
    · simp [q, sector]
    · simp [q]
  · ext p
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨g, hg, h⟩ := hO _ (hyO z)
      refine ⟨g, Subgroup.closure_mono ?_ hg, t z, ht z, by rw [h]⟩
      rintro _ (rfl | rfl)
      exacts [⟨_, by simp, rfl⟩, ⟨_, by simp, rfl⟩]
    · rintro ⟨g, hg, s, hs, rfl⟩
      have hgx : g x ∈ O := by
        have : (g x ∈ O) = (x ∈ O) := by
          refine apply_eq_of_mem_changes (σ := σ) (t := Pi.single i 1) (f := (· ∈ O))
            (fun l hl w => propext ?_) ?_ x
          · rcases eq_or_eq_or_eq i l with rfl | rfl | rfl
            · simp at hl
            exacts [haO w, hbO w]
          · rwa [changes, show {l | (Pi.single i 1 : Fin 3 → ℝ) l = 0} = {j | j ≠ i} by
              ext l; simp [Pi.single_apply]]
        exact this.mpr hxO
      have h2 : 0 < (E (mk σ (g x) s)).2 := by rwa [hEO _ hgx]
      exact ⟨_, (hf _ _ (hqE _ h2)).symm⟩

/-- The space is a surface: every point has a chart to the plane. -/
theorem exists_chart [Finite Φ] (hσ : ∀ i x, σ i (σ i x) = x) {sgn : Φ → Bool}
    (hs : ∀ i x, sgn (σ i x) = !sgn x) (p : FlagSpace σ) :
    ∃ e : OpenPartialHomeomorph (FlagSpace σ) ℂ, p ∈ e.source := by
  obtain ⟨x, t, rfl⟩ := exists_mk p
  obtain ⟨i, hi⟩ := exists_ne_zero t
  obtain ⟨f, hf, -, hr⟩ := exists_isOpenEmbedding_star hσ hs i x
  refine ⟨(hf.toOpenPartialHomeomorph f).symm, ?_⟩
  simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target, hr]
  exact ⟨1, one_mem _, t, (t.2.1 i).lt_of_ne' hi, rfl⟩

end FlagSpace

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- **The space of a combinatorial map is a surface**: every point has a chart to the plane. -/
theorem exists_chart (p : M.Realization) :
    ∃ e : OpenPartialHomeomorph M.Realization ℂ, p ∈ e.source :=
  FlagSpace.exists_chart flagChange_flagChange (sgn := Prod.snd) snd_flagChange p

/-- Every point of the surface of a combinatorial map is planar. -/
theorem isPlanarAt (p : M.Realization) : Surface.IsPlanarAt p :=
  have ⟨e, he⟩ := M.exists_chart p
  ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simpa⟩

end CombinatorialMapB
