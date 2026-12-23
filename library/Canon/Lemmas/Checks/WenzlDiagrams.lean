/-
The coefficients of Wenzl's path representations and the diagrams that label them.
-/
import Canon.Hecke.Wenzl.Diagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wenzl's diagrams and the coefficients of the path representations

The standard tableaux whose shapes are all `(k, ℓ)`-diagrams are a basis of a representation of the
Hecke algebra at `q = e^{2πi/ℓ}` (Freedman–Larsen–Wang, p. 9). Its `i`-th generator has on a tableau
the diagonal coefficient `α = [d + 1] / ([2] [d])`, where `d` is the axial distance of the boxes
with entries `i` and `i + 1`, and the coefficient `√(α (1 - α))` towards the tableau in which these
are exchanged. The formula needs that `[d]` is not zero, and that `α` is `0` or `1` when the
exchanged tableau is not of the kind. Both are true for `YoungDiagram.IsWenzlDiagram`, and `α` lies
strictly between `0` and `1` when the exchanged tableau is of the kind.

## Main result

* `Checks.pathCoefficient_spec`: these three facts.
-/

open Real

namespace Checks

/-- The coefficient `[d + 1] / ([2] [d])` of the path representations at the axial distance `d`, for
the quantum numbers `[m] = sin (π m / ℓ) / sin (π / ℓ)`. -/
noncomputable def pathCoefficient (ℓ : ℕ) (d : ℤ) : ℝ :=
  sin (π * (d + 1) / ℓ) * sin (π / ℓ) / (sin (π * 2 / ℓ) * sin (π * d / ℓ))

variable {ℓ : ℕ} {d : ℤ}

/-- The sine of a multiple of `π / ℓ` below `ℓ` is positive. -/
private theorem sin_pos_of_lt (h₀ : 0 < d) (h : d < ℓ) : 0 < sin (π * d / ℓ) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast h₀.trans h
  have h₁ : (0 : ℝ) < d := by exact_mod_cast h₀
  have h₂ : (d : ℝ) < ℓ := by exact_mod_cast h
  refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hℓ]
  exact mul_lt_mul_of_pos_left h₂ pi_pos

/-- The coefficients of a tableau and of the exchanged one add up to `1`. -/
theorem pathCoefficient_neg (hℓ : 3 ≤ ℓ) (hd : sin (π * d / ℓ) ≠ 0) :
    pathCoefficient ℓ (-d) = 1 - pathCoefficient ℓ d := by
  have h₂ : sin (π * 2 / ℓ) ≠ 0 := by
    have := sin_pos_of_lt (ℓ := ℓ) (d := 2) two_pos (by exact_mod_cast hℓ)
    push_cast at this
    exact this.ne'
  have e : sin (π * (d + 1) / ℓ) + sin (π * (d - 1) / ℓ) =
      2 * sin (π * d / ℓ) * cos (π / ℓ) := by
    rw [show π * (d + 1) / ℓ = π * d / ℓ + π / ℓ by ring,
      show π * (d - 1) / ℓ = π * d / ℓ - π / ℓ by ring, sin_add, sin_sub]
    ring
  have e₂ : sin (π * 2 / ℓ) = 2 * sin (π / ℓ) * cos (π / ℓ) := by
    rw [← sin_two_mul]
    ring_nf
  have e₃ : sin (π * (((-d : ℤ) : ℝ) + 1) / ℓ) = -sin (π * (d - 1) / ℓ) := by
    rw [← sin_neg]
    push_cast
    ring_nf
  have e₄ : sin (π * ((-d : ℤ) : ℝ) / ℓ) = -sin (π * d / ℓ) := by
    rw [← sin_neg]
    push_cast
    ring_nf
  rw [pathCoefficient, pathCoefficient, e₃, e₄, eq_sub_iff_add_eq, mul_neg, neg_mul, neg_div_neg_eq,
    ← add_div, div_eq_one_iff_eq (mul_ne_zero h₂ hd), ← add_mul, add_comm, e, e₂]
  ring

/-- The coefficient lies between `0` and `1` for a distance between `2` and `ℓ - 2`. -/
private theorem pathCoefficient_mem_of_le (h : 2 ≤ d) (h' : d + 2 ≤ ℓ) :
    pathCoefficient ℓ d ∈ Set.Ioo 0 1 ∧ pathCoefficient ℓ (-d) ∈ Set.Ioo 0 1 := by
  have h₁ := sin_pos_of_lt (ℓ := ℓ) (d := d + 1) (by omega) (by omega)
  have h₂ := sin_pos_of_lt (ℓ := ℓ) (d := 1) (by omega) (by omega)
  have h₃ := sin_pos_of_lt (ℓ := ℓ) (d := 2) (by omega) (by omega)
  have h₄ := sin_pos_of_lt (ℓ := ℓ) (d := d) (by omega) (by omega)
  have h₅ := sin_pos_of_lt (ℓ := ℓ) (d := d - 1) (by omega) (by omega)
  push_cast at h₁ h₂ h₃ h₅
  rw [mul_one] at h₂
  have hpos : 0 < pathCoefficient ℓ d := by
    rw [pathCoefficient]
    positivity
  have hneg : 0 < pathCoefficient ℓ (-d) := by
    have e₁ : sin (π * (((-d : ℤ) : ℝ) + 1) / ℓ) = -sin (π * (d - 1) / ℓ) := by
      rw [← sin_neg]
      push_cast
      ring_nf
    have e₂ : sin (π * ((-d : ℤ) : ℝ) / ℓ) = -sin (π * d / ℓ) := by
      rw [← sin_neg]
      push_cast
      ring_nf
    rw [pathCoefficient, e₁, e₂, mul_neg, neg_mul, neg_div_neg_eq]
    positivity
  have h := pathCoefficient_neg (by omega) h₄.ne'
  exact ⟨⟨hpos, by linarith⟩, hneg, by linarith⟩

/-- A box added to a diagram continues its row. -/
private theorem rowLen_of_insert {μ ν : YoungDiagram} {x : ℕ × ℕ} (hx : x ∉ μ)
    (h : ν.cells = insert x μ.cells) :
    x.2 = μ.rowLen x.1 ∧ ∀ i, ν.rowLen i = μ.rowLen i + if i = x.1 then 1 else 0 := by
  have hmem : ∀ c, c ∈ ν ↔ c = x ∨ c ∈ μ := fun c => by
    rw [← YoungDiagram.mem_cells, h, Finset.mem_insert, YoungDiagram.mem_cells]
  have hle : μ.rowLen x.1 ≤ x.2 := by
    by_contra hc
    exact hx (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hc))
  have hx₂ : x.2 = μ.rowLen x.1 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hle
    have hν : (x.1, μ.rowLen x.1) ∈ ν := ν.up_left_mem le_rfl hlt.le ((hmem x).2 (.inl rfl))
    rcases (hmem _).1 hν with he | hm
    · exact hlt.ne (congrArg Prod.snd he)
    · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 hm)
  refine ⟨hx₂, fun i => eq_of_forall_lt_iff fun j => ?_⟩
  rw [← YoungDiagram.mem_iff_lt_rowLen, hmem, YoungDiagram.mem_iff_lt_rowLen, Prod.ext_iff]
  split_ifs with hi
  · subst hi
    simp only [true_and]
    omega
  · simp [hi]

/-- A box at the end of a row that is shorter than the row above it can be added. -/
private theorem exists_insert {μ : YoungDiagram} {y : ℕ × ℕ} (h : y.2 = μ.rowLen y.1)
    (h' : ∀ i < y.1, y.2 < μ.rowLen i) : ∃ ν : YoungDiagram, ν.cells = insert y μ.cells := by
  refine ⟨⟨insert y μ.cells, fun a b hba ha => ?_⟩, rfl⟩
  rw [Finset.mem_coe, Finset.mem_insert, YoungDiagram.mem_cells] at ha ⊢
  rcases ha with rfl | ha
  · rcases hba.1.lt_or_eq with h₁ | h₁
    · exact .inr (YoungDiagram.mem_iff_lt_rowLen.2 (hba.2.trans_lt (h' _ h₁)))
    · rcases hba.2.lt_or_eq with h₂ | h₂
      · refine .inr (YoungDiagram.mem_iff_lt_rowLen.2 ?_)
        rw [h₁, ← h]
        exact h₂
      · exact .inl (Prod.ext h₁ h₂)
  · exact .inr (μ.isLowerSet hba ha)

variable {k : ℕ} {μ ν κ : YoungDiagram} {x y : ℕ × ℕ}

/-- A diagram with at most `k` rows has nothing in the row `k`, and conversely. -/
private theorem colLen_le_iff (μ : YoungDiagram) (k : ℕ) : μ.colLen 0 ≤ k ↔ μ.rowLen k = 0 := by
  rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, not_lt,
    Nat.le_zero]

/-- The axial distance of two boxes added one after the other, when they may be exchanged and when
they may not. -/
private theorem distance_spec (hk : 1 ≤ k) (hx : x ∉ μ) (hν : ν.cells = insert x μ.cells)
    (hy : y ∉ ν) (hκ : κ.cells = insert y ν.cells) (hμ : μ.IsWenzlDiagram k ℓ)
    (h₁ : ν.IsWenzlDiagram k ℓ) (h₂ : κ.IsWenzlDiagram k ℓ)
    (hd : d = (x.2 - y.2 : ℤ) - (x.1 - y.1)) :
    ((∃ ν' : YoungDiagram, ν'.cells = insert y μ.cells ∧ ν'.IsWenzlDiagram k ℓ) →
      (2 ≤ d ∧ d + 2 ≤ ℓ) ∨ (2 ≤ -d ∧ -d + 2 ≤ ℓ)) ∧
    ((¬∃ ν' : YoungDiagram, ν'.cells = insert y μ.cells ∧ ν'.IsWenzlDiagram k ℓ) →
      d = -1 ∨ d = 1 ∨ d = 1 - ℓ) := by
  obtain ⟨hx₂, hνr⟩ := rowLen_of_insert hx hν
  obtain ⟨hy₂, hκr⟩ := rowLen_of_insert hy hκ
  have hyμ : y ∉ μ := fun h => hy (by
    rw [← YoungDiagram.mem_cells, hν]
    exact Finset.mem_insert_of_mem h)
  rw [YoungDiagram.IsWenzlDiagram, colLen_le_iff] at hμ h₁ h₂
  have hr : x.1 < k := by
    by_contra hc
    have := ν.rowLen_anti k x.1 (not_lt.1 hc)
    have := hνr x.1
    rw [if_pos rfl] at this
    omega
  have hs : y.1 < k := by
    by_contra hc
    have := κ.rowLen_anti k y.1 (not_lt.1 hc)
    have := hκr y.1
    rw [if_pos rfl] at this
    omega
  have hxr : ∀ i < x.1, μ.rowLen x.1 + 1 ≤ μ.rowLen i := fun i hi => by
    have h := ν.rowLen_anti i x.1 hi.le
    rwa [hνr, hνr, if_pos rfl, if_neg hi.ne, add_zero] at h
  have hys : ∀ i < y.1, ν.rowLen y.1 + 1 ≤ ν.rowLen i := fun i hi => by
    have h := κ.rowLen_anti i y.1 hi.le
    rwa [hκr, hκr, if_pos rfl, if_neg hi.ne, add_zero] at h
  have a₁ := μ.rowLen_anti x.1 (k - 1) (by omega)
  have a₂ := μ.rowLen_anti y.1 (k - 1) (by omega)
  have h0 := hνr 0
  have hk' := hνr (k - 1)
  have hsν := hνr y.1
  constructor
  · rintro ⟨ν', hν', h₃⟩
    obtain ⟨hy₂', hν'r⟩ := rowLen_of_insert hyμ hν'
    rw [YoungDiagram.IsWenzlDiagram, colLen_le_iff] at h₃
    have h0' := hν'r 0
    have hk'' := hν'r (k - 1)
    have hne : y.1 ≠ x.1 := fun h => by
      rw [if_pos h] at hsν
      omega
    have hys' : ∀ i < y.1, μ.rowLen y.1 + 1 ≤ μ.rowLen i := fun i hi => by
      have h := ν'.rowLen_anti i y.1 hi.le
      rwa [hν'r, hν'r, if_pos rfl, if_neg hi.ne, add_zero] at h
    rcases lt_or_gt_of_ne hne with h | h
    · have := hxr _ h
      right
      rcases Nat.eq_zero_or_pos y.1 with hz | hz
      · rw [if_pos hz.symm] at h0'
        rw [if_neg (by omega)] at hk''
        have := congrArg μ.rowLen hz
        omega
      · have := hys' 0 hz
        omega
    · have := hys' _ h
      left
      rcases Nat.eq_zero_or_pos x.1 with hz | hz
      · rw [if_pos hz.symm] at h0
        rw [if_neg (by omega)] at hk'
        have := congrArg μ.rowLen hz
        omega
      · have := hxr 0 hz
        omega
  · intro hno
    by_cases hsr : y.1 = x.1
    · rw [if_pos hsr] at hsν
      rw [hsr] at hsν
      left
      rw [hd, hsr, hy₂, hsr, hx₂]
      omega
    rw [if_neg hsr, add_zero] at hsν
    by_cases hall : ∀ i < y.1, μ.rowLen y.1 < μ.rowLen i
    · obtain ⟨ν', hν'⟩ := exists_insert (hy₂.trans hsν) (by rwa [hy₂, hsν])
      obtain ⟨hy₂', hν'r⟩ := rowLen_of_insert hyμ hν'
      have h₃ : ¬ν'.IsWenzlDiagram k ℓ := fun h => hno ⟨ν', hν', h⟩
      rw [YoungDiagram.IsWenzlDiagram, colLen_le_iff, hν'r, hν'r, hν'r, if_neg hs.ne', hμ.1] at h₃
      have hz : y.1 = 0 := by
        by_contra hc
        rw [if_neg (Ne.symm hc)] at h₃
        omega
      have hk₁ : k - 1 ≠ y.1 := fun hc => by
        rw [if_pos hc, if_pos hz.symm] at h₃
        omega
      rw [if_neg hk₁, if_pos hz.symm] at h₃
      rw [hκr, hκr, hκr, h0, hk', if_neg hk₁, if_pos hz.symm, if_neg (hz ▸ hsr : 0 ≠ x.1)] at h₂
      have hx₁ : k - 1 = x.1 := by
        by_contra hc
        rw [if_neg hc] at h₂
        omega
      have := congrArg μ.rowLen hz
      have := congrArg μ.rowLen hx₁
      right
      right
      omega
    · push Not at hall
      obtain ⟨i, hi, hle⟩ := hall
      have h := hys i hi
      rw [hsν, hνr] at h
      have hir : i = x.1 := by
        by_contra hc
        rw [if_neg hc] at h
        omega
      subst hir
      have hs' : y.1 = x.1 + 1 := by
        by_contra hc
        have h := hys (x.1 + 1) (by omega)
        rw [hsν, hνr, if_neg (by omega)] at h
        have := μ.rowLen_anti x.1 (x.1 + 1) (by omega)
        omega
      rw [if_pos rfl] at h
      have := μ.rowLen_anti x.1 y.1 (by omega)
      right
      left
      omega

/-- **The path representations are defined on the `(k, ℓ)`-diagrams.**  Let `ν` arise from `μ` by
the box `x`, and `κ` from `ν` by the box `y`, all three being `(k, ℓ)`-diagrams, and let `d` be the
axial distance of the two boxes.  Then `[d]` is not zero, the coefficient `[d + 1] / ([2] [d])` lies
strictly between `0` and `1` if `μ` with the box `y` alone is a `(k, ℓ)`-diagram as well, and it is
`0` or `1` if not. -/
theorem pathCoefficient_spec (hk : 1 ≤ k) (hℓ : 3 ≤ ℓ) (hx : x ∉ μ)
    (hν : ν.cells = insert x μ.cells) (hy : y ∉ ν) (hκ : κ.cells = insert y ν.cells)
    (hμ : μ.IsWenzlDiagram k ℓ) (h₁ : ν.IsWenzlDiagram k ℓ) (h₂ : κ.IsWenzlDiagram k ℓ)
    (hd : d = (x.2 - y.2 : ℤ) - (x.1 - y.1)) :
    sin (π * d / ℓ) ≠ 0 ∧
      ((∃ ν' : YoungDiagram, ν'.cells = insert y μ.cells ∧ ν'.IsWenzlDiagram k ℓ) →
        pathCoefficient ℓ d ∈ Set.Ioo 0 1) ∧
      ((¬∃ ν' : YoungDiagram, ν'.cells = insert y μ.cells ∧ ν'.IsWenzlDiagram k ℓ) →
        pathCoefficient ℓ d = 0 ∨ pathCoefficient ℓ d = 1) := by
  obtain ⟨hyes, hno⟩ := distance_spec hk hx hν hy hκ hμ h₁ h₂ hd
  have hℓ₀ : (ℓ : ℝ) ≠ 0 := by
    have : ℓ ≠ 0 := by omega
    exact_mod_cast this
  have hpos := sin_pos_of_lt (ℓ := ℓ) (d := 1) one_pos (by omega)
  have hpos₂ := sin_pos_of_lt (ℓ := ℓ) (d := 2) two_pos (by omega)
  push_cast at hpos hpos₂
  rw [mul_one] at hpos
  have hne₁ : sin (π * ((1 : ℤ) : ℝ) / ℓ) ≠ 0 := by
    rw [Int.cast_one, mul_one]
    exact hpos.ne'
  have hα₁ : pathCoefficient ℓ 1 = 1 := by
    rw [pathCoefficient, Int.cast_one, one_add_one_eq_two, mul_one]
    exact div_self (mul_ne_zero hpos₂.ne' hpos.ne')
  have hneg : ∀ e : ℤ, sin (π * ((-e : ℤ) : ℝ) / ℓ) = -sin (π * e / ℓ) := fun e => by
    rw [← sin_neg]
    push_cast
    ring_nf
  have hshift : ∀ e : ℝ, sin (π * (e - ℓ) / ℓ) = -sin (π * e / ℓ) := fun e => by
    rw [← sin_sub_pi, mul_sub, sub_div, mul_div_cancel_right₀ _ hℓ₀]
  by_cases hex : ∃ ν' : YoungDiagram, ν'.cells = insert y μ.cells ∧ ν'.IsWenzlDiagram k ℓ
  · refine and_assoc.1 ⟨?_, fun h => absurd hex h⟩
    rcases hyes hex with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨(sin_pos_of_lt (by omega) (by omega)).ne', fun _ => (pathCoefficient_mem_of_le h h').1⟩
    · refine ⟨fun h₀ => (sin_pos_of_lt (ℓ := ℓ) (d := -d) (by omega) (by omega)).ne' ?_,
        fun _ => ?_⟩
      · rw [hneg, h₀, neg_zero]
      · have := (pathCoefficient_mem_of_le h h').2
        rwa [neg_neg] at this
  · suffices h : sin (π * d / ℓ) ≠ 0 ∧ (pathCoefficient ℓ d = 0 ∨ pathCoefficient ℓ d = 1) from
      ⟨h.1, fun h' => absurd h' hex, fun _ => h.2⟩
    rcases hno hex with rfl | rfl | rfl
    · refine ⟨?_, .inl ?_⟩
      · rw [hneg]
        exact neg_ne_zero.2 hne₁
      · rw [pathCoefficient_neg hℓ hne₁, hα₁, sub_self]
    · exact ⟨hne₁, .inr hα₁⟩
    · have e : sin (π * ((1 - (ℓ : ℤ) : ℤ) : ℝ) / ℓ) = -sin (π / ℓ) := by
        push_cast
        rw [hshift, mul_one]
      refine ⟨e ▸ neg_ne_zero.2 hpos.ne', .inr ?_⟩
      have e₂ : sin (π * (((1 - (ℓ : ℤ) : ℤ) : ℝ) + 1) / ℓ) = -sin (π * 2 / ℓ) := by
        push_cast
        rw [← hshift]
        ring_nf
      rw [pathCoefficient, e, e₂, mul_neg, neg_mul, neg_div_neg_eq]
      exact div_self (mul_ne_zero hpos₂.ne' hpos.ne')

end Checks
