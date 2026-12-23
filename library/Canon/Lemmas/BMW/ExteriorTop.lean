/-
The highest degree of the quantum exterior algebra of a braiding datum.
-/
import Canon.Lemmas.BMW.VectorDatum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The highest degree of the quantum exterior algebra of a braiding datum

For a braiding datum `d` on `ι` a function on words *kills the relations* in length `m` if it
vanishes on the image of `X + q⁻¹` at every pair of neighbouring letters of the words of length
`m`. These functions are the dual of the degree `m` part of the quantum exterior algebra.

Along the one-step extensions, which add a first and a last letter, such functions vanish above
the number `N` of letters and are proportional in degree `N`. Quantum gamma matrices, built by the
same recursion, give a nonzero one in degree `N` for the orthogonal series.

## Main definitions

* `BMW.Datum.KillsRelations`: the functions that kill the relations.
* `BMW.Datum.IsExteriorBounded`: they vanish above `N` and are proportional in length `N`.
* `BMW.Datum.HasGammaTrace`: gamma matrices with a linear form for the length `N`.

## Main results

* `BMW.orthDatum_isExteriorBounded`, `BMW.sympDatum_isExteriorBounded`.
* `BMW.orthDatum_exists_topForm`: the nonzero function of length `N`.
-/

open Finset Matrix
open scoped Kronecker

namespace BMW

namespace Datum

variable {k : Type*} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coefficient of `e_i ⊗ e_j` in the image of `e_u ⊗ e_v` under `X + q⁻¹`. -/
def relCoeff (d : Datum k k ι) (u v i j : ι) : k :=
  d.X i j u v + if i = u ∧ j = v then d.q⁻¹ else 0

/-- The function `g` on words vanishes on the image of `X + q⁻¹` at every place of the words of
length `m`. -/
def KillsRelations (d : Datum k k ι) (m : ℕ) (g : List ι → k) : Prop :=
  ∀ x y : List ι, x.length + y.length + 2 = m → ∀ u v,
    ∑ i, ∑ j, d.relCoeff u v i j * g (x ++ i :: j :: y) = 0

/-- The functions that kill the relations vanish in lengths above `N` and are proportional in
length `N`. -/
structure IsExteriorBounded (d : Datum k k ι) (N : ℕ) : Prop where
  eq_zero : ∀ {m : ℕ}, N < m → ∀ g, d.KillsRelations m g → ∀ w : List ι, w.length = m → g w = 0
  proportional : ∀ g g', d.KillsRelations N g → d.KillsRelations N g' →
    ∀ w w' : List ι, w.length = N → w'.length = N → g w * g' w' = g w' * g' w

/-- Matrices on which `X + q⁻¹` acts by the cap and the cup by a scalar, with a linear form that
vanishes on the shorter products of the parity of `N` and not on all products of length `N`. -/
def HasGammaTrace (d : Datum k k ι) (N : ℕ) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (γ : ι → Matrix σ σ k) (χ : Matrix σ σ k),
    (∀ u v, ∑ i, ∑ j, d.relCoeff u v i j • (γ i * γ j) = d.D u v • 1) ∧
    ((∑ i, ∑ j, d.C i j • (γ i * γ j)) = ((d.a * d.q - 1) / (d.q - d.q⁻¹)) • 1) ∧
    (∀ w : List ι, w.length < N → w.length % 2 = N % 2 → Matrix.trace (χ * (w.map γ).prod) = 0) ∧
    ∃ w : List ι, w.length = N ∧ Matrix.trace (χ * (w.map γ).prod) ≠ 0

/-- Gamma matrices give a function of length `N` that kills the relations and is not zero. -/
theorem HasGammaTrace.exists_topForm {d : Datum k k ι} {N : ℕ} (h : d.HasGammaTrace N) :
    ∃ g, d.KillsRelations N g ∧ ∃ w : List ι, w.length = N ∧ g w ≠ 0 := by
  obtain ⟨σ, _, _, γ, χ, hrel, -, hlow, w, hw, hne⟩ := h
  refine ⟨fun w => Matrix.trace (χ * (w.map γ).prod), fun x y hxy u v => ?_, w, hw, hne⟩
  calc ∑ i, ∑ j, d.relCoeff u v i j * Matrix.trace (χ * ((x ++ i :: j :: y).map γ).prod)
      = Matrix.trace (χ * ((x.map γ).prod * (∑ i, ∑ j, d.relCoeff u v i j • (γ i * γ j)) *
          (y.map γ).prod)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, Matrix.mul_smul, Matrix.smul_mul,
          trace_smul, smul_eq_mul, List.map_append, List.map_cons, List.prod_append,
          List.prod_cons, Matrix.mul_assoc]
    _ = d.D u v * Matrix.trace (χ * ((x ++ y).map γ).prod) := by
        rw [hrel]
        simp [List.prod_append]
    _ = 0 := by
        rw [hlow _ (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega), mul_zero]

section Reindex

variable {κ : Type} [Fintype κ] [DecidableEq κ] (d : Datum k k ι) (e : ι ≃ κ)

/-- The bound on the exterior algebra does not depend on the names of the letters. -/
theorem IsExteriorBounded.reindex {N : ℕ} (h : d.IsExteriorBounded N) :
    (d.reindex e).IsExteriorBounded N := by
  have hk : ∀ {m g}, (d.reindex e).KillsRelations m g →
      d.KillsRelations m fun w => g (w.map e) := by
    intro m g hg x y hxy u v
    have := hg (x.map e) (y.map e) (by simpa using hxy) (e u) (e v)
    rw [← e.sum_comp] at this
    simp only [← e.sum_comp (fun j => (d.reindex e).relCoeff _ _ _ j * _)] at this
    simpa [relCoeff, Datum.reindex] using this
  have hm : ∀ w : List κ, (w.map e.symm).map e = w := fun w => by simp [Function.comp_def]
  refine ⟨fun {m} hm' g hg w hw => ?_, fun g g' hg hg' w w' hw hw' => ?_⟩
  · simpa [hm] using h.eq_zero hm' _ (hk hg) (w.map e.symm) (by simpa using hw)
  · simpa [hm] using h.proportional _ _ (hk hg) (hk hg') (w.map e.symm) (w'.map e.symm)
      (by simpa using hw) (by simpa using hw')

/-- Gamma matrices do not depend on the names of the letters. -/
theorem HasGammaTrace.reindex {N : ℕ} (h : d.HasGammaTrace N) :
    (d.reindex e).HasGammaTrace N := by
  obtain ⟨σ, i₁, i₂, γ, χ, hrel, hcup, hlow, w, hw, hne⟩ := h
  refine ⟨σ, i₁, i₂, γ ∘ e.symm, χ, fun u v => ?_, ?_, fun v hv hp => ?_, w.map e,
    by simpa using hw, by simpa [Function.comp_def] using hne⟩
  · rw [← e.sum_comp]
    simp only [← e.sum_comp (fun j => (d.reindex e).relCoeff u v _ j • _)]
    simpa [relCoeff, Datum.reindex, ← Equiv.eq_symm_apply] using hrel (e.symm u) (e.symm v)
  · rw [← e.sum_comp]
    simp only [← e.sum_comp (fun j => (d.reindex e).C _ j • _)]
    simpa [Datum.reindex] using hcup
  · simpa [Function.comp_def] using hlow (v.map e.symm) (by simpa using hv) (by simpa using hp)

end Reindex

/-! ### One-step extension -/

section Extend

open Ext3

variable {d : Datum k k ι} {m : ℕ} {g : List (Ext3 ι) → k}

/-- The relations of the first and of the last letter with the others. -/
theorem KillsRelations.extend_rules (hg : d.extend.KillsRelations m g) (hq : d.q + d.q⁻¹ ≠ 0)
    (x y : List (Ext3 ι)) (hxy : x.length + y.length + 2 = m) :
    (g (x ++ lo :: lo :: y) = 0 ∧ g (x ++ hi :: hi :: y) = 0 ∧
      g (x ++ hi :: lo :: y) = -g (x ++ lo :: hi :: y)) ∧
    ∀ i, g (x ++ mid i :: lo :: y) = -d.q * g (x ++ lo :: mid i :: y) ∧
      g (x ++ hi :: mid i :: y) = -d.q * g (x ++ mid i :: hi :: y) := by
  have h := hg x y hxy
  have hq0 := d.hq
  refine ⟨⟨?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · have := h lo lo
    simp [Ext3.sum_eq, relCoeff, Datum.extend, extX] at this
    exact this.resolve_left hq
  · have := h hi hi
    simp [Ext3.sum_eq, relCoeff, Datum.extend, extX] at this
    exact this.resolve_left hq
  · have := h hi lo
    simp [Ext3.sum_eq, relCoeff, Datum.extend, extX] at this
    field_simp at this
    linear_combination this
  · have := h (mid i) lo
    simp [Ext3.sum_eq, relCoeff, Datum.extend, extX] at this
    field_simp at this
    linear_combination this
  · have := h hi (mid i)
    simp [Ext3.sum_eq, relCoeff, Datum.extend, extX] at this
    field_simp at this
    linear_combination this

/-- The relations between the middle letters, with the correction by the first and last one. -/
theorem KillsRelations.extend_mid (hg : d.extend.KillsRelations m g) (x y : List (Ext3 ι))
    (hxy : x.length + y.length + 2 = m) (u v : ι) :
    ∑ i, ∑ j, d.relCoeff u v i j * g (x ++ mid i :: mid j :: y) =
      (d.q - d.q⁻¹) * (d.a * d.q)⁻¹ * d.D u v * g (x ++ lo :: hi :: y) := by
  have := hg x y hxy (mid u) (mid v)
  simp only [Ext3.sum_eq] at this
  simp [relCoeff, Datum.extend, extX] at this ⊢
  linear_combination this

variable (hg : d.extend.KillsRelations m g) (hq : d.q + d.q⁻¹ ≠ 0)
include hg hq

/-- The first letter moves to the left up to a factor. -/
theorem KillsRelations.exists_move_lo : ∀ x p y : List (Ext3 ι),
    p.length + x.length + y.length + 1 = m →
      ∃ c, g (p ++ x ++ lo :: y) = c * g (p ++ lo :: x ++ y) := by
  intro x
  induction x with
  | nil => exact fun p y _ => ⟨1, by simp⟩
  | cons a x ih =>
    intro p y hm
    obtain ⟨c, hc⟩ := ih (p ++ [a]) y (by simp at hm ⊢; omega)
    obtain ⟨⟨h1, -, h2⟩, h3⟩ := hg.extend_rules hq p (x ++ y) (by simp at hm ⊢; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hc h1 h2 h3 ⊢
    rcases a with _ | i | _
    · exact ⟨0, by rw [hc, h1, zero_mul, mul_zero]⟩
    · exact ⟨c * -d.q, by rw [hc, (h3 i).1]; ring⟩
    · exact ⟨-c, by rw [hc, h2]; ring⟩

/-- The last letter moves to the right up to a factor. -/
theorem KillsRelations.exists_move_hi : ∀ x p y : List (Ext3 ι),
    p.length + x.length + y.length + 1 = m →
      ∃ c, g (p ++ hi :: x ++ y) = c * g (p ++ x ++ hi :: y) := by
  intro x
  induction x with
  | nil => exact fun p y _ => ⟨1, by simp⟩
  | cons a x ih =>
    intro p y hm
    obtain ⟨c, hc⟩ := ih (p ++ [a]) y (by simp at hm ⊢; omega)
    obtain ⟨⟨-, h1, h2⟩, h3⟩ := hg.extend_rules hq p (x ++ y) (by simp at hm ⊢; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hc h1 h2 h3 ⊢
    rcases a with _ | i | _
    · exact ⟨-c, by rw [h2, hc]; ring⟩
    · exact ⟨c * -d.q, by rw [(h3 i).2, hc]; ring⟩
    · exact ⟨0, by rw [h1, zero_mul]⟩

/-- Words with the first letter twice have the value zero. -/
theorem KillsRelations.two_lo (p x y : List (Ext3 ι))
    (hm : p.length + x.length + y.length + 2 = m) : g (p ++ lo :: x ++ lo :: y) = 0 := by
  obtain ⟨c, hc⟩ := hg.exists_move_lo hq x (p ++ [lo]) y (by simp; omega)
  have h := (hg.extend_rules hq p (x ++ y) (by simp; omega)).1.1
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc h ⊢
  rw [hc, h, mul_zero]

/-- Words with the last letter twice have the value zero. -/
theorem KillsRelations.two_hi (p x y : List (Ext3 ι))
    (hm : p.length + x.length + y.length + 2 = m) : g (p ++ hi :: x ++ hi :: y) = 0 := by
  obtain ⟨c, hc⟩ := hg.exists_move_hi hq x p (hi :: y) (by simp; omega)
  have h := (hg.extend_rules hq (p ++ x) y (by simp; omega)).1.2.1
  simp only [List.append_assoc, List.cons_append] at hc h ⊢
  rw [hc, h, mul_zero]

/-- The values between a first and a last letter kill the inner relations. -/
theorem KillsRelations.inner (l : ℕ) (hl : l + 2 = m) :
    d.KillsRelations l fun v => g (lo :: v.map mid ++ [hi]) := by
  intro x y hxy u v
  have h := hg.extend_mid (lo :: x.map mid) (y.map mid ++ [hi]) (by simp; omega) u v
  have h0 := hg.two_lo hq [] (x.map mid) (hi :: y.map mid ++ [hi]) (by simp; omega)
  simp only [List.nil_append, List.cons_append] at h h0
  rw [h0, mul_zero] at h
  simpa using h

end Extend

omit [Fintype ι] [DecidableEq ι] in
/-- A word without first and last letters consists of middle letters. -/
theorem exists_map_mid {w : List (Ext3 ι)} (hl : Ext3.lo ∉ w) (hh : Ext3.hi ∉ w) :
    ∃ v : List ι, w = v.map Ext3.mid := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    simp only [List.mem_cons, not_or] at hl hh
    obtain ⟨v, rfl⟩ := ih hl.2 hh.2
    rcases a with _ | i | _
    · exact absurd rfl hl.1
    · exact ⟨i :: v, rfl⟩
    · exact absurd rfl hh.1

open Ext3 in
/-- A function that kills the relations of the extension vanishes as soon as it vanishes on the
words with a first letter in front and a last one at the end. -/
theorem KillsRelations.eq_zero_of_inner {d : Datum k k ι} {N m : ℕ} {g : List (Ext3 ι) → k}
    (hb : d.IsExteriorBounded N) (hq : d.q + d.q⁻¹ ≠ 0) (hm : N + 2 ≤ m)
    (hg : d.extend.KillsRelations m g)
    (h0 : ∀ v : List ι, v.length + 2 = m → g (lo :: v.map mid ++ [hi]) = 0)
    {w : List (Ext3 ι)} (hw : w.length = m) : g w = 0 := by
  -- one first letter, no last one
  have hA : ∀ v : List ι, v.length + 1 = m → g (lo :: v.map mid) = 0 := by
    intro v hv
    refine hb.eq_zero (m := m - 1) (by omega) (fun v => g (lo :: v.map mid))
      (fun x y hxy u u' => ?_) v (by omega)
    have h := hg.extend_mid (lo :: x.map mid) (y.map mid) (by simp; omega) u u'
    have h2 := hg.two_lo hq [] (x.map mid) (hi :: y.map mid) (by simp; omega)
    simp only [List.nil_append, List.cons_append] at h h2
    rw [h2, mul_zero] at h
    simpa using h
  -- one last letter, no first one
  have hB : ∀ v : List ι, v.length + 1 = m → g (v.map mid ++ [hi]) = 0 := by
    intro v hv
    refine hb.eq_zero (m := m - 1) (by omega) (fun v => g (v.map mid ++ [hi]))
      (fun x y hxy u u' => ?_) v (by omega)
    have h := hg.extend_mid (x.map mid) (y.map mid ++ [hi]) (by simp; omega) u u'
    have h2 := hg.two_hi hq (x.map mid ++ [lo]) (y.map mid) [] (by simp; omega)
    simp only [List.nil_append, List.append_assoc, List.cons_append] at h h2
    rw [h2, mul_zero] at h
    simpa using h
  -- words with a first letter
  have hlo : ∀ x y : List (Ext3 ι), x.length + y.length + 1 = m → g (x ++ lo :: y) = 0 := by
    intro x y hxy
    obtain ⟨c, hc⟩ := hg.exists_move_lo hq x [] y (by simpa using hxy)
    simp only [List.nil_append, List.cons_append] at hc
    rw [hc]
    generalize hz : x ++ y = z
    have hzl : z.length + 1 = m := by rw [← hz]; simpa using hxy
    by_cases hl : lo ∈ z
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
      have := hg.two_lo hq [] s t (by simp at hzl ⊢; omega)
      simp only [List.nil_append, List.cons_append] at this
      rw [this, mul_zero]
    by_cases hh : hi ∈ z
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hh
      obtain ⟨c', hc'⟩ := hg.exists_move_hi hq t (lo :: s) [] (by simp at hzl ⊢; omega)
      simp only [List.append_assoc, List.cons_append, List.append_nil] at hc' ⊢
      rw [hc']
      by_cases hh' : hi ∈ s ++ t
      · obtain ⟨s', t', h'⟩ := List.append_of_mem hh'
        have := hg.two_hi hq (lo :: s') t' [] (by
          have := congrArg List.length h'; simp at this hzl ⊢; omega)
        rw [← List.append_assoc, h']
        simp only [List.append_assoc, List.cons_append] at this ⊢
        rw [this]
        ring
      · obtain ⟨v, hv⟩ := exists_map_mid (w := s ++ t)
          (fun h => hl (by simp at h ⊢; tauto)) hh'
        have := h0 v (by have := congrArg List.length hv; simp at this hzl; omega)
        rw [← hv, List.cons_append, List.append_assoc] at this
        rw [this]
        ring
    · obtain ⟨v, rfl⟩ := exists_map_mid hl hh
      rw [hA v (by simpa using hzl), mul_zero]
  by_cases hl : lo ∈ w
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hl
    exact hlo s t (by simp at hw; omega)
  by_cases hh : hi ∈ w
  · obtain ⟨s, t, rfl⟩ := List.append_of_mem hh
    obtain ⟨c, hc⟩ := hg.exists_move_hi hq t s [] (by simp at hw ⊢; omega)
    simp only [List.append_assoc, List.append_nil] at hc
    rw [hc, ← List.append_assoc]
    by_cases hh' : hi ∈ s ++ t
    · obtain ⟨s', t', h'⟩ := List.append_of_mem hh'
      have := hg.two_hi hq s' t' [] (by
        have := congrArg List.length h'; simp at this hw ⊢; omega)
      rw [h']
      simp only [List.append_assoc, List.cons_append] at this ⊢
      rw [this, mul_zero]
    · obtain ⟨v, hv⟩ := exists_map_mid (w := s ++ t)
        (fun h => hl (by simp at h ⊢; tauto)) hh'
      rw [hv, hB v (by have := congrArg List.length hv; simp at this hw; omega), mul_zero]
  obtain ⟨v, rfl⟩ := exists_map_mid hl hh
  refine hb.eq_zero (m := m) (by omega) (fun v => g (v.map mid)) (fun x y hxy u u' => ?_) v
    (by simpa using hw)
  have h := hg.extend_mid (x.map mid) (y.map mid) (by simp; omega) u u'
  rw [hlo (x.map mid) (hi :: y.map mid) (by simp; omega), mul_zero] at h
  simpa using h

open Ext3 in
/-- The bound on the exterior algebra grows by two in a one-step extension. -/
theorem IsExteriorBounded.extend {d : Datum k k ι} {N : ℕ} (hb : d.IsExteriorBounded N)
    (hq : d.q + d.q⁻¹ ≠ 0) : d.extend.IsExteriorBounded (N + 2) := by
  refine ⟨fun {m} hm g hg w hw => ?_, fun g g' hg hg' w w' hw hw' => ?_⟩
  · exact hg.eq_zero_of_inner hb hq hm.le
      (fun v hv => hb.eq_zero (m := m - 2) (by omega) _ (hg.inner hq (m - 2) (by omega)) v
        (by omega)) hw
  · by_cases h0 : ∀ v : List ι, v.length = N → g (lo :: v.map mid ++ [hi]) = 0
    · rw [hg.eq_zero_of_inner hb hq le_rfl (fun v hv => h0 v (by omega)) hw,
        hg.eq_zero_of_inner hb hq le_rfl (fun v hv => h0 v (by omega)) hw']
      ring
    · push Not at h0
      obtain ⟨u, hu, hne⟩ := h0
      set a := g (lo :: u.map mid ++ [hi])
      set b := g' (lo :: u.map mid ++ [hi])
      have hh : d.extend.KillsRelations (N + 2) fun z => a * g' z - b * g z := by
        intro x y hxy s t
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ a, mul_left_comm _ b,
          ← Finset.mul_sum, hg x y hxy s t, hg' x y hxy s t]
        ring
      have key : ∀ z : List (Ext3 ι), z.length = N + 2 → a * g' z - b * g z = 0 := fun z hz =>
        hh.eq_zero_of_inner hb hq le_rfl (fun v hv => by
          have := hb.proportional _ _ (hg.inner hq N rfl) (hg'.inner hq N rfl) u v hu (by omega)
          linear_combination this) hz
      have e := key w hw
      have e' := key w' hw'
      apply mul_left_cancel₀ hne
      linear_combination g w * e' - g w' * e

/-- The middle letters of a word of the extension. -/
def middleLetters : List (Ext3 ι) → List ι
  | [] => []
  | Ext3.mid i :: w => i :: middleLetters w
  | _ :: w => middleLetters w

open Ext3 in
/-- Gamma matrices of a one-step extension. -/
theorem HasGammaTrace.extend {d : Datum k k ι} {N : ℕ} (h : d.HasGammaTrace N) :
    d.extend.HasGammaTrace (N + 2) := by
  obtain ⟨σ, _, _, γ, χ, hrel, hcup, hlow, w₀, hw₀, hne⟩ := h
  have hq := d.hq
  have ha := d.ha
  have hz2 := d.hz
  have hz : d.q - d.q⁻¹ ≠ 0 := fun h0 => d.hz (by field_simp at h0; linear_combination h0)
  let P : Ext3 ι → Matrix (Fin 2) (Fin 2) k := fun
    | lo => !![0, 0; 1, 0]
    | mid _ => !![1, 0; 0, -d.q]
    | hi => !![0, d.a * d.q ^ 2; 0, 0]
  let Q : Ext3 ι → Matrix σ σ k := fun
    | mid i => γ i
    | _ => 1
  let γ' : Ext3 ι → Matrix (Fin 2 × σ) (Fin 2 × σ) k := fun a => P a ⊗ₖ Q a
  let χ₂ : Matrix (Fin 2) (Fin 2) k := !![1, 0; 0, -((-d.q) ^ N)⁻¹]
  have hprod : ∀ w : List (Ext3 ι),
      (w.map γ').prod = (w.map P).prod ⊗ₖ ((middleLetters w).map γ).prod := by
    intro w
    induction w with
    | nil => simp [middleLetters]
    | cons a w ih =>
      simp only [List.map_cons, List.prod_cons, ih, γ', ← Matrix.mul_kronecker_mul]
      rcases a with _ | i | _ <;> simp [middleLetters, Q]
  have hpar : ∀ w : List (Ext3 ι), ∀ i j : Fin 2,
      ((i : ℕ) + j + w.length + (middleLetters w).length) % 2 = 1 → (w.map P).prod i j = 0 := by
    intro w
    induction w with
    | nil =>
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [middleLetters] at hij ⊢
    | cons a w ih =>
      intro i j hij
      simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two]
      rcases a with _ | b | _ <;> fin_cases i <;> simp [P, middleLetters] at hij ⊢ <;>
        first
          | exact ih _ j (by simp; omega)
          | exact Or.inr (ih _ j (by simp; omega))
  have hdiag : ∀ w : List (Ext3 ι), (middleLetters w).length = w.length →
      (w.map P).prod = !![1, 0; 0, (-d.q) ^ w.length] := by
    intro w
    induction w with
    | nil => intro _; simp [Matrix.one_fin_two]
    | cons a w ih =>
      intro hw
      have hle : (middleLetters w).length ≤ w.length := by
        clear ih hw
        induction w with
        | nil => simp [middleLetters]
        | cons b w ih => rcases b with _ | c | _ <;> simp [middleLetters] <;> omega
      rcases a with _ | b | _ <;> simp [middleLetters] at hw
      · omega
      · rw [List.map_cons, List.prod_cons, ih hw]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, pow_succ']
      · omega
  have hsum : ∀ (A : Matrix (Fin 2) (Fin 2) k) (c : ι → ι → k),
      ∑ i, ∑ j, c i j • (A ⊗ₖ (γ i * γ j)) = A ⊗ₖ (∑ i, ∑ j, c i j • (γ i * γ j)) := fun A c => by
    ext ⟨b, s⟩ ⟨b', t⟩
    simp [Matrix.sum_apply, Finset.mul_sum, mul_left_comm]
  have hCsum : ∀ c : k, ∑ i, ∑ j, (c * d.C i j) • (γ i * γ j) =
      c • ∑ i, ∑ j, d.C i j • (γ i * γ j) := fun c => by
    simp only [mul_smul, Finset.smul_sum]
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) k,
      Matrix.trace (χ₂ * M) = M 0 0 - ((-d.q) ^ N)⁻¹ * M 1 1 := fun M => by
    simp only [χ₂, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  refine ⟨Fin 2 × σ, inferInstance, inferInstance, γ', χ₂ ⊗ₖ χ, fun u v => ?_, ?_,
    fun w hw hp => ?_, lo :: w₀.map mid ++ [hi], by simp [hw₀], ?_⟩
  · simp only [γ', ← Matrix.mul_kronecker_mul, Ext3.sum_eq]
    rcases u with _ | u | _ <;> rcases v with _ | v | _ <;>
      simp [relCoeff, Datum.extend, extX, extD, P, Q, ite_smul]
    all_goals try rw [hsum]
    all_goals try
      simp only [relCoeff] at hrel
      rw [hrel]
    all_goals try rw [← Finset.sum_congr rfl fun _ _ => (add_smul _ _ _).symm]
    all_goals try simp only [hCsum, hcup]
    all_goals (try simp [add_smul, ite_smul, Finset.sum_add_distrib])
    all_goals try right
    all_goals
      ext ⟨b, s⟩ ⟨b', t⟩
      fin_cases b <;> fin_cases b' <;> simp [Matrix.one_apply, Prod.ext_iff]
    all_goals (try split_ifs) <;> (try field_simp) <;> (try ring1)
  · simp only [γ', ← Matrix.mul_kronecker_mul, Ext3.sum_eq]
    simp [Datum.extend, extC, P, Q]
    rw [hsum, hcup]
    ext ⟨b, s⟩ ⟨b', t⟩
    fin_cases b <;> fin_cases b' <;> simp [Matrix.one_apply, Prod.ext_iff]
    all_goals (try split_ifs) <;> (try field_simp) <;> (try ring1)
  · rw [hprod, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    have hle : (middleLetters w).length ≤ w.length := by
      clear hw hp
      induction w with
      | nil => simp [middleLetters]
      | cons b w ih => rcases b with _ | c | _ <;> simp [middleLetters] <;> omega
    by_cases hodd : (w.length + (middleLetters w).length) % 2 = 1
    · rw [htr, hpar w 0 0 (by simpa using hodd), hpar w 1 1 (by simp; omega)]
      simp
    · by_cases hlt : (middleLetters w).length < N
      · rw [hlow _ hlt (by omega), mul_zero]
      · have he : (middleLetters w).length = w.length := by omega
        have hN : w.length = N := by omega
        rw [hdiag w he, hN]
        have : (-d.q) ^ N ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 hq)
        simp [htr, this]
  · rw [hprod, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    have hm : ∀ v : List ι, middleLetters (v.map mid ++ [hi]) = v := fun v => by
      induction v with
      | nil => rfl
      | cons c v ih => simp [middleLetters, ih]
    have hv : (((w₀.map mid).map P).prod) = !![1, 0; 0, (-d.q) ^ N] := by
      rw [hdiag, List.length_map, hw₀]
      clear hw₀ hne
      induction w₀ with
      | nil => rfl
      | cons c v ih => simp [middleLetters, ih]
    refine mul_ne_zero ?_ (by simpa [middleLetters, hm] using hne)
    simp only [List.cons_append, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      hv, List.map_nil, List.prod_nil, mul_one]
    rw [htr]
    simp [P, ha, hq]

/-- The datum on one letter is bounded by `1`. -/
theorem unit_isExteriorBounded {q : k} (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    (Datum.unit k k q hq hz).IsExteriorBounded 1 := by
  have hq1 : 1 + q⁻¹ ≠ 0 := fun h0 => hz (by
    field_simp at h0
    linear_combination (q - 1) * h0)
  refine ⟨fun {m} hm g hg w hw => ?_, fun g g' _ _ w w' hw hw' => ?_⟩
  · obtain ⟨a, b, y, rfl⟩ : ∃ a b y, w = a :: b :: y := by
      rcases w with _ | ⟨a, _ | ⟨b, y⟩⟩
      · simp at hw; omega
      · simp at hw; omega
      · exact ⟨a, b, y, rfl⟩
    have h := hg [] y (by simp at hw ⊢; omega) () ()
    simp [relCoeff, Datum.unit] at h
    exact h.resolve_left hq1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hw
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hw'
    rfl

/-- Gamma matrices of the datum on one letter. -/
theorem unit_hasGammaTrace {q : k} (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    (Datum.unit k k q hq hz).HasGammaTrace 1 := by
  have hq1 : q + 1 ≠ 0 := fun h0 => hz (by linear_combination (q - 1) * h0)
  have hq2 : q - q⁻¹ ≠ 0 := fun h0 => hz (by field_simp at h0; linear_combination h0)
  refine ⟨Fin 2, inferInstance, inferInstance, fun _ => !![0, q / (q + 1); 1, 0], !![0, 1; 0, 0],
    fun u v => ?_, ?_, fun w hw hp => ?_, [()], rfl, by simp [Matrix.trace_fin_two]⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [relCoeff, Datum.unit] <;> field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Datum.unit] <;> field_simp <;> ring
  · omega

/-- A datum without letters is bounded by `0`. -/
theorem isExteriorBounded_of_isEmpty (d : Datum k k ι) [IsEmpty ι] :
    d.IsExteriorBounded 0 := by
  have h : ∀ w : List ι, w = [] := fun w => by
    rcases w with _ | ⟨a, _⟩
    · rfl
    · exact isEmptyElim a
  refine ⟨fun {m} hm g _ w hw => ?_, fun g g' _ _ w w' _ _ => by rw [h w, h w']⟩
  simp [h w] at hw
  omega

/-- Gamma matrices of the empty datum of the even orthogonal series. -/
theorem emptyOrth_hasGammaTrace {q : k} (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    (Datum.emptyOrth k k q hq hz).HasGammaTrace 0 :=
  ⟨Unit, inferInstance, inferInstance, fun x => x.elim, 1, fun u => u.elim,
    by simp [Datum.emptyOrth, inv_mul_cancel₀ hq], fun w hw => absurd hw (Nat.not_lt_zero _),
    [], rfl, by simp⟩

end Datum

section Series

variable (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)

/-- The quantum parameter of the orthogonal data. -/
theorem orthDatum_q : ∀ N, (orthDatum K q hq hz N).q = q :=
  fun N => (orthDatum_isVector K q hq hz N).q_eq

variable (hq' : q + q⁻¹ ≠ 0)
include hq'

/-- The exterior algebra of the orthogonal series is bounded by the number of letters. -/
theorem orthDatum_isExteriorBounded : ∀ N, (orthDatum K q hq hz N).IsExteriorBounded N
  | 0 => (Datum.isExteriorBounded_of_isEmpty _).reindex _ _
  | 1 => (Datum.unit_isExteriorBounded hq hz).reindex _ _
  | N + 2 => ((orthDatum_isExteriorBounded N).extend (by rwa [orthDatum_q])).reindex _ _

/-- The exterior algebra of the symplectic series is bounded by the number of letters. -/
theorem sympDatum_isExteriorBounded : ∀ n, (sympDatum K q hq hz n).IsExteriorBounded (2 * n)
  | 0 => (Datum.isExteriorBounded_of_isEmpty _).reindex _ _
  | n + 1 => ((sympDatum_isExteriorBounded n).extend
      (by rwa [(sympDatum_isVector K q hq hz n).q_eq])).reindex _ _

omit hq'

/-- The orthogonal series has gamma matrices. -/
theorem orthDatum_hasGammaTrace : ∀ N, (orthDatum K q hq hz N).HasGammaTrace N
  | 0 => (Datum.emptyOrth_hasGammaTrace hq hz).reindex _ _
  | 1 => (Datum.unit_hasGammaTrace hq hz).reindex _ _
  | N + 2 => (orthDatum_hasGammaTrace N).extend.reindex _ _

/-- The top degree of the quantum exterior algebra of the orthogonal series is not zero. -/
theorem orthDatum_exists_topForm (N : ℕ) :
    ∃ g, (orthDatum K q hq hz N).KillsRelations N g ∧
      ∃ w : List (Fin N), w.length = N ∧ g w ≠ 0 :=
  (orthDatum_hasGammaTrace K q hq hz N).exists_topForm

end Series

end BMW
