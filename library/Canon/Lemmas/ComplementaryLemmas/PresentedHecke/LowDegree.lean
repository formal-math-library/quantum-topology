import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphDegrees

/-!
# Sorted graphs of low degree between short colour sequences

The graphs of lowest degree that only end strands of the colour sequences `s`, `ss`, `sts`, or only
make them.

## Main results

* `ComplementaryLemmas.GraphModel.eq_of_isDown_triple`
* `ComplementaryLemmas.GraphModel.eq_of_isUp_triple`
-/

noncomputable section

open Module CoxeterMatrix.Realization

namespace ComplementaryLemmas.GraphModel

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h}

/-- A strand does not end in degree zero. -/
theorem eq_of_isDown_single {s : B} {ls : List P.Layer} (h : ∀ a ∈ ls, IsDown a.gen) {z : List B}
    {n : ℤ} (hg : IsGraph ls [s] z n) (hn : n ≤ 0) : ls = [] ∧ z = [s] := by
  cases ls with
  | nil => exact ⟨rfl, hg.1.symm⟩
  | cons b ls =>
    obtain ⟨hb, hg⟩ := hg
    have h₃ := repeats_le_of_isDown (fun a ha => h a (List.mem_cons_of_mem _ ha)) hg
    have h₄ := repeats_nonneg z
    obtain ⟨l, g, r⟩ := b
    cases h _ (List.mem_cons_self ..) with
    | endDot u =>
      have h₅ : 1 = l.length + (r.length + 1) := by
        simpa [Layer.bottom, Generator.bottom] using congrArg List.length hb
      obtain rfl := List.length_eq_zero_iff.1 (show l.length = 0 by omega)
      obtain rfl := List.length_eq_zero_iff.1 (show r.length = 0 by omega)
      change repeats z ≤ repeats [] + (n - 1) at h₃
      simp only [repeats] at h₃
      omega
    | merge u =>
      have := congrArg List.length hb
      simp [Layer.bottom, Generator.bottom] at this
      omega

/-- Two equal strands are merged in degree minus one. -/
theorem eq_of_isDown_double {s : B} {ls : List P.Layer} (h : ∀ a ∈ ls, IsDown a.gen) {z : List B}
    {n : ℤ} (hg : IsGraph ls [s, s] z n) (hn : n < 0) :
    ls = [([], .merge s, [])] ∧ z = [s] := by
  cases ls with
  | nil => exact absurd hg.2 hn.ne
  | cons b ls =>
    obtain ⟨hb, hg⟩ := hg
    have h₁ : ∀ a ∈ ls, IsDown a.gen := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have h₃ := repeats_le_of_isDown h₁ hg
    have h₄ := repeats_nonneg z
    obtain ⟨l, g, r⟩ := b
    cases h _ (List.mem_cons_self ..) with
    | endDot u =>
      change [s, s] = l ++ u :: r at hb
      change repeats z ≤ repeats (l ++ r) + (n - 1) at h₃
      have h₅ : repeats (l ++ r) = 0 := by
        rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at hb
        · obtain ⟨-, rfl⟩ := hb; rfl
        · obtain ⟨-, -, rfl⟩ := hb; rfl
      omega
    | merge u =>
      change [s, s] = l ++ u :: u :: r at hb
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := eq_of_isDown_single h₁ hg (by simp [Generator.degree]; omega)
      exact ⟨rfl, rfl⟩

/-- The graphs of degree zero that end strands of the colour sequence `sts`. -/
theorem eq_of_isDown_triple {s t : B} (hst : s ≠ t) {ls : List P.Layer}
    (h : ∀ a ∈ ls, IsDown a.gen) {z : List B} {n : ℤ} (hg : IsGraph ls [s, t, s] z n) (hn : n ≤ 0) :
    ls = [] ∧ z = [s, t, s] ∨
      ls = [([s], .endDot t, [s]), ([], .merge s, [])] ∧ z = [s] := by
  cases ls with
  | nil => exact Or.inl ⟨rfl, hg.1.symm⟩
  | cons b ls =>
    obtain ⟨hb, hg⟩ := hg
    have h₁ : ∀ a ∈ ls, IsDown a.gen := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have h₃ := repeats_le_of_isDown h₁ hg
    have h₄ := repeats_nonneg z
    obtain ⟨l, g, r⟩ := b
    cases h _ (List.mem_cons_self ..) with
    | endDot u =>
      change [s, t, s] = l ++ u :: r at hb
      change IsGraph ls (l ++ r) z (n - 1) at hg
      change repeats z ≤ repeats (l ++ r) + (n - 1) at h₃
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hb
      · obtain ⟨rfl, rfl⟩ := hb
        simp [repeats, hst.symm] at h₃
        omega
      · obtain ⟨rfl, rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := eq_of_isDown_double h₁ hg (by omega)
        exact Or.inr ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
        simp [repeats, hst] at h₃
        omega
    | merge u =>
      change [s, t, s] = l ++ u :: u :: r at hb
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hb
      · exact (hst (hb.1.trans hb.2.1.symm)).elim
      · exact (hst (hb.2.2.1.trans hb.2.1.symm)).elim

/-- The last layer of a graph. -/
theorem exists_last {ls : List P.Layer} (h : ∀ a ∈ ls, IsUp a.gen) {z y : List B} {n : ℤ}
    (hg : IsGraph ls z y n) : (ls = [] ∧ z = y ∧ n = 0) ∨ ∃ ls' b, ls = ls' ++ [b] ∧
      (∀ a ∈ ls', IsUp a.gen) ∧ IsUp b.gen ∧ b.top = y ∧
        IsGraph ls' z b.bottom (n - b.gen.degree) := by
  rcases List.eq_nil_or_concat' ls with rfl | ⟨ls, b, rfl⟩
  · exact Or.inl ⟨rfl, hg⟩
  · obtain ⟨x, m, h₁, rfl, h₂, h₃⟩ := isGraph_append_iff.1 hg
    obtain rfl : n - b.gen.degree = m := by linarith
    exact Or.inr ⟨ls, b, rfl, fun a ha => h a (List.mem_append_left _ ha), h b (by simp), h₂, h₁⟩

/-- A strand does not start in degree zero. -/
theorem eq_of_isUp_single {s : B} {ls : List P.Layer} (h : ∀ a ∈ ls, IsUp a.gen) {z : List B}
    {n : ℤ} (hg : IsGraph ls z [s] n) (hn : n ≤ 0) : ls = [] ∧ z = [s] := by
  rcases exists_last h hg with ⟨rfl, rfl, -⟩ | ⟨ls, ⟨l, g, r⟩, rfl, h₁, h₂, hb, hg'⟩
  · exact ⟨rfl, rfl⟩
  · have h₃ := repeats_le_of_isUp h₁ hg'
    have h₄ := repeats_nonneg z
    cases h₂ with
    | startDot u =>
      have h₅ : l.length + (r.length + 1) = 1 := by
        simpa [Layer.top, Generator.top] using congrArg List.length hb
      obtain rfl := List.length_eq_zero_iff.1 (show l.length = 0 by omega)
      obtain rfl := List.length_eq_zero_iff.1 (show r.length = 0 by omega)
      change repeats z ≤ repeats [] + (n - 1) at h₃
      simp only [repeats] at h₃
      omega
    | split u =>
      have := congrArg List.length hb
      simp [Layer.top, Generator.top] at this
      omega
    | @box i f hi =>
      change l ++ r = [s] at hb
      change repeats z ≤ repeats (l ++ r) + (n - i) at h₃
      simp only [hb, repeats] at h₃
      omega

/-- Two equal strands arise from one in degree minus one. -/
theorem eq_of_isUp_double {s : B} {ls : List P.Layer} (h : ∀ a ∈ ls, IsUp a.gen) {z : List B}
    {n : ℤ} (hg : IsGraph ls z [s, s] n) (hn : n < 0) : ls = [([], .split s, [])] ∧ z = [s] := by
  rcases exists_last h hg with ⟨-, -, h0⟩ | ⟨ls, ⟨l, g, r⟩, rfl, h₁, h₂, hb, hg'⟩
  · exact absurd h0 hn.ne
  · have h₃ := repeats_le_of_isUp h₁ hg'
    have h₄ := repeats_nonneg z
    cases h₂ with
    | startDot u =>
      change l ++ u :: r = [s, s] at hb
      change repeats z ≤ repeats (l ++ r) + (n - 1) at h₃
      have h₅ : repeats (l ++ r) = 0 := by
        rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at hb
        · obtain ⟨-, rfl⟩ := hb; rfl
        · obtain ⟨-, -, rfl⟩ := hb; rfl
      omega
    | split u =>
      change l ++ u :: u :: r = [s, s] at hb
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := eq_of_isUp_single h₁ hg' (by simp [Generator.degree]; omega)
      exact ⟨rfl, rfl⟩
    | @box i f hi =>
      change l ++ r = [s, s] at hb
      change repeats z ≤ repeats (l ++ r) + (n - i) at h₃
      simp [hb, repeats] at h₃
      omega

/-- The graphs of degree zero that make the strands of the colour sequence `sts`. -/
theorem eq_of_isUp_triple {s t : B} (hst : s ≠ t) {ls : List P.Layer}
    (h : ∀ a ∈ ls, IsUp a.gen) {z : List B} {n : ℤ} (hg : IsGraph ls z [s, t, s] n) (hn : n ≤ 0) :
    ls = [] ∧ z = [s, t, s] ∨
      ls = [([], .split s, []), ([s], .startDot t, [s])] ∧ z = [s] := by
  rcases exists_last h hg with ⟨rfl, rfl, -⟩ | ⟨ls, ⟨l, g, r⟩, rfl, h₁, h₂, hb, hg'⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have h₃ := repeats_le_of_isUp h₁ hg'
    have h₄ := repeats_nonneg z
    cases h₂ with
    | startDot u =>
      change l ++ u :: r = [s, t, s] at hb
      change IsGraph ls z (l ++ r) (n - 1) at hg'
      change repeats z ≤ repeats (l ++ r) + (n - 1) at h₃
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hb
      · obtain ⟨rfl, rfl⟩ := hb
        simp [repeats, hst.symm] at h₃
        omega
      · obtain ⟨rfl, rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := eq_of_isUp_double h₁ hg' (by omega)
        exact Or.inr ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
        simp [repeats, hst] at h₃
        omega
    | split u =>
      change l ++ u :: u :: r = [s, t, s] at hb
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hb
      · exact (hst (hb.1.symm.trans hb.2.1)).elim
      · exact (hst (hb.2.2.1.symm.trans hb.2.1)).elim
    | @box i f hi =>
      change l ++ r = [s, t, s] at hb
      change repeats z ≤ repeats (l ++ r) + (n - i) at h₃
      simp [hb, repeats, hst, hst.symm] at h₃
      omega

end ComplementaryLemmas.GraphModel
