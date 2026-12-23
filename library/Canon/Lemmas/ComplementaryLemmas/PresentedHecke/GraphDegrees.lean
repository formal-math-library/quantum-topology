import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.SortedGraphs

/-!
# Degrees of morphisms without finite bonds

In the category of graphs of a Coxeter system without finite bonds, a morphism between Bott–Samelson
objects of colour sequences without adjacent equal colours has degree at least zero.

## Main results

* `ComplementaryLemmas.GraphModel.homogeneous_le`
* `ComplementaryLemmas.GraphModel.homogeneous_eq_bot`
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.GraphModel

open GraphCategory hiding word

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h} {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- A property of morphisms of one degree that is linear and holds for sorted graphs holds for all
morphisms of this degree. -/
theorem homogeneous_le (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0)
    {X Y : GraphCategory P cs} {n : ℤ} {N : Submodule k (X ⟶ Y)}
    (hN : ∀ (ls ls' : List P.Layer) (φ : X ⟶ Y), (∀ a ∈ ls, IsDown a.gen) →
      (∀ a ∈ ls', IsUp a.gen) → IsGraph (ls ++ ls') X.word Y.word n →
        IsClass φ n (word (ls ++ ls')) → φ ∈ N) : homogeneous X Y n ≤ N := by
  let N' : Submodule k P.LayerAlgebra :=
    { carrier := {c | ∃ φ ∈ N, IsClass φ n c}
      add_mem' := fun ⟨φ, h₁, h₂⟩ ⟨ψ, h₃, h₄⟩ => ⟨φ + ψ, N.add_mem h₁ h₃, h₂.add h₄⟩
      zero_mem' := ⟨0, N.zero_mem, IsClass.zero X Y n⟩
      smul_mem' := fun t _ ⟨φ, h₁, h₂⟩ => ⟨t • φ, N.smul_mem t h₁, h₂.smul t⟩ }
  have key : P.graphCombinations X.word Y.word n ≤ N' := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ls, hls, rfl⟩
    refine sorted_le (fun ls₁ ls₂ _ h₁ h₂ hg => ?_) (fun c hc => ?_)
      (word_mem_sorted (cs := cs) hd hM hls)
    · exact ⟨_, hN ls₁ ls₂ _ h₁ h₂ hg (IsClass.of_mem (word_mem hg)), IsClass.of_mem (word_mem hg)⟩
    · have h := IsClass.of_mem (relationCombinations_le _ _ _ hc)
      exact ⟨0, N.zero_mem, h.eq_zero hc ▸ h⟩
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨φ, hφ, h⟩ := key hc
  exact h.eq ▸ hφ

open Classical in
/-- The number of adjacent equal colours in a colour sequence. -/
def repeats : List B → ℤ
  | s :: t :: l => (if s = t then 1 else 0) + repeats (t :: l)
  | _ => 0

/-- Two equal adjacent colours are counted. -/
theorem repeats_double (l r : List B) (s : B) :
    repeats (l ++ s :: s :: r) = repeats (l ++ s :: r) + 1 := by
  induction l with
  | nil => simp [repeats, add_comm]
  | cons a l ih =>
    cases l with
    | nil => simp [repeats]; ring
    | cons b l => simp only [List.cons_append, repeats] at ih ⊢; rw [ih]; ring

/-- No colour sequence has a negative number of repetitions. -/
theorem repeats_nonneg (l : List B) : 0 ≤ repeats l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    cases l with
    | nil => exact le_rfl
    | cons b l => simp only [repeats]; split_ifs <;> omega

/-- Leaving out a colour makes at most one repetition. -/
theorem repeats_append_le (l r : List B) (s : B) :
    repeats (l ++ r) ≤ repeats (l ++ s :: r) + 1 := by
  induction l with
  | nil =>
    cases r with
    | nil => simp [repeats]
    | cons b r => simp only [List.nil_append, repeats]; split_ifs <;> omega
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [repeats]; split_ifs <;> omega
      | cons b r => simp only [List.cons_append, List.nil_append, repeats]; split_ifs <;> omega
    | cons b l => simp only [List.cons_append, repeats] at ih ⊢; linarith

omit [IsDomain k] in
/-- End dots and merging vertices raise the number of repetitions at most by their degree. -/
theorem repeats_le_of_isDown {ls : List P.Layer} (h : ∀ a ∈ ls, IsDown a.gen) {x y : List B} {n : ℤ}
    (hg : IsGraph ls x y n) : repeats y ≤ repeats x + n := by
  induction hg using IsGraph.induction with
  | nil x => simp
  | cons a _ ih =>
    have h₁ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₂ : repeats a.top ≤ repeats a.bottom + a.gen.degree := by
      have ha := h a (List.mem_cons_self ..)
      obtain ⟨l, g, r⟩ := a
      cases ha with
      | endDot s => exact repeats_append_le l r s
      | merge s =>
        have : repeats (l ++ s :: r) ≤ repeats (l ++ s :: s :: r) + -1 := by
          rw [repeats_double]; omega
        exact this
    linarith

omit [IsDomain k] in
/-- The other generators lower the number of repetitions at most by their degree. -/
theorem repeats_le_of_isUp {ls : List P.Layer} (h : ∀ a ∈ ls, IsUp a.gen) {x y : List B} {n : ℤ}
    (hg : IsGraph ls x y n) : repeats x ≤ repeats y + n := by
  induction hg using IsGraph.induction with
  | nil x => simp
  | cons a _ ih =>
    have h₁ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₂ : repeats a.bottom ≤ repeats a.top + a.gen.degree := by
      have ha := h a (List.mem_cons_self ..)
      obtain ⟨l, g, r⟩ := a
      cases ha with
      | startDot s => exact repeats_append_le l r s
      | split s =>
        have : repeats (l ++ s :: r) ≤ repeats (l ++ s :: s :: r) + -1 := by
          rw [repeats_double]; omega
        exact this
      | @box i f hi => exact (le_add_iff_nonneg_right _).2 hi.le
    linarith

/-- Morphisms between objects of few repetitions do not have low degree. -/
theorem homogeneous_eq_bot (hd : P.IsDemazureSurjective) (hM : ∀ s t, s ≠ t → M s t = 0)
    {X Y : GraphCategory P cs} {n : ℤ} (hn : n + repeats X.word + repeats Y.word < 0) :
    homogeneous X Y n = ⊥ := by
  refine eq_bot_iff.2 (homogeneous_le hd hM fun ls ls' φ h₁ h₂ hg _ => ?_)
  obtain ⟨z, m, h₃, h₄⟩ := isGraph_append_iff.1 hg
  have h₅ := repeats_le_of_isDown h₁ h₃
  have h₆ := repeats_le_of_isUp h₂ h₄
  have h₇ := repeats_nonneg z
  omega

end ComplementaryLemmas.GraphModel
