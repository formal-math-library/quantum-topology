/-
The segment in which a mark of a spreading lies.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Recut

/-!
# Splitting a spreading at a mark

What a spreading puts before one of its marks is made of whole segments and the part of one more
segment up to that mark.  So the last entry of the filled word before the mark is the last one
filled in this part of the segment, or else the corner of the segment.

* `ChainFactorization.Recut.exists_split_mark`: the splitting.
* `ChainFactorization.Recut.getLast?_follow`: the last entry before the mark.
-/

namespace ChainFactorization

/-- A list splits in one way at an entry that occurs once. -/
theorem eq_of_append_cons_eq {A : Type*} {l₁ l₂ r₁ r₂ : List A} {a : A}
    (e : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) (hn : (l₁ ++ a :: r₁).Nodup) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b l₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp at hn
  | cons b l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp at hn
    | cons c l₂ =>
      simp only [List.cons_append, List.cons.injEq] at e
      rw [e.1, ih e.2 (List.nodup_cons.1 hn).2]

namespace Recut

variable {A : Type*} [DecidableEq A] {R : Recut A} (h : R.IsValid) {Q : List (A × List A)}
  (hk : Q.map Prod.fst = R.mark :: R.marks) (hf : Q.flatMap Prod.snd = R.rest)
  {Q₁ Q₂ : List (A × List A)} {y : A} {B : List A}
include h hk

omit [DecidableEq A] h in
/-- After the first block come marks other than the marked one. -/
theorem mem_marks_of_split (hQ : Q = Q₁ ++ (y, B) :: Q₂) (hne : Q₁ ≠ []) : y ∈ R.marks := by
  rw [hQ] at hk
  cases Q₁ with
  | nil => exact absurd rfl hne
  | cons b Q₁ =>
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at hk
    rw [← hk.2]
    simp

include hf

/-- **What comes before a mark**: whole segments and the start of one. -/
theorem exists_split_mark (hQ : Q = Q₁ ++ (y, B) :: Q₂) (hne : Q₁ ≠ []) :
    ∃ v M₁ M₂ W₁ W₂, R.first :: R.rest = W₁ ++ v :: W₂ ∧
      R.segment Q v = v :: M₁ ++ y :: M₂ ∧ R.olds Q₁ = W₁.flatMap (R.segment Q) ++ v :: M₁ := by
  have hy := mem_marks_of_split hk hQ hne
  obtain ⟨-, -, hn, hmem⟩ := olds_data h hk hf
  have hyO : y ∈ (R.first :: R.rest).flatMap (R.segment Q) :=
    olds_eq_flatMap h hk hf ▸ (hmem y).2 (Or.inr hy)
  obtain ⟨v, hv, hyv⟩ := List.mem_flatMap.1 hyO
  have hyv' : y ∈ blockOf (runs R.inWord (R.olds Q)) v := by
    refine (List.mem_cons.1 hyv).resolve_left ?_
    rintro rfl
    exact word_off_marks h hv (List.mem_cons_of_mem _ hy)
  obtain ⟨M₁, M₂, hM⟩ := List.append_of_mem hyv'
  obtain ⟨W₁, W₂, hW⟩ := List.append_of_mem hv
  have hseg : R.segment Q v = v :: M₁ ++ y :: M₂ := by rw [segment, hM]; rfl
  refine ⟨v, M₁, M₂, W₁, W₂, hW, hseg, ?_⟩
  have e1 : R.olds Q = R.olds Q₁ ++ y :: (B ++ R.olds Q₂) := by
    rw [hQ]
    simp [olds, head_of_mem h hy]
  have e2 : R.olds Q = (W₁.flatMap (R.segment Q) ++ v :: M₁) ++
      y :: (M₂ ++ W₂.flatMap (R.segment Q)) := by
    conv_lhs => rw [olds_eq_flatMap h hk hf, hW]
    simp [hseg]
  exact eq_of_append_cons_eq (e1 ▸ e2) (e1 ▸ hn)

/-- **The last entry before a mark**, entries being filled in by `f`. -/
theorem getLast?_follow {f : A → List A} (hf' : ∀ u, ∀ v ∈ f u, v ∈ R.entries)
    (hQ : Q = Q₁ ++ (y, B) :: Q₂) (hne : Q₁ ≠ []) {v : A} {M₁ M₂ W₁ : List A}
    (hseg : R.segment Q v = v :: M₁ ++ y :: M₂)
    (hO : R.olds Q₁ = W₁.flatMap (R.segment Q) ++ v :: M₁) (hv : v ∈ R.first :: R.rest) :
    (R.first :: Q₁.flatMap fun b => f (R.head b.1) ++ b.2.flatMap fun u => u :: f u).getLast? =
      (v :: (v :: M₁).flatMap f).getLast? := by
  have hoff : ∀ u, ∀ w ∈ f u, w ∉ R.marks := fun u w hw hm =>
    (entries_off h (hf' u w hw)).2 (List.mem_cons_of_mem _ hm)
  have hkeep : ∀ u, (f u).filter (fun w => !R.isMark w) = f u := fun u =>
    List.filter_eq_self.2 fun w hw => by simp [isMark, hoff u w hw]
  have e : ((R.olds Q₁).flatMap fun u => u :: f u).filter (fun u => !R.isMark u) =
      R.first :: Q₁.flatMap fun b => f (R.head b.1) ++ b.2.flatMap fun u => u :: f u := by
    rw [merge_eq]
    cases Q₁ with
    | nil => exact absurd rfl hne
    | cons b Q₁ =>
      rw [hQ, List.cons_append, List.map_cons, List.cons.injEq] at hk
      have hZ : ∀ c ∈ Q, ∀ u ∈ f (R.head c.1) ++ c.2.flatMap (fun u => u :: f u),
          u ∉ R.marks := fun c hc u hu => by
        rcases List.mem_append.1 hu with hu | hu
        · exact hoff _ u hu
        · obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact fun hm => word_off_marks h (List.mem_cons_of_mem _ (mem_rest_of_block hf hc hw))
              (List.mem_cons_of_mem _ hm)
          · exact hoff _ u hu
      have hfirst : R.first ∉ R.marks := fun hc =>
        word_off_marks h List.mem_cons_self (List.mem_cons_of_mem _ hc)
      simp only [List.flatMap_cons, List.cons_append]
      rw [show R.head b.1 = R.first by rw [head, if_pos hk.1],
        List.filter_cons_of_pos (by simp [isMark, hfirst]), List.filter_append,
        filter_follow_marks h
          (fun c hc => hk.2 ▸ List.mem_map_of_mem (f := Prod.fst) (List.mem_append_left _ hc))
          fun c hc => hZ c (by simp [hQ, hc])]
      refine congrArg₂ List.cons rfl (congrArg (· ++ _) (List.filter_eq_self.2 fun u hu => ?_))
      have := hZ b (by simp [hQ]) u (by rwa [show R.head b.1 = R.first by rw [head, if_pos hk.1]])
      simp [isMark, this]
  have hM : ∀ m ∈ M₁, m ∈ R.marks := fun m hm => by
    have hh : blockOf (runs R.inWord (R.olds Q)) v = M₁ ++ y :: M₂ := by
      rw [segment] at hseg
      exact (List.cons.inj hseg).2
    exact mem_segment_tail h hk hf (x := v) (by rw [hh]; simp [hm])
  have hvm : v ∉ R.marks := fun hm => word_off_marks h hv (List.mem_cons_of_mem _ hm)
  rw [← e, hO, List.flatMap_append, List.filter_append, List.flatMap_cons, List.cons_append,
    List.filter_cons_of_pos (by simp [isMark, hvm]), List.filter_append, hkeep]
  have hrest : (M₁.flatMap fun u => u :: f u).filter (fun u => !R.isMark u) = M₁.flatMap f := by
    rw [List.filter_flatMap, List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun m hm => ?_)
    rw [List.filter_cons_of_neg (by simp [isMark, hM m hm]), hkeep]
  rw [hrest, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

end Recut

end ChainFactorization
