/-
Filling two circles one after the other, in either order.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Fillings
import Canon.Lemmas.ChainFactorization.Cellular.Runs

/-!
# Re-cutting blocks

A word `first :: rest` has some of its entries among the corners of a circle that is to receive
the entries `entries`, and is itself to be spread over the corners `mark :: marks` of another
circle, where `first` takes the place of `mark`.  Filling the first circle and spreading the
widened word gives the same as spreading the word and filling the first circle with its corners
re-cut: after a corner on the word now come the corners of the other circle met before the next
entry of the word.

* `ChainFactorization.Recut.segment`, `recutCorners`: the re-cut corners.
* `ChainFactorization.Recut.back`: the widened spreading of a re-cut filling.
* `ChainFactorization.Recut.filter_merge`, `blocks_of_merge`: cutting a filled spreading.
-/

namespace ChainFactorization

variable {A : Type*} [DecidableEq A]

/-- The data of re-cutting: a word, the corners it is spread over, the corners of the circle that
is filled, and the entries that fill it. -/
structure Recut (A : Type*) where
  /-- The first entry of the word. -/
  first : A
  /-- The other entries of the word. -/
  rest : List A
  /-- The marked corner, whose place the first entry takes. -/
  mark : A
  /-- The other corners the word is spread over. -/
  marks : List A
  /-- The corners of the circle that is filled. -/
  corners : List A
  /-- The entries that fill it. -/
  entries : List A

namespace Recut

variable (R : Recut A)

/-- The names are distinct and the corners are off the marks and the entries. -/
structure IsValid : Prop where
  nodup : ((R.first :: R.rest) ++ (R.mark :: R.marks) ++ R.entries).Nodup
  nodup_corners : R.corners.Nodup
  corners_off : ∀ x ∈ R.corners, x ∉ R.mark :: R.marks ∧ x ∉ R.entries

/-- The name of a mark after spreading. -/
def head (y : A) : A := if y = R.mark then R.first else y

/-- Whether an entry is in the word. -/
def inWord (u : A) : Bool := decide (u ∈ R.first :: R.rest)

/-- Whether an entry is a mark other than the marked corner. -/
def isMark (u : A) : Bool := decide (u ∈ R.marks)

/-- The word and the marks, in the order of a spreading. -/
def olds (Q : List (A × List A)) : List A := Q.flatMap fun b => R.head b.1 :: b.2

/-- A corner followed by the marks met before the next entry of the word. -/
def segment (Q : List (A × List A)) (x : A) : List A :=
  x :: blockOf (runs R.inWord (R.olds Q)) x

/-- The corners of the filled circle after spreading. -/
def recutCorners (Q : List (A × List A)) : List A := R.corners.flatMap (R.segment Q)

/-- The word after filling, without its first entry. -/
def spreadWord (P : List (A × List A)) : List A :=
  blockOf P R.first ++ R.rest.flatMap fun x => x :: blockOf P x

/-- The filling and the spreading of the widened word that a spreading and a re-cut filling
give. -/
def back (q : List (A × List A) × List (A × List A)) : List (A × List A) × List (A × List A) :=
  (R.corners.map fun x => (x, (R.segment q.1 x).flatMap (blockOf q.2)),
    q.1.map fun b =>
      (b.1, blockOf q.2 (R.head b.1) ++ b.2.flatMap fun u => u :: blockOf q.2 u))

variable {R} (h : R.IsValid)
include h

omit [DecidableEq A] in
theorem nodup_word : (R.first :: R.rest).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 h.nodup).1).1

omit [DecidableEq A] in
theorem nodup_marks : (R.mark :: R.marks).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 h.nodup).1).2.1

omit [DecidableEq A] in
theorem mark_notMem : R.mark ∉ R.marks := (List.nodup_cons.1 (nodup_marks h)).1

omit [DecidableEq A] in
theorem first_notMem : R.first ∉ R.rest := (List.nodup_cons.1 (nodup_word h)).1

omit [DecidableEq A] in
theorem word_off_marks {u : A} (hu : u ∈ R.first :: R.rest) : u ∉ R.mark :: R.marks := fun hv =>
  (List.nodup_append.1 (List.nodup_append.1 h.nodup).1).2.2 u hu u hv rfl

omit [DecidableEq A] in
theorem entries_off {u : A} (hu : u ∈ R.entries) :
    u ∉ R.first :: R.rest ∧ u ∉ R.mark :: R.marks :=
  ⟨fun hv => (List.nodup_append.1 h.nodup).2.2 u (List.mem_append_left _ hv) u hu rfl,
    fun hv => (List.nodup_append.1 h.nodup).2.2 u (List.mem_append_right _ hv) u hu rfl⟩

/-- A mark other than the marked one keeps its name. -/
theorem head_of_mem {y : A} (hy : y ∈ R.marks) : R.head y = y :=
  if_neg fun he : y = R.mark => mark_notMem h (he ▸ hy)

section Spreading

variable {Q : List (A × List A)} (hk : Q.map Prod.fst = R.mark :: R.marks)
  (hf : Q.flatMap Prod.snd = R.rest)
include hk hf

omit [DecidableEq A] h in
/-- A spreading split at the marked corner. -/
theorem exists_eq_cons : ∃ B Q', Q = (R.mark, B) :: Q' ∧ Q'.map Prod.fst = R.marks ∧
    B ++ Q'.flatMap Prod.snd = R.rest := by
  cases Q with
  | nil => simp at hk
  | cons b Q' =>
    obtain ⟨y, B⟩ := b
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨rfl, hk⟩ := hk
    exact ⟨B, Q', rfl, hk, by simpa using hf⟩

omit [DecidableEq A] h hk in
/-- Blocks of a spreading consist of the rest of the word. -/
theorem mem_rest_of_block {b : A × List A} (hb : b ∈ Q) {u : A} (hu : u ∈ b.2) : u ∈ R.rest :=
  hf ▸ List.mem_flatMap.2 ⟨b, hb, hu⟩

omit hk hf in
/-- Deleting the marks from blocks that follow marks other than the marked one. -/
theorem filter_follow_marks {Z : A × List A → List A} {T : List (A × List A)}
    (hT : ∀ b ∈ T, b.1 ∈ R.marks) (hZ : ∀ b ∈ T, ∀ u ∈ Z b, u ∉ R.marks) :
    (T.flatMap fun b => R.head b.1 :: Z b).filter (fun u => !R.isMark u) = T.flatMap Z := by
  induction T with
  | nil => rfl
  | cons b T ih =>
    have hb := hT b List.mem_cons_self
    simp only [List.flatMap_cons, List.cons_append]
    rw [List.filter_cons_of_neg (by simp [isMark, head_of_mem h hb, hb]), List.filter_append,
      ih (fun c hc => hT c (List.mem_cons_of_mem _ hc))
        fun c hc => hZ c (List.mem_cons_of_mem _ hc),
      List.filter_eq_self.2 fun u hu => by simp [isMark, hZ b List.mem_cons_self u hu]]

/-- Deleting the marks from a list that follows a spreading. -/
theorem filter_follow {Z : A × List A → List A}
    (hZ : ∀ b ∈ Q, ∀ u ∈ Z b, u ∉ R.marks) :
    (Q.flatMap fun b => R.head b.1 :: Z b).filter (fun u => !R.isMark u) =
      R.first :: Q.flatMap Z := by
  obtain ⟨B, Q', rfl, hk', -⟩ := exists_eq_cons hk hf
  have hfirst : R.first ∉ R.marks := fun hc =>
    word_off_marks h List.mem_cons_self (List.mem_cons_of_mem _ hc)
  simp only [List.flatMap_cons, List.cons_append]
  rw [head, if_pos rfl, List.filter_cons_of_pos (by simp [isMark, hfirst]), List.filter_append,
    filter_follow_marks h (fun b hb => hk' ▸ List.mem_map_of_mem hb)
      fun b hb => hZ b (List.mem_cons_of_mem _ hb),
    List.filter_eq_self.2 fun u hu => by simp [isMark, hZ _ List.mem_cons_self u hu]]

/-- The entries of the word in a spreading are the word, the others the marks. -/
theorem olds_data : R.olds Q = R.first :: (R.olds Q).tail ∧
    (R.olds Q).filter R.inWord = R.first :: R.rest ∧ (R.olds Q).Nodup ∧
      ∀ u, u ∈ R.olds Q ↔ u ∈ R.first :: R.rest ∨ u ∈ R.marks := by
  have hperm : (R.olds Q).Perm ((R.first :: R.rest) ++ R.marks) := by
    obtain ⟨B, Q', rfl, hk', hf'⟩ := exists_eq_cons hk hf
    have e : ∀ T : List (A × List A), (∀ b ∈ T, b.1 ∈ R.marks) →
        (T.flatMap fun b => R.head b.1 :: b.2).Perm (T.flatMap Prod.snd ++ T.map Prod.fst) := by
      intro T hT
      induction T with
      | nil => rfl
      | cons b T ih =>
        simp only [List.flatMap_cons, List.map_cons]
        rw [head_of_mem h (hT b List.mem_cons_self)]
        refine ((List.Perm.append_left b.2 (ih fun c hc => hT c (List.mem_cons_of_mem _ hc))).cons
          _).trans ?_
        rw [← List.append_assoc]
        exact (List.perm_middle (a := b.1) (l₁ := b.2 ++ T.flatMap Prod.snd)).symm
    have e' := e Q' fun b hb => hk' ▸ List.mem_map_of_mem hb
    rw [hk'] at e'
    simp only [olds, List.flatMap_cons, head, if_pos, List.cons_append]
    refine List.Perm.cons _ ((List.Perm.append_left B e').trans ?_)
    rw [← List.append_assoc, hf']
  refine ⟨?_, ?_, hperm.nodup_iff.2 ?_, fun u => by rw [hperm.mem_iff, List.mem_append]⟩
  · obtain ⟨B, Q', rfl, -, -⟩ := exists_eq_cons hk hf
    simp [olds, head]
  · have e := filter_follow h hk hf (Z := Prod.snd) fun b hb u hu hm =>
      word_off_marks h (List.mem_cons_of_mem _ (mem_rest_of_block hf hb hu))
        (List.mem_cons_of_mem _ hm)
    rw [hf] at e
    refine (List.filter_congr fun u hu => ?_).trans e
    rcases List.mem_append.1 (hperm.mem_iff.1 hu) with hw | hm
    · have : u ∉ R.marks := fun hm => word_off_marks h hw (List.mem_cons_of_mem _ hm)
      simp [inWord, isMark, hw, this]
    · have : u ∉ R.first :: R.rest := fun hw => word_off_marks h hw (List.mem_cons_of_mem _ hm)
      simp [inWord, isMark, hm, this]
  · refine List.nodup_append.2 ⟨nodup_word h, (List.nodup_cons.1 (nodup_marks h)).2, ?_⟩
    exact fun u hu v hv he => word_off_marks h hu (List.mem_cons_of_mem _ (he ▸ hv))

/-- The runs of the word are the segments. -/
theorem runs_olds : runs R.inWord (R.olds Q) =
      (R.first :: R.rest).map (fun x => (x, blockOf (runs R.inWord (R.olds Q)) x)) ∧
    expandRuns (runs R.inWord (R.olds Q)) = R.olds Q := by
  obtain ⟨hhd, hfil, -, -⟩ := olds_data h hk hf
  have hkeys : (runs R.inWord (R.olds Q)).map Prod.fst = R.first :: R.rest :=
    (map_fst_runs _ _).trans hfil
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← map_blockOf (P := runs R.inWord (R.olds Q)) (hkeys ▸ nodup_word h), hkeys]
  · rw [hhd]
    exact expandRuns_runs (by simp [inWord]) _

/-- An entry of the word heads the run of its segment. -/
theorem mem_runs {x : A} (hx : x ∈ R.first :: R.rest) :
    (x, blockOf (runs R.inWord (R.olds Q)) x) ∈ runs R.inWord (R.olds Q) := by
  have hm := List.mem_map_of_mem (f := fun x => (x, blockOf (runs R.inWord (R.olds Q)) x)) hx
  rwa [← (runs_olds h hk hf).1] at hm

/-- The word and the marks are the segments in order. -/
theorem olds_eq_flatMap : R.olds Q = (R.first :: R.rest).flatMap (R.segment Q) := by
  conv_lhs => rw [← (runs_olds h hk hf).2, (runs_olds h hk hf).1, expandRuns, List.flatMap_map]
  rfl

/-- A segment is its corner and marks. -/
theorem mem_segment {x u : A} (hu : u ∈ R.segment Q x) :
    u = x ∨ x ∈ R.first :: R.rest ∧ u ∈ R.marks := by
  rcases List.mem_cons.1 hu with rfl | hu
  · exact Or.inl rfl
  by_cases hx : x ∈ R.first :: R.rest
  · refine Or.inr ⟨hx, ?_⟩
    have hm := mem_runs h hk hf hx
    have hw : R.inWord u = false := not_of_mem_runs hm hu
    have ho : u ∈ R.olds Q := by
      rw [← (runs_olds h hk hf).2]
      exact List.mem_flatMap.2 ⟨_, hm, List.mem_cons_of_mem _ hu⟩
    exact (((olds_data h hk hf).2.2.2 u).1 ho).resolve_left (by simpa [inWord] using hw)
  · rw [blockOf_eq_nil] at hu
    · simp at hu
    · rw [map_fst_runs, (olds_data h hk hf).2.1]
      exact hx

/-- After its corner a segment consists of marks. -/
theorem mem_segment_tail {x u : A} (hu : u ∈ blockOf (runs R.inWord (R.olds Q)) x) :
    u ∈ R.marks := by
  rcases mem_segment h hk hf (x := x) (u := u) (List.mem_cons_of_mem _ hu) with rfl | ⟨-, hm⟩
  · exfalso
    by_cases hx : u ∈ R.first :: R.rest
    · exact absurd (not_of_mem_runs (mem_runs h hk hf hx) hu)
        (by simp [inWord, List.mem_cons.1 hx])
    · rw [blockOf_eq_nil (by rw [map_fst_runs, (olds_data h hk hf).2.1]; exact hx)] at hu
      exact List.not_mem_nil hu
  · exact hm

/-- Off the word a segment is its corner alone. -/
theorem segment_of_notMem {x : A} (hx : x ∉ R.first :: R.rest) : R.segment Q x = [x] := by
  rw [segment, blockOf_eq_nil]
  rw [map_fst_runs, (olds_data h hk hf).2.1]
  exact hx

/-- Segments of different entries of the word are disjoint. -/
theorem segment_unique {x y u : A} (hx : x ∈ R.first :: R.rest) (hy : y ∈ R.first :: R.rest)
    (hux : u ∈ R.segment Q x) (huy : u ∈ R.segment Q y) : x = y := by
  have hn : ((R.first :: R.rest).flatMap (R.segment Q)).Nodup :=
    olds_eq_flatMap h hk hf ▸ (olds_data h hk hf).2.2.1
  by_contra hne
  have hd : Std.Symm (Function.onFun (List.Disjoint (α := A)) (R.segment Q)) :=
    ⟨fun _ _ => List.Disjoint.symm⟩
  exact (List.nodup_flatMap.1 hn).2.forall hx hy hne hux huy

/-- The re-cut corners are distinct. -/
theorem nodup_recutCorners : (R.recutCorners Q).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun x _ => ?_, ?_⟩
  · by_cases hx : x ∈ R.first :: R.rest
    · have hn : ((R.first :: R.rest).flatMap (R.segment Q)).Nodup :=
        olds_eq_flatMap h hk hf ▸ (olds_data h hk hf).2.2.1
      exact (List.nodup_flatMap.1 hn).1 x hx
    · rw [segment_of_notMem h hk hf hx]
      exact List.nodup_singleton x
  · refine h.nodup_corners.pairwise_of_forall_ne fun x hx y hy hne u hux huy => hne ?_
    rcases mem_segment h hk hf hux with rfl | ⟨hxw, hum⟩
    · rcases mem_segment h hk hf huy with e | ⟨-, hum⟩
      · exact e
      · exact absurd (List.mem_cons_of_mem _ hum) (h.corners_off u hx).1
    · rcases mem_segment h hk hf huy with rfl | ⟨hyw, -⟩
      · exact absurd (List.mem_cons_of_mem _ hum) (h.corners_off u hy).1
      · exact segment_unique h hk hf hxw hyw hux huy

/-- Filling the entries after the word and the marks, then deleting the marks. -/
theorem filter_merge {f : A → List A} (hb : ∀ u, ∀ v ∈ f u, v ∈ R.entries) :
    ((R.olds Q).flatMap fun u => u :: f u).filter (fun u => !R.isMark u) =
      (R.first :: R.rest).flatMap fun x => x :: (R.segment Q x).flatMap f := by
  have hkeep : ∀ u, (f u).filter (fun v => !R.isMark v) = f u := fun u =>
    List.filter_eq_self.2 fun v hv => by
      have : v ∉ R.marks := fun hm => (entries_off h (hb u v hv)).2 (List.mem_cons_of_mem _ hm)
      simp [isMark, this]
  conv_lhs => rw [olds_eq_flatMap h hk hf, List.flatMap_assoc, List.filter_flatMap]
  simp only [List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun x hx => ?_)
  rw [← List.flatMap_def, segment, List.flatMap_cons, List.cons_append,
    List.filter_cons_of_pos ?_, List.filter_append, hkeep, List.map_cons, List.flatten_cons]
  · congr 2
    rw [List.filter_flatMap, ← List.flatMap_def]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun u hu => ?_)
    rw [List.filter_cons_of_neg (by simp [isMark, mem_segment_tail h hk hf hu]), hkeep]
  · have : x ∉ R.marks := fun hm => word_off_marks h hx (List.mem_cons_of_mem _ hm)
    simp [isMark, this]

omit h hk hf in
/-- Filling the entries after the word and the marks, mark by mark. -/
theorem merge_eq (f : A → List A) :
    ((R.olds Q).flatMap fun u => u :: f u) = Q.flatMap fun b =>
      R.head b.1 :: (f (R.head b.1) ++ b.2.flatMap fun u => u :: f u) := by
  simp [olds, List.flatMap_assoc]

end Spreading

/-- Cutting recovers the blocks of a filled spreading. -/
theorem blocks_of_merge {Q : List (A × List A)} (hk : Q.map Prod.fst = R.mark :: R.marks)
    {Z Z' : A × List A → List A}
    (hZ : ∀ b ∈ Q, ∀ u ∈ Z b, u ≠ R.first ∧ u ∉ R.marks)
    (hZ' : ∀ b ∈ Q, ∀ u ∈ Z' b, u ≠ R.first ∧ u ∉ R.marks)
    (he : (Q.flatMap fun b => R.head b.1 :: Z b) = Q.flatMap fun b => R.head b.1 :: Z' b)
    {b : A × List A} (hb : b ∈ Q) : Z b = Z' b := by
  let p : A → Bool := fun u => decide (u = R.first) || R.isMark u
  have hhead : ∀ c ∈ Q, p (R.head c.1) = true := fun c hc => by
    rcases List.mem_cons.1 (hk ▸ List.mem_map_of_mem (f := Prod.fst) hc) with hy | hy
    · simp [p, head, hy]
    · simp [p, isMark, head_of_mem h hy, hy]
  have key : ∀ {Y : A × List A → List A}, (∀ b ∈ Q, ∀ u ∈ Y b, u ≠ R.first ∧ u ∉ R.marks) →
      runs p (Q.flatMap fun b => R.head b.1 :: Y b) = Q.map fun b => (R.head b.1, Y b) := by
    intro Y hY
    rw [← runs_expandRuns (p := p) (T := Q.map fun b => (R.head b.1, Y b))]
    · simp [expandRuns, List.flatMap_map]
    · intro t ht
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      exact ⟨hhead c hc, fun u hu => by simp [p, isMark, hY c hc u hu]⟩
  have e := key hZ
  rw [he, key hZ'] at e
  exact (congrArg Prod.snd (List.map_inj_left.1 e b hb)).symm

end Recut

end ChainFactorization
