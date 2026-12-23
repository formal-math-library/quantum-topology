/-
Filling first and spreading first give the same fillings.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Recut

/-!
# Re-cutting is a bijection

The pairs of a spreading of a word and a filling of the re-cut corners correspond, one to one, to
the pairs of a filling of the corners and a spreading of the widened word.

* `ChainFactorization.Recut.filledFirst`, `spreadFirst`: the two families.
* `ChainFactorization.Recut.perm_back`: `Recut.back` is a bijection between them.
-/

namespace ChainFactorization

namespace Recut

variable {A : Type*} [DecidableEq A] {R : Recut A} (h : R.IsValid)
include h

section Bijection

/-- Whether an entry is of the word or a mark other than the marked corner. -/
def isOld (R : Recut A) (u : A) : Bool := R.inWord u || R.isMark u

omit h in
theorem isOld_eq_true {u : A} : R.isOld u = true ↔ u ∈ R.first :: R.rest ∨ u ∈ R.marks := by
  simp [isOld, inWord, isMark]

omit h in
theorem isOld_eq_false {u : A} :
    R.isOld u = false ↔ u ∉ R.first :: R.rest ∧ u ∉ R.marks := by
  simp [isOld, inWord, isMark]

theorem isOld_head {y : A} (hy : y ∈ R.mark :: R.marks) : R.isOld (R.head y) = true := by
  rw [isOld_eq_true]
  rcases List.mem_cons.1 hy with rfl | hy
  · simp [head]
  · exact Or.inr (by rwa [head_of_mem h hy])

theorem isOld_entry {u : A} (hu : u ∈ R.entries) : R.isOld u = false :=
  isOld_eq_false.2
    ⟨(entries_off h hu).1, fun hm => (entries_off h hu).2 (List.mem_cons_of_mem _ hm)⟩

omit h in
/-- The first entry followed by the widened word is the whole word, filled. -/
theorem cons_spreadWord (R : Recut A) (P : List (A × List A)) :
    R.first :: R.spreadWord P = (R.first :: R.rest).flatMap fun x => x :: blockOf P x := by
  simp [spreadWord]

variable {room : A → Bool} {room' : List (A × List A) → A → Bool}

/-- Fillings of the circle, each with a spreading of the widened word. -/
def filledFirst (R : Recut A) (room : A → Bool) : List (List (A × List A) × List (A × List A)) :=
  (fillings room R.corners R.entries).flatMap fun P =>
    (fillings room (R.mark :: R.marks) (R.spreadWord P)).map (Prod.mk P)

/-- Spreadings of the word, each with a filling of the re-cut circle. -/
def spreadFirst (R : Recut A) (room : A → Bool) (room' : List (A × List A) → A → Bool) :
    List (List (A × List A) × List (A × List A)) :=
  (fillings room (R.mark :: R.marks) R.rest).flatMap fun Q =>
    (fillings (room' Q) (R.recutCorners Q) R.entries).map (Prod.mk Q)

omit [DecidableEq A] h in
/-- Members of a family of fillings followed by fillings. -/
theorem mem_flatMap_map_mk {B C : Type*} {l : List B} {g : B → List C} {q : B × C} :
    q ∈ l.flatMap (fun b => (g b).map (Prod.mk b)) ↔ q.1 ∈ l ∧ q.2 ∈ g q.1 := by
  obtain ⟨b, c⟩ := q
  simp

omit [DecidableEq A] h in
/-- Fillings followed by fillings occur once. -/
theorem nodup_flatMap_map_mk {B C : Type*} {l : List B} {g : B → List C} (hl : l.Nodup)
    (hg : ∀ b ∈ l, (g b).Nodup) : (l.flatMap fun b => (g b).map (Prod.mk b)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun b hb => (hg b hb).map fun _ _ e => (Prod.mk.inj e).2, ?_⟩
  refine hl.pairwise_of_forall_ne fun b _ b' _ hne q hq hq' => hne ?_
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
  obtain ⟨_, -, e⟩ := List.mem_map.1 hq'
  exact ((Prod.mk.inj e).1).symm

omit h in
theorem spreadWord_off {P : List (A × List A)} (hP : P.flatMap Prod.snd = R.entries) {u : A}
    (hu : u ∈ R.spreadWord P) : u ∈ R.rest ∨ u ∈ R.entries := by
  rcases List.mem_append.1 hu with hu | hu
  · exact Or.inr (hP ▸ mem_of_mem_blockOf hu)
  · obtain ⟨x, hx, hu⟩ := List.mem_flatMap.1 hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact Or.inl hx
    · exact Or.inr (hP ▸ mem_of_mem_blockOf hu)

section Spread

variable {Q : List (A × List A)} (hk : Q.map Prod.fst = R.mark :: R.marks)
  (hf : Q.flatMap Prod.snd = R.rest)
include hk hf

/-- Off the corners the segments miss the re-cut corners. -/
theorem notMem_recutCorners {x u : A} (hx : x ∈ R.first :: R.rest) (hxC : x ∉ R.corners)
    (hu : u ∈ R.segment Q x) : u ∉ R.recutCorners Q := fun hc => by
  obtain ⟨y, hy, huy⟩ := List.mem_flatMap.1 hc
  by_cases hyw : y ∈ R.first :: R.rest
  · exact hxC (segment_unique h hk hf hx hyw hu huy ▸ hy)
  · rw [segment_of_notMem h hk hf hyw, List.mem_singleton] at huy
    subst huy
    rcases mem_segment h hk hf hu with rfl | ⟨-, hm⟩
    · exact hxC hy
    · exact (h.corners_off u hy).1 (List.mem_cons_of_mem _ hm)

omit hk in
/-- The entries of a spread block avoid the first entry and the marks. -/
theorem merge_block_off {f : A → List A} (hf' : ∀ u, ∀ v ∈ f u, v ∈ R.entries)
    {b : A × List A} (hb : b ∈ Q) {u : A}
    (hu : u ∈ f (R.head b.1) ++ b.2.flatMap fun v => v :: f v) :
    u ≠ R.first ∧ u ∉ R.marks := by
  have hu' : u ∈ R.rest ∨ u ∈ R.entries := by
    rcases List.mem_append.1 hu with hu | hu
    · exact Or.inr (hf' _ u hu)
    · obtain ⟨v, hv, hu⟩ := List.mem_flatMap.1 hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Or.inl (mem_rest_of_block hf hb hv)
      · exact Or.inr (hf' _ u hu)
  rcases hu' with hu' | hu'
  · exact ⟨fun e => first_notMem h (e ▸ hu'),
      fun hm => word_off_marks h (List.mem_cons_of_mem _ hu') (List.mem_cons_of_mem _ hm)⟩
  · exact ⟨fun e => (entries_off h hu').1 (e ▸ List.mem_cons_self),
      fun hm => (entries_off h hu').2 (List.mem_cons_of_mem _ hm)⟩

omit hk in
/-- The blocks of a spreading are the entries of the word in the filled blocks. -/
theorem filter_merge_block {f : A → List A} (hf' : ∀ u, ∀ v ∈ f u, v ∈ R.entries)
    {b : A × List A} (hb : b ∈ Q) :
    (f (R.head b.1) ++ b.2.flatMap fun v => v :: f v).filter R.inWord = b.2 := by
  have hnil : ∀ u, (f u).filter R.inWord = [] := fun u =>
    List.filter_eq_nil_iff.2 fun v hv => by simp [inWord, entries_off h (hf' u v hv)]
  rw [List.filter_append, hnil, List.nil_append, List.filter_flatMap]
  have hw : ∀ v ∈ b.2, R.inWord v = true := fun v hv => by
    simp [inWord, mem_rest_of_block hf hb hv]
  conv_rhs => rw [← List.flatMap_singleton' b.2]
  simp only [List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun v hv => ?_)
  rw [List.filter_cons_of_pos (hw v hv), hnil]

/-- Cutting a filled spreading gives back what was filled in. -/
theorem runs_merge {f : A → List A} (hf' : ∀ u, ∀ v ∈ f u, v ∈ R.entries) :
    runs R.isOld ((R.olds Q).flatMap fun u => u :: f u) = (R.olds Q).map fun u => (u, f u) := by
  rw [← runs_expandRuns (p := R.isOld) (T := (R.olds Q).map fun u => (u, f u))]
  · simp [expandRuns, List.flatMap_map]
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact ⟨isOld_eq_true.2 (((olds_data h hk hf).2.2.2 u).1 hu),
      fun v hv => isOld_entry h (hf' u v hv)⟩

end Spread

variable (hroom : ∀ Q ∈ fillings room (R.mark :: R.marks) R.rest, ∀ b ∈ Q,
    room' Q (R.head b.1) = room b.1 ∧ ∀ u ∈ b.2, room' Q u = room b.1)
  (hroomC : ∀ Q ∈ fillings room (R.mark :: R.marks) R.rest, ∀ u ∈ R.corners,
    u ∉ R.first :: R.rest → room' Q u = room u)
  (hword : ∀ x ∈ R.corners, x ∈ R.first :: R.rest → room x = true)

include hroom hroomC hword in
/-- A re-cut filling gives a filling and a spreading of the widened word. -/
theorem back_mem {q} (hq : q ∈ R.spreadFirst room room') : R.back q ∈ R.filledFirst room := by
  obtain ⟨Q, P⟩ := q
  obtain ⟨hQ, hP⟩ := mem_flatMap_map_mk.1 hq
  obtain ⟨hk, hf, hr⟩ := mem_fillings.1 hQ
  obtain ⟨hPk, hPf, hPr⟩ := mem_fillings.1 hP
  have hnR := nodup_recutCorners h hk hf
  have hent : ∀ u, ∀ v ∈ blockOf P u, v ∈ R.entries := fun u v hv => hPf ▸ mem_of_mem_blockOf hv
  have hnil : ∀ u, u ∉ R.recutCorners Q → blockOf P u = [] := fun u hu =>
    blockOf_eq_nil (hPk ▸ hu)
  have hempty : ∀ u, room' Q u = false → blockOf P u = [] := fun u hu => by
    by_cases hm : u ∈ R.recutCorners Q
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (hPk ▸ hm)
      rw [blockOf_eq (hPk ▸ hnR) hb]
      exact hPr b hb hu
    · exact hnil u hm
  have hblock : ∀ x ∈ R.first :: R.rest, blockOf (R.back (Q, P)).1 x =
      (R.segment Q x).flatMap (blockOf P) := by
    intro x hx
    have hn : ((R.back (Q, P)).1.map Prod.fst).Nodup := by
      simpa [back, Function.comp_def] using h.nodup_corners
    by_cases hxC : x ∈ R.corners
    · exact blockOf_eq hn (b := (x, (R.segment Q x).flatMap (blockOf P)))
        (List.mem_map.2 ⟨x, hxC, rfl⟩)
    · rw [blockOf_eq_nil (by simpa [back, Function.comp_def] using hxC)]
      exact (List.flatMap_eq_nil_iff.2 fun u hu =>
        hnil u (notMem_recutCorners h hk hf hx hxC hu)).symm
  refine mem_flatMap_map_mk.2 ⟨mem_fillings.2 ⟨?_, ?_, ?_⟩, mem_fillings.2 ⟨?_, ?_, ?_⟩⟩
  · simp [back, Function.comp_def]
  · have e : (R.back (Q, P)).1.flatMap Prod.snd = (R.recutCorners Q).flatMap (blockOf P) := by
      simp [back, recutCorners, List.flatMap_map, List.flatMap_assoc]
    rw [e, ← hPk, flatMap_blockOf (hPk ▸ hnR), hPf]
  · intro b hb hbr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have hxw : x ∉ R.first :: R.rest := fun hw => by simp [hword x hx hw] at hbr
    simp only [segment_of_notMem h hk hf hxw, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hempty x ((hroomC Q hQ x hx hxw).trans hbr)
  · simpa [back, Function.comp_def] using hk
  · have e := filter_follow h hk hf
      (Z := fun b => blockOf P (R.head b.1) ++ b.2.flatMap fun u => u :: blockOf P u)
      fun b hb u hu => (merge_block_off h hf hent hb hu).2
    rw [← merge_eq, filter_merge h hk hf hent] at e
    have e' : R.first :: R.spreadWord (R.back (Q, P)).1 =
        (R.first :: R.rest).flatMap fun x => x :: (R.segment Q x).flatMap (blockOf P) := by
      rw [cons_spreadWord, List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun x hx => by rw [hblock x hx])
    rw [← e'] at e
    simp only [back, List.flatMap_map]
    exact (List.cons.inj e).2.symm
  · intro b hb hbr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    simp only [hr c hc hbr, List.flatMap_nil, List.append_nil]
    exact hempty _ ((hroom Q hQ c hc).1.trans hbr)

/-- Different re-cut fillings give different fillings. -/
theorem back_injOn {q} (hq : q ∈ R.spreadFirst room room') {q'}
    (hq' : q' ∈ R.spreadFirst room room') (he : R.back q = R.back q') : q = q' := by
  obtain ⟨Q, P⟩ := q
  obtain ⟨Q', P'⟩ := q'
  obtain ⟨hQ, hP⟩ := mem_flatMap_map_mk.1 hq
  obtain ⟨hQ', hP'⟩ := mem_flatMap_map_mk.1 hq'
  obtain ⟨hk, hf, -⟩ := mem_fillings.1 hQ
  obtain ⟨hk', hf', -⟩ := mem_fillings.1 hQ'
  obtain ⟨hPk, hPf, -⟩ := mem_fillings.1 hP
  obtain ⟨hPk', hPf', -⟩ := mem_fillings.1 hP'
  have hent : ∀ u, ∀ v ∈ blockOf P u, v ∈ R.entries := fun u v hv => hPf ▸ mem_of_mem_blockOf hv
  have hent' : ∀ u, ∀ v ∈ blockOf P' u, v ∈ R.entries := fun u v hv =>
    hPf' ▸ mem_of_mem_blockOf hv
  simp only [back, Prod.mk.injEq] at he
  obtain ⟨he₁, he₂⟩ := he
  have hQQ : Q = Q' := by
    have := congrArg (List.map fun b : A × List A => (b.1, b.2.filter R.inWord)) he₂
    simp only [List.map_map, Function.comp_def] at this
    rwa [List.map_congr_left fun b hb => by rw [filter_merge_block h hf hent hb],
      List.map_id', List.map_congr_left fun b hb => by rw [filter_merge_block h hf' hent' hb],
      List.map_id'] at this
  subst hQQ
  have hM : ((R.olds Q).flatMap fun u => u :: blockOf P u) =
      (R.olds Q).flatMap fun u => u :: blockOf P' u := by
    rw [merge_eq, merge_eq, List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun b hb => ?_)
    rw [(Prod.mk.inj (List.map_inj_left.1 he₂ b hb)).2]
  have hold : ∀ u ∈ R.olds Q, blockOf P u = blockOf P' u := fun u hu => by
    have := runs_merge h hk hf hent
    rw [hM, runs_merge h hk hf hent'] at this
    exact (Prod.mk.inj (List.map_inj_left.1 this u hu)).2.symm
  refine Prod.ext rfl ?_
  show P = P'
  rw [← map_blockOf (P := P) (hPk ▸ nodup_recutCorners h hk hf),
    ← map_blockOf (P := P') (hPk' ▸ nodup_recutCorners h hk hf), hPk, hPk']
  refine List.map_congr_left fun u hu => Prod.ext rfl ?_
  obtain ⟨x, hx, hux⟩ := List.mem_flatMap.1 hu
  by_cases hxw : x ∈ R.first :: R.rest
  · refine hold u ?_
    rw [olds_eq_flatMap h hk hf]
    exact List.mem_flatMap.2 ⟨x, hxw, hux⟩
  · rw [segment_of_notMem h hk hf hxw, List.mem_singleton] at hux
    subst hux
    have := (Prod.mk.inj (List.map_inj_left.1 he₁ u hx)).2
    simpa [segment_of_notMem h hk hf hxw] using this

include hroom hroomC in
/-- Every filling with a spreading of the widened word comes from a re-cut filling. -/
theorem exists_back {p} (hp : p ∈ R.filledFirst room) :
    ∃ q ∈ R.spreadFirst room room', R.back q = p := by
  obtain ⟨P, S⟩ := p
  obtain ⟨hP, hS⟩ := mem_flatMap_map_mk.1 hp
  obtain ⟨hPk, hPf, hPr⟩ := mem_fillings.1 hP
  obtain ⟨hSk, hSf, hSr⟩ := mem_fillings.1 hS
  dsimp only at hPk hPf hPr hSk hSf hSr
  have hSn : (S.map Prod.fst).Nodup := hSk ▸ nodup_marks h
  set Q := S.map fun b => (b.1, b.2.filter R.inWord) with hQdef
  set M := S.flatMap fun b => R.head b.1 :: b.2 with hMdef
  set f : A → List A := fun u =>
    if u ∈ R.olds Q then blockOf (runs R.isOld M) u else blockOf P u with hfdef
  have hblk : ∀ b ∈ S, ∀ u ∈ b.2, u ∈ R.rest ∨ u ∈ R.entries := fun b hb u hu =>
    spreadWord_off hPf (hSf ▸ List.mem_flatMap.2 ⟨b, hb, hu⟩)
  have hblk' : ∀ b ∈ S, ∀ u ∈ b.2, u ≠ R.first ∧ u ∉ R.marks := fun b hb u hu => by
    rcases hblk b hb u hu with hu | hu
    · exact ⟨fun e => first_notMem h (e ▸ hu),
        fun hm => word_off_marks h (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hm)⟩
    · exact ⟨fun e => (entries_off h hu).1 (e ▸ List.mem_cons_self),
        fun hm => (entries_off h hu).2 (List.mem_cons_of_mem _ hm)⟩
  have hk : Q.map Prod.fst = R.mark :: R.marks := by rw [← hSk]; simp [hQdef, Function.comp_def]
  have hf : Q.flatMap Prod.snd = R.rest := by
    rw [hQdef, List.flatMap_map, ← List.filter_flatMap, hSf, spreadWord, List.filter_append,
      List.filter_flatMap]
    have hnil : ∀ u, (blockOf P u).filter R.inWord = [] := fun u =>
      List.filter_eq_nil_iff.2 fun v hv => by
        simp [inWord, entries_off h (hPf ▸ mem_of_mem_blockOf hv)]
    rw [hnil, List.nil_append]
    conv_rhs => rw [← List.flatMap_singleton' R.rest]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun v hv => ?_)
    rw [List.filter_cons_of_pos (by simp [inWord, hv]), hnil]
  have hQ : Q ∈ fillings room (R.mark :: R.marks) R.rest := mem_fillings.2 ⟨hk, hf, by
    intro b hb hbr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    simp [hSr c hc hbr]⟩
  have hhead : ∃ M', M = R.first :: M' := by
    cases S with
    | nil => simp at hSk
    | cons b S =>
      obtain ⟨y, B⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hSk
      exact ⟨_, by simp [hMdef, head, hSk.1]; rfl⟩
  obtain ⟨M', hM'⟩ := hhead
  have hfirst : R.isOld R.first = true := isOld_eq_true.2 (Or.inl List.mem_cons_self)
  have hkeys : (runs R.isOld M).map Prod.fst = R.olds Q := by
    rw [map_fst_runs, hMdef, olds, hQdef, List.flatMap_map, List.filter_flatMap]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun b hb => ?_)
    rw [List.filter_cons_of_pos (isOld_head h (hSk ▸ List.mem_map_of_mem hb))]
    refine congrArg₂ List.cons rfl (List.filter_congr fun u hu => ?_)
    simp [isOld, isMark, (hblk' b hb u hu).2]
  have hnO := (olds_data h hk hf).2.2.1
  have hmerge : ((R.olds Q).flatMap fun u => u :: f u) = M := by
    conv_rhs => rw [hM', ← expandRuns_runs hfirst M', ← hM',
      ← map_blockOf (P := runs R.isOld M) (hkeys ▸ hnO), hkeys, expandRuns, List.flatMap_map]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun u hu => ?_)
    simp [hfdef, hu]
  have hent : ∀ u, ∀ v ∈ f u, v ∈ R.entries := by
    intro u v hv
    simp only [hfdef] at hv
    split at hv
    · have hv' := mem_of_mem_blockOf hv
      rw [hM', flatMap_snd_runs R.isOld hfirst M', List.mem_filter, Bool.not_eq_true'] at hv'
      have hvM : v ∈ M := hM' ▸ List.mem_cons_of_mem _ hv'.1
      obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.1 hvM
      rcases List.mem_cons.1 hvb with rfl | hvb
      · rw [isOld_head h (hSk ▸ List.mem_map_of_mem hb)] at hv'
        exact absurd hv'.2 (by simp)
      · exact (hblk b hb v hvb).resolve_left fun hr =>
          (isOld_eq_false.1 hv'.2).1 (List.mem_cons_of_mem _ hr)
    · exact hPf ▸ mem_of_mem_blockOf hv
  have hZ : ∀ b ∈ Q, (f (R.head b.1) ++ b.2.flatMap fun u => u :: f u) = blockOf S b.1 := by
    intro b hb
    refine blocks_of_merge h hk (Z' := fun c => blockOf S c.1)
      (fun c hc u hu => merge_block_off h hf hent hc hu) ?_ ?_ hb
    · intro c hc u hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      rw [blockOf_eq hSn ha] at hu
      exact hblk' a ha u hu
    · rw [← merge_eq, hmerge, hMdef, hQdef, List.flatMap_map]
      simp only [List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun a ha => by rw [blockOf_eq hSn ha])
  have hseg : ∀ x ∈ R.first :: R.rest, (R.segment Q x).flatMap f = blockOf P x := by
    have e := filter_follow h hk hf (Z := fun b => f (R.head b.1) ++ b.2.flatMap fun u => u :: f u)
      fun b hb u hu => (merge_block_off h hf hent hb hu).2
    have e' : Q.flatMap (fun b => f (R.head b.1) ++ b.2.flatMap fun u => u :: f u) =
        R.spreadWord P := by
      rw [← hSf, List.flatMap_def, List.flatMap_def,
        List.map_congr_left (g := fun b => blockOf S b.1) fun b hb => hZ b hb]
      rw [hQdef, List.map_map]
      exact congrArg List.flatten (List.map_congr_left fun a ha => blockOf_eq hSn ha)
    rw [← merge_eq, filter_merge h hk hf hent, e', cons_spreadWord] at e
    have hr : ∀ g : A → List A, (∀ x, ∀ v ∈ g x, v ∈ R.entries) →
        runs R.inWord ((R.first :: R.rest).flatMap fun x => x :: g x) =
          (R.first :: R.rest).map fun x => (x, g x) := fun g hg => by
      rw [← runs_expandRuns (p := R.inWord) (T := (R.first :: R.rest).map fun x => (x, g x))]
      · simp only [expandRuns, List.flatMap_map]
      · intro t ht
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
        exact ⟨by simp [inWord, List.mem_cons.1 hx], fun v hv => by
          simp [inWord, entries_off h (hg x v hv)]⟩
    intro x hx
    have := congrArg (runs R.inWord) e
    rw [hr _ fun x v hv => ?_, hr _ fun x v hv => hPf ▸ mem_of_mem_blockOf hv] at this
    · exact (Prod.mk.inj (List.map_inj_left.1 this x hx)).2
    · obtain ⟨u, -, hv⟩ := List.mem_flatMap.1 hv
      exact hent u v hv
  have hcorner : ∀ x ∈ R.corners, (R.segment Q x).flatMap f = blockOf P x := fun x hx => by
    by_cases hxw : x ∈ R.first :: R.rest
    · exact hseg x hxw
    · have hxO : x ∉ R.olds Q := fun hm => by
        rcases ((olds_data h hk hf).2.2.2 x).1 hm with hw | hm
        · exact hxw hw
        · exact (h.corners_off x hx).1 (List.mem_cons_of_mem _ hm)
      simp [segment_of_notMem h hk hf hxw, hfdef, hxO]
  set P' := (R.recutCorners Q).map fun u => (u, f u) with hP'def
  have hn' : (P'.map Prod.fst).Nodup := by
    simpa [hP'def, Function.comp_def] using nodup_recutCorners h hk hf
  have hblockP : ∀ u ∈ R.olds Q ++ R.recutCorners Q, blockOf P' u = f u := by
    intro u hu
    by_cases huc : u ∈ R.recutCorners Q
    · exact blockOf_eq hn' (b := (u, f u)) (List.mem_map.2 ⟨u, huc, rfl⟩)
    · rw [blockOf_eq_nil (by simpa [hP'def, Function.comp_def] using huc)]
      have hu' := (List.mem_append.1 hu).resolve_right huc
      rw [olds_eq_flatMap h hk hf] at hu'
      obtain ⟨x, hx, hux⟩ := List.mem_flatMap.1 hu'
      have hxC : x ∉ R.corners := fun hc => huc (List.mem_flatMap.2 ⟨x, hc, hux⟩)
      have e := hseg x hx
      rw [blockOf_eq_nil (P := P) (hPk ▸ hxC)] at e
      exact (List.flatMap_eq_nil_iff.1 e u hux).symm
  refine ⟨(Q, P'), mem_flatMap_map_mk.2 ⟨hQ, mem_fillings.2 ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · simp [hP'def, Function.comp_def]
  · rw [hP'def, List.flatMap_map, recutCorners, List.flatMap_assoc, List.flatMap_def,
      List.map_congr_left hcorner, ← List.flatMap_def, ← hPk, flatMap_blockOf, hPf]
    exact hPk ▸ h.nodup_corners
  · intro b hb hbr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
    by_cases huO : u ∈ R.olds Q
    · obtain ⟨c, hc, huc⟩ := List.mem_flatMap.1 huO
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      rcases List.mem_cons.1 huc with rfl | huc
      · have hy : room a.1 = false := by rw [← (hroom Q hQ _ hc).1]; exact hbr
        have e := hZ _ hc
        rw [blockOf_eq hSn ha, hSr a ha hy, List.append_eq_nil_iff] at e
        exact e.1
      · have hy : room a.1 = false := by rw [← (hroom Q hQ _ hc).2 u huc]; exact hbr
        simp [hSr a ha hy] at huc
    · obtain ⟨x, hx, hux⟩ := List.mem_flatMap.1 hu
      have hxw : x ∉ R.first :: R.rest := fun hw =>
        huO (by rw [olds_eq_flatMap h hk hf]; exact List.mem_flatMap.2 ⟨x, hw, hux⟩)
      rw [segment_of_notMem h hk hf hxw, List.mem_singleton] at hux
      subst hux
      have hy : room u = false := by rw [← hroomC Q hQ u hx hxw]; exact hbr
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 (hPk ▸ hx)
      simp [hfdef, huO, blockOf_eq (hPk ▸ h.nodup_corners) hb', hPr b hb' hy]
  · simp only [back, Prod.mk.injEq]
    constructor
    · rw [← map_blockOf (P := P) (hPk ▸ h.nodup_corners), hPk]
      refine List.map_congr_left fun x hx => Prod.ext rfl ?_
      refine Eq.trans ?_ (hcorner x hx)
      simp only [List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun u hu => hblockP u
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, hu⟩)))
    · conv_rhs => rw [← List.map_id S]
      rw [hQdef, List.map_map]
      refine List.map_congr_left fun a ha => Prod.ext rfl ?_
      have hc : (a.1, a.2.filter R.inWord) ∈ Q := List.mem_map.2 ⟨a, ha, rfl⟩
      have hmem : ∀ v ∈ R.head a.1 :: a.2.filter R.inWord, blockOf P' v = f v := fun v hv =>
        hblockP v (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hc, hv⟩))
      refine Eq.trans ?_ ((hZ _ hc).trans (blockOf_eq hSn ha))
      simp only [Function.comp_apply, List.flatMap_def]
      rw [hmem _ List.mem_cons_self,
        List.map_congr_left fun v hv => by rw [hmem v (List.mem_cons_of_mem _ hv)]]

include hroom hroomC hword in
/-- **Re-cutting is a bijection** between spreading first and filling first. -/
theorem perm_back : ((R.spreadFirst room room').map R.back).Perm (R.filledFirst room) := by
  refine (List.perm_ext_iff_of_nodup (List.Nodup.map_on (fun q hq q' hq' e =>
    back_injOn h hq hq' e) ?_) ?_).2 fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · exact nodup_flatMap_map_mk (nodup_fillings _ _ _) fun _ _ => nodup_fillings _ _ _
  · exact nodup_flatMap_map_mk (nodup_fillings _ _ _) fun _ _ => nodup_fillings _ _ _
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact back_mem h hroom hroomC hword hq
  · obtain ⟨q, hq, rfl⟩ := exists_back h hroom hroomC hp
    exact List.mem_map.2 ⟨q, hq, rfl⟩

end Bijection

end Recut

end ChainFactorization
