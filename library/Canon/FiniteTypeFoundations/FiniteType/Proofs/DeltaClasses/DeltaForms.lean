/-
Forms of delta tangles: one cup for each component, with circles capped on the right.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaMerge

/-!
# Forms of delta tangles

A delta tangle has a form when it is a word of crossings on named cups with one name for each
component, capped on the last pairs for the circles.  The form records the names and directions at
the top, the names of the circles and the signed crossings of the names.  A crossing, a curl, a
cup and a cap change the form in the expected way, and the form decides the delta tangle.

## Main definitions

* `FiniteTypeFoundations.DeltaTangle.HasForm`.

## Main results

* `FiniteTypeFoundations.DeltaTangle.HasForm.unique`: the form decides the delta tangle.
-/

open TangleB Autonomous.WordCat

noncomputable section

namespace FiniteTypeFoundations

variable {κ ι : Type*}

/-- The labelled ends of named circles capped at the right end. -/
def capEnds (C : List κ) : List (κ × Bool) := C.flatMap fun a => [(a, false), (a, true)]

theorem map_snd_capEnds (C : List κ) : (capEnds C).map Prod.snd = capSigns C.length := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C a ih => simp [capEnds, capSigns, ← ih]

theorem map_capEnds (g : κ → ι) (C : List κ) :
    (capEnds C).map (Prod.map g id) = capEnds (C.map g) := by
  simp [capEnds, List.map_flatMap, List.flatMap_map]

theorem map_fst_filter_platEnds (cs : List (κ × ℤ)) :
    ((platEnds cs).filter Prod.snd).map Prod.fst = cs.map Prod.fst := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [platEnds] at ih ⊢; exact ih

theorem exists_perm_map_eq {α β : Type*} (f : α → β) :
    ∀ (L : List β) {l : List α}, (l.map f).Perm L → ∃ l', l.Perm l' ∧ l'.map f = L
  | [], l, h => ⟨[], by rw [List.map_eq_nil_iff.1 h.eq_nil], rfl⟩
  | b :: L, l, h => by
    classical
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    have hl := List.perm_cons_erase ha
    obtain ⟨l', h1, h2⟩ := exists_perm_map_eq f L
      (((hl.map f).symm.trans h).cons_inv (l₁ := (l.erase a).map f))
    exact ⟨a :: l', hl.trans (h1.cons a), by rw [List.map_cons, h2]⟩

namespace DeltaTangle

/-- The delta tangle `x` is a word of crossings on cups with different names, capped on the last
pairs: `F` are the names and directions at the top, `C` the names of the circles, and `Λ` the
form of the word. -/
def HasForm (x : DeltaTangle) (F : List (κ × Bool)) (C : List κ)
    (Λ : (κ → κ → ℤ) → ℤ) : Prop :=
  ∃ (cs : List (κ × ℤ)) (w : List (ℕ × Bool)), (cs.map Prod.fst).Nodup ∧
    permuteBy w (platEnds cs) = F ++ capEnds C ∧
    capTail C.length (act w (platTangle cs)) = x ∧
    ∀ H : κ → κ → ℤ, (∀ a b, H a b = H b a) → platForm H w cs = Λ H

variable {x : DeltaTangle} {F : List (κ × Bool)} {C : List κ} {Λ : (κ → κ → ℤ) → ℤ}

theorem hasForm_empty : HasForm (κ := κ) empty [] [] fun _ => 0 :=
  ⟨[], [], List.nodup_nil, rfl, rfl, fun _ _ => rfl⟩

theorem top_word {w : List (ℕ × Bool)} {cs : List (κ × ℤ)}
    (h : permuteBy w (platEnds cs) = F ++ capEnds C) :
    (act w (platTangle cs)).top = F.map Prod.snd ++ capSigns C.length := by
  rw [top_act_platTangle, h, List.map_append, map_snd_capEnds]

theorem HasForm.top_eq (h : HasForm x F C Λ) : x.top = F.map Prod.snd := by
  obtain ⟨cs, w, -, hp, rfl, -⟩ := h
  exact top_capTail (top_word hp)

theorem HasForm.congr (h : HasForm x F C Λ) {Λ' : (κ → κ → ℤ) → ℤ}
    (e : ∀ H : κ → κ → ℤ, (∀ a b, H a b = H b a) → Λ H = Λ' H) : HasForm x F C Λ' := by
  obtain ⟨cs, w, hn, hp, hx, hΛ⟩ := h
  exact ⟨cs, w, hn, hp, hx, fun H hH => (hΛ H hH).trans (e H hH)⟩

/-- The names of a form. -/
def formNames (F : List (κ × Bool)) (C : List κ) : Set κ := {a | a ∈ F.map Prod.fst ∨ a ∈ C}

theorem mem_formNames {w : List (ℕ × Bool)} {cs : List (κ × ℤ)}
    (hp : permuteBy w (platEnds cs) = F ++ capEnds C) {z : κ} (hz : z ∈ cs.map Prod.fst) :
    z ∈ formNames F C := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  have : (c.1, true) ∈ F ++ capEnds C :=
    hp ▸ (permuteBy_perm w _).mem_iff.2 (List.mem_flatMap.2 ⟨c, hc, by simp⟩)
  rcases List.mem_append.1 this with h | h
  · exact Or.inl (List.mem_map.2 ⟨_, h, rfl⟩)
  · obtain ⟨a, ha, hea⟩ := List.mem_flatMap.1 h
    simp at hea
    exact Or.inr (hea ▸ ha)

theorem HasForm.nodup_ends (h : HasForm x F C Λ) : (F ++ capEnds C).Nodup := by
  obtain ⟨cs, w, hn, hp, -, -⟩ := h
  exact hp ▸ (permuteBy_perm w _).nodup_iff.2 (nodup_platEnds hn)

/-- A circle has no ends at the top. -/
theorem HasForm.not_mem_circles (h : HasForm x F C Λ) {a : κ} {e : Bool} (ha : (a, e) ∈ F) :
    a ∉ C := fun hC =>
  List.disjoint_of_nodup_append h.nodup_ends ha
    (List.mem_flatMap.2 ⟨a, hC, by cases e <;> simp⟩)

/-- A name at the top has an end of each direction there. -/
theorem HasForm.mem_not (h : HasForm x F C Λ) {a : κ} {e : Bool} (ha : (a, e) ∈ F) :
    (a, !e) ∈ F := by
  have hC := h.not_mem_circles ha
  obtain ⟨cs, w, -, hp, -, -⟩ := h
  have hmem : ∀ q, q ∈ F ++ capEnds C ↔ q ∈ platEnds cs := fun q => by
    rw [← hp, (permuteBy_perm w _).mem_iff]
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 ((hmem _).1 (List.mem_append_left _ ha))
  have hca : c.1 = a := by simp at hq; rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  rcases List.mem_append.1 ((hmem _).2 (List.mem_flatMap.2
    ⟨c, hc, (by cases e <;> simp [hca] : (a, !e) ∈ [(c.1, true), (c.1, false)])⟩)) with h | h
  · exact h
  · obtain ⟨b, hb, hq⟩ := List.mem_flatMap.1 h
    simp at hq
    rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd hb hC

/-- The circles have different names. -/
theorem HasForm.nodup_circles (h : HasForm x F C Λ) : C.Nodup := by
  have := (List.nodup_append.1 h.nodup_ends).2.1
  refine List.Nodup.of_map (fun a => (a, true)) ?_
  have e : ∀ C : List κ, (capEnds C).filter Prod.snd = C.map fun a => (a, true) := fun C => by
    clear this h
    induction C with
    | nil => rfl
    | cons a C ih => simp [capEnds] at ih ⊢; exact ih
  exact e C ▸ this.filter _

/-- An injective change of names. -/
theorem HasForm.map (h : HasForm x F C Λ) {g : κ → ι}
    (hg : Set.InjOn g (formNames F C)) :
    HasForm x (F.map (Prod.map g id)) (C.map g) fun H => Λ fun a b => H (g a) (g b) := by
  obtain ⟨cs, w, hn, hp, hx, hΛ⟩ := h
  refine ⟨cs.map (Prod.map g id), w, ?_, ?_, ?_, fun H hH => ?_⟩
  · rw [List.map_map, show Prod.fst ∘ Prod.map g id = g ∘ (Prod.fst : κ × ℤ → κ) from rfl,
      ← List.map_map]
    exact hn.map_on fun a ha b hb e => hg (mem_formNames hp ha) (mem_formNames hp hb) e
  · rw [← map_platEnds, ← map_permuteBy, hp, List.map_append, map_capEnds]
  · rw [List.length_map]
    convert hx using 3
    simp [platTangle, List.map_map, Function.comp_def]
  · rw [platForm_map]
    exact hΛ _ fun a b => hH _ _

/-- Neighbouring circles may be exchanged. -/
theorem HasForm.swap_circles {A B : List κ} {a b : κ} (h : HasForm x F (A ++ a :: b :: B) Λ) :
    HasForm x F (A ++ b :: a :: B) Λ := by
  obtain ⟨cs, w, hn, hp, hx, hΛ⟩ := h
  let R := shiftBy ((F ++ capEnds A).length) (slideRight 2)
  have e0 : ∀ (u v : κ), F ++ capEnds (A ++ u :: v :: B) = (F ++ capEnds A) ++
      (u, false) :: (u, true) :: ([(v, false), (v, true)] ++ capEnds B) := fun u v => by
    simp [capEnds, List.append_assoc]
  have hlen : (F ++ capEnds A).length = (F.map Prod.snd).length + 2 * A.length := by
    simp [← length_capSigns, ← map_snd_capEnds A]
  refine ⟨cs, w ++ R, hn, ?_, ?_, fun H hH => ?_⟩
  · rw [permuteBy_append, hp, e0 a b, e0 b a, permuteBy_shiftBy]
    exact congrArg (_ ++ ·) (slideRight_spec (fun _ _ => 0) (a, false) (a, true)
      [(b, false), (b, true)] (capEnds B)).1
  · have hl : (A ++ b :: a :: B).length = A.length + 2 + B.length := by simp; omega
    have hl' : (A ++ a :: b :: B).length = A.length + 2 + B.length := by simp; omega
    have htop := top_word hp
    rw [hl'] at htop hx
    rw [hl, act_append, show R = shiftBy ((F.map Prod.snd).length + 2 * A.length) (slideRight 2) by
      rw [← hlen], capTail_swapPairs htop, hx]
  · have es := (slideRight_spec (dirWeight H) (a, false) (a, true) [(b, false), (b, true)]
      (capEnds B)).2
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at es
    rw [← hΛ H hH, platForm, platForm, signSum_append, hp, e0 a b, signSum_shiftBy, es]
    have := sum_dirWeight_pair H a false [(b, false), (b, true)]
    simp only [Bool.not_false] at this
    rw [this, add_zero]

/-- The circles may be rearranged. -/
theorem HasForm.perm_circles {C' : List κ} (h : HasForm x F C Λ) (hC : C.Perm C') :
    HasForm x F C' Λ := by
  suffices ∀ A, HasForm x F (A ++ C) Λ → HasForm x F (A ++ C') Λ from this [] h
  clear h
  induction hC with
  | nil => exact fun A h => h
  | cons a _ ih => exact fun A h => by simpa using ih (A ++ [a]) (by simpa using h)
  | swap a b L => exact fun A h => h.swap_circles
  | trans _ _ ih ih' => exact fun A h => ih' A (ih A h)

/-- **The form decides the delta tangle.** -/
theorem HasForm.unique {y : DeltaTangle} (hx : HasForm x F C Λ) (hy : HasForm y F C Λ) :
    x = y := by
  obtain ⟨cs, w, hn, hp, rfl, hΛ⟩ := hx
  obtain ⟨cs', w', hn', hp', rfl, hΛ'⟩ := hy
  have hperm : (cs'.map Prod.fst).Perm (cs.map Prod.fst) := by
    rw [← map_fst_filter_platEnds, ← map_fst_filter_platEnds cs]
    refine (((permuteBy_perm w' _).symm.trans ?_).trans (permuteBy_perm w _)).filter _ |>.map _
    rw [hp, hp']
  obtain ⟨cs'', h1, h2⟩ := exists_perm_map_eq Prod.fst _ hperm
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_reorder h1.symm
  have hp2 : permuteBy (R ++ w') (platEnds cs'') = F ++ capEnds C := by
    rw [permuteBy_append, hR2, hp']
  have hf : ∀ H : κ → κ → ℤ, (∀ a b, H a b = H b a) →
      platForm H w cs = platForm H (R ++ w') cs'' := fun H hH => by
    rw [hΛ H hH, ← hΛ' H hH, platForm, platForm, signSum_append, hR3, hR2, zero_add]
    exact congrArg (_ + ·) (h1.map _).sum_eq
  have hends : platEnds cs'' = platEnds cs := by
    have e : ∀ l : List (κ × ℤ),
        platEnds l = (l.map Prod.fst).flatMap fun a => [(a, true), (a, false)] := fun l => by
      rw [List.flatMap_map]; rfl
    rw [e, e, h2]
  have := act_eq_of_platForm hn h2.symm
    (show permuteBy w (platEnds cs) = permuteBy (R ++ w') (platEnds cs'') by rw [hp, hp2]) hf
  rw [this, act_append, hR1]

/-- A crossing at the top. -/
theorem HasForm.cross (h : HasForm x F C Λ) {i : ℕ} (hi : i + 1 < F.length) (p : Bool) :
    HasForm (cross i p x) (swapAt i F) C fun H => Λ H + signAt (dirWeight H) i p F := by
  obtain ⟨cs, w, hn, hp, rfl, hΛ⟩ := h
  refine ⟨cs, w ++ [(i, p)], hn, ?_, ?_, fun H hH => ?_⟩
  · rw [permuteBy_append, hp]
    exact swapAt_append_of_lt _ _ _ hi
  · rw [cross_capTail (F := F.map Prod.snd) (by simpa using hi) p (top_word hp), act_append]
    rfl
  · show _ = Λ H + _
    rw [← hΛ H hH, platForm, platForm, signSum_append, hp]
    simp only [signSum, add_zero]
    rw [signAt_append_of_lt _ _ _ _ hi]
    ring

/-- A block of curls at the top. -/
theorem HasForm.curl (h : HasForm x F C Λ) {l r : List (κ × Bool)} {a : κ} {e : Bool}
    (hF : F = l ++ (a, e) :: r) (n : ℤ) :
    HasForm (curl l.length n x) F C fun H => Λ H + n * H a a := by
  obtain ⟨cs, w, hn, hp, rfl, hΛ⟩ := h
  have hlt : l.length < (F.map Prod.snd).length := by simp [hF]
  rw [curl_capTail hlt n (top_word hp)]
  obtain ⟨i, hi, hL⟩ := act_curl (α := κ × Bool) w l.length n (platTangle cs)
  rw [hi]
  have hget : (platEnds cs).getD i (a, !e) = (a, e) := by
    rw [← hL _ _ (by rw [top_platTangle, List.length_map]), hp, hF, List.getD_eq_getElem?_getD]
    simp
  have hilt : i < (platEnds cs).length := by
    by_contra hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hget
    simp at hget
  rw [length_platEnds] at hilt
  obtain ⟨l', c, r', rfl, hl'⟩ : ∃ l' c r', cs = l' ++ c :: r' ∧ l'.length = i / 2 :=
    ⟨cs.take (i / 2), cs[i / 2], cs.drop (i / 2 + 1),
      by rw [List.getElem_cons_drop, List.take_append_drop], by simp; omega⟩
  have hca : c.1 = a := by
    have e1 : (platEnds (l' ++ c :: r')).getD i (a, !e) = (c.1, decide (i % 2 = 0)) := by
      rw [platEnds_append, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [length_platEnds]; omega), length_platEnds]
      rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
      · rw [show i - 2 * l'.length = 0 by omega, h2]; simp [platEnds]
      · rw [show i - 2 * l'.length = 1 by omega, h2]; simp [platEnds]
    exact congrArg Prod.fst (e1.symm.trans hget)
  have hplat : curl i n (platTangle (l' ++ c :: r')) = platTangle (l' ++ (c.1, c.2 + n) :: r') := by
    have e1 : ∀ d : κ × ℤ, platTangle (l' ++ d :: r') =
        curl (2 * l'.length) d.2 (cup (2 * l'.length) true (plat ((l' ++ r').map Prod.snd))) :=
      fun d => by
        have := plat_insert (l'.map Prod.snd) (r'.map Prod.snd) d.2
        simpa [platTangle] using this
    rw [e1, e1]
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [show i = 2 * l'.length by omega, curl_curl]
    · rw [show i = 2 * l'.length + 1 by omega, curl_comm,
        ← curl_cup (by rw [length_plat]; simp), curl_curl, add_comm]
  rw [hplat]
  refine ⟨l' ++ (c.1, c.2 + n) :: r', w, by simpa using hn, ?_, rfl, fun H hH => ?_⟩
  · rw [← hp]; simp [platEnds]
  · show _ = Λ H + _
    rw [← hΛ H hH, platForm, platForm,
      show platEnds (l' ++ (c.1, c.2 + n) :: r') = platEnds (l' ++ c :: r') by simp [platEnds]]
    simp [twistSum, hca]
    ring

/-- A cup at the top, with a new name. -/
theorem HasForm.cup (h : HasForm x F C Λ) {l r : List (κ × Bool)} (hF : F = l ++ r) {a : κ}
    (ha : a ∉ formNames F C) (s : Bool) :
    HasForm (cup l.length s x) (l ++ (a, s) :: (a, !s) :: r) C Λ := by
  -- the cup that opens upwards from the left
  have main : HasForm (DeltaTangle.cup l.length true x) (l ++ (a, true) :: (a, false) :: r) C Λ := by
    obtain ⟨cs, w, hn, hp, rfl, hΛ⟩ := h
    rw [cup_capTail (F := F.map Prod.snd) (by simp [hF]) true (top_word hp)]
    refine ⟨(a, 0) :: cs, shiftBy 2 w ++ slideRight l.length, ?_, ?_, ?_, fun H hH => ?_⟩
    · exact List.nodup_cons.2 ⟨fun hm => ha (mem_formNames hp hm), hn⟩
    · rw [permuteBy_append,
        show platEnds ((a, (0 : ℤ)) :: cs) = [(a, true), (a, false)] ++ platEnds cs from rfl,
        show (2 : ℕ) = [((a, true) : κ × Bool), (a, false)].length from rfl, permuteBy_shiftBy, hp,
        hF, List.append_assoc]
      simpa [List.append_assoc] using (slideRight_spec (fun _ _ => 0) (a, true) (a, false) l
        (r ++ capEnds C)).1
    · congr 1
      rw [act_append]
      show act _ (act (shiftBy 2 w) (DeltaTangle.curl 0 0 (DeltaTangle.cup 0 true (platTangle cs)))) = _
      rw [curl_zero, act_shiftBy_cup]
      have := act_slideRight_cup l.length 0 true (act w (platTangle cs))
        (by rw [top_word hp]; simp [hF])
      rw [show shiftBy 0 (slideRight l.length) = slideRight l.length by simp [shiftBy],
        Nat.zero_add] at this
      exact this
    · rw [← hΛ H hH, platForm, platForm, signSum_append,
        show platEnds ((a, (0 : ℤ)) :: cs) = [(a, true), (a, false)] ++ platEnds cs from rfl,
        show (2 : ℕ) = [((a, true) : κ × Bool), (a, false)].length from rfl, signSum_shiftBy,
        permuteBy_shiftBy, hp, hF]
      have e := (slideRight_spec (dirWeight H) (a, true) (a, false) l (r ++ capEnds C)).2
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e ⊢
      rw [e]
      have := sum_dirWeight_pair H a true l
      simp only [Bool.not_true] at this
      rw [this]
      simp [twistSum]
  cases s
  · have e : DeltaTangle.cup l.length false x =
        DeltaTangle.cross l.length true (DeltaTangle.curl l.length 1 (DeltaTangle.cup l.length true x)) :=
      cup_flip (by rw [h.top_eq]; simp [hF]) true
    rw [e]
    have := (main.curl (l := l) (a := a) (e := true) rfl 1).cross (i := l.length) (by simp) true
    rw [swapAt_append] at this
    refine this.congr fun H hH => ?_
    rw [signAt_append]
    simp [dirWeight]
  · exact main

/-- A pair with the directions turned so that its cap is canonical. -/
theorem HasForm.turn (h : HasForm x F C Λ) {l r : List (κ × Bool)} {a b : κ}
    (hF : F = l ++ (a, true) :: (b, false) :: r) :
    ∃ y, DeltaTangle.cap l.length y = DeltaTangle.cap l.length x ∧
      HasForm y (l ++ (b, false) :: (a, true) :: r) C fun H => Λ H + (H a a - H a b) := by
  refine ⟨DeltaTangle.cross l.length true (DeltaTangle.curl l.length 1 x),
    (cap_flip (l := l.map Prod.snd) (s := true) (r := r.map Prod.snd)
      (by simp [h.top_eq, hF]) (by simp)).symm, ?_⟩
  have := (h.curl hF 1).cross (i := l.length) (by simp [hF]) true
  rw [hF, swapAt_append] at this
  refine this.congr fun H hH => ?_
  rw [signAt_append]
  simp [dirWeight]
  ring

/-- The canonical cap of a pair, before the pair slides to the right. -/
private theorem cap_at_end {l r : List (κ × Bool)} {a b : κ} {cs : List (κ × ℤ)}
    {w : List (ℕ × Bool)} (hF : F = l ++ (a, false) :: (b, true) :: r)
    (hp : permuteBy w (platEnds cs) = F ++ capEnds C) :
    let R := shiftBy l.length (slideRight (r ++ capEnds C).length)
    permuteBy (w ++ R) (platEnds cs) = (l ++ r ++ capEnds C) ++ [(a, false), (b, true)] ∧
      DeltaTangle.cap l.length (capTail C.length (act w (platTangle cs))) =
        capTail C.length (DeltaTangle.cap (l ++ r ++ capEnds C).length
          (act (w ++ R) (platTangle cs))) ∧
      ∀ H : κ → κ → ℤ, platForm H (w ++ R) cs = platForm H w cs +
        ((r ++ capEnds C).map fun c => dirWeight H (b, true) c + dirWeight H (a, false) c).sum := by
  intro R
  have hp' : permuteBy w (platEnds cs) =
      l ++ (a, false) :: (b, true) :: ((r ++ capEnds C) ++ []) := by simp [hp, hF]
  refine ⟨?_, ?_, fun H => ?_⟩
  · rw [permuteBy_append, hp', permuteBy_shiftBy,
      (slideRight_spec (fun _ _ => 0) _ _ _ _).1]
    simp
  · rw [cap_capTail (F := F.map Prod.snd) (l := l.map Prod.snd) (s := true)
      (r := r.map Prod.snd) (by simp [hF]) (by simp) (top_word hp)]
    refine congrArg (capTail C.length) ?_
    have := cap_slideRight ((r ++ capEnds C).map Prod.snd) (l.map Prod.snd) true []
      (act w (platTangle cs)) (by simp [top_act_platTangle, hp'])
    simp only [List.length_map] at this
    rw [act_append, ← this]
    congr 1
    simp
  · rw [platForm, platForm, signSum_append, hp', signSum_shiftBy,
      (slideRight_spec (dirWeight H) _ _ _ _).2]
    ring

/-- A cap that closes a component. -/
theorem HasForm.close (h : HasForm x F C Λ) {l r : List (κ × Bool)} {a : κ} {e : Bool}
    (hF : F = l ++ (a, e) :: (a, !e) :: r) :
    HasForm (DeltaTangle.cap l.length x) (l ++ r) (C ++ [a]) Λ := by
  suffices ∀ {y : DeltaTangle} {F : List (κ × Bool)}, HasForm y F C Λ →
      F = l ++ (a, false) :: (a, true) :: r →
      HasForm (DeltaTangle.cap l.length y) (l ++ r) (C ++ [a]) Λ by
    cases e
    · exact this h hF
    · obtain ⟨y, hy, hy'⟩ := h.turn hF
      rw [← hy]
      exact this (hy'.congr fun H _ => by ring) rfl
  clear h hF
  intro y F h hF
  obtain ⟨cs, w, hn, hp, rfl, hΛ⟩ := h
  obtain ⟨hp', hx', hf⟩ := cap_at_end hF hp
  refine ⟨cs, w ++ shiftBy l.length (slideRight (r ++ capEnds C).length), hn, ?_, ?_,
    fun H hH => ?_⟩
  · rw [hp']
    simp [capEnds]
  · rw [hx', List.length_append, List.length_singleton]
    show capTail C.length (DeltaTangle.cap (_ - 2) _) = _
    congr 2
    rw [length_act, top_platTangle, List.length_map, ← length_permuteBy
      (w ++ shiftBy l.length (slideRight (r ++ capEnds C).length)) (platEnds cs), hp']
    simp
    omega
  · rw [hf, hΛ H hH]
    have := sum_dirWeight_pair H a false (r ++ capEnds C)
    simp only [Bool.not_false] at this
    rw [this, add_zero]

/-- A cap that joins two components, which then bear one name. -/
theorem HasForm.join [DecidableEq κ] (h : HasForm x F C Λ) {l r : List (κ × Bool)} {a b : κ}
    {e : Bool} (hF : F = l ++ (a, e) :: (b, !e) :: r) (hab : a ≠ b) :
    ∃ g : κ → κ, g a = g b ∧ (∀ z, g (g z) = g z) ∧ (∀ z, g z = z ∨ z = a ∨ z = b) ∧
      (g a = a ∨ g a = b) ∧
      HasForm (DeltaTangle.cap l.length x) ((l ++ r).map (Prod.map g id)) (C.map g)
        fun H => Λ fun y z => H (g y) (g z) := by
  suffices main : ∀ {a b : κ} {y : DeltaTangle} {F : List (κ × Bool)} {Λ : (κ → κ → ℤ) → ℤ},
      a ≠ b → HasForm y F C Λ → F = l ++ (a, false) :: (b, true) :: r →
      HasForm (DeltaTangle.cap l.length y)
        ((l ++ r).map (Prod.map (fun z => if z = b then a else z) id))
        (C.map fun z => if z = b then a else z)
        fun H => Λ fun u v => H (if u = b then a else u) (if v = b then a else v) by
    cases e
    · refine ⟨fun z => if z = b then a else z, by simp [hab], fun z => ?_, fun z => ?_, ?_,
        main hab h hF⟩
      · by_cases hz : z = b <;> simp [hz, hab]
      · by_cases hz : z = b <;> simp [hz]
      · simp [hab]
    · obtain ⟨y, hy, hy'⟩ := h.turn hF
      refine ⟨fun z => if z = a then b else z, by simp [hab.symm], fun z => ?_, fun z => ?_, ?_, ?_⟩
      · by_cases hz : z = a <;> simp [hz, hab.symm]
      · by_cases hz : z = a <;> simp [hz]
      · simp
      · rw [← hy]
        refine (main hab.symm hy' rfl).congr fun H hH => ?_
        simp [hab.symm]
  clear h hF hab
  intro a b y F Λ hab h hF
  obtain ⟨cs, w, hn, hp, rfl, hΛ⟩ := h
  obtain ⟨hp', hx', hf⟩ := cap_at_end hF hp
  obtain ⟨cs', w', hn', hp2, ha, hf'⟩ := exists_merge hn hab hp'
  refine ⟨cs', w', hn', ?_, ?_, fun H hH => ?_⟩
  · rw [hp2, List.map_append, map_capEnds]
  · rw [hx', List.length_map, ← ha]
  · rw [hf' H hH, hf, hΛ _ fun u v => hH _ _]
    have := sum_dirWeight_pair (fun u v => H (if u = b then a else u) (if v = b then a else v)) a
      false (r ++ capEnds C)
    simp only [Bool.not_false] at this
    rw [List.map_congr_left (g := fun c =>
        dirWeight (fun u v => H (if u = b then a else u) (if v = b then a else v)) (a, true) c +
          dirWeight (fun u v => H (if u = b then a else u) (if v = b then a else v)) (a, false) c)
      (fun c _ => by simp [dirWeight, hab]), this, add_zero]

end DeltaTangle

end FiniteTypeFoundations

end
