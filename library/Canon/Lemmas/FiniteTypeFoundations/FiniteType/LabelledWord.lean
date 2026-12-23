/-
Labelled words of slabs between labelled and signed ends.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LabelledWrithe

/-!
# Labelled words of slabs

A list of labelled and signed ends can be read to another with given labels for the cups and given
crossing weights when some word of slabs between their signs does so.  Such readings compose, and
crossings, cups and caps are examples.  By pure words of crossings two ends cross, with signs, any
even number of times, and two neighbouring strands of one label cross themselves any number of
times.

## Main definitions

* `FiniteTypeFoundations.Reads`, `HasReading`, `pairEnds`.

## Main results

* `FiniteTypeFoundations.exists_permuteBy_eq_self`: a pure word of crossings of two ends.
* `FiniteTypeFoundations.HasReading.self`, `hasReading_cups`, `hasReading_caps`, `hasReading_pure`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {κ : Type*}

/-- A pure word of crossings makes two ends cross, with signs, any even number of times. -/
theorem exists_permuteBy_eq_self {α : Type*} {L : List α} {x y : α} (hx : x ∈ L) (hy : y ∈ L)
    (hne : x ≠ y) (c : ℤ) :
    ∃ w : List (ℕ × Bool), permuteBy w L = L ∧
      ∀ G : α → α → ℤ, (∀ a b, G a b = G b a) → signSum G w L = 2 * c * G x y := by
  have twist : ∀ (a b : α) (r : List α) (p : Bool) (n : ℕ),
      permuteBy (List.replicate (2 * n) (0, p)) (a :: b :: r) = a :: b :: r ∧
        ∀ G : α → α → ℤ, (∀ a b, G a b = G b a) →
          signSum G (List.replicate (2 * n) (0, p)) (a :: b :: r) =
            2 * n * ((if p then 1 else -1) * G a b) := by
    intro a b r p n
    induction n with
    | zero => exact ⟨rfl, fun G _ => by simp [signSum]⟩
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, List.replicate_add]
      refine ⟨by rw [permuteBy_append]; exact ih.1, fun G hG => ?_⟩
      rw [signSum_append, show permuteBy (List.replicate 2 (0, p)) (a :: b :: r) = a :: b :: r
        from rfl, ih.2 G hG]
      cases p <;> simp [signSum, signAt, swapAt, List.replicate, hG b a] <;> ring
  have apart : ∀ (m l r : List α) (a b : α), ∃ w : List (ℕ × Bool),
      permuteBy w (l ++ a :: (m ++ b :: r)) = l ++ a :: (m ++ b :: r) ∧
        ∀ G : α → α → ℤ, (∀ a b, G a b = G b a) →
          signSum G w (l ++ a :: (m ++ b :: r)) = 2 * c * G a b := by
    intro m
    induction m with
    | nil =>
      intro l r a b
      obtain ⟨h1, h2⟩ := twist a b r (decide (0 ≤ c)) c.natAbs
      refine ⟨shiftBy l.length (List.replicate (2 * c.natAbs) (0, decide (0 ≤ c))),
        by rw [List.nil_append, permuteBy_shiftBy, h1], fun G hG => ?_⟩
      rw [List.nil_append, signSum_shiftBy, h2 G hG]
      rcases le_or_gt 0 c with h | h
      · rw [Int.natAbs_of_nonneg h]
        simp [h]
      · rw [Int.ofNat_natAbs_of_nonpos h.le]
        simp [not_le.2 h]
    | cons z m ih =>
      intro l r a b
      obtain ⟨w, h1, h2⟩ := ih (l ++ [z]) r a b
      have e1 : swapAt l.length (l ++ a :: (z :: m ++ b :: r)) =
          (l ++ [z]) ++ a :: (m ++ b :: r) := by
        simp [swapAt_append]
      refine ⟨(l.length, true) :: (w ++ [(l.length, false)]), ?_, fun G hG => ?_⟩
      · show permuteBy (w ++ [(l.length, false)]) (swapAt _ _) = _
        rw [e1, permuteBy_append, h1]
        simp [permuteBy, swapAt_append]
      · rw [signSum, e1, signSum_append, h2 G hG, h1]
        simp [signSum, signAt_append, hG z a]
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
    obtain ⟨w, h1, h2⟩ := apart l₂ l₁ r y x
    have e : (l₁ ++ y :: l₂) ++ x :: r = l₁ ++ y :: (l₂ ++ x :: r) := by simp
    rw [e]
    exact ⟨w, h1, fun G hG => by rw [h2 G hG, hG y x]⟩
  · obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ((List.mem_cons.1 h).resolve_left hne.symm)
    exact apart r₁ l r₂ x y

variable [DecidableEq κ]

theorem labelPair_symm (u v a b : κ) : labelPair u v a b = labelPair u v b a := by
  simp only [labelPair]
  exact if_congr ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩
    rfl rfl

/-- The word of slabs `W` between the signs of two lists of ends reads the labels of the first
list, with the labels `new` for the cups, to those of the second, and its crossings have the
weights `Λ`. -/
def Reads (W : List (Slab RibbonCat.sig)) (A B : List (κ × Bool)) (new : List κ)
    (Λ : κ → κ → ℤ) : Prop :=
  IsPath (A.map Prod.snd) W (B.map Prod.snd) ∧
    ∀ (later : List κ) (acc₀ : List (ℤ × κ × κ)), ∃ acc,
      W.foldl readSlab (some (A.map Prod.fst, new ++ later, acc₀)) =
          some (B.map Prod.fst, later, acc) ∧
        ∀ u v, labelWeight u v acc = labelWeight u v acc₀ + Λ u v

/-- Some word of slabs reads the first list of ends to the second. -/
def HasReading (A B : List (κ × Bool)) (new : List κ) (Λ : κ → κ → ℤ) : Prop :=
  ∃ W : List (Slab RibbonCat.sig), Reads W A B new Λ

namespace Reads

theorem nil (A : List (κ × Bool)) : Reads [] A A [] 0 :=
  ⟨rfl, fun _ acc => ⟨acc, rfl, fun u v => by simp⟩⟩

theorem append {A B C : List (κ × Bool)} {new new' : List κ} {Λ Λ' : κ → κ → ℤ}
    {W W' : List (Slab RibbonCat.sig)} (h : Reads W A B new Λ) (h' : Reads W' B C new' Λ') :
    Reads (W ++ W') A C (new ++ new') (Λ + Λ') := by
  obtain ⟨hW, h⟩ := h
  obtain ⟨hW', h'⟩ := h'
  refine ⟨hW.append hW', fun later acc₀ => ?_⟩
  obtain ⟨a, ha, hΛ⟩ := h (new' ++ later) acc₀
  obtain ⟨a', ha', hΛ'⟩ := h' later a
  exact ⟨a', by rw [List.foldl_append, List.append_assoc, ha, ha'],
    fun u v => by rw [hΛ', hΛ, Pi.add_apply, Pi.add_apply, add_assoc]⟩

theorem congr {A B : List (κ × Bool)} {new : List κ} {Λ Λ' : κ → κ → ℤ}
    {W : List (Slab RibbonCat.sig)} (h : Reads W A B new Λ) (e : ∀ u v, Λ u v = Λ' u v) :
    Reads W A B new Λ' :=
  funext₂ e ▸ h

theorem box (p : Bool) (l : List (κ × Bool)) (a b : κ × Bool) (r : List (κ × Bool)) :
    Reads [⟨l.map Prod.snd, .box (p, a.2, b.2), r.map Prod.snd⟩] (l ++ a :: b :: r)
      (l ++ b :: a :: r) []
      fun u v => (if p then 1 else -1) * DeltaTangle.dirWeight (labelPair u v) a b := by
  refine ⟨⟨by simp [Slab.src, Autonomous.WordCat.Gen.dom],
      by simp [IsPath, Slab.tgt, Autonomous.WordCat.Gen.cod]⟩, fun later acc₀ => ?_⟩
  refine ⟨((if p then 1 else -1) * (if a.2 = b.2 then 1 else -1), a.1, b.1) :: acc₀, ?_,
    fun u v => ?_⟩
  · simp [readSlab]
  · simp only [labelWeight, List.map_cons, List.sum_cons, DeltaTangle.dirWeight]
    split_ifs <;> ring

theorem cup (l r : List (κ × Bool)) (u : κ) (s : Bool) :
    Reads [⟨l.map Prod.snd, .cup s, r.map Prod.snd⟩] (l ++ r) (l ++ (u, s) :: (u, !s) :: r)
      [u] 0 :=
  ⟨⟨by simp [Slab.src, Autonomous.WordCat.Gen.dom],
      by simp [IsPath, Slab.tgt, Autonomous.WordCat.Gen.cod]⟩,
    fun later acc₀ => ⟨acc₀, by simp [readSlab], fun u v => by simp⟩⟩

theorem cap (l r : List (κ × Bool)) (u : κ) (s : Bool) :
    Reads [⟨l.map Prod.snd, .cap s, r.map Prod.snd⟩] (l ++ (u, !s) :: (u, s) :: r) (l ++ r) [] 0 :=
  ⟨⟨by simp [Slab.src, Autonomous.WordCat.Gen.dom],
      by simp [IsPath, Slab.tgt, Autonomous.WordCat.Gen.cod]⟩,
    fun later acc₀ => ⟨acc₀, by simp [readSlab], fun u v => by simp⟩⟩

end Reads

namespace HasReading

theorem refl (A : List (κ × Bool)) : HasReading A A [] 0 := ⟨[], Reads.nil A⟩

theorem trans {A B C : List (κ × Bool)} {new new' : List κ} {Λ Λ' : κ → κ → ℤ}
    (h : HasReading A B new Λ) (h' : HasReading B C new' Λ') :
    HasReading A C (new ++ new') (Λ + Λ') := by
  obtain ⟨W, h⟩ := h
  obtain ⟨W', h'⟩ := h'
  exact ⟨W ++ W', h.append h'⟩

theorem congr {A B : List (κ × Bool)} {new : List κ} {Λ Λ' : κ → κ → ℤ}
    (h : HasReading A B new Λ) (e : ∀ u v, Λ u v = Λ' u v) : HasReading A B new Λ' :=
  funext₂ e ▸ h

theorem cross (p : Bool) (l : List (κ × Bool)) (a b : κ × Bool) (r : List (κ × Bool)) :
    HasReading (l ++ a :: b :: r) (l ++ b :: a :: r) []
      fun u v => (if p then 1 else -1) * DeltaTangle.dirWeight (labelPair u v) a b :=
  ⟨_, Reads.box p l a b r⟩

theorem cup (l r : List (κ × Bool)) (u : κ) (s : Bool) :
    HasReading (l ++ r) (l ++ (u, s) :: (u, !s) :: r) [u] 0 :=
  ⟨_, Reads.cup l r u s⟩

theorem cap (l r : List (κ × Bool)) (u : κ) (s : Bool) :
    HasReading (l ++ (u, !s) :: (u, s) :: r) (l ++ r) [] 0 :=
  ⟨_, Reads.cap l r u s⟩

/-- A word of crossings at positions. -/
theorem word (w : List (ℕ × Bool)) (L : List (κ × Bool)) :
    HasReading L (permuteBy w L) []
      fun u v => signSum (DeltaTangle.dirWeight (labelPair u v)) w L := by
  induction w generalizing L with
  | nil => exact HasReading.refl L
  | cons c w ih =>
    rcases le_or_gt L.length (c.1 + 1) with h | h
    · show HasReading L (permuteBy w (swapAt c.1 L)) [] _
      rw [swapAt_of_le _ _ h]
      exact (ih L).congr fun u v => by
        rw [signSum, signAt_of_le _ _ _ h, swapAt_of_le _ _ h, zero_add]
    · obtain ⟨l, a, b, r, rfl, hl⟩ : ∃ l a b r, L = l ++ a :: b :: r ∧ l.length = c.1 :=
        ⟨L.take c.1, L[c.1], L[c.1 + 1], L.drop (c.1 + 2),
          by rw [List.getElem_cons_drop, List.getElem_cons_drop, List.take_append_drop],
          by simp; omega⟩
      show HasReading _ (permuteBy w (swapAt c.1 _)) [] _
      rw [← hl, swapAt_append]
      exact ((HasReading.cross c.2 l a b r).trans (ih _)).congr fun u v => by
        rw [signSum, ← hl, signAt_append, swapAt_append]
        rfl

/-- Two neighbouring strands of one label and opposite signs cross themselves any number of
times; their signs are exchanged when the number is odd. -/
theorem self_parity (u : κ) (q : ℤ) :
    ∀ (l r : List (κ × Bool)) (s : Bool),
      HasReading (l ++ (u, s) :: (u, !s) :: r)
        (l ++ (u, s ^^ decide (Odd q)) :: (u, !(s ^^ decide (Odd q))) :: r) []
        fun a b => q * labelPair a b u u := by
  have step : ∀ (p : Bool) (q : ℤ), (∀ (l r : List (κ × Bool)) (s : Bool),
      HasReading (l ++ (u, s) :: (u, !s) :: r)
        (l ++ (u, s ^^ decide (Odd q)) :: (u, !(s ^^ decide (Odd q))) :: r) []
        fun a b => q * labelPair a b u u) →
      ∀ (l r : List (κ × Bool)) (s : Bool),
        HasReading (l ++ (u, s) :: (u, !s) :: r)
          (l ++ (u, !(s ^^ decide (Odd q))) :: (u, s ^^ decide (Odd q)) :: r) []
          fun a b => (q + if p then -1 else 1) * labelPair a b u u := fun p q he l r s =>
    ((he l r s).trans (HasReading.cross p l (u, _) (u, _) r)).congr fun a b => by
      simp [DeltaTangle.dirWeight]
      split_ifs <;> ring
  have odd : ∀ (s : Bool) (q d : ℤ), (d = 1 ∨ d = -1) →
      (s ^^ decide (Odd (q + d))) = !(s ^^ decide (Odd q)) := by
    intro s q d hd
    have h : Odd (q + d) ↔ ¬Odd q := by
      rcases hd with rfl | rfl <;> simp only [Int.odd_iff] <;> omega
    rw [decide_eq_decide.2 h, decide_not, Bool.xor_not]
  induction q using Int.induction_on with
  | zero =>
    intro l r s
    simpa using (HasReading.refl _).congr fun a b => by simp
  | succ i ih =>
    intro l r s
    rw [odd s i 1 (Or.inl rfl), Bool.not_not]
    exact step false i ih l r s
  | pred i ih =>
    intro l r s
    rw [sub_eq_add_neg, odd s (-i) (-1) (Or.inr rfl), Bool.not_not]
    exact step true (-i) ih l r s

/-- Two neighbouring strands of one label and opposite signs cross themselves any number of
times; their signs are then exchanged or kept, whatever they are. -/
theorem self (u : κ) (q : ℤ) :
    ∃ e : Bool, ∀ (l r : List (κ × Bool)) (s : Bool),
      HasReading (l ++ (u, s) :: (u, !s) :: r) (l ++ (u, s ^^ e) :: (u, !(s ^^ e)) :: r) []
        fun a b => q * labelPair a b u u :=
  ⟨_, self_parity u q⟩

end HasReading

/-- Two ends for each label, the first signed downwards. -/
def pairEnds (ms : List κ) : List (κ × Bool) := ms.flatMap fun m => [(m, true), (m, false)]

omit [DecidableEq κ] in
theorem mem_pairEnds {ms : List κ} {m : κ} (s : Bool) (h : m ∈ ms) : (m, s) ∈ pairEnds ms :=
  List.mem_flatMap.2 ⟨m, h, by cases s <;> simp⟩

/-- Cups for a list of labels, each crossing itself a given number of times. -/
theorem hasReading_cups (q : κ → ℤ) (ms : List κ) (r : List (κ × Bool)) :
    HasReading r (pairEnds ms ++ r) ms.reverse
      fun a b => (ms.map fun m => q m * labelPair a b m m).sum := by
  induction ms with
  | nil => exact HasReading.refl r
  | cons m ms ih =>
    obtain ⟨e, he⟩ := HasReading.self m (q m)
    have h := (ih.trans (HasReading.cup [] _ m (!e))).trans (he [] _ (!e))
    have e1 : ((!e) ^^ e) = true := by cases e <;> rfl
    simp only [e1, List.nil_append, List.append_nil, Bool.not_true] at h
    rw [List.reverse_cons]
    exact h.congr fun a b => by simp; ring

/-- Caps for a list of labels, each crossing itself a given number of times before. -/
theorem hasReading_caps (q : κ → ℤ) (l : List (κ × Bool)) (ms : List κ) (r : List (κ × Bool)) :
    HasReading (l ++ (pairEnds ms ++ r)) (l ++ r) []
      fun a b => (ms.map fun m => q m * labelPair a b m m).sum := by
  induction ms with
  | nil => exact HasReading.refl _
  | cons m ms ih =>
    obtain ⟨e, he⟩ := HasReading.self m (q m)
    have h1 := he l (pairEnds ms ++ r) true
    have e1 : (true ^^ e) = !e := by cases e <;> rfl
    rw [e1, Bool.not_not] at h1
    have h := (h1.trans (HasReading.cap l _ m e)).trans ih
    exact h.congr fun a b => by simp

/-- **Pure crossings realise any weights between labels that have ends in the list.** -/
theorem hasReading_pure [Fintype κ] (L : List (κ × Bool)) (rep : κ → Bool) {M : κ → κ → ℤ}
    (hM : ∀ u v, M u v = M v u) (hmem : ∀ u v, u ≠ v → M u v ≠ 0 → (u, rep u) ∈ L) :
    HasReading L L [] fun u v => if u = v then 0 else 2 * M u v := by
  let ord := Fintype.equivFin κ
  have hpairs : ∀ ps : List (κ × κ), (∀ p ∈ ps, p.1 ≠ p.2) →
      HasReading L L [] fun u v => (ps.map fun p => 2 * M p.1 p.2 * labelPair u v p.1 p.2).sum := by
    intro ps
    induction ps with
    | nil => exact fun _ => (HasReading.refl _).congr fun u v => by simp
    | cons p ps ih =>
      intro hp
      have hne := hp p List.mem_cons_self
      have ih := ih fun q hq => hp q (List.mem_cons_of_mem _ hq)
      by_cases h0 : M p.1 p.2 = 0
      · exact ih.congr fun u v => by simp [h0]
      obtain ⟨w, hw, hG⟩ := exists_permuteBy_eq_self (hmem _ _ hne h0)
        (hmem _ _ hne.symm (hM p.1 p.2 ▸ h0)) (fun e => hne (congrArg Prod.fst e))
        (if rep p.1 = rep p.2 then M p.1 p.2 else -M p.1 p.2)
      have h := HasReading.word w L
      rw [hw] at h
      refine (h.trans ih).congr fun u v => ?_
      rw [Pi.add_apply, Pi.add_apply, hG _ (DeltaTangle.dirWeight_symm (labelPair_symm u v)),
        List.map_cons, List.sum_cons]
      by_cases hr : rep p.1 = rep p.2 <;> simp [DeltaTangle.dirWeight, hr]
  let ps := (Finset.univ.filter fun p : κ × κ => ord p.1 < ord p.2).toList
  refine (hpairs ps fun p hp e => ?_).congr fun u v => ?_
  · simp [ps, e] at hp
  rw [Finset.sum_map_toList, Finset.sum_filter]
  rcases eq_or_ne u v with rfl | h
  · rw [if_pos rfl]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [labelPair]
    rintro hlt e1 e2
    exact absurd hlt (by rw [e1, e2]; exact lt_irrefl _)
  · rw [if_neg h]
    rcases lt_or_gt_of_ne (ord.injective.ne h) with hlt | hlt
    · rw [Finset.sum_eq_single (u, v) (fun p _ hp => ?_) (by simp)]
      · simp [hlt, labelPair]
      · simp only [labelPair, ite_eq_right_iff]
        intro hp'
        rw [if_neg]
        · ring
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact hp (Prod.ext e1 e2)
        · rw [e1, e2] at hp'; exact lt_asymm hlt hp'
    · rw [Finset.sum_eq_single (v, u) (fun p _ hp => ?_) (by simp)]
      · simp [hlt, labelPair, hM v u]
      · simp only [labelPair, ite_eq_right_iff]
        intro hp'
        rw [if_neg]
        · ring
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · rw [e1, e2] at hp'; exact lt_asymm hlt hp'
        · exact hp (Prod.ext e1 e2)

end FiniteTypeFoundations

end
