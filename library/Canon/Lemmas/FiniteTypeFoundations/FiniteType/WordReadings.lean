/-
Readings of framed, renamed and nested words.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LabelledWord
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CurlWords

/-!
# Readings of framed, renamed and nested words

Readings stay readings between passive strands and under injective renamings of the labels.  An
end that passes pairs of opposite ends of the same labels gains no weight, so pairs are nested and
permuted for free.  The crossings of a power `±1` of the twist cross any two strands twice, and
nested cups and caps with single curls are read with the curls as self crossings.

## Main definitions

* `FiniteTypeFoundations.pairsOf`, `nestOf`: pairs side by side and nested pairs.

## Main results

* `FiniteTypeFoundations.Reads.frame`, `Reads.comap`.
* `FiniteTypeFoundations.hasReading_nest`, `hasReading_perm`, `hasReading_reorient`.
* `FiniteTypeFoundations.reads_signedBraidWord`, `reads_nestedCups`, `reads_nestedCaps`.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab Gen IsPath)

noncomputable section

namespace FiniteTypeFoundations

open DeltaTangle (dirWeight)

variable {κ : Type*} [DecidableEq κ]

/-- A slab read between passive strands. -/
theorem readSlab_frame {L R : List κ} {sl sr : List Bool} (hl : sl.length = L.length)
    {S : Slab RibbonCat.sig} {X Y new new' : List κ} {acc acc' : List (ℤ × κ × κ)}
    (h : readSlab (some (X, new, acc)) S = some (Y, new', acc')) :
    readSlab (some (L ++ (X ++ R), new, acc)) ((S.addRight sr).addLeft sl) =
      some (L ++ (Y ++ R), new', acc') := by
  obtain ⟨le, gen, ri⟩ := S
  have ht : le.length ≤ X.length →
      (L ++ (X ++ R)).drop (sl ++ le).length = X.drop le.length ++ R ∧
        (L ++ (X ++ R)).take (sl ++ le).length = L ++ X.take le.length := fun hle => by
    rw [List.length_append, hl, ← List.drop_drop, List.drop_left,
      List.drop_append_of_le_length hle, List.take_length_add_append,
      List.take_append_of_le_length hle]
    exact ⟨rfl, rfl⟩
  have hd : ∀ a b rest, X.drop le.length = a :: b :: rest →
      (L ++ (X ++ R)).drop (sl ++ le).length = a :: b :: (rest ++ R) ∧
        (L ++ (X ++ R)).take (sl ++ le).length = L ++ X.take le.length := by
    intro a b rest e
    have hle : le.length ≤ X.length := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by omega)] at e
      simp at e
    exact ⟨(ht hle).1.trans (by rw [e]; rfl), (ht hle).2⟩
  cases gen with
  | box g =>
    obtain ⟨p, s, t⟩ := g
    rcases e : X.drop le.length with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp [readSlab, e] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := hd a b rest e
    simp only [readSlab, Slab.addLeft, Slab.addRight, Option.bind_some, e1, e2]
    simp
  | cup s =>
    rcases new with _ | ⟨c, new⟩ <;> simp [readSlab] at h
    obtain ⟨hle, rfl, rfl, rfl⟩ := h
    simp only [readSlab, Slab.addLeft, Slab.addRight, Option.bind_some, (ht hle).1, (ht hle).2]
    rw [if_pos (by simp [hl]; omega)]
    simp
  | cap s =>
    rcases e : X.drop le.length with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
      simp [readSlab, e] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨e1, e2⟩ := hd a a rest e
    simp only [readSlab, Slab.addLeft, Slab.addRight, Option.bind_some, e1, e2]
    simp

namespace Reads

variable {A B : List (κ × Bool)} {new : List κ} {Λ : κ → κ → ℤ} {W : List (Slab RibbonCat.sig)}

/-- A reading between passive strands. -/
theorem frame (l r : List (κ × Bool)) (h : Reads W A B new Λ) :
    Reads (W.map (Slab.addLeft (l.map Prod.snd) ∘ Slab.addRight (r.map Prod.snd)))
      (l ++ (A ++ r)) (l ++ (B ++ r)) new Λ := by
  obtain ⟨hW, h⟩ := h
  refine ⟨?_, fun later acc₀ => ?_⟩
  · rw [← List.map_map]
    simpa using (hW.addRight (r.map Prod.snd)).addLeft (l.map Prod.snd)
  obtain ⟨acc, ha, hΛ⟩ := h later acc₀
  refine ⟨acc, ?_, hΛ⟩
  have key : ∀ (W : List (Slab RibbonCat.sig)) (X nw : List κ) (ac : List (ℤ × κ × κ))
      (Y nw' : List κ) (ac' : List (ℤ × κ × κ)),
      W.foldl readSlab (some (X, nw, ac)) = some (Y, nw', ac') →
      (W.map (Slab.addLeft (l.map Prod.snd) ∘ Slab.addRight (r.map Prod.snd))).foldl readSlab
          (some (l.map Prod.fst ++ (X ++ r.map Prod.fst), nw, ac)) =
        some (l.map Prod.fst ++ (Y ++ r.map Prod.fst), nw', ac') := by
    intro W
    induction W with
    | nil =>
      intro X nw ac Y nw' ac' e
      simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rfl
    | cons S W ih =>
      intro X nw ac Y nw' ac' e
      rw [List.foldl_cons] at e
      rcases hS : readSlab (some (X, nw, ac)) S with _ | ⟨X', nw₁, ac₁⟩
      · rw [hS, readSlab_foldl_none] at e
        simp at e
      · rw [hS] at e
        rw [List.map_cons, List.foldl_cons, Function.comp_apply,
          readSlab_frame (by simp) hS]
        exact ih X' nw₁ ac₁ Y nw' ac' e
  simpa only [List.map_append] using key W _ _ _ _ _ _ ha

/-- A reading with passive strands on the left. -/
theorem addLeft (l : List (κ × Bool)) (h : Reads W A B new Λ) :
    Reads (W.map (Slab.addLeft (l.map Prod.snd))) (l ++ A) (l ++ B) new Λ := by
  have h' := h.frame l []
  simp only [List.append_nil, List.map_nil] at h'
  rwa [List.map_congr_left fun (S : Slab RibbonCat.sig) _ => show
    (Slab.addLeft (l.map Prod.snd) ∘ Slab.addRight ([] : List Bool)) S =
      S.addLeft (l.map Prod.snd) by simp [Slab.addLeft, Slab.addRight]] at h'

/-- A reading with passive strands on the right. -/
theorem addRight (r : List (κ × Bool)) (h : Reads W A B new Λ) :
    Reads (W.map (Slab.addRight (r.map Prod.snd))) (A ++ r) (B ++ r) new Λ := by
  have h' := h.frame [] r
  simp only [List.nil_append, List.map_nil] at h'
  rwa [List.map_congr_left fun (S : Slab RibbonCat.sig) _ => show
    (Slab.addLeft ([] : List Bool) ∘ Slab.addRight (r.map Prod.snd)) S =
      S.addRight (r.map Prod.snd) by simp [Slab.addLeft, Slab.addRight]] at h'

/-- A reading with labels in the range of an injective renaming is one of the old labels. -/
theorem comap {κ' : Type*} [DecidableEq κ'] {e : κ' → κ} (he : Function.Injective e)
    {A' B' : List (κ' × Bool)} {new' : List κ'}
    (h : Reads W (A'.map (Prod.map e id)) (B'.map (Prod.map e id)) (new'.map e) Λ) :
    IsPath (A'.map Prod.snd) W (B'.map Prod.snd) ∧
      ∃ acc, readWord W (A'.map Prod.fst) new' = some (B'.map Prod.fst, [], acc) ∧
        ∀ u v, labelWeight u v acc = Λ (e u) (e v) := by
  obtain ⟨hW, h⟩ := h
  simp only [List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] at hW h
  refine ⟨hW, ?_⟩
  obtain ⟨acc, hacc, hΛ⟩ := h [] []
  let E : List κ' × List κ' × List (ℤ × κ' × κ') → List κ × List κ × List (ℤ × κ × κ) :=
    fun x => (x.1.map e, x.2.1.map e, x.2.2.map fun c => (c.1, e c.2.1, e c.2.2))
  have step : ∀ (st : Option (List κ' × List κ' × List (ℤ × κ' × κ'))) (S : Slab RibbonCat.sig),
      readSlab (st.map E) S = (readSlab st S).map E := by
    rintro (_ | ⟨X, nw, ac⟩) ⟨le, gen, ri⟩
    · rfl
    cases gen with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      rcases e' : X.drop le.length with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
        simp [readSlab, E, e', ← List.map_drop, ← List.map_take]
    | cup s =>
      rcases nw with _ | ⟨c, nw⟩ <;> simp [readSlab, E, ← List.map_drop, ← List.map_take]
    | cap s =>
      rcases e' : X.drop le.length with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
        simp [readSlab, E, e', ← List.map_drop, ← List.map_take, he.eq_iff]
  have fold : ∀ (W : List (Slab RibbonCat.sig))
      (st : Option (List κ' × List κ' × List (ℤ × κ' × κ'))),
      W.foldl readSlab (st.map E) = (W.foldl readSlab st).map E := by
    intro W
    induction W with
    | nil => intro st; rfl
    | cons S W ih => intro st; rw [List.foldl_cons, step, ih, List.foldl_cons]
  have e0 := (fold W (some (A'.map Prod.fst, new', []))).symm
  simp only [Option.map_some, E, List.map_map, Function.comp_def, List.map_nil] at e0
  simp only [List.append_nil] at hacc
  rw [hacc, Option.map_eq_some_iff] at e0
  obtain ⟨⟨Y, nw, ac⟩, hfold, hY⟩ := e0
  simp only [Prod.mk.injEq, List.map_eq_nil_iff] at hY
  obtain ⟨hY, rfl, rfl⟩ := hY
  obtain rfl : Y = B'.map Prod.fst :=
    List.map_injective_iff.2 he (hY.trans (by rw [List.map_map]; rfl))
  refine ⟨ac, hfold, fun u v => ?_⟩
  have := hΛ (e u) (e v)
  simp only [labelWeight, List.map_map, List.map_nil, List.sum_nil, zero_add] at this ⊢
  rw [← this]
  exact congrArg List.sum (List.map_congr_left fun c _ => by simp [labelPair, he.eq_iff])

end Reads

/-- A reading between passive strands. -/
theorem HasReading.frame {A B : List (κ × Bool)} {new : List κ} {Λ : κ → κ → ℤ}
    (l r : List (κ × Bool)) (h : HasReading A B new Λ) :
    HasReading (l ++ (A ++ r)) (l ++ (B ++ r)) new Λ :=
  ⟨_, h.choose_spec.frame l r⟩

/-- An end passes a block, in front of it when `p`. -/
theorem HasReading.pass (p : Bool) (a : κ × Bool) :
    ∀ (l B r : List (κ × Bool)), HasReading (l ++ a :: (B ++ r)) (l ++ (B ++ a :: r)) []
      fun u v => (B.map fun b => (if p then 1 else -1) * dirWeight (labelPair u v) a b).sum
  | l, [], r => (HasReading.refl _).congr fun u v => by simp
  | l, b :: B, r => by
    have h := (HasReading.cross p l a b (B ++ r)).trans
      (by simpa using HasReading.pass p a (l ++ [b]) B r)
    simp only [List.cons_append, List.append_nil] at h ⊢
    exact h.congr fun u v => by simp [Pi.add_apply]

/-- An end passes a block backwards. -/
theorem HasReading.passBack (p : Bool) (a : κ × Bool) :
    ∀ (l B r : List (κ × Bool)), HasReading (l ++ (B ++ a :: r)) (l ++ a :: (B ++ r)) []
      fun u v => (B.map fun b => (if p then 1 else -1) * dirWeight (labelPair u v) b a).sum
  | l, [], r => (HasReading.refl _).congr fun u v => by simp
  | l, b :: B, r => by
    have h := (show HasReading (l ++ b :: (B ++ a :: r)) (l ++ b :: a :: (B ++ r)) [] _ by
      simpa using HasReading.passBack p a (l ++ [b]) B r).trans
        (HasReading.cross p l b a (B ++ r))
    simp only [List.cons_append, List.append_nil] at h ⊢
    exact h.congr fun u v => by
      simp [Int.add_comm]

variable (σ : κ → Bool)

/-- The left legs of pairs with signs `σ`. -/
def endsOf (ms : List κ) : List (κ × Bool) := ms.map fun m => (m, σ m)

/-- The right legs of nested pairs. -/
def coEndsOf (ms : List κ) : List (κ × Bool) := (ms.map fun m => (m, !σ m)).reverse

/-- Nested pairs, the first label outermost. -/
def nestOf (ms : List κ) : List (κ × Bool) := endsOf σ ms ++ coEndsOf σ ms

/-- Pairs side by side. -/
def pairsOf (ms : List κ) : List (κ × Bool) := ms.flatMap fun m => [(m, σ m), (m, !σ m)]

omit [DecidableEq κ] in
theorem map_snd_endsOf (ms : List κ) : (endsOf σ ms).map Prod.snd = ms.map σ := by
  simp [endsOf, Function.comp_def]

omit [DecidableEq κ] in
theorem map_snd_coEndsOf (ms : List κ) : (coEndsOf σ ms).map Prod.snd = rightSigns σ ms := by
  simp [coEndsOf, rightSigns, List.map_reverse, Function.comp_def]

omit [DecidableEq κ] in
theorem nestOf_cons (m : κ) (ms : List κ) :
    nestOf σ (m :: ms) = (m, σ m) :: (nestOf σ ms ++ [(m, !σ m)]) := by
  simp [nestOf, endsOf, coEndsOf]

omit [DecidableEq κ] in
theorem pairsOf_true (ms : List κ) : pairsOf (fun _ : κ => true) ms = pairEnds ms := rfl

omit [DecidableEq κ] in
/-- Nested pairs and pairs side by side have no weight against an end. -/
theorem sum_dirWeight_nestOf (G : κ → κ → ℤ) (a : κ × Bool) (e : ℤ) (ms : List κ) :
    ((nestOf σ ms).map fun b => e * dirWeight G a b).sum = 0 ∧
      ((nestOf σ ms).map fun b => e * dirWeight G b a).sum = 0 ∧
      ((pairsOf σ ms).map fun b => e * dirWeight G a b).sum = 0 := by
  induction ms with
  | nil => simp [nestOf, endsOf, coEndsOf, pairsOf]
  | cons m ms ih =>
    have e1 : dirWeight G a (m, !σ m) = -dirWeight G a (m, σ m) ∧
        dirWeight G (m, !σ m) a = -dirWeight G (m, σ m) a := by
      obtain ⟨a, s⟩ := a
      cases s <;> cases σ m <;> simp [dirWeight]
    refine ⟨?_, ?_, ?_⟩
    · simp only [nestOf_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        List.map_nil, List.sum_nil, ih.1, e1.1]
      ring
    · simp only [nestOf_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        List.map_nil, List.sum_nil, ih.2.1, e1.2]
      ring
    · simp only [pairsOf, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.sum_cons, e1.1]
      simp only [pairsOf] at ih
      rw [ih.2.2]
      ring

/-- **Pairs are nested for free**, and taken apart for free. -/
theorem hasReading_nest (ms : List κ) :
    HasReading (pairsOf σ ms) (nestOf σ ms) [] 0 ∧
      HasReading (nestOf σ ms) (pairsOf σ ms) [] 0 := by
  induction ms with
  | nil => exact ⟨HasReading.refl _, HasReading.refl _⟩
  | cons m ms ih =>
    have h1 := ih.1.frame [(m, σ m), (m, !σ m)] []
    have h2 := HasReading.pass true (m, !σ m) [(m, σ m)] (nestOf σ ms) []
    have h3 := HasReading.passBack true (m, !σ m) [(m, σ m)] (nestOf σ ms) []
    have h4 := ih.2.frame [(m, σ m), (m, !σ m)] []
    simp only [List.append_nil, List.cons_append, List.nil_append, ← nestOf_cons] at h1 h2 h3 h4
    exact ⟨(h1.trans h2).congr fun u v => by
        simp only [Pi.add_apply, Pi.zero_apply, zero_add]
        exact (sum_dirWeight_nestOf σ _ _ _ ms).1,
      (h3.trans h4).congr fun u v => by
        simp only [Pi.add_apply, Pi.zero_apply, add_zero]
        exact (sum_dirWeight_nestOf σ _ _ _ ms).2.1⟩

/-- An end of a nest moves past another nest for free. -/
theorem hasReading_passCoEnds (l : List (κ × Bool)) (xs ys : List κ) (r : List (κ × Bool)) :
    HasReading (l ++ (coEndsOf σ xs ++ (nestOf σ ys ++ r)))
      (l ++ (nestOf σ ys ++ (coEndsOf σ xs ++ r))) [] 0 := by
  generalize coEndsOf σ xs = C
  induction C generalizing l with
  | nil => exact HasReading.refl _
  | cons c C ih =>
    have h1 := ih (l ++ [c])
    have h2 := HasReading.pass true c l (nestOf σ ys) (C ++ r)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1
    exact (h1.trans h2).congr fun u v => by
      simp only [Pi.add_apply, Pi.zero_apply, zero_add]
      exact (sum_dirWeight_nestOf σ _ _ _ ys).1

/-- **Pairs are permuted for free.** -/
theorem hasReading_perm {ms ms' : List κ} (h : ms.Perm ms') :
    HasReading (pairsOf σ ms) (pairsOf σ ms') [] 0 := by
  suffices key : ∀ l, HasReading (l ++ pairsOf σ ms) (l ++ pairsOf σ ms') [] 0 from key []
  induction h with
  | nil => exact fun l => HasReading.refl _
  | cons x _ ih =>
    intro l
    simpa [pairsOf] using ih (l ++ [(x, σ x), (x, !σ x)])
  | swap x y ms =>
    intro l
    have h1 := HasReading.pass true (y, !σ y) (l ++ [(y, σ y)]) (pairsOf σ [x]) (pairsOf σ ms)
    have h2 := HasReading.pass true (y, σ y) l (pairsOf σ [x]) ((y, !σ y) :: pairsOf σ ms)
    simp only [pairsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append] at h1 h2 ⊢
    refine (h1.trans h2).congr fun u v => ?_
    have e := fun a e => (sum_dirWeight_nestOf σ (labelPair u v) a e [x]).2.2
    simp only [pairsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] at e
    simp only [Pi.add_apply, e]
    rfl
  | trans _ _ ih ih' => exact fun l => ((ih l).trans (ih' l)).congr fun u v => by simp

/-- Pairs get other signs by self crossings of the right parities. -/
theorem hasReading_reorient (τ : κ → Bool) (q : κ → ℤ) :
    ∀ {ms : List κ}, (∀ m ∈ ms, (Odd (q m) ↔ σ m ≠ τ m)) →
      HasReading (pairsOf σ ms) (pairsOf τ ms) []
        fun u v => (ms.map fun m => q m * labelPair u v m m).sum
  | [], _ => (HasReading.refl _).congr fun u v => by simp
  | m :: ms, h => by
    have ih := (hasReading_reorient τ q (ms := ms)
      fun x hx => h x (List.mem_cons_of_mem _ hx)).frame [(m, σ m), (m, !σ m)] []
    have h1 := HasReading.self_parity m (q m) [] (pairsOf τ ms) (σ m)
    have e : (σ m ^^ decide (Odd (q m))) = τ m := by
      have := h m List.mem_cons_self
      by_cases hq : Odd (q m)
      · rw [decide_eq_true hq]
        revert this
        cases σ m <;> cases τ m <;> simp [hq]
      · rw [decide_eq_false hq]
        revert this
        cases σ m <;> cases τ m <;> simp [hq]
    rw [e] at h1
    simp only [List.append_nil, List.cons_append, List.nil_append] at ih h1
    exact (ih.trans h1).congr fun u v => by simp; ring

/-- A word and its inverse read two lists of ends to each other with opposite weights. -/
def ReadsBoth (W : List (Slab RibbonCat.sig)) (A B : List (κ × Bool)) (Λ : κ → κ → ℤ) : Prop :=
  Reads W A B [] Λ ∧ Reads (inverseWord W) B A [] (-Λ)

namespace ReadsBoth

variable {A B C : List (κ × Bool)} {Λ Λ' : κ → κ → ℤ} {W W' : List (Slab RibbonCat.sig)}

theorem append (h : ReadsBoth W A B Λ) (h' : ReadsBoth W' B C Λ') :
    ReadsBoth (W ++ W') A C (Λ + Λ') := by
  refine ⟨h.1.append h'.1, ?_⟩
  rw [show inverseWord (W ++ W') = inverseWord W' ++ inverseWord W by simp [inverseWord]]
  exact (h'.2.append h.2).congr fun u v => by simp

theorem congr (h : ReadsBoth W A B Λ) (e : ∀ u v, Λ u v = Λ' u v) : ReadsBoth W A B Λ' :=
  funext₂ e ▸ h

theorem addLeft (l : List (κ × Bool)) (h : ReadsBoth W A B Λ) :
    ReadsBoth (W.map (Slab.addLeft (l.map Prod.snd))) (l ++ A) (l ++ B) Λ := by
  have e : inverseWord (W.map (Slab.addLeft (l.map Prod.snd))) =
      (inverseWord W).map (Slab.addLeft (l.map Prod.snd)) := by
    simp only [inverseWord, List.map_reverse, List.map_map]
    refine congrArg _ (List.map_congr_left fun ⟨le, gen, ri⟩ _ => ?_)
    cases gen <;> rfl
  exact ⟨h.1.addLeft l, e ▸ h.2.addLeft l⟩

end ReadsBoth

/-- A crossing and its opposite. -/
theorem readsBoth_box (p : Bool) (l : List (κ × Bool)) (a b : κ × Bool) (r : List (κ × Bool)) :
    ReadsBoth [⟨l.map Prod.snd, .box (p, a.2, b.2), r.map Prod.snd⟩] (l ++ a :: b :: r)
      (l ++ b :: a :: r)
      fun u v => (if p then 1 else -1) * dirWeight (labelPair u v) a b :=
  ⟨Reads.box p l a b r, (Reads.box (!p) l b a r).congr fun u v => by
    rw [DeltaTangle.dirWeight_symm (labelPair_symm u v) b a]
    cases p <;> simp⟩

theorem readsBoth_nil (A : List (κ × Bool)) : ReadsBoth [] A A 0 :=
  ⟨Reads.nil A, (Reads.nil A).congr fun u v => by simp⟩

/-- The passes of one strand in the twist of a word. -/
theorem readsBoth_passes (a : κ × Bool) : ∀ (l B : List (κ × Bool)),
    ReadsBoth (strandPass true a.2 (l.map Prod.snd) (B.map Prod.snd) [] ++
        blockPass true a.2 (l.map Prod.snd) (B.map Prod.snd) [])
      (l ++ a :: B) (l ++ a :: B)
      fun u v => (B.map fun b => 2 * dirWeight (labelPair u v) a b).sum
  | l, [] => (readsBoth_nil _).congr fun u v => by simp
  | l, b :: B => by
    have ih := readsBoth_passes a (l ++ [b]) B
    have h1 := readsBoth_box true l a b B
    have h2 := readsBoth_box true l b a B
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append] at ih
    have h := (h1.append ih).append h2
    simp only [List.map_cons, strandPass, blockPass, List.cons_append, List.append_nil,
      List.append_assoc, List.nil_append] at h ⊢
    refine h.congr fun u v => ?_
    simp only [Pi.add_apply, if_true, List.sum_cons,
      DeltaTangle.dirWeight_symm (labelPair_symm u v) b a]
    ring

/-- Twice the weight of every two ends of a list. -/
def twiceWeight (G : κ → κ → ℤ) : List (κ × Bool) → ℤ
  | [] => 0
  | a :: B => (B.map fun b => 2 * dirWeight G a b).sum + twiceWeight G B

/-- The crossings of the twist. -/
theorem readsBoth_twistBraidWord : ∀ A : List (κ × Bool),
    ReadsBoth (twistBraidWord (A.map Prod.snd)) A A fun u v => twiceWeight (labelPair u v) A
  | [] => readsBoth_nil _
  | a :: B => (readsBoth_passes a [] B).append ((readsBoth_twistBraidWord B).addLeft [a])

/-- **The crossings of a power `±1` of the twist cross every two strands twice.** -/
theorem reads_signedBraidWord {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (A : List (κ × Bool)) :
    Reads (signedBraidWord ε (A.map Prod.snd)) A A []
      fun u v => ε * twiceWeight (labelPair u v) A := by
  rcases hε with rfl | rfl
  · exact (readsBoth_twistBraidWord A).1.congr fun u v => by simp
  · exact (readsBoth_twistBraidWord A).2.congr fun u v => by simp

/-- A cup or a cap with crossed legs is read with its curls as self crossings. -/
theorem reads_kink (m : κ) (s : Bool) {a : ℤ} (ha : a.natAbs ≤ 1) :
    Reads (kinkCup s a) [] [(m, s), (m, !s)] [m] (fun u v => a * labelPair u v m m) ∧
      Reads (kinkCap s a) [(m, s), (m, !s)] [] [] (fun u v => a * labelPair u v m m) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = -1) with rfl | rfl | rfl
  · refine ⟨(Reads.cup [] [] m s).congr fun u v => by simp, ?_⟩
    have h := Reads.cap [] [] m (!s)
    rw [Bool.not_not] at h
    exact h.congr fun u v => by simp
  all_goals
    constructor
    · refine ((Reads.cup [] [] m (!s)).append (Reads.box _ [] (m, !s) (m, !!s) [])).congr
        (Λ' := _) ?_ |> fun h => (by simpa [kinkCup] using h)
      intro u v
      cases s <;> simp [dirWeight]
    · refine ((Reads.box _ [] (m, s) (m, !s) []).append (Reads.cap [] [] m s)).congr
        (Λ' := _) ?_ |> fun h => (by simpa [kinkCap] using h)
      intro u v
      cases s <;> simp [dirWeight]

/-- Nested cups with curls. -/
theorem reads_nestedCups {a : κ → ℤ} : ∀ {ms : List κ}, (∀ m ∈ ms, (a m).natAbs ≤ 1) →
    Reads (nestedCups σ a ms) [] (nestOf σ ms) ms
      fun u v => (ms.map fun m => a m * labelPair u v m m).sum
  | [], _ => (Reads.nil _).congr fun u v => by simp
  | m :: ms, h => by
    have h1 := (reads_kink m (σ m) (h m List.mem_cons_self)).1
    have h2 := (reads_nestedCups (ms := ms) fun x hx => h x (List.mem_cons_of_mem _ hx)).frame
      [(m, σ m)] [(m, !σ m)]
    simp only [List.nil_append, List.singleton_append, List.map_cons, List.map_nil,
      ← nestOf_cons] at h2
    exact (h1.append h2).congr fun u v => by simp

/-- Nested caps with curls. -/
theorem reads_nestedCaps {a : κ → ℤ} : ∀ {ms : List κ}, (∀ m ∈ ms, (a m).natAbs ≤ 1) →
    Reads (nestedCaps σ a ms) (nestOf σ ms) [] []
      fun u v => (ms.map fun m => a m * labelPair u v m m).sum
  | [], _ => (Reads.nil _).congr fun u v => by simp
  | m :: ms, h => by
    have h1 := (reads_kink m (σ m) (h m List.mem_cons_self)).2
    have h2 := (reads_nestedCaps (ms := ms) fun x hx => h x (List.mem_cons_of_mem _ hx)).frame
      [(m, σ m)] [(m, !σ m)]
    simp only [List.nil_append, List.singleton_append, List.map_cons, List.map_nil,
      ← nestOf_cons] at h2
    exact (h2.append h1).congr fun u v => by simp [add_comm]

end FiniteTypeFoundations

end
