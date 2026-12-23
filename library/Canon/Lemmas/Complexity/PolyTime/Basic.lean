import Canon.Lemmas.Complexity.PolyFun.Append
import Canon.Lemmas.Complexity.PolyFun.Iterate
import Canon.Lemmas.TM2.Multiplier

/-!
# Functions between coded types computed in polynomial time

A type with a code (`Complexity.PCode`) writes each of its values as a word over a finite
alphabet. A function `f : α → β` between two such types is computed in polynomial time
(`Complexity.PolyTime f`) when one stack machine sends the code of every `a` to the code of
`f a` within a number of steps polynomial in the length of the code of `a`.

This file gives the codes of the basic types (one letter for the values of a finite type, marked
concatenation for pairs, a separator for options and lists, binary digits for natural
numbers) and the first closure properties: identity, constants, composition, pairs and
their projections, functions computed by a machine on words, and the choice between finitely
many functions by a value of a finite type.
-/

namespace Complexity

/-- A code for the values of a type: an alphabet with finitely many letters and decidable
equality, and an injective map sending each value to a word. -/
class PCode (α : Type) where
  /-- The alphabet of the code. -/
  Letter : Type
  /-- The alphabet is finite. -/
  fintypeLetter : Fintype Letter
  /-- Equality of letters is decidable. -/
  decEqLetter : DecidableEq Letter
  /-- The word that writes a value. -/
  enc : α → List Letter
  /-- Different values are written by different words. -/
  enc_injective : Function.Injective enc

namespace PCode

/-- The alphabet of a code is finite. -/
instance instFintypeLetter (α : Type) [PCode α] : Fintype (Letter α) :=
  fintypeLetter

/-- Equality of the letters of a code is decidable. -/
instance instDecidableEqLetter (α : Type) [PCode α] : DecidableEq (Letter α) :=
  decEqLetter

/-- The size of a value: the length of its code. -/
def size {α : Type} [PCode α] (a : α) : ℕ :=
  (enc a).length

/-- The code of a finite type: each value is one letter. -/
abbrev ofFintype (α : Type) [Fintype α] [DecidableEq α] : PCode α where
  Letter := α
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc a := [a]
  enc_injective _ _ h := List.head_eq_of_cons_eq h

/-- The code of a type that embeds into a coded type. -/
abbrev ofInjective {α β : Type} [PCode β] (e : α → β) (he : Function.Injective e) : PCode α where
  Letter := Letter β
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc a := enc (e a)
  enc_injective _ _ h := he (enc_injective h)

/-- The one value of `Unit` is written by the empty word. -/
instance instUnit : PCode Unit where
  Letter := Empty
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc _ := []
  enc_injective _ _ _ := rfl

/-- A truth value is one letter. -/
instance instBool : PCode Bool :=
  ofFintype Bool

/-- A number below `n` is one letter. -/
instance instFin (n : ℕ) : PCode (Fin n) :=
  ofFintype (Fin n)

/-- A pair is written by the code of its first component, marked `Sum.inl`, followed by the code
of its second component, marked `Sum.inr`. -/
instance instProd (α β : Type) [PCode α] [PCode β] : PCode (α × β) where
  Letter := Letter α ⊕ Letter β
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc p := (enc p.1).map Sum.inl ++ (enc p.2).map Sum.inr
  enc_injective p p' h := by
    have h₁ := congrArg (List.filterMap Sum.getLeft?) h
    have h₂ := congrArg (List.filterMap Sum.getRight?) h
    simp only [List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr,
      filterMap_getRight?_map_inl, filterMap_getRight?_map_inr, List.append_nil,
      List.nil_append] at h₁ h₂
    exact Prod.ext (enc_injective h₁) (enc_injective h₂)

/-- The absent value is written by the empty word, a present value by a separator followed by
its code. -/
instance instOption (α : Type) [PCode α] : PCode (Option α) where
  Letter := Option (Letter α)
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc
    | none => []
    | some a => none :: (enc a).map some
  enc_injective := by
    rintro (_ | a) (_ | a') h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (enc_injective
        (List.map_injective_iff.2 (Option.some_injective _) (List.tail_eq_of_cons_eq h)))

/-- The word that writes a list: for each member in turn, a separator followed by the code of
the member. -/
def encList {α : Type} [PCode α] (l : List α) : List (Option (Letter α)) :=
  l.flatMap fun a => none :: (enc a).map some

/-- The code of the empty list is the empty word. -/
@[simp]
theorem encList_nil {α : Type} [PCode α] : encList ([] : List α) = [] :=
  rfl

/-- The code of a list begins with a separator and the code of its first member. -/
@[simp]
theorem encList_cons {α : Type} [PCode α] (a : α) (l : List α) :
    encList (a :: l) = none :: ((enc a).map some ++ encList l) :=
  rfl

/-- The code of a concatenation is the concatenation of the codes. -/
@[simp]
theorem encList_append {α : Type} [PCode α] (l l' : List α) :
    encList (l ++ l') = encList l ++ encList l' :=
  List.flatMap_append

/-- Two words of letters and a word that starts with a separator or is empty: if the letters
followed by the rest agree, the letters agree and the rests agree. -/
theorem map_some_append_inj {A : Type} {u u' : List A} {v v' : List (Option A)}
    (hvn : ∀ a, v.head? ≠ some (some a)) (hvn' : ∀ a, v'.head? ≠ some (some a))
    (h : u.map some ++ v = u'.map some ++ v') : u = u' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => exact ⟨rfl, h⟩
    | cons a u' =>
      have : v.head? = some (some a) := by rw [List.map_nil, List.nil_append] at h; rw [h]; rfl
      exact absurd this (hvn a)
  | cons a u ih =>
    cases u' with
    | nil =>
      have : v'.head? = some (some a) := by rw [List.map_nil, List.nil_append] at h; rw [← h]; rfl
      exact absurd this (hvn' a)
    | cons a' u' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, hv⟩ := ih h
      exact ⟨rfl, hv⟩

/-- The code of a list does not start with a letter of a member. -/
theorem head?_encList_ne {α : Type} [PCode α] (l : List α) (x : Letter α) :
    (encList l).head? ≠ some (some x) := by
  cases l with
  | nil => simp
  | cons a l => simp

/-- Different lists are written by different words. -/
theorem encList_injective {α : Type} [PCode α] : Function.Injective (encList (α := α)) := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons a l' => cases h
  | cons a l ih =>
    cases l' with
    | nil => cases h
    | cons a' l' =>
      simp only [encList_cons, List.cons.injEq, true_and] at h
      obtain ⟨h₁, h₂⟩ := map_some_append_inj (head?_encList_ne l)
        (head?_encList_ne l') h
      rw [enc_injective h₁, ih h₂]

/-- A list is written member by member, a separator before the code of each member. -/
instance instList (α : Type) [PCode α] : PCode (List α) where
  Letter := Option (Letter α)
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc := encList
  enc_injective := encList_injective

/-- A natural number is written by its binary digits, the lowest first, without a zero at the
high end. -/
instance instNat : PCode ℕ where
  Letter := Bool
  fintypeLetter := inferInstance
  decEqLetter := inferInstance
  enc := Nat.bits
  enc_injective := Function.LeftInverse.injective TM2.bitsVal_bits

end PCode

open PCode

variable {α β γ δ : Type} [PCode α] [PCode β] [PCode γ] [PCode δ]

/-- The function `f` between coded types is computed in polynomial time: some word function,
computed by a stack machine in polynomial time on the codes of the values of the source, sends
the code of every `a` to the code of `f a`. -/
@[fun_prop]
def PolyTime (f : α → β) : Prop :=
  ∃ g : List (Letter α) → List (Letter β),
    PolyFunOn (Set.range enc) g ∧ ∀ a, g (enc a) = enc (f a)

/-- A function is computed in polynomial time exactly when one machine writes the code of each
value `f a` on the code of `a` within polynomially many steps. -/
theorem polyTime_iff {f : α → β} :
    PolyTime f ↔ ∃ (M : Turing.TM2ComputableAux (Letter α) (Letter β)) (p : Polynomial ℕ),
      ∀ a, OutputsWithin M (enc a) (enc (f a)) (p.eval (enc a).length) := by
  constructor
  · rintro ⟨g, ⟨M, p, hM⟩, hg⟩
    exact ⟨M, p, fun a => hg a ▸ hM _ ⟨a, rfl⟩⟩
  · intro h
    obtain ⟨g, hg, hP⟩ := exists_polyFunOn_range (enc := enc) (val := fun a => enc (f a)) h
    exact ⟨g, hP, hg⟩

/-- A word function computed in polynomial time on the codes that sends the code of every `a` to
the code of `f a` shows that `f` is computed in polynomial time. -/
theorem PolyTime.of_polyFunOn {f : α → β} {g : List (Letter α) → List (Letter β)}
    (hg : PolyFunOn (Set.range enc) g) (h : ∀ a, g (enc a) = enc (f a)) : PolyTime f :=
  ⟨g, hg, h⟩

/-- A word function computed in polynomial time on all words that sends the code of every `a` to
the code of `f a` shows that `f` is computed in polynomial time. -/
theorem PolyTime.of_polyFun {f : α → β} {g : List (Letter α) → List (Letter β)}
    (hg : PolyFun g) (h : ∀ a, g (enc a) = enc (f a)) : PolyTime f :=
  ⟨g, hg.polyFunOn _, h⟩

/-- Two functions with the same values are computed by the same machines. -/
theorem PolyTime.congr {f g : α → β} (hf : PolyTime f) (h : ∀ a, f a = g a) : PolyTime g := by
  obtain rfl : f = g := funext h
  exact hf

/-- The values of a function computed in polynomial time have polynomial size. -/
theorem PolyTime.size_le {f : α → β} (hf : PolyTime f) :
    ∃ q : Polynomial ℕ, ∀ a, size (f a) ≤ q.eval (size a) := by
  obtain ⟨g, hg, h⟩ := hf
  obtain ⟨q, hq⟩ := hg.length_le
  exact ⟨q, fun a => by simpa [size, h] using hq _ ⟨a, rfl⟩⟩

/-- The identity is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_id : PolyTime fun a : α => a :=
  PolyTime.of_polyFun (polyFun_map fun x => x) fun _ => List.map_id _

/-- Constant functions are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_const (b : β) : PolyTime fun _ : α => b :=
  PolyTime.of_polyFun (polyFun_const (enc b)) fun _ => rfl

/-- The composite of two functions computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.comp {f : β → γ} {g : α → β} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f (g a) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  refine ⟨fun w => F (G w), hF.comp hG ?_, fun a => by simp only [hG', hF']⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨g a, (hG' a).symm⟩

/-- The pair of two functions computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.prodMk {f : α → β} {g : α → γ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => (f a, g a) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨G, hG, hG'⟩ := hg
  refine ⟨fun w => (F w).map Sum.inl ++ (G w).map Sum.inr,
    ((polyFun_map Sum.inl).comp_polyFunOn hF).append ((polyFun_map Sum.inr).comp_polyFunOn hG),
    fun a => by simp only [hF', hG']; rfl⟩

/-- The code of a pair without the letters of its second component. -/
theorem filterMap_getLeft?_enc_prod (p : α × β) :
    (enc p).filterMap Sum.getLeft? = enc p.1 := by
  change ((enc p.1).map Sum.inl ++ (enc p.2).map Sum.inr).filterMap Sum.getLeft? = _
  rw [List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr,
    List.append_nil]

/-- The code of a pair without the letters of its first component. -/
theorem filterMap_getRight?_enc_prod (p : α × β) :
    (enc p).filterMap Sum.getRight? = enc p.2 := by
  change ((enc p.1).map Sum.inl ++ (enc p.2).map Sum.inr).filterMap Sum.getRight? = _
  rw [List.filterMap_append, filterMap_getRight?_map_inl, filterMap_getRight?_map_inr,
    List.nil_append]

/-- Keeping the letters on which a partial map of letters is defined is computed in linear
time. -/
theorem polyFun_filterMap {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (f : A → Option B) : PolyFun (List.filterMap f) :=
  (polyFun_flatMap fun a => (f a).toList).congr fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons, ih, List.filterMap_cons]
      cases f a <;> rfl

/-- The first projection is computed in polynomial time. -/
theorem PolyTime.fst' : PolyTime (Prod.fst : α × β → α) :=
  PolyTime.of_polyFun (polyFun_filterMap Sum.getLeft?) filterMap_getLeft?_enc_prod

/-- The second projection is computed in polynomial time. -/
theorem PolyTime.snd' : PolyTime (Prod.snd : α × β → β) :=
  PolyTime.of_polyFun (polyFun_filterMap Sum.getRight?) filterMap_getRight?_enc_prod

/-- The first component of a pair computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fst {f : α → β × γ} (hf : PolyTime f) : PolyTime fun a => (f a).1 :=
  PolyTime.fst'.comp hf

/-- The second component of a pair computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.snd {f : α → β × γ} (hf : PolyTime f) : PolyTime fun a => (f a).2 :=
  PolyTime.snd'.comp hf

end Complexity
