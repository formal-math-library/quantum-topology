import Canon.Lemmas.JonesCounting.QueryReducible

/-!
# Reductions by questions to a problem whose instances are written in bits

`Complexity.QueryReducible` speaks of questions that are words over Mathlib's machine alphabet.
A problem whose instances are written as words of bits, such as a problem on multigraphs given
by `Graph.edgeListCode`, is met by writing every bit as the letter `Γ'.bit` of that alphabet.
This file carries a reduction by such questions to the problem itself: the oracle machine
writes the questions, strips them to words of bits and asks those.

* `Complexity.filterMap_bitLetter`: a list of words over the machine alphabet, a separator
  before each word, is stripped to the words of their bits letter by letter.
* `Complexity.QueryReducible.polyTimeTuringReducible_of_map_bit`: a function computed by
  questions to a problem, the codes of its instances read as words over the machine alphabet,
  is polynomial-time Turing reducible to the problem.
* `Complexity.sharpPHard_of_queryReducible_map_bit`: such a problem is #P-hard when every
  function of #P is computed by questions to it.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The letter that a letter of a list of words over the machine alphabet, a separator before
each word, leaves in the list of the words of their bits: the separators and the bits stay,
the other letters go. -/
def bitLetter : Option Γ' → Option (Option Bool)
  | none => some none
  | some (Γ'.bit b) => some (some b)
  | some _ => none

/-- A list of words over the machine alphabet, a separator before each word, is stripped letter
by letter to the list of the words of their bits. -/
theorem filterMap_bitLetter (L : List (List Γ')) :
    (L.flatMap fun q => none :: q.map some).filterMap bitLetter =
      (L.map fun q => q.flatMap letterBits).flatMap fun q => none :: q.map some := by
  have hword : ∀ q : List Γ', (q.map some).filterMap bitLetter =
      (q.flatMap letterBits).map some := by
    intro q
    induction q with
    | nil => rfl
    | cons x q ih =>
      rw [List.map_cons, List.flatMap_cons, List.map_append, ← ih]
      cases x <;> rfl
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, List.map_cons, List.flatMap_cons,
      List.filterMap_cons_some (f := bitLetter) (a := none) (b := none) rfl, hword,
      List.cons_append]

/-- The word of bits of a word of bits written over the machine alphabet is the word. -/
theorem flatMap_letterBits_map_bit (w : List Bool) : (w.map Γ'.bit).flatMap letterBits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

variable {α β : Type} {g : List Bool → ℕ} {enc : α → List Bool} {out : β → List Γ'} {f : α → β}

/-- **Questions to a problem written in bits.** Let the instances `a` of a function problem be
written as words of bits `enc a`. A function computed by questions to the problem, the code of
an instance being read as the word `(enc a).map Γ'.bit` over the machine alphabet, is
polynomial-time Turing reducible to the problem with the codes `enc`: the oracle machine asks
the words of bits of the questions. -/
theorem QueryReducible.polyTimeTuringReducible_of_map_bit
    (h : QueryReducible g (fun a => (enc a).map Γ'.bit) out f) :
    PolyTimeTuringReducible (fun x : List Bool => x) encodeNat g enc out f := by
  obtain ⟨Q, P, B, hQ, hP, hinst, hlen, hback⟩ := h
  obtain ⟨G, hG, hG'⟩ := hQ
  obtain ⟨H, hH, hH'⟩ := hP
  -- a question is the word over the machine alphabet of its word of bits
  have hmem : ∀ x, ∀ q ∈ Q x, (q.flatMap letterBits).map Γ'.bit = q := by
    intro x q hq
    obtain ⟨a, rfl⟩ := hinst x q hq
    rw [flatMap_letterBits_map_bit]
  have hQx : ∀ x (l : List α), l.map enc = (Q x).map (fun q => q.flatMap letterBits) →
      l.map (fun a => (enc a).map Γ'.bit) = Q x := by
    intro x l hl
    have h₁ : (l.map enc).map (List.map Γ'.bit) =
        ((Q x).map fun q => q.flatMap letterBits).map (List.map Γ'.bit) := by rw [hl]
    rw [List.map_map, List.map_map] at h₁
    refine h₁.trans ((List.map_congr_left fun q hq => ?_).trans (List.map_id _))
    exact hmem x q hq
  -- the questions in bits, a separator before each
  have hF : PolyFunOn Set.univ fun x : List Bool =>
      ((Q x).map fun q => q.flatMap letterBits).flatMap fun q => none :: q.map some := by
    have h₁ : PolyFunOn Set.univ fun x : List Bool => G (PCode.enc x) :=
      hG.comp (polyFun_enc_list_bool.polyFunOn _) fun x _ => ⟨x, rfl⟩
    have h₂ : PolyFun (List.filterMap unnestLetter) := polyFun_filterMap _
    have h₃ : PolyFun (List.filterMap bitLetter) := polyFun_filterMap _
    exact (h₃.comp_polyFunOn (h₂.comp_polyFunOn h₁)).congr fun x _ => by
      rw [hG', filterMap_unnestLetter_enc, filterMap_bitLetter]
  -- the computation on the input and the answers
  have hPost : PolyFunOn {w : List (Bool ⊕ Option Γ') | ∃ (x : List Bool) (L : List (List Γ')),
      w = x.map Sum.inl ++ (L.flatMap fun u => none :: u.map some).map Sum.inr}
      fun w => H (w.flatMap nestLetter) :=
    hH.comp ((polyFun_flatMap nestLetter).polyFunOn _) (by
      rintro _ ⟨x, L, rfl⟩
      exact ⟨(x, L), (flatMap_nestLetter x L).symm⟩)
  have e : ∀ l : List α, (l.flatMap fun b => none :: (out (f b)).map some) =
      (l.map fun b => out (f b)).flatMap fun u => none :: u.map some := fun l => by
    rw [List.flatMap_map]
  refine polyTimeTuringReducible_of_queryList_post (enc₁ := fun x : List Bool => x)
    (Q := fun x => (Q x).map fun q => q.flatMap letterBits) hF hPost B
    (fun _ => Set.mem_univ _) (fun x q' hq' => ?_) (fun x b hb => ?_)
    (fun x l _ => ⟨x, l.map fun b => out (f b), by rw [e]⟩) fun x l hl => ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨a, rfl⟩ := hinst x q hq
    exact ⟨a, (flatMap_letterBits_map_bit _).symm⟩
  · obtain ⟨q, hq, e'⟩ := List.mem_map.1 hb
    refine hlen x b ?_
    have h₁ := hmem x q hq
    rw [e'] at h₁
    change (enc b).map Γ'.bit ∈ Q x
    rw [h₁]
    exact hq
  · rw [e, flatMap_nestLetter, hH', hback x l (hQx x l hl)]
    exact (encodeNat_eq_bits _).symm

/-- A problem whose instances are written in bits is #P-hard when every function of #P is
computed by questions to it, the code of an instance being read as a word over the machine
alphabet. -/
theorem sharpPHard_of_queryReducible_map_bit
    (h : ∀ g : List Bool → ℕ, SharpP g → QueryReducible g (fun a => (enc a).map Γ'.bit) out f) :
    SharpPHard enc out f :=
  fun g hg => (h g hg).polyTimeTuringReducible_of_map_bit

end Complexity
