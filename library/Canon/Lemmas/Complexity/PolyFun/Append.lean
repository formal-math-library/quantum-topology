import Canon.Lemmas.Complexity.PolyFun.Forward
import Canon.Lemmas.TM2.PairMachine

/-!
# The concatenation of two values computed in polynomial time

If two word functions `f` and `g` are computed by stack machines in polynomial time on a set
`D` of words, so is `w ↦ f w ++ g w` (`Complexity.PolyFunOn.append`). One machine is applied to
a part of a word at a time (`Complexity.PolyFunOn.part`, from
`Canon.Lemmas.TM2.PairMachine`): the input is doubled, each letter twice with two marks; `g` is
applied to the letters with the second mark, the marks are exchanged, `f` is applied to the
copy of the input, and the marks are removed.
-/

namespace Complexity

open Turing

variable {A B : Type}

/-- A function computed in polynomial time, applied to a part of a word over a sum of two
alphabets: the letters of the first alphabet `C` are kept, the function is applied to the mirror
image of the letters of the second alphabet; the value is the mirror image of the value of the
function, followed by the mirror image of the letters of `C`. -/
theorem PolyFunOn.part (C : Type) [Fintype C] [Fintype B] {E : Set (List A)}
    {h : List A → List B} (hh : PolyFunOn E h) :
    PolyFunOn {v : List (C ⊕ A) | (v.filterMap Sum.getRight?).reverse ∈ E} fun v =>
      ((h (v.filterMap Sum.getRight?).reverse).map Sum.inr).reverse ++
        ((v.filterMap Sum.getLeft?).map Sum.inl).reverse := by
  obtain ⟨q, hq⟩ := hh.length_le
  obtain ⟨M, p, hM⟩ := hh
  have : Fintype (M.tm.Γ M.tm.k₁) := Fintype.ofEquiv B M.outputAlphabet.symm
  refine ⟨M.part C, Polynomial.X + q + 2 + p, fun v hv => ?_⟩
  have r := TM2ComputableAux.part_outputsInTime M C (hM _ hv)
  refine OutputsWithin.of_le r ?_
  have hlen : (v.filterMap Sum.getRight?).reverse.length ≤ v.length := by
    rw [List.length_reverse]
    exact List.length_filterMap_le _ _
  have h₁ := (hq _ hv).trans (q.eval_mono_nat hlen)
  have h₂ := p.eval_mono_nat hlen
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  simp only at h₁ h₂
  omega

/-- The word in which each letter of `w` stands twice, with the first and with the second
mark. -/
def doubleWord (w : List A) : List (A ⊕ A) :=
  w.flatMap fun a => [Sum.inl a, Sum.inr a]

/-- The letters with the first mark of a doubled word. -/
theorem filterMap_getLeft?_doubleWord (w : List A) :
    (doubleWord w).filterMap Sum.getLeft? = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (a :: ·) ih

/-- The letters with the second mark of a doubled word. -/
theorem filterMap_getRight?_doubleWord (w : List A) :
    (doubleWord w).filterMap Sum.getRight? = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (a :: ·) ih

/-- A word whose letters all carry the first mark has no letter with the second mark. -/
theorem filterMap_getRight?_map_inl (l : List A) :
    (l.map (Sum.inl : A → A ⊕ B)).filterMap Sum.getRight? = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- The letters of a word whose letters all carry the second mark. -/
theorem filterMap_getRight?_map_inr (l : List B) :
    (l.map (Sum.inr : B → A ⊕ B)).filterMap Sum.getRight? = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- The letters of a word whose letters all carry the first mark. -/
theorem filterMap_getLeft?_map_inl (l : List A) :
    (l.map (Sum.inl : A → A ⊕ B)).filterMap Sum.getLeft? = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- A word whose letters all carry the second mark has no letter with the first mark. -/
theorem filterMap_getLeft?_map_inr (l : List B) :
    (l.map (Sum.inr : B → A ⊕ B)).filterMap Sum.getLeft? = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- The concatenation of the values of two functions computed in polynomial time is computed in
polynomial time. -/
theorem PolyFunOn.append {Γ₀ Γ₁ : Type} [Fintype Γ₁] {D : Set (List Γ₀)}
    {f g : List Γ₀ → List Γ₁} (hf : PolyFunOn D f) (hg : PolyFunOn D g) :
    PolyFunOn D fun w => f w ++ g w := by
  classical
  obtain ⟨Mf, -, -⟩ := id hf
  have : Fintype Γ₀ := @Fintype.ofEquiv _ _ Mf.tm.Γk₀Fin Mf.inputAlphabet
  -- without letters to write, both values are empty
  rcases isEmpty_or_nonempty Γ₁ with h₁ | h₁
  · refine ((polyFun_const (Γ₀ := Γ₀) ([] : List Γ₁)).polyFunOn D).congr fun w _ => ?_
    exact Subsingleton.elim _ _
  -- without letters to read, the empty word is the only word
  rcases isEmpty_or_nonempty Γ₀ with h₀ | h₀
  · refine ((polyFun_const (Γ₀ := Γ₀) (f [] ++ g [])).polyFunOn D).congr fun w _ => ?_
    rw [Subsingleton.elim w []]
  have : Inhabited Γ₀ := ⟨Classical.choice h₀⟩
  have : Inhabited Γ₁ := ⟨Classical.choice h₁⟩
  -- `g` on the mirror image of a word, and the mirror image of `f`
  have hg' : PolyFunOn {x : List Γ₀ | x.reverse ∈ D} fun x => g x.reverse :=
    hg.comp (polyFun_reverse.polyFunOn _) fun x hx => hx
  have hf' : PolyFunOn D fun x => (f x).reverse := polyFun_reverse.comp_polyFunOn hf
  -- each of them applied to the letters with the second mark
  have e₁ := hg'.part Γ₀
  have e₂ := hf'.part Γ₁
  have hdbl : PolyFun (doubleWord : List Γ₀ → List (Γ₀ ⊕ Γ₀)) :=
    polyFun_flatMap fun a => [Sum.inl a, Sum.inr a]
  have hswap : PolyFun (List.map (Sum.swap : Γ₀ ⊕ Γ₁ → Γ₁ ⊕ Γ₀)) := polyFun_map _
  have hjoin : PolyFun (List.map (Sum.elim id id : Γ₁ ⊕ Γ₁ → Γ₁)) := polyFun_map _
  have c₁ := e₁.comp (hdbl.polyFunOn D) fun w hw => by
    simpa [filterMap_getRight?_doubleWord] using hw
  have key : ∀ w, ((((g ((doubleWord w).filterMap Sum.getRight?).reverse.reverse).map
      (Sum.inr : Γ₁ → Γ₀ ⊕ Γ₁)).reverse ++ (((doubleWord w).filterMap Sum.getLeft?).map
      (Sum.inl : Γ₀ → Γ₀ ⊕ Γ₁)).reverse).map Sum.swap) =
      ((g w).reverse.map Sum.inl ++ w.reverse.map Sum.inr : List (Γ₁ ⊕ Γ₀)) := by
    intro w
    simp [filterMap_getRight?_doubleWord, filterMap_getLeft?_doubleWord, List.map_reverse,
      Function.comp_def]
  have c₂ := e₂.comp (hswap.comp_polyFunOn c₁) fun w hw => by
    change ((List.filterMap Sum.getRight? _).reverse) ∈ D
    rw [key w, List.filterMap_append, filterMap_getRight?_map_inl, filterMap_getRight?_map_inr,
      List.nil_append, List.reverse_reverse]
    exact hw
  refine (hjoin.comp_polyFunOn c₂).congr fun w _ => ?_
  rw [key w, List.filterMap_append, filterMap_getRight?_map_inl, filterMap_getRight?_map_inr,
    List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr]
  simp [List.map_reverse]

end Complexity
