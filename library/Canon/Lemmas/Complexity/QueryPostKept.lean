import Canon.Lemmas.Complexity.QueryPost

/-!
# One query, with a post-processing that sees a word kept from the input

`Complexity.polyTimeTuringReducible_of_query_kept_post` is the form of
`Complexity.polyTimeTuringReducible_of_query_post` for instances that are words of bits and
values that are natural numbers: the query `Q x`, a word `A x` kept from the input and the
post-processing `Post (A x) u` of the kept word and the answer `u` are computed in polynomial
time.
-/

namespace Complexity

/-- **A reduction by one question whose answer is processed together with a word kept from the
input.** Let `Q` send the instances `x` of the first problem, words of bits, to codes of
instances of the second problem, let `A x` be a word of bits, and let `Post (A x) u` be the
binary digits of `g x` when `u` is the answer to the question `Q x`. If `Q`, `A` and `Post`
are computed in polynomial time and the answers have polynomial length, then the problem of
computing `g` is polynomial-time Turing reducible to the second problem. -/
theorem polyTimeTuringReducible_of_query_kept_post {α₂ β₂ Γq Γa : Type} [Fintype Γq]
    [Fintype Γa] {enc₂ : α₂ → List Γq} {out₂ : β₂ → List Γa}
    {f₂ : α₂ → β₂} {g : List Bool → ℕ} {Q : List Bool → List Γq} {A : List Bool → List Bool}
    {Post : List Bool → List Γa → List Bool} (hQ : PolyFun Q) (hA : PolyFun A)
    (hPost : PolyFun fun w : List (Bool ⊕ Γa) =>
      Post (w.filterMap Sum.getLeft?) (w.filterMap Sum.getRight?))
    (B : Polynomial ℕ) (hinst : ∀ x, ∃ a, enc₂ a = Q x)
    (hlen : ∀ x a, enc₂ a = Q x → (out₂ (f₂ a)).length ≤ B.eval x.length)
    (hback : ∀ x a, enc₂ a = Q x → Post (A x) (out₂ (f₂ a)) = Computability.encodeNat (g x)) :
    PolyTimeTuringReducible (fun x : List Bool => x) Computability.encodeNat g enc₂ out₂ f₂ := by
  classical
  -- the letters of the two kinds of a word
  have hl : PolyFun fun w : List (Bool ⊕ Γa) => w.filterMap Sum.getLeft? :=
    (polyFun_flatMap fun c : Bool ⊕ Γa => (Sum.getLeft? c).toList).congr fun w => by
      induction w with
      | nil => rfl
      | cons c w ih => cases c <;> simp [List.filterMap_cons, ih]
  have hr : PolyFun fun w : List (Bool ⊕ Γa) => w.filterMap Sum.getRight? :=
    (polyFun_flatMap fun c : Bool ⊕ Γa => (Sum.getRight? c).toList).congr fun w => by
      induction w with
      | nil => rfl
      | cons c w ih => cases c <;> simp [List.filterMap_cons, ih]
  -- the kept word in place of the input
  have hK : PolyFun fun w : List (Bool ⊕ Γa) =>
      ((A (w.filterMap Sum.getLeft?)).map Sum.inl ++ (w.filterMap Sum.getRight?).map Sum.inr :
        List (Bool ⊕ Γa)) :=
    PolyFunOn.append ((polyFun_map Sum.inl).comp (hA.comp hl)) ((polyFun_map Sum.inr).comp hr)
  have hP : PolyFunOn Set.univ fun w : List (Bool ⊕ Γa) =>
      Post (A (w.filterMap Sum.getLeft?)) (w.filterMap Sum.getRight?) :=
    (hPost.comp hK).congr fun w => by
      simp only [List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr,
        filterMap_getRight?_map_inl, filterMap_getRight?_map_inr, List.append_nil,
        List.nil_append]
  refine polyTimeTuringReducible_of_query_post (enc₁ := fun x : List Bool => x)
    (hQ.polyFunOn Set.univ) hP B (fun _ => Set.mem_univ _) hinst hlen
    (fun _ _ _ => Set.mem_univ _) fun x a ha => ?_
  simp only [List.filterMap_append, filterMap_getLeft?_map_inl, filterMap_getLeft?_map_inr,
    filterMap_getRight?_map_inl, filterMap_getRight?_map_inr, List.append_nil, List.nil_append]
  exact hback x a ha

end Complexity
