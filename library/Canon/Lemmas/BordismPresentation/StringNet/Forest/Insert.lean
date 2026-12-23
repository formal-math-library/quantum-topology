import Canon.Lemmas.BordismPresentation.StringNet.Forest.Unique

/-!
# Pictures of strands alone inside pictures

A picture without node has a strand between neighbouring legs, so it can be inserted into another
picture with other keys at every place.

## Main results

* `LetterPairing.IsForest.exists_adjacent`: a strand between neighbouring legs.
* `LetterPairing.IsForest.insertAt`: insertion of a picture without node.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι} {κ : Type z}

namespace LetterPairing

variable {P : LetterPairing o flip}

namespace IsForest

/-- Without legs a picture without node has the trivial value. -/
theorem eq_id_of_nil (hP : P.IsCyclic) {c : listObj o [] ⟶ listObj o []}
    (hF : P.IsForest ([] : List (ι × κ)) (𝟙 _) [] [] c) : c = 𝟙 _ := by
  rcases hF.exists_turn hP with ⟨U, V, hnl, -, g, g', rfl⟩ |
    ⟨a, k, M, L₀, L₁, c₀, U, V, -, -, hM, hl, -⟩
  · simp only [List.nil_eq, List.append_eq_nil_iff] at hnl
    obtain ⟨rfl, rfl⟩ := hnl
    simp [turn_nil]
  · simp only [List.nil_eq, List.append_eq_nil_iff] at hl
    simp [hl] at hM

/-- Strands alone have one between neighbouring legs. -/
theorem exists_adjacent (hP : P.IsCyclic) :
    ∀ (n : ℕ) {m : List (ι × κ)} {L : List ι} {d : listObj o [] ⟶ listObj o L},
      m.length ≤ n → P.IsForest ([] : List (ι × κ)) (𝟙 _) m L d → m ≠ [] →
      ∃ (A B : List (ι × κ)) (a : ι) (k : κ)
        (d₀ : listObj o [] ⟶ listObj o ((A ++ B).map Prod.fst))
        (e : (A ++ B).map Prod.fst = A.map Prod.fst ++ ([] ++ B.map Prod.fst))
        (e' : L = A.map Prod.fst ++ ([flip a, a] ++ B.map Prod.fst)),
        m = A ++ (flip a, k) :: (a, k) :: B ∧ k ∉ (A ++ B).map Prod.snd ∧
        P.IsForest ([] : List (ι × κ)) (𝟙 _) (A ++ B) ((A ++ B).map Prod.fst) d₀ ∧
        d = d₀ ≫ inWord (A.map Prod.fst) (B.map Prod.fst) e e' (P.unit a) := by
  intro n
  induction n with
  | zero =>
    intro m L d hlen _ hm
    exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)) hm
  | succ n ih =>
    intro m L d hlen hF hm
    rcases hF.exists_turn hP with ⟨U, V, hnl, rfl, -⟩ |
      ⟨a, k, M, L₀, L₁, c₀, U, V, hc₀, hk, hM, rfl, q, q', g, g', rfl⟩
    · simp only [List.nil_eq, List.append_eq_nil_iff] at hnl
      simp [hnl] at hm
    · obtain rfl := hc₀.letters_eq
      rcases U with _ | ⟨x, _ | ⟨y, U⟩⟩
      · obtain rfl : V = (flip a, k) :: (a, k) :: M := hM.symm
        refine ⟨[], M, a, k, c₀, q, by simpa using g', by simp, by simpa using hk, hc₀, ?_⟩
        simp only [List.map_nil, turn_nil, List.nil_append, Category.assoc, inWord_comp_castIso]
      · simp only [List.singleton_append, List.cons.injEq] at hM
        obtain ⟨rfl, rfl⟩ := hM
        rcases M with _ | ⟨x, M⟩
        · obtain rfl := eq_id_of_nil hP hc₀
          refine ⟨[], [], flip a, k, 𝟙 _, rfl, by simpa [P.flip_flip] using g',
              by simp [P.flip_flip],
            by simp, node, ?_⟩
          simp only [List.map_cons, List.map_nil, Category.id_comp]
          exact P.turn_unit a q q' g g' (by simpa [P.flip_flip] using g')
        · have hne : x :: M ≠ [] := List.cons_ne_nil x M
          generalize x :: M = M' at *
          obtain ⟨A, B, a', k', d₀, e, e', rfl, hk', hd₀, rfl⟩ :=
            ih (by simp at hlen ⊢; omega) hc₀ hne
          have hkAB : k ∉ (A ++ B).map Prod.snd ∧ k ≠ k' := by
            simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hk ⊢
            tauto
          have h1 := (hd₀.pair a k (L' := [] ++ ([flip a, a] ++ (A ++ B).map Prod.fst)) rfl rfl
            hkAB.1).turn (U := [(flip a, k)]) (V := (a, k) :: (A ++ B))
            (L' := (((a, k) :: A) ++ (B ++ [(flip a, k)])).map Prod.fst) (by simp) (by simp)
          refine ⟨(a, k) :: A, B ++ [(flip a, k)], a', k',
            P.turn [flip a] ((a, k) :: (A ++ B) |>.map Prod.fst) (by simp) (by simp)
              (d₀ ≫ inWord (L' := [] ++ ([flip a, a] ++ (A ++ B).map Prod.fst)) []
                ((A ++ B).map Prod.fst) rfl rfl (P.unit a)),
            by simp, by simpa using g', by simp, ?_, h1.congr (by simp) rfl (by simp), ?_⟩
          · have := hkAB.2
            simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hk' ⊢
            rintro ((h | h) | h | h) <;> tauto
          · rw [← P.turn_comp (U := [flip a])
              (V' := ((a, k) :: (A ++ (flip a', k') :: (a', k') :: B)).map Prod.fst)
              (A := [flip a, a] ++ A.map Prod.fst) (W := B.map Prod.fst) (M := L₁)
              (k := by simp) (k' := by simp [q']) (e := g) (e' := g') (eA := by simp)
              (eB := by simp) (lV := by simp) (lV' := by simp)]
            congr 1
            rw [Category.assoc, Category.assoc]
            congr 1
            rw [inWord_swap' (U := []) (M := A.map Prod.fst) (eU := by simp) (eW := by simp)]
            refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
              (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [q']
      · simp only [List.cons_append, List.cons.injEq] at hM
        obtain ⟨rfl, rfl, rfl⟩ := hM
        have h₀ : (U ++ V).map Prod.fst = U.map Prod.fst ++ V.map Prod.fst := List.map_append
        have h₂ : L = V.map Prod.fst ++ ([flip a, a] ++ U.map Prod.fst) := by simpa using g'
        have hc := turn_unit_front hP a (L := (V ++ U).map Prod.fst) q q' h₀
          (by simpa using g) h₂ List.map_append (by simp) h₂ c₀
        refine ⟨V, U, a, k, _, _, h₂, rfl, ?_, hc₀.turn h₀ List.map_append, hc⟩
        simp only [List.map_append, List.mem_append] at hk ⊢
        tauto

variable {nl : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)}

/-- A picture of strands alone with other keys inserted anywhere. -/
theorem insertAt (hP : P.IsCyclic) :
    ∀ (n : ℕ) {A B m : List (ι × κ)} {L L' M : List ι} {c : listObj o [] ⟶ listObj o L}
      {d : listObj o [] ⟶ listObj o M},
      m.length ≤ n → P.IsForest nl f (A ++ B) L c →
      P.IsForest ([] : List (ι × κ)) (𝟙 _) m M d →
      (∀ k ∈ m.map Prod.snd, k ∉ (A ++ B).map Prod.snd) →
      ∀ (h : L = A.map Prod.fst ++ ([] ++ B.map Prod.fst))
        (h' : L' = A.map Prod.fst ++ (M ++ B.map Prod.fst)),
        P.IsForest nl f (A ++ m ++ B) L'
          (c ≫ inWord (A.map Prod.fst) (B.map Prod.fst) h h' d) := by
  intro n
  induction n with
  | zero =>
    intro A B m L L' M c d hlen hc hd _ h h'
    obtain rfl : m = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    obtain rfl := hd.letters_eq
    obtain rfl := eq_id_of_nil hP hd
    exact hc.congr (by simp) (h.trans h'.symm) (congrArg (c ≫ ·) (inWord_id _ _ h h').symm)
  | succ n ih =>
    intro A B m L L' M c d hlen hc hd hdisj h h'
    by_cases hm : m = []
    · subst hm
      exact ih (Nat.zero_le _) hc hd hdisj h h'
    obtain ⟨A', B', a, k, d₀, e, e', rfl, hk, hd₀, rfl⟩ := exists_adjacent hP _ le_rfl hd hm
    have hlt : (A' ++ B').length ≤ n := by
      simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    have h1 := ih hlt hc hd₀ (fun i hi => hdisj i (by simp at hi ⊢; tauto))
      (L' := (A ++ (A' ++ B') ++ B).map Prod.fst) h (by simp)
    have hk' : k ∉ ((A ++ A') ++ (B' ++ B)).map Prod.snd := by
      have := hdisj k (by simp)
      simp only [List.map_append, List.mem_append] at this hk ⊢
      tauto
    refine ((h1.congr (l' := (A ++ A') ++ (B' ++ B)) (by simp) rfl rfl).pairAt hP a hk' (L' := L')
      (by simp) (by simpa [e'] using h')).congr (by simp) rfl ?_
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
    rw [inWord_of_comp, inWord_nest]
    congr 1
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp

end IsForest

end LetterPairing

end BordismPresentation.StringNets
