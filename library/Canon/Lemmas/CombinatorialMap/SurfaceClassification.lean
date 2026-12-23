import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.FaceWordMoves

/-!
# The moves join all decompositions of a closed surface

The classification of closed oriented surfaces for combinatorial maps: a connected map is joined
by moves M1, M2 and their inverses to the map with one face whose boundary word is a product of
`g` handles, or to the segment on the sphere. As the moves keep the Euler characteristic, two
connected maps of one genus are joined.

## Main results

* `CombinatorialMapB.exists_normalWord`: the normal form of a word with one face.
* `CombinatorialMapB.joined_of_hasGenus`: maps of one genus are joined.
-/

universe u

open Equiv

namespace CombinatorialMapB

variable {W : List (List Letter.{u})} {l : List Letter.{u}}

/-- The boundary word of a product of handles. -/
def handleWord (hs : List (Letter.{u} × Letter.{u})) : List Letter.{u} :=
  hs.flatMap fun h => [h.1, h.2, -h.1, -h.2]

/-- The word of handles, one handle at a time. -/
theorem handleWord_cons (h : Letter.{u} × Letter.{u}) (hs : List (Letter.{u} × Letter.{u})) :
    handleWord (h :: hs) = h.1 :: h.2 :: -h.1 :: -h.2 :: handleWord hs :=
  rfl

/-- With a letter the word of handles contains its inverse. -/
theorem neg_mem_handleWord {hs : List (Letter.{u} × Letter.{u})} {a : Letter.{u}}
    (h : a ∈ handleWord hs) : -a ∈ handleWord hs := by
  induction hs with
  | nil => simp [handleWord] at h
  | cons p hs ih =>
    simp only [handleWord_cons, List.mem_cons] at h ⊢
    rcases h with rfl | rfl | rfl | rfl | h
    iterate 4 simp only [neg_neg, true_or, or_true]
    exact Or.inr (Or.inr (Or.inr (Or.inr (ih h))))

/-- In a list that is closed under a change of sign and has no letter twice, some letter stands
next to its negative or two edges are interlaced. -/
theorem exists_spur_or_interlaced (U : List Letter.{u}) (hne : U ≠ []) (hn : U.Nodup)
    (hc : ∀ a ∈ U, -a ∈ U) :
    (∃ P S a, U = P ++ a :: -a :: S) ∨
      ∃ a b P Q R S₂ S₃, U = S₂ ++ WordJoined.interlacedWord a b P Q R S₃ := by
  induction hk : U.length using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    obtain ⟨a, U', rfl⟩ := List.exists_cons_of_ne_nil hne
    have ha : -a ∈ U' := (List.mem_cons.1 (hc a (List.mem_cons_self ..))).resolve_left
      (Letter.neg_ne a)
    obtain ⟨M, N, rfl⟩ := List.append_of_mem ha
    rcases M with _ | ⟨m, M⟩
    · exact Or.inl ⟨[], N, a, rfl⟩
    by_cases hM : ∀ b ∈ m :: M, -b ∈ m :: M
    · have hn' : (m :: M).Nodup := (List.nodup_append.1 (List.nodup_cons.1 hn).2).1
      have hlt : (m :: M).length < k := by
        rw [← hk]
        simp only [List.length_cons, List.length_append]
        omega
      rcases ih (m :: M).length hlt (m :: M) (List.cons_ne_nil _ _) hn' hM rfl with
        ⟨P, S, b, h⟩ | ⟨b, c, P, Q, R, S₂, S₃, h⟩
      · exact Or.inl ⟨a :: P, S ++ -a :: N, b, by rw [h]; simp⟩
      · exact Or.inr ⟨b, c, P, Q, R, a :: S₂, S₃ ++ -a :: N, by
          rw [h]; simp [WordJoined.interlacedWord]⟩
    · simp only [not_forall] at hM
      obtain ⟨b, hb, hb'⟩ := hM
      have hbN : -b ∈ N := by
        have h := hc b (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
        simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append] at hn
        simp only [List.mem_cons, List.mem_append] at h hb hb'
        rcases h with h | h | h | h
        · rw [neg_eq_iff_eq_neg] at h
          exact absurd h (hn.2.2.2 b hb (-a) (Or.inl rfl))
        · exact absurd h hb'
        · exact absurd (neg_injective h ▸ (Or.inl hb)) hn.1
        · exact h
      obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hb
      obtain ⟨R, S, rfl⟩ := List.append_of_mem hbN
      exact Or.inr ⟨a, b, P, Q, R, [], S, by
        rw [hPQ]; simp [WordJoined.interlacedWord]⟩

/-- The normal form: a word with one face is joined to a product of handles or to the segment. -/
theorem exists_normalWord (U : List Letter.{u}) (hs : List (Letter.{u} × Letter.{u}))
    (hW : IsWord [handleWord hs ++ U]) (hne : handleWord hs ++ U ≠ []) :
    (∃ hs', hs' ≠ [] ∧ WordJoined [handleWord hs ++ U] [handleWord hs']) ∨
      ∃ a, WordJoined [handleWord hs ++ U] [[a, -a]] := by
  induction hk : U.length using Nat.strong_induction_on generalizing U hs with
  | _ k ih =>
    by_cases hU : U = []
    · subst hU
      rw [List.append_nil] at hW hne ⊢
      exact Or.inl ⟨hs, fun h => hne (by rw [h]; rfl), WordJoined.refl hW⟩
    have hn := hW.nodup
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nodup_append] at hn
    have hc : ∀ a ∈ U, -a ∈ U := fun a ha => by
      have h := hW.neg_mem a (by simp [ha])
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at h
      refine h.resolve_left fun h => ?_
      exact hn.2.2 a (neg_neg a ▸ neg_mem_handleWord h) a ha rfl
    rcases exists_spur_or_interlaced U hU hn.2.1 hc with
      ⟨P, S, a, rfl⟩ | ⟨a, b, P, Q, R, S₂, S₃, rfl⟩
    · by_cases hrest : S ++ (handleWord hs ++ P) = []
      · simp only [List.append_eq_nil_iff] at hrest
        refine Or.inr ⟨a, ?_⟩
        rw [hrest.1, hrest.2.1, hrest.2.2] at hW ⊢
        exact WordJoined.refl hW
      have e1 := WordJoined.rotate_single hW hne (m := a :: -a :: (S ++ (handleWord hs ++ P)))
        (by simpa using (List.isRotated_append (l := handleWord hs ++ P) (l' := a :: -a :: S)))
      have e2 := WordJoined.spur e1.isWord_right hrest
      have e3 := WordJoined.rotate_single e2.isWord_right hrest
        (m := handleWord hs ++ (P ++ S))
        (by simpa using (List.isRotated_append (l := S) (l' := handleWord hs ++ P)))
      have e := e1.trans (e2.trans e3)
      have hne' : handleWord hs ++ (P ++ S) ≠ [] := fun h => hrest (by
        simp only [List.append_eq_nil_iff] at h ⊢
        exact ⟨h.2.2, h.1, h.2.1⟩)
      rcases ih (P ++ S).length (by rw [← hk]; simp) _ hs e.isWord_right hne' rfl with
        ⟨hs', h1, h2⟩ | ⟨c, h2⟩
      · exact Or.inl ⟨hs', h1, e.trans h2⟩
      · exact Or.inr ⟨c, e.trans h2⟩
    · have e1 := WordJoined.rotate_single hW hne
        (m := WordJoined.interlacedWord a b P Q R (S₃ ++ (handleWord hs ++ S₂)))
        (by simpa [WordJoined.interlacedWord] using
          (List.isRotated_append (l := handleWord hs ++ S₂)
            (l' := WordJoined.interlacedWord a b P Q R S₃)))
      obtain ⟨x, y, e2⟩ := WordJoined.handle e1.isWord_right
      have hsplit : P ++ (S₃ ++ (handleWord hs ++ S₂)) ++ R ++ Q =
          (P ++ S₃) ++ (handleWord hs ++ (S₂ ++ R ++ Q)) := by simp
      rw [hsplit] at e2
      obtain ⟨x', y', e3⟩ := WordJoined.float e2.isWord_right
      have e4 : WordJoined [x' :: y' :: -x' :: -y' :: ((handleWord hs ++ (S₂ ++ R ++ Q)) ++
          (P ++ S₃))] [handleWord ((x', y') :: hs) ++ ((S₂ ++ R ++ Q) ++ (P ++ S₃))] := by
        have h : [x' :: y' :: -x' :: -y' :: ((handleWord hs ++ (S₂ ++ R ++ Q)) ++ (P ++ S₃))] =
            [handleWord ((x', y') :: hs) ++ ((S₂ ++ R ++ Q) ++ (P ++ S₃))] := by
          simp [handleWord_cons]
        rw [← h]
        exact WordJoined.refl e3.isWord_right
      have e := e1.trans (e2.trans (e3.trans e4))
      rcases ih ((S₂ ++ R ++ Q) ++ (P ++ S₃)).length
          (by rw [← hk]; simp [WordJoined.interlacedWord]; omega) _ _ e.isWord_right
          (by simp [handleWord_cons]) rfl with ⟨hs', h1, h2⟩ | ⟨c, h2⟩
      · exact Or.inl ⟨hs', h1, e.trans h2⟩
      · exact Or.inr ⟨c, e.trans h2⟩

/-- Every splitting of the faces of the word leaves an edge between the two parts. -/
def CrossConnected (W : List (List Letter.{u})) : Prop :=
  ∀ W₁ W₂, W.Perm (W₁ ++ W₂) → W₁ ≠ [] → W₂ ≠ [] → ∃ a ∈ W₁.flatten, -a ∈ W₂.flatten

/-- A connected word is joined to a word with one face. -/
theorem exists_wordJoined_single (W : List (List Letter.{u})) (hW : IsWord W) (hne : W ≠ [])
    (hl : [] ∉ W) (hc : CrossConnected W) : ∃ m, m ≠ [] ∧ WordJoined W [m] := by
  induction hk : W.length using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    obtain ⟨l, R, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hl0 : l ≠ [] := fun h => hl (by simp [h])
    rcases R with _ | ⟨l', R'⟩
    · exact ⟨l, hl0, WordJoined.refl hW⟩
    obtain ⟨a, ha, ha'⟩ := hc [l] (l' :: R') (List.Perm.refl _) (by simp) (by simp)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at ha
    obtain ⟨l₂, hl₂, hal₂⟩ := List.mem_flatten.1 ha'
    obtain ⟨R₁, hR₁⟩ : ∃ R₁, (l' :: R').Perm (l₂ :: R₁) :=
      ⟨_, List.perm_cons_erase hl₂⟩
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
    obtain ⟨C, D, rfl⟩ := List.append_of_mem hal₂
    have hne0 : ∀ {Z : List (List Letter.{u})} {z : List Letter.{u}} {c : Letter.{u}},
        z ∈ Z → c ∈ z → Z.flatten ≠ [] := fun hz hc h =>
      List.not_mem_nil (h ▸ List.mem_flatten.2 ⟨_, hz, hc⟩)
    have e1 := WordJoined.of_perm hW (by simp) (hR₁.cons (A ++ a :: B))
    have e2 := WordJoined.rotate e1.isWord_right (by simp) (m := (B ++ A) ++ [a])
      (by simpa using (List.isRotated_append (l := A ++ [a]) (l' := B)))
    have e3 := WordJoined.of_perm e2.isWord_right (by simp) (List.Perm.swap _ _ _)
    have e4 := WordJoined.rotate e3.isWord_right (by simp) (m := (D ++ C) ++ [-a])
      (by simpa using (List.isRotated_append (l := C ++ [-a]) (l' := D)))
    have e5 := WordJoined.of_perm e4.isWord_right (by simp) (List.Perm.swap _ _ _)
    have e6 := WordJoined.pendantMerge e5.isWord_right
    have e := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
    set new := B ++ A ++ a :: -a :: (D ++ C) with hnew
    have hmem : ∀ c, c ∈ new ↔ c ∈ A ++ a :: B ∨ c ∈ C ++ -a :: D := fun c => by
      simp only [hnew, List.mem_append, List.mem_cons]
      tauto
    have hl' : [] ∉ new :: R₁ := by
      simp only [List.mem_cons, not_or]
      refine ⟨by simp [hnew], fun h => hl ?_⟩
      exact List.mem_cons_of_mem _ (hR₁.mem_iff.2 (List.mem_cons_of_mem _ h))
    have hc' : CrossConnected (new :: R₁) := by
      intro W₁ W₂ hp h1 h2
      have hnew' : new ∈ W₁ ∨ new ∈ W₂ :=
        List.mem_append.1 (hp.mem_iff.1 (List.mem_cons_self ..))
      rcases hnew' with hn1 | hn2
      · obtain ⟨W₁', h3⟩ : ∃ W₁', W₁.Perm (new :: W₁') := ⟨_, List.perm_cons_erase hn1⟩
        have h4 : R₁.Perm (W₁' ++ W₂) := List.Perm.cons_inv (a := new)
          (hp.trans (h3.append_right W₂))
        have h5 : ((A ++ a :: B) :: l' :: R').Perm
            (((A ++ a :: B) :: (C ++ -a :: D) :: W₁') ++ W₂) :=
          (hR₁.trans (h4.cons _)).cons _
        obtain ⟨c, hc1, hc2⟩ := hc _ W₂ h5 (by simp) h2
        refine ⟨c, h3.flatten.mem_iff.2 ?_, hc2⟩
        simp only [List.flatten_cons, List.mem_append] at hc1 ⊢
        rw [hmem]
        simp only [List.mem_append]
        tauto
      · obtain ⟨W₂', h3⟩ : ∃ W₂', W₂.Perm (new :: W₂') := ⟨_, List.perm_cons_erase hn2⟩
        have h4 : R₁.Perm (W₁ ++ W₂') := List.Perm.cons_inv (a := new)
          ((hp.trans (h3.append_left W₁)).trans List.perm_middle)
        have h5 : ((A ++ a :: B) :: l' :: R').Perm
            (W₁ ++ ((A ++ a :: B) :: (C ++ -a :: D) :: W₂')) :=
          ((hR₁.trans (h4.cons _)).cons _).trans
            (((List.perm_middle.symm).cons _).trans List.perm_middle.symm)
        obtain ⟨c, hc1, hc2⟩ := hc W₁ _ h5 h1 (by simp)
        refine ⟨c, hc1, h3.flatten.mem_iff.2 ?_⟩
        simp only [List.flatten_cons, List.mem_append] at hc2 ⊢
        rw [hmem]
        simp only [List.mem_append]
        tauto
    have hlen : (new :: R₁).length < k := by
      rw [← hk]
      have := hR₁.length_eq
      simp only [List.length_cons] at this ⊢
      omega
    obtain ⟨m, hm, h⟩ := ih _ hlen (new :: R₁) e.isWord_right (by simp) hl' hc' rfl
    exact ⟨m, hm, e.trans h⟩

/-- A word with one face has one face. -/
theorem card_face_single (hW : IsWord [l]) (hne : l ≠ []) :
    Nat.card (Quotient (Perm.SameCycle.setoid hW.stepPerm)) = 1 := by
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hn : l.Nodup := hW.nodup_of_mem (List.mem_singleton_self l)
  let z : WordDart [l] := ⟨l[0], by simp⟩
  have hz : ∀ x : WordDart [l], hW.stepPerm.SameCycle z x := by
    intro x
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (by simpa using x.2 : x.1 ∈ l)
    refine ⟨(i : ℤ), Subtype.ext ?_⟩
    rw [zpow_natCast, IsWord.stepPerm, Perm.subtypePerm_pow]
    change (wordStep [l] ^ i) l[0] = x.1
    rw [wordStep, List.map_singleton, List.prod_singleton,
      List.formPerm_pow_apply_getElem l hn i 0 hpos, ← hix]
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hi]
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun p q => Quotient.inductionOn₂ p q fun x y =>
    Quotient.sound ((hz x).symm.trans (hz y))⟩, ⟨⟦z⟧⟩⟩

/-- A word has half as many edges as letters. -/
theorem two_mul_card_edge (hW : IsWord W) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid hW.flipPerm)) = W.flatten.length := by
  classical
  have hcard : Nat.card (WordDart W) = W.flatten.length := by
    rw [← List.toFinset_card_of_nodup hW.nodup, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun a => List.mem_toFinset.symm)
  have := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid hW.flipPerm))
  rw [← hcard, card_darts_eq_sum (wordMap hW).edge,
    Finset.sum_congr rfl fun e _ => card_darts_of_edge (wordMap hW) e, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

/-- A product of handles has one vertex. -/
theorem card_vert_handleWord {hs : List (Letter.{u} × Letter.{u})}
    (hW : IsWord [handleWord hs]) (hne : hs ≠ []) :
    Nat.card (Quotient (Perm.SameCycle.setoid (hW.flipPerm * hW.stepPerm⁻¹))) = 1 := by
  set σ := hW.flipPerm * hW.stepPerm⁻¹ with hσ
  have step : ∀ (x y : WordDart [handleWord hs]), hW.stepPerm x = y →
      σ.SameCycle y (hW.flipPerm x) := fun x y h => ⟨1, by
    rw [zpow_one, hσ, Perm.mul_apply, ← h, Perm.inv_def, Equiv.symm_apply_apply]⟩
  have inblock : ∀ pre post h, hs = pre ++ h :: post →
      ∀ (x : WordDart [handleWord hs]) (z : WordDart [handleWord hs]), z.1 = h.1 →
        x.1 ∈ [h.1, h.2, -h.1, -h.2] → σ.SameCycle x z := by
    intro pre post h hh x z hz hx
    have hl : handleWord pre ++ h.1 :: h.2 :: -h.1 :: -h.2 :: handleWord post ∈
        [handleWord hs] := by
      simp [hh, handleWord, List.flatMap_append]
    have m : ∀ w ∈ [h.1, h.2, -h.1, -h.2], w ∈ [handleWord hs].flatten := fun w hw =>
      List.mem_flatten.2 ⟨_, hl, List.mem_append_right _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
        tauto)⟩
    let a : WordDart [handleWord hs] := ⟨h.1, m _ (by simp)⟩
    let b : WordDart [handleWord hs] := ⟨h.2, m _ (by simp)⟩
    let a' : WordDart [handleWord hs] := ⟨-h.1, m _ (by simp)⟩
    let b' : WordDart [handleWord hs] := ⟨-h.2, m _ (by simp)⟩
    have h1 : σ.SameCycle b a' := step a b (Subtype.ext
      (hW.wordStep_mid (handleWord pre) (-h.1 :: -h.2 :: handleWord post) hl))
    have h2 : σ.SameCycle a' b' := step b a' (Subtype.ext
      (hW.wordStep_mid (handleWord pre ++ [h.1]) (-h.2 :: handleWord post) (by simpa using hl)))
    have h3 : σ.SameCycle b' a := by
      have := step a' b' (Subtype.ext
        (hW.wordStep_mid (handleWord pre ++ [h.1, h.2]) (handleWord post) (by simpa using hl)))
      rwa [show hW.flipPerm a' = a from Subtype.ext (neg_neg _)] at this
    obtain rfl : z = a := Subtype.ext hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx | hx
    · obtain rfl : x = a := Subtype.ext hx
      exact Perm.SameCycle.refl _ _
    · obtain rfl : x = b := Subtype.ext hx
      exact h1.trans (h2.trans h3)
    · obtain rfl : x = a' := Subtype.ext hx
      exact h2.trans h3
    · obtain rfl : x = b' := Subtype.ext hx
      exact h3
  have link : ∀ pre post h h', hs = pre ++ h :: h' :: post →
      ∀ (z z' : WordDart [handleWord hs]), z.1 = h.1 → z'.1 = h'.1 → σ.SameCycle z' z := by
    intro pre post h h' hh z z' hz hz'
    have hl : (handleWord pre ++ [h.1, h.2, -h.1]) ++
        -h.2 :: h'.1 :: (h'.2 :: -h'.1 :: -h'.2 :: handleWord post) ∈ [handleWord hs] := by
      simp [hh, handleWord, List.flatMap_append]
    let b' : WordDart [handleWord hs] :=
      ⟨-h.2, List.mem_flatten.2 ⟨_, hl, List.mem_append_right _ (List.mem_cons_self ..)⟩⟩
    have h1 := step b' z' (Subtype.ext ((hW.wordStep_mid _ _ hl).trans hz'.symm))
    exact h1.trans (inblock pre (h' :: post) h hh (hW.flipPerm b') z hz
      (by simp [b', IsWord.flipPerm]))
  obtain ⟨h₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  let z₀ : WordDart [handleWord (h₀ :: rest)] := ⟨h₀.1, by simp [handleWord_cons]⟩
  have first : ∀ pre post h, h₀ :: rest = pre ++ h :: post →
      ∀ z : WordDart [handleWord (h₀ :: rest)], z.1 = h.1 → σ.SameCycle z z₀ := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro post h hh z hz
      obtain ⟨rfl, -⟩ := List.cons.inj hh
      obtain rfl : z = z₀ := Subtype.ext hz
      exact Perm.SameCycle.refl _ _
    | append_singleton pre g ih =>
      intro post h hh z hz
      have hh' : h₀ :: rest = pre ++ g :: h :: post := by simpa using hh
      let zg : WordDart [handleWord (h₀ :: rest)] := ⟨g.1, by
        rw [hh']
        simp [handleWord, List.flatMap_append]⟩
      exact (link pre post g h hh' zg z rfl hz).trans (ih (h :: post) g hh' zg rfl)
  have all : ∀ x : WordDart [handleWord (h₀ :: rest)], σ.SameCycle x z₀ := by
    intro x
    have hx : x.1 ∈ handleWord (h₀ :: rest) := by simpa using x.2
    obtain ⟨h, hh, hxh⟩ := List.mem_flatMap.1 hx
    obtain ⟨pre, post, hpp⟩ := List.append_of_mem hh
    let z : WordDart [handleWord (h₀ :: rest)] := ⟨h.1, by
      rw [hpp]
      simp [handleWord, List.flatMap_append]⟩
    exact (inblock pre post h hpp x z rfl hxh).trans (first pre post h hpp z rfl)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun p q => Quotient.inductionOn₂ p q fun x y =>
    Quotient.sound ((all x).trans (all y).symm)⟩, ⟨⟦z₀⟧⟩⟩

/-- The Euler characteristic of a product of `g` handles is `2 - 2 g`. -/
theorem euler_handleWord {hs : List (Letter.{u} × Letter.{u})}
    (hW : IsWord [handleWord hs]) (hne : hs ≠ []) :
    (Nat.card (Quotient (Perm.SameCycle.setoid (hW.flipPerm * hW.stepPerm⁻¹))) : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid hW.flipPerm)) +
        Nat.card (Quotient (Perm.SameCycle.setoid hW.stepPerm)) = 2 - 2 * hs.length := by
  have hne' : handleWord hs ≠ [] := by
    obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [handleWord_cons]
  have hlen : (handleWord hs).length = 4 * hs.length := by
    clear hW hne hne'
    induction hs with
    | nil => rfl
    | cons h t ih => simp only [handleWord_cons, List.length_cons, ih]; omega
  have he := two_mul_card_edge hW
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hlen] at he
  rw [card_vert_handleWord hW hne, card_face_single hW hne']
  omega

/-- The segment on the sphere has Euler characteristic `2`. -/
theorem euler_segmentWord {a : Letter.{u}} (hW : IsWord [[a, -a]]) :
    (Nat.card (Quotient (Perm.SameCycle.setoid (hW.flipPerm * hW.stepPerm⁻¹))) : ℤ) -
        Nat.card (Quotient (Perm.SameCycle.setoid hW.flipPerm)) +
        Nat.card (Quotient (Perm.SameCycle.setoid hW.stepPerm)) = 2 := by
  have he := two_mul_card_edge hW
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
    List.length_nil] at he
  have hσ : hW.flipPerm * hW.stepPerm⁻¹ = 1 := by
    refine Equiv.ext fun x => Subtype.ext ?_
    obtain ⟨z, rfl⟩ := hW.stepPerm.surjective x
    rw [Perm.mul_apply, Perm.inv_def, Equiv.symm_apply_apply, Perm.one_apply]
    change -z.1 = wordStep _ z.1
    have hz : z.1 = a ∨ z.1 = -a := by simpa using z.2
    rcases hz with h | h <;> rw [h]
    · exact (hW.wordStep_mid [] [] (List.mem_singleton_self _)).symm
    · rw [neg_neg]
      exact (hW.wordStep_last [] (List.mem_singleton_self _)).symm
  have hv : Nat.card (Quotient (Perm.SameCycle.setoid (hW.flipPerm * hW.stepPerm⁻¹))) =
      Nat.card (WordDart [[a, -a]]) := (Nat.card_eq_of_bijective (Quotient.mk _)
    ⟨fun x y h => Perm.sameCycle_one.1 (hσ ▸ Quotient.eq.1 h), Quotient.mk_surjective⟩).symm
  have hd : Nat.card (WordDart [[a, -a]]) = 2 := by
    classical
    rw [show (2 : ℕ) = [[a, -a]].flatten.toFinset.card by
        rw [List.toFinset_card_of_nodup hW.nodup]; rfl,
      ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)
  rw [hv, hd, card_face_single hW (List.cons_ne_nil _ _)]
  omega

/-- A change of names that carries a product of handles to another one. -/
def handleMap : List (Letter.{u} × Letter.{u}) → List (Letter.{u} × Letter.{u}) →
    Letter.{u} → Letter.{u}
  | (x, y) :: hs, (x', y') :: hs', z =>
    if z = x then x' else if z = -x then -x' else if z = y then y' else if z = -y then -y'
    else handleMap hs hs' z
  | _, _, z => z

/-- The renaming of handles commutes with inversion. -/
theorem handleMap_neg (hs hs' : List (Letter.{u} × Letter.{u})) (z : Letter.{u}) :
    handleMap hs hs' (-z) = -handleMap hs hs' z := by
  induction hs generalizing hs' with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨x, y⟩ := h
    rcases hs' with _ | ⟨⟨x', y'⟩, t'⟩
    · rfl
    simp only [handleMap, neg_eq_iff_eq_neg]
    have := ih t'
    split_ifs <;> simp_all [Letter.ne_neg]

/-- The renaming of handles takes one word of handles to the other. -/
theorem map_handleMap {hs hs' : List (Letter.{u} × Letter.{u})}
    (hn : (handleWord hs).Nodup) (h : hs.length = hs'.length) :
    (handleWord hs).map (handleMap hs hs') = handleWord hs' := by
  induction hs generalizing hs' with
  | nil => rw [List.length_eq_zero_iff.1 h.symm]; rfl
  | cons p t ih =>
    obtain ⟨x, y⟩ := p
    rcases hs' with _ | ⟨⟨x', y'⟩, t'⟩
    · simp at h
    simp only [handleWord_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hxy, hxx, hxy', hxT⟩, ⟨hyx, hyy, hyT⟩, ⟨hxy'', hxT'⟩, hyT', hT⟩ := hn
    have hrest : ∀ z ∈ handleWord t,
        handleMap ((x, y) :: t) ((x', y') :: t') z = handleMap t t' z := fun z hz => by
      have h1 : z ≠ x := fun h => hxT (h ▸ hz)
      have h2 : z ≠ -x := fun h => hxT' (h ▸ hz)
      have h3 : z ≠ y := fun h => hyT (h ▸ hz)
      have h4 : z ≠ -y := fun h => hyT' (h ▸ hz)
      simp [handleMap, h1, h2, h3, h4]
    simp only [handleWord_cons, List.map_cons, List.map_congr_left hrest,
      ih hT (Nat.succ.inj h)]
    simp [handleMap, Letter.neg_ne, Ne.symm hxy, hyx, Ne.symm hxy', Ne.symm hxy'']

/-- Two normal words of one Euler characteristic are joined. -/
theorem wordJoined_handleWord {hs hs' : List (Letter.{u} × Letter.{u})}
    (hW : IsWord [handleWord hs]) (hW' : IsWord [handleWord hs']) (hne : hs ≠ [])
    (h : hs.length = hs'.length) : WordJoined [handleWord hs] [handleWord hs'] := by
  have hm := map_handleMap (hW.nodup_of_mem (List.mem_singleton_self _)) h
  have := WordJoined.relabel hW (by
      obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp [handleWord_cons]) (handleMap hs hs')
    (fun a _ => handleMap_neg hs hs' a) (fun a ha b hb hab => by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at ha hb
      refine List.inj_on_of_nodup_map ?_ ha hb hab
      rw [hm]
      exact hW'.nodup_of_mem (List.mem_singleton_self _))
  simpa [hm] using this

/-- Two words of one segment are joined. -/
theorem wordJoined_segment {a b : Letter.{u}} (hW : IsWord [[a, -a]]) :
    WordJoined [[a, -a]] [[b, -b]] := by
  have := WordJoined.relabel hW (by simp) (fun z => if z = a then b else -b)
    (fun z hz => by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp [Letter.neg_ne])
    (fun z hz w hw h => by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz hw
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
        simp [Letter.neg_ne, Letter.ne_neg] at h ⊢)
  simpa [Letter.neg_ne] using this

variable {D V E F : Type u} [Finite D]

/-- A map whose darts are named by letters, with its boundary lists, is joined to their word. -/
theorem exists_wordJoined_of_map (M : CombinatorialMapB D V E F) :
    ∃ (W : List (List Letter.{u})) (hW : IsWord W), [] ∉ W ∧ W.length = Nat.card F ∧
      (Nonempty D → M.Joined (wordMap hW)) ∧
      ((∀ S : Set D, S.Nonempty → (∀ x, M.flip x ∈ S ↔ x ∈ S) → (∀ x, M.rot x ∈ S ↔ x ∈ S) →
        S = Set.univ) → CrossConnected W) := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E
  choose rep hrep using M.edge_surjective
  let lab : D → Letter.{u} := fun x => ⟨⟨(e (M.edge x)).1⟩, decide (rep (M.edge x) = x)⟩
  have hedge : ∀ x, M.edge (M.flip x) = M.edge x := fun x =>
    ((M.edge_eq_iff x (M.flip x)).2 (Or.inr rfl)).symm
  have hlneg : ∀ x, lab (M.flip x) = -lab x := fun x => by
    change (⟨_, _⟩ : Letter.{u}) = ⟨_, !_⟩
    rw [hedge]
    congr 1
    rcases (M.edge_eq_iff x (rep (M.edge x))).1 (hrep _).symm with h | h
    · simp [lab, h, (M.flip_ne x).symm]
    · simp [lab, h, M.flip_ne x]
  have hlinj : Function.Injective lab := fun x y h => by
    have h1 : M.edge x = M.edge y :=
      e.injective (Fin.ext (congrArg (fun a : Letter.{u} => a.index.down) h))
    rcases (M.edge_eq_iff x y).1 h1 with rfl | rfl
    · rfl
    · exact absurd ((hlneg x).symm.trans h.symm) (Letter.neg_ne _)
  set φ := M.rot⁻¹ * M.flip with hφ
  choose b hb using M.face_surjective
  let L : F → List D := fun f =>
    (List.range (Function.minimalPeriod φ (b f))).map fun i => φ^[i] (b f)
  have hpos : ∀ f, 0 < Function.minimalPeriod φ (b f) := fun f =>
    Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts _)
  have hLmem : ∀ f x, x ∈ L f ↔ M.face x = f := by
    intro f x
    simp only [L, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, -, rfl⟩
      conv_rhs => rw [← hb f]
      rw [eq_comm, M.face_eq_iff, ← hφ, Perm.iterate_eq_pow]
      exact ⟨(i : ℤ), by rw [zpow_natCast]⟩
    · intro hx
      obtain ⟨i, hi⟩ := ((M.face_eq_iff _ _).1 ((hb f).trans hx.symm)).exists_nat_pow_eq
      refine ⟨i % Function.minimalPeriod φ (b f), Nat.mod_lt _ (hpos f), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow]
      exact hi
  have hLnodup : ∀ f, (L f).Nodup := fun f =>
    List.Nodup.map_on (fun i hi j hj h => Function.iterate_injOn_Iio_minimalPeriod
      (List.mem_range.1 hi) (List.mem_range.1 hj) h) List.nodup_range
  obtain ⟨m, ⟨eF⟩⟩ := Finite.exists_equiv_fin F
  let W : List (List Letter.{u}) := List.ofFn fun i => (L (eF.symm i)).map lab
  have hWmem : ∀ a, a ∈ W.flatten ↔ ∃ x, lab x = a := fun a => by
    simp only [W, List.mem_flatten, List.mem_ofFn]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨eF (M.face x), rfl⟩, List.mem_map.2 ⟨x, by simp [hLmem], rfl⟩⟩
  have hW : IsWord W := by
    refine ⟨List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun i j hij => ?_⟩,
      fun a ha => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
      exact (hLnodup _).map hlinj
    · intro a ha ha'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 ha'
      obtain rfl := hlinj hxy
      exact absurd (eF.symm.injective (((hLmem _ _).1 hx).symm.trans ((hLmem _ _).1 hy))) hij.ne
    · obtain ⟨x, rfl⟩ := (hWmem a).1 ha
      exact (hWmem _).2 ⟨M.flip x, hlneg x⟩
  refine ⟨W, hW, fun h => ?_, ?_, fun hD => ?_, fun hconn W₁ W₂ hp h1 h2 => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
    have := (hLmem (eF.symm i) (b (eF.symm i))).2 (hb _)
    rw [List.map_eq_nil_iff.1 hi] at this
    exact List.not_mem_nil this
  · simp [W, Nat.card_congr eF]
  · let f : D ≃ WordDart W := Equiv.ofBijective (fun x => ⟨lab x, (hWmem _).2 ⟨x, rfl⟩⟩)
      ⟨fun x y h => hlinj (congrArg Subtype.val h), fun a => by
        obtain ⟨x, hx⟩ := (hWmem _).1 a.2
        exact ⟨x, Subtype.ext hx⟩⟩
    have hstep : ∀ x, wordStep W (lab x) = lab (φ x) := by
      intro x
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem ((hLmem _ x).2 rfl)
      have hl : (L (M.face x)).map lab ∈ W :=
        List.mem_ofFn.2 ⟨eF (M.face x), by simp⟩
      have hlen : (L (M.face x)).length = Function.minimalPeriod φ (b (M.face x)) := by
        simp [L]
      rw [wordStep_eq_formPerm hW.nodup hl (List.mem_map.2 ⟨x, (hLmem _ x).2 rfl, rfl⟩)]
      have hget := List.formPerm_apply_getElem _ ((hLnodup (M.face x)).map hlinj) i
        (by simpa using hi)
      simp only [List.getElem_map, List.length_map, hix] at hget
      rw [hget]
      congr 1
      simp only [L, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range] at hix ⊢
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply', hix]
    obtain ⟨d⟩ := hD
    refine joined_of_equiv (M := M) (M' := wordMap hW) d f.symm (fun y => ?_) fun y => ?_
    · obtain ⟨x, rfl⟩ := f.surjective y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
      refine Subtype.ext ?_
      obtain ⟨z, rfl⟩ := φ.surjective x
      rw [wordMap_rot_val hW ((hWmem _).2 ⟨z, rfl⟩) (f (φ z)) (hstep z)]
      change -lab z = lab (M.rot (φ z))
      rw [← hlneg, hφ, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]
    · obtain ⟨x, rfl⟩ := f.surjective y
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
      exact Subtype.ext (hlneg x).symm
  · by_contra hcross
    simp only [not_exists, not_and] at hcross
    let S : Set D := {x | lab x ∈ W₁.flatten}
    have hpf := hp.flatten
    have hn' := hpf.nodup_iff.1 hW.nodup
    rw [List.flatten_append, List.nodup_append] at hn'
    have hflip : ∀ x ∈ S, M.flip x ∈ S := by
      intro x hx
      have h := hpf.mem_iff.1 ((hWmem _).2 ⟨M.flip x, rfl⟩)
      rw [List.flatten_append, List.mem_append] at h
      exact h.resolve_right fun h' => hcross _ hx (hlneg x ▸ h')
    have hφS : ∀ x ∈ S, φ x ∈ S := by
      intro x hx
      obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 (hx : lab x ∈ W₁.flatten)
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.2 (List.mem_append_left _ hl))
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hxl
      obtain rfl := hlinj hxy
      refine List.mem_flatten.2 ⟨_, hl, List.mem_map.2 ⟨_, (hLmem _ _).2 ?_, rfl⟩⟩
      rw [← (hLmem _ _).1 hy, eq_comm, M.face_eq_iff, ← hφ]
      exact ⟨1, by rw [zpow_one]⟩
    have hinv : ∀ (π : Perm D), (∀ x ∈ S, π x ∈ S) → ∀ x, π x ∈ S ↔ x ∈ S := fun π hπ x =>
      ⟨fun h => mem_of_sameCycle_of_mapsTo (S := S) hπ h
        (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl π x)), hπ x⟩
    have hf : ∀ x, M.flip x ∈ S ↔ x ∈ S := hinv _ hflip
    have hrot : ∀ x, M.rot x ∈ S ↔ x ∈ S := fun x => by
      obtain ⟨z, rfl⟩ := φ.surjective x
      rw [hinv φ hφS, hφ, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, hf]
    have hne₁ : ∀ {V : List (List Letter.{u})}, (∀ l ∈ V, l ∈ W) → V ≠ [] →
        ∃ x, lab x ∈ V.flatten := by
      intro V hV hne
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hV l hl)
      exact ⟨b (eF.symm i), List.mem_flatten.2
        ⟨_, hl, List.mem_map.2 ⟨_, (hLmem _ _).2 (hb _), rfl⟩⟩⟩
    have huniv := hconn S (hne₁ (fun l hl => hp.mem_iff.2 (List.mem_append_left _ hl)) h1)
      hf hrot
    obtain ⟨x, hx⟩ := hne₁ (fun l hl => hp.mem_iff.2 (List.mem_append_right _ hl)) h2
    have hx₁ : x ∈ S := huniv ▸ Set.mem_univ x
    exact hn'.2.2 _ hx₁ _ hx rfl

/-- A connected map is joined to a product of handles or to the segment on the sphere, and its
Euler characteristic is the one of that normal form. -/
theorem exists_normalForm (M : CombinatorialMapB D V E F) (hD : Nonempty D)
    (hconn : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') :
    (∃ hs : List (Letter.{u} × Letter.{u}), hs ≠ [] ∧
      (Nat.card V : ℤ) - Nat.card E + Nat.card F = 2 - 2 * hs.length ∧
        ∃ hW : IsWord [handleWord hs], M.Joined (wordMap hW)) ∨
    ((Nat.card V : ℤ) - Nat.card E + Nat.card F = 2 ∧
      ∃ a : Letter.{u}, ∃ hW : IsWord [[a, -a]], M.Joined (wordMap hW)) := by
  obtain ⟨W, hW, hl, hlen, hj, hcc⟩ := exists_wordJoined_of_map M
  have hcc := hcc fun S ⟨x₀, hx₀⟩ hf hr => Set.eq_univ_of_forall fun y => by
    obtain ⟨s, hs, rfl⟩ := hconn x₀ y
    have key : ∀ x, s x ∈ S ↔ x ∈ S := by
      refine Subgroup.closure_induction (p := fun (π : Perm D) _ => ∀ x, π x ∈ S ↔ x ∈ S)
        ?_ (fun _ => Iff.rfl) (fun π ρ _ _ hπ hρ x => ?_) (fun π _ hπ x => ?_) hs
      · rintro π (rfl | rfl)
        · exact hr
        · exact hf
      · rw [Perm.mul_apply, hπ, hρ]
      · rw [← hπ, Perm.inv_def, Equiv.apply_symm_apply]
    exact (key x₀).2 hx₀
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Nonempty F := ⟨M.face hD.some⟩
  have hWne : W ≠ [] := List.ne_nil_of_length_pos (hlen ▸ Nat.card_pos)
  obtain ⟨m, hm, h1⟩ := exists_wordJoined_single W hW hWne hl hcc
  rcases exists_normalWord m [] h1.isWord_right (by simpa [handleWord] using hm) with
    ⟨hs, hne, h2⟩ | ⟨a, h2⟩
  · have h3 : WordJoined W [handleWord hs] := h1.trans (by simpa [handleWord] using h2)
    obtain ⟨_, hW', h4⟩ := h3
    have hJ := (hj hD).trans h4
    exact Or.inl ⟨hs, hne, hJ.card_sub_card_add_card.trans (euler_handleWord hW' hne), hW', hJ⟩
  · have h3 : WordJoined W [[a, -a]] := h1.trans (by simpa [handleWord] using h2)
    obtain ⟨_, hW', h4⟩ := h3
    have hJ := (hj hD).trans h4
    exact Or.inr ⟨hJ.card_sub_card_add_card.trans (euler_segmentWord hW'), a, hW', hJ⟩

/-- A connected map that is not empty has a genus. -/
theorem exists_hasGenus (M : CombinatorialMapB D V E F) (hD : Nonempty D)
    (hconn : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') :
    ∃ g, M.HasGenus g := by
  rcases exists_normalForm M hD hconn with ⟨hs, -, hχ, -⟩ | ⟨hχ, -⟩
  · exact ⟨hs.length, hD, hconn, hχ⟩
  · exact ⟨0, hD, hconn, by simpa using hχ⟩

variable {D' V' E' F' : Type u} [Finite D']

/-- **The classification of closed oriented surfaces, for combinatorial maps**: two maps of one
genus are joined by moves M1, M2 and their inverses. -/
theorem joined_of_hasGenus {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    {g : ℕ} (h : M.HasGenus g) (h' : M'.HasGenus g) : M.Joined M' := by
  have hχ := h.2.2
  have hχ' := h'.2.2
  rcases exists_normalForm M h.1 h.2.1 with ⟨hs, hne, he, hW, hJ⟩ | ⟨he, a, hW, hJ⟩ <;>
    rcases exists_normalForm M' h'.1 h'.2.1 with ⟨hs', hne', he', hW', hJ'⟩ | ⟨he', b, hW', hJ'⟩
  · obtain ⟨_, _, hj⟩ := wordJoined_handleWord hW hW' hne (by omega)
    exact hJ.trans (hj.trans hJ'.symm)
  · exact absurd (List.length_eq_zero_iff.1 (by omega : hs.length = 0)) hne
  · exact absurd (List.length_eq_zero_iff.1 (by omega : hs'.length = 0)) hne'
  · obtain ⟨_, _, hj⟩ := wordJoined_segment (b := b) hW
    exact hJ.trans (hj.trans hJ'.symm)

end CombinatorialMapB
