import Canon.Lemmas.BordismPresentation.StringNet.Forest.Keyed

/-!
# A keyed picture has one value

When the endomorphisms of the unit commute with the letters, the value of a picture with one node
and non-crossing strands is determined by its keyed word of legs: a strand between neighbouring
legs can always be taken out.

## Main definitions and results

* `LetterPairing.IsCentral`: endomorphisms of the empty word commute with letters.
* `LetterPairing.IsForest.extract`: a strand between the first two legs is taken out.
* `LetterPairing.IsForest.value_unique`: the value is unique.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {flip : ι → ι} {κ : Type z}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- Endomorphisms of the empty word are the same on either side of every letter. -/
def IsCentral (_P : LetterPairing o flip) : Prop :=
  ∀ (f : listObj o [] ⟶ listObj o []) (a : ι),
    inWord (L := [a]) (L' := [a]) [a] [] rfl rfl f = inWord [] [a] rfl rfl f

variable {P}

/-- A strand turned is the opposite strand. -/
theorem turn_unit (a : ι) {L₁ L₂ : List ι} (e : ([] : List ι) = [] ++ ([] ++ []))
    (e' : L₁ = [] ++ ([flip a, a] ++ [])) (g : L₁ = [flip a] ++ [a]) (g' : L₂ = [a] ++ [flip a])
    (k' : L₂ = [] ++ ([flip (flip a), flip a] ++ [])) :
    P.turn [flip a] [a] g g' (inWord [] [] e e' (P.unit a)) =
      inWord [] [] e k' (P.unit (flip a)) := by
  subst g g'
  have key := P.idv_flip a (L := [a] ++ revFlip flip [a]) rfl rfl (by simp [revFlip, P.flip_flip])
  simp only [inWord_whole, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  have hu : ∀ (b : ι) (h : revFlip flip [b] ++ [b] = [flip b, b]),
      P.cup [b] ≫ (castIso o h).hom = P.unit b := by
    intro b h
    simp [cup, inWord, onRight_nil, onLeft_nil]
  rw [← hu a (by simp [revFlip]), ← hu (flip a) (by simp [revFlip])]
  rw [turn_castIso_left, Category.assoc, castIso_hom_trans]
  exact key

/-- A scalar times a strand, turned, is the scalar times the opposite strand. -/
theorem turn_scalar_unit (hP : P.IsCyclic) (hC : P.IsCentral) (a : ι)
    (f : listObj o [] ⟶ listObj o []) {L₁ L₂ : List ι} (e : ([] : List ι) = [] ++ ([] ++ []))
    (e' : L₁ = [] ++ ([flip a, a] ++ [])) (g : L₁ = [flip a] ++ [a]) (g' : L₂ = [a] ++ [flip a])
    (k' : L₂ = [] ++ ([flip (flip a), flip a] ++ [])) :
    P.turn [flip a] [a] g g' (f ≫ inWord [] [] e e' (P.unit a)) =
      f ≫ inWord [] [] e k' (P.unit (flip a)) := by
  subst g g'
  have hswap : f ≫ inWord [] [] e e' (P.unit a) =
      inWord (L' := [flip a] ++ [a]) [] [] (by simp) (by simp) (P.unit a) ≫
        inWord (L' := [flip a] ++ [a]) [flip a] [a] (by simp) (by simp) f := by
    have hA : inWord (L := [flip a] ++ [a]) (L' := [flip a] ++ [a]) [flip a] [a] (by simp) (by simp)
        f = inWord [] ([flip a] ++ [a]) (by simp) (by simp) f := by
      have := congrArg (inWord (o := o) (L := [flip a] ++ [a]) (L' := [flip a] ++ [a]) [] [a]
        (by simp) (by simp)) (hC f (flip a))
      rw [inWord_nest, inWord_nest] at this
      exact this
    rw [hA, inWord_swap_values (eU := by simp) (eW := by simp)]
    simp [inWord_whole]
  rw [hswap, turn_comp_left hP (A := [flip a]) (B := [a] ++ [flip a]) (U := [flip a])
      (U' := [flip a]) (V := [a]) (L' := [a] ++ [flip a]) (S := []) (Y := []) (Y' := [])
      rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp),
    turn_unit a (by simp) (by simp) rfl rfl k', inWord_swap_values (eU := by simp) (eW := by simp)]
  simp [inWord_whole]

namespace IsForest

variable {nl : List (ι × κ)} {f : listObj o [] ⟶ listObj o (nl.map Prod.fst)}

/-- A strand between the first two legs is taken out. -/
theorem extract (hP : P.IsCyclic) (hC : P.IsCentral) (hn : (nl.map Prod.snd).Nodup) :
    ∀ (n : ℕ) {l M : List (ι × κ)} {L : List ι} {c : listObj o [] ⟶ listObj o L} {a : ι} {k : κ},
      l.length ≤ n → P.IsForest nl f l L c → l = (flip a, k) :: (a, k) :: M →
      ∀ (e : M.map Prod.fst = [] ++ ([] ++ M.map Prod.fst))
        (e' : L = [] ++ ([flip a, a] ++ M.map Prod.fst)),
      ∃ c₀, P.IsForest nl f M (M.map Prod.fst) c₀ ∧
        c = c₀ ≫ inWord [] (M.map Prod.fst) e e' (P.unit a) := by
  intro n
  induction n with
  | zero =>
    intro l M L c a k hlen _ hl
    simp [hl] at hlen
  | succ n ih =>
    intro l M L c a k hlen hF hl e e'
    rcases hF.exists_turn hP with ⟨U, V, hnl, hl', -⟩ |
      ⟨a', k', M', L₀, L₁, c₀, U, V, hc₀, hk, hM, hl', q, q', g, g', rfl⟩
    · have hd : (l.map Prod.snd).Nodup := by
        subst hnl hl'
        exact ((List.perm_append_comm).map Prod.snd).nodup_iff.1 hn
      simp [hl] at hd
    · obtain rfl := hc₀.letters_eq
      rcases U with _ | ⟨x, _ | ⟨y, U⟩⟩
      · -- the front strand is the last one
        obtain rfl : V = (flip a', k') :: (a', k') :: M' := hM.symm
        rw [hl, List.append_nil] at hl'
        simp only [List.cons.injEq, Prod.mk.injEq] at hl'
        obtain ⟨⟨-, rfl⟩, ⟨rfl, -⟩, rfl⟩ := hl'
        refine ⟨c₀, hc₀, ?_⟩
        simp only [List.map_nil, turn_nil, Category.assoc, inWord_comp_castIso]
      · -- the front strand goes round
        simp only [List.singleton_append, List.cons.injEq] at hM
        obtain ⟨rfl, rfl⟩ := hM
        rcases M' with _ | ⟨m, M'⟩
        · rw [hl] at hl'
          simp only [List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq] at hl'
          obtain ⟨⟨ha, rfl⟩, ⟨ha', -⟩, rfl⟩ := hl'
          subst ha'
          refine ⟨c₀, hc₀, ?_⟩
          exact turn_scalar_unit hP hC a' c₀ q q' g g' e'
        · rw [hl] at hl'
          simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq] at hl'
          obtain ⟨⟨-, rfl⟩, rfl, -⟩ := hl'
          simp at hk
      · simp only [List.cons_append, List.cons.injEq] at hM
        obtain ⟨rfl, rfl, rfl⟩ := hM
        have h₀ : (U ++ V).map Prod.fst = U.map Prod.fst ++ V.map Prod.fst := List.map_append
        have h₂ : L = V.map Prod.fst ++ ([flip a', a'] ++ U.map Prod.fst) := by simpa using g'
        have hc := turn_unit_front hP a' (L := (V ++ U).map Prod.fst) q q' h₀
          (by simpa using g) h₂ List.map_append (by simp) h₂ c₀
        have hc' : P.IsForest nl f (V ++ U) ((V ++ U).map Prod.fst) _ :=
          hc₀.turn h₀ List.map_append
        rcases V with _ | ⟨x, _ | ⟨y, V⟩⟩
        · rw [hl, List.nil_append] at hl'
          simp only [List.cons.injEq, Prod.mk.injEq] at hl'
          obtain ⟨⟨-, rfl⟩, ⟨rfl, -⟩, rfl⟩ := hl'
          exact ⟨_, hc', hc⟩
        · rw [hl] at hl'
          simp only [List.cons_append, List.cons.injEq] at hl'
          obtain ⟨rfl, ⟨-, rfl⟩, -⟩ := hl'
          simp at hk
        · rw [hl] at hl'
          simp only [List.cons_append, List.cons.injEq] at hl'
          obtain ⟨rfl, rfl, rfl⟩ := hl'
          obtain ⟨c₂, hc₂, e₂⟩ := ih (l := (flip a, k) :: (a, k) :: (V ++ U)) (M := V ++ U)
            (L := ((flip a, k) :: (a, k) :: V ++ U).map Prod.fst) (a := a) (k := k)
            (by simp [hl] at hlen ⊢; omega) hc' rfl (by simp) (by simp)
          have hk' : k' ∉ (V ++ U).map Prod.snd := by
            simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at hk ⊢
            tauto
          refine ⟨_, hc₂.pairAt hP a' hk' (L' := (V ++ (flip a', k') :: (a', k') :: U).map Prod.fst)
            (by simp) (by simp), ?_⟩
          refine hc.trans ?_
          rw [e₂, Category.assoc, Category.assoc]
          congr 1
          rw [inWord_swap (M := V.map Prod.fst) (eU := by simp) (eW := by simp)]
          refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
            (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [h₂]

/-- Carrying all legs round changes nothing. -/
theorem turn_all (hP : P.IsCyclic) (U : List ι) {L L' : List ι} (h : L = U ++ [])
    (h' : L' = [] ++ U) (a : listObj o [] ⟶ listObj o L) :
    P.turn U [] h h' a = a ≫ (castIso o (show L = L' by simp [h, h'])).hom := by
  have key := hP [] U h' h (a ≫ (castIso o (show L = L' by simp [h, h'])).hom)
  rw [turn_nil, Category.assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom,
    Category.comp_id] at key
  exact key

/-- **The value of a keyed picture is unique.** -/
theorem value_unique (hP : P.IsCyclic) (hC : P.IsCentral) (hn : (nl.map Prod.snd).Nodup) :
    ∀ (n : ℕ) {l : List (ι × κ)} {L : List ι} {c c' : listObj o [] ⟶ listObj o L},
      l.length ≤ n → P.IsForest nl f l L c → P.IsForest nl f l L c' → c = c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l L c c' hlen hF hF'
    rcases hF.exists_turn hP with ⟨U, V, hnl, rfl, g, g', rfl⟩ |
      ⟨a, k, M, L₀, L₁, c₀, U, V, hc₀, -, hM, rfl, e, e', g, g', rfl⟩
    · rcases hF'.exists_turn hP with ⟨U', V', hnl', hl, k, k', rfl⟩ |
        ⟨a, k, M, L₀, L₁, c₀, U', V', hc₀, -, hM, hl, -⟩
      · -- two rotations of the node with the same result
        have hr : nl.rotate U.length = nl.rotate U'.length := by
          conv_lhs => rw [hnl, List.rotate_append_length_eq]
          rw [hl]
          conv_rhs => rw [hnl', List.rotate_append_length_eq]
        by_cases hne : nl = []
        · simp only [hne, List.nil_eq, List.append_eq_nil_iff] at hnl hnl'
          obtain ⟨rfl, rfl⟩ := hnl
          obtain ⟨rfl, rfl⟩ := hnl'
          rfl
        have hlenU : U.length ≤ nl.length := by simp [hnl]
        have hlenU' : U'.length ≤ nl.length := by simp [hnl']
        have hmod := ((hn.of_map _).rotate_congr_iff (i := U.length) (j := U'.length)).1 hr
        replace hmod := hmod.resolve_right hne
        by_cases hUU : U.length = U'.length
        · obtain ⟨rfl, rfl⟩ := List.append_inj (hnl.symm.trans hnl') hUU
          rfl
        · rcases hlenU.eq_or_lt with h1 | h1 <;> rcases hlenU'.eq_or_lt with h2 | h2
          · omega
          · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod
            obtain rfl : U' = [] := List.length_eq_zero_iff.1 hmod.symm
            obtain rfl : V = [] := List.length_eq_zero_iff.1 (by
              have := congrArg List.length hnl
              simp at this
              omega)
            simp only [List.map_nil, turn_nil, turn_all hP]
          · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt h1] at hmod
            obtain rfl : U = [] := List.length_eq_zero_iff.1 hmod
            obtain rfl : V' = [] := List.length_eq_zero_iff.1 (by
              have := congrArg List.length hnl'
              simp at this
              omega)
            simp only [List.map_nil, turn_nil, turn_all hP]
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
            exact absurd hmod hUU
      · exfalso
        have h1 := hc₀.length_le
        have h2 := congrArg List.length hM
        have h3 := congrArg List.length hl
        have h4 := congrArg List.length hnl
        simp at h2 h3 h4
        omega
    · obtain rfl := hc₀.letters_eq
      have hb : P.IsForest nl f (U ++ V) L₁ _ := hF'.turn (U := V) (V := U) g' g
      obtain ⟨c₁, hc₁, e₁⟩ := extract hP hC hn _ le_rfl hb hM.symm e e'
      have h2 := congrArg List.length hM
      simp at h2 hlen
      obtain rfl : c₁ = c₀ := ih (n - 1) (by omega) (by omega) hc₁ hc₀
      rw [← e₁, hP]

end IsForest

end LetterPairing

end BordismPresentation.StringNets
