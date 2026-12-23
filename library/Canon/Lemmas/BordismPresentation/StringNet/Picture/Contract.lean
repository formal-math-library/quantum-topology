/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Map
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Read

/-!
# Neighbouring legs of a picture joined to each other

Two neighbouring legs of a picture with different keys are joined to one edge, the two keys becoming
one.

## Main result

* `LetterPairing.IsPicture.contractAt`: neighbouring legs joined to each other.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z z' t t'

variable {ι : Type w} {κ : Type z} {κ' : Type z'} {ν : Type t} {ν' : Type t'} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}

namespace LetterPairing

variable {P : LetterPairing o flip} {N : ν → List (ι × κ)} {N' : ν' → List (ι × κ')}
  {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}
  {f' : ∀ v, listObj o [] ⟶ listObj o ((N' v).map Prod.fst)} {σ : κ → κ'}

/-- The evaluation of an equal letter inside a word. -/
theorem inWord_counit_congr {a b : ι} (e : a = b) {U W L L' : List ι}
    (h : L = U ++ ([a, flip a] ++ W)) (k : L = U ++ ([b, flip b] ++ W)) (h' : L' = U ++ ([] ++ W)) :
    inWord U W h h' (P.counit a) = inWord U W k h' (P.counit b) := by
  subst e
  rfl

/-- A value rotated by one letter. -/
theorem turn_singleton (a : ι) {B K L L' : List ι} (h : L = [a] ++ B) (h' : L' = B ++ [a])
    (l : [flip a] = [flip a] ++ ([] ++ [])) (m : K = [flip a] ++ (L ++ []))
    (m' : K = [] ++ ([flip a, flip (flip a)] ++ B)) (n : B = [] ++ ([] ++ B))
    (c : listObj o [] ⟶ listObj o L) :
    P.turn [a] B h h' c = P.unit a ≫ inWord [] [a] rfl h'
      (inWord [flip a] [] l m c ≫ inWord [] B m' n (P.counit (flip a))) := by
  subst m
  rw [← P.cup_singleton, ← P.cap_singleton]
  rfl

/-- A strand over a value whose first leg is joined to the strand: the value is rotated. -/
theorem overArc_comp_counit {a : ι} {B D L L' M M₁ : List ι}
    (h : L = [flip (flip a)] ++ (M₁ ++ (flip a :: D)))
    (k : L = [] ++ ([a, flip a] ++ L')) (k' : L' = [] ++ ([] ++ L'))
    (hM : M = B ++ [flip a]) (l : M = M ++ ([] ++ [])) (l' : L' = M ++ (D ++ []))
    (hB : M₁ = [flip a] ++ B) (c : listObj o [] ⟶ listObj o M₁) (d : listObj o [] ⟶ listObj o D) :
    P.overArc (flip a) h c d ≫ inWord [] L' k k' (P.counit a) =
      P.turn [flip a] B hB hM c ≫ inWord M [] l l' d := by
  subst hM hB
  have hf : flip (flip a) = a := P.flip_flip a
  rw [inWord_swap_values _ _ _ _ rfl rfl]
  rw [turn_singleton (flip a) rfl rfl (by simp) rfl (by simp [hf]) (by simp)]
  simp only [overArc, Category.assoc, inWord_of_comp, inWord_nest]
  rw [inWord_counit_congr hf _ (by simp [hf])]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
      simp [h, l']

/-- A node joined to a value with all its ends but the first, which is then joined to the next leg:
the node is joined to the value with all its ends. -/
theorem node_comp_counit (hP : P.IsCyclic) {a : ι} {G K L₀ L' W : List ι} (hG : G = [a] ++ W)
    (h₀ : L₀ = revFlip flip W ++ ([flip a] ++ L')) (m : G = [a] ++ (W ++ []))
    (m' : K = [a] ++ (([flip a] ++ L') ++ [])) (k : K = [] ++ ([a, flip a] ++ L'))
    (k' : L' = [] ++ ([] ++ L')) (q : L₀ = [] ++ (revFlip flip G ++ L'))
    (g : listObj o [] ⟶ listObj o G) (c : listObj o [] ⟶ listObj o L₀) :
    (g ≫ inWord [a] [] m m' (P.bend W h₀ c)) ≫ inWord [] L' k k' (P.counit a) =
      c ≫ inWord [] L' q k' (P.close G rfl g) := by
  subst hG
  rw [comp_close hP (by simpa using q), P.bend_append _ h₀ (by simp) (by simp) (by simp) (by simp),
    P.cap_singleton, Category.assoc]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_
    _ _ _ _ _)) <;> simp [k]

namespace IsPicture

variable {s : Multiset ν} {s' : Multiset ν'} {L L' : List ι} {c : listObj o [] ⟶ listObj o L}

/-- The first two legs of a picture joined to each other. -/
theorem contract (hP : P.IsCyclic) {a : ι} {k₁ k₂ : κ} {M : List (ι × κ)}
    (hF : P.IsPicture N f s ((a, k₁) :: (flip a, k₂) :: M) L c) (hk : k₁ ≠ k₂)
    (hs : Multiset.Rel (P.IsTurnedNode N N' f f' σ) s s') (hσ : σ k₁ = σ k₂)
    (hσ' : Set.InjOn σ {k | k ≠ k₁}) (h : L = [] ++ ([a, flip a] ++ L'))
    (h' : L' = [] ++ ([] ++ L')) :
    P.IsPicture N' f' s' (mapKeys σ M) L' (c ≫ inWord [] L' h h' (P.counit a)) := by
  classical
  have hc := hF.count_keys k₁
  obtain rfl : L' = M.map Prod.fst := by simpa using h.symm.trans hF.letters_eq
  have hR := hF.isRead hP (by simp)
  generalize hl : (a, k₁) :: (flip a, k₂) :: M = l at hF hR hc
  cases hR with
  | @strand s t B D b k L c₁ c₂ hL h₁ h₂ =>
    obtain ⟨e₁, e₂⟩ := List.cons.inj hl
    obtain ⟨e₃, rfl⟩ := Prod.mk.inj e₁
    have hb : b = flip a := by rw [e₃, P.flip_flip]
    subst hb
    obtain ⟨s₁, s₂, hs₁, hs₂, rfl⟩ := Multiset.rel_add_left.1 hs
    rcases B with _ | ⟨y, B⟩
    · exact absurd (Prod.mk.inj (List.cons.inj e₂).1).2.symm hk
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₂
    rw [pictureKeys_arc, Multiset.count_add, Multiset.count_add, Multiset.insert_eq_cons,
      Multiset.count_cons_self, Multiset.count_singleton_self] at hc
    have h3 : ∀ x ∈ pictureKeys N s ((flip a, k₂) :: B), x ≠ k₁ := by
      rintro x hx rfl
      have := Multiset.count_pos.2 hx
      omega
    have h4 : ∀ x ∈ pictureKeys N t D, x ≠ k₁ := by
      rintro x hx rfl
      have := Multiset.count_pos.2 hx
      omega
    have h5 := (h₁.map hP hs₁ (hσ'.mono h3)).turn (U := [(flip a, σ k₂)])
      (V := mapKeys σ B) (L' := B.map Prod.fst ++ [flip a]) (by simp) (by simp)
    have h6 : Disjoint (pictureKeys N' s₁ (mapKeys σ B ++ [(flip a, σ k₂)]))
        (pictureKeys N' s₂ (mapKeys σ D)) := by
      rw [show mapKeys σ B ++ [(flip a, σ k₂)] = mapKeys σ (B ++ [(flip a, k₂)]) by simp,
        pictureKeys_map hs₁, pictureKeys_map hs₂, Multiset.disjoint_map_map,
        pictureKeys_perm N s List.perm_append_comm]
      intro x hx y hy hxy
      obtain rfl := hσ' (h3 x hx) (h4 y hy) hxy
      exact Multiset.disjoint_left.1 (hF.disjoint_of_strand h₁ h₂) hx hy
    have h7 := h5.append (K := (B.append ((flip a, k₁) :: D)).map Prod.fst) (by simp) (by simp)
      (h₂.map hP hs₂ (hσ'.mono h4)) h6
    refine h7.congr rfl (by simp [hσ]) rfl ?_
    rw [overArc_comp_counit hL h h' rfl (by simp) (by simp) rfl,
      P.turn_congr rfl (map_fst_mapKeys σ B) _ _ rfl rfl]
    simp
  | @node s v Y Z B x L L₀ c₁ e h₀ g g' h₁ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    obtain ⟨v', s'', hv, hs', rfl⟩ := Multiset.rel_cons_left.1 hs
    obtain ⟨U', V', e', h1, h2, h3⟩ := hv.exists_turnNode hP e
    have h4 := (h₁.map hP hs' (hσ'.mono fun k hk' => ?_)).congr
      (l' := revKeyed flip (V' ++ U') ++ mapKeys σ M) rfl (by simp [h2, revKeyed_cons, hσ]) rfl rfl
    · refine (h4.join (L' := M.map Prod.fst) e' (by simp [h1, h₀, revFlip_cons]) h').congr rfl
        rfl rfl ?_
      refine Eq.trans ?_ (node_comp_counit hP (a := a) (W := (Z ++ Y).map Prod.fst) (by simp)
        h₀ g g' h h' (by simp [h₀, revFlip_cons]) (P.turnNode N f e) c₁).symm
      rw [P.inWord_close_castIso h1 _ _ (by simp [h₀, revFlip_cons]), h3]
      simp
    · rintro rfl
      rw [pictureKeys_node (flip := flip) s _ e, Multiset.count_add, Multiset.insert_eq_cons,
        Multiset.count_cons_self, Multiset.count_singleton_self] at hc
      have := Multiset.count_pos.2 hk'
      omega

/-- **Neighbouring legs of a picture with different keys joined to each other.** -/
theorem contractAt (hP : P.IsCyclic) {a : ι} {k₁ k₂ : κ} {A B : List (ι × κ)}
    (hF : P.IsPicture N f s (A ++ ([(a, k₁), (flip a, k₂)] ++ B)) L c) (hk : k₁ ≠ k₂)
    (hs : Multiset.Rel (P.IsTurnedNode N N' f f' σ) s s') (hσ : σ k₁ = σ k₂)
    (hσ' : Set.InjOn σ {k | k ≠ k₁})
    (h : L = A.map Prod.fst ++ ([a, flip a] ++ B.map Prod.fst))
    (h' : L' = A.map Prod.fst ++ ([] ++ B.map Prod.fst)) :
    P.IsPicture N' f' s' (mapKeys σ (A ++ B)) L'
      (c ≫ inWord (A.map Prod.fst) (B.map Prod.fst) h h' (P.counit a)) := by
  have h1 := (hF.turn (U := A) (V := [(a, k₁), (flip a, k₂)] ++ B)
    (L' := [a, flip a] ++ (B ++ A).map Prod.fst) (by simpa using h) (by simp)).congr
      (l' := (a, k₁) :: (flip a, k₂) :: (B ++ A)) rfl (by simp) rfl rfl
  have h2 := h1.contract hP hk hs hσ hσ' (L' := (B ++ A).map Prod.fst) rfl rfl
  rw [mapKeys_append] at h2 ⊢
  refine (h2.turn (L' := L') (by simp) (by simpa using h')).congr rfl rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  rw [P.turn_congr (map_fst_mapKeys σ B) (map_fst_mapKeys σ A) _ _ (by simp) (by simpa using h'),
    turn_comp_left hP (U := [a, flip a] ++ B.map Prod.fst) (V := A.map Prod.fst) (L' := L)
    (B := A.map Prod.fst) (S := B.map Prod.fst) (by simp) (by simpa using h) (by simp)
    (by simpa using h') (by simp) (by simp) (by simp) h h' (by simp) (by simp) (by simp)]
  rw [turn_back hP (by simp)]

end IsPicture

end LetterPairing

end BordismPresentation.StringNets
