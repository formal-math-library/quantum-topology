/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Basic

/-!
# The first leg of a planar picture

Following the edge of the first leg of a planar picture one comes to another leg, and the strand
separates the picture, or to an end of a node, and the node can be taken out.

## Main definitions and results

* `LetterPairing.overArc`: a strand over one value, beside another one.
* `LetterPairing.IsRead`: a picture as it is read from its first leg.
* `LetterPairing.IsPicture.isRead`: every picture with legs is read from its first leg.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z t

variable {ι : Type w} {κ : Type z} {ν : Type t}

/-- A letter of a concatenation lies in the first or in the second word. -/
theorem append_eq_append_cons {α : Type*} {A U B D : List α} {y : α}
    (h : A ++ U = B ++ y :: D) :
    (∃ R, A = B ++ y :: R ∧ D = R ++ U) ∨ ∃ R, U = R ++ y :: D ∧ B = A ++ R := by
  rcases List.append_eq_append_iff.1 h with ⟨R, hB, hU⟩ | ⟨R, hA, hD⟩
  · exact .inr ⟨R, hU, hB⟩
  · rcases R with _ | ⟨z, R⟩
    · exact .inr ⟨[], by simpa using hD.symm, by simpa using hA.symm⟩
    · obtain ⟨rfl, hD'⟩ := List.cons.inj hD
      exact .inl ⟨R, hA, hD'⟩

/-- The keys of a picture separated by a strand. -/
theorem pictureKeys_arc (N : ν → List (ι × κ)) (s₁ s₂ : Multiset ν) (x y : ι × κ)
    (B D : List (ι × κ)) : pictureKeys N (s₁ + s₂) (x :: (B ++ y :: D)) =
      pictureKeys N s₁ B + pictureKeys N s₂ D + {x.2, y.2} := by
  have h : (((x :: (B ++ y :: D)).map Prod.snd : List κ) : Multiset κ) =
      (B.map Prod.snd : List κ) + (D.map Prod.snd : List κ) + {x.2, y.2} := by
    simp only [List.map_cons, List.map_append, ← Multiset.cons_coe, ← Multiset.coe_add,
      Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  rw [pictureKeys, pictureKeys, pictureKeys, Multiset.add_bind, h]
  abel

/-- The keys of a picture whose first leg is an end of a node. -/
theorem pictureKeys_node {flip : ι → ι} {N : ν → List (ι × κ)} (s : Multiset ν) {v : ν}
    {Y Z : List (ι × κ)} {x : ι × κ} (B : List (ι × κ)) (e : N v = Y ++ x :: Z) :
    pictureKeys N (v ::ₘ s) (x :: B) =
      pictureKeys N s (revKeyed flip (Z ++ Y) ++ B) + {x.2, x.2} := by
  have h : (((revKeyed flip (Z ++ Y) ++ B).map Prod.snd : List κ) : Multiset κ) =
      ((Y ++ Z).map Prod.snd : List κ) + (B.map Prod.snd : List κ) := by
    rw [Multiset.coe_add, Multiset.coe_eq_coe, List.map_append, map_snd_revKeyed]
    exact List.Perm.append_right _ ((List.reverse_perm _).trans (List.perm_append_comm.map _))
  rw [pictureKeys, pictureKeys, Multiset.cons_bind, e, h]
  simp only [List.map_cons, List.map_append, ← Multiset.cons_coe, ← Multiset.coe_add,
    Multiset.insert_eq_cons, ← Multiset.singleton_add]
  abel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip)

/-- A strand over the value `c`, followed by the value `d`. -/
def overArc (a : ι) {B D L : List ι} (h : L = [flip a] ++ (B ++ (a :: D)))
    (c : listObj o [] ⟶ listObj o B) (d : listObj o [] ⟶ listObj o D) :
    listObj o [] ⟶ listObj o L :=
  d ≫ inWord (L' := [flip a] ++ ([] ++ (a :: D))) [] D rfl rfl (P.unit a) ≫
    inWord [flip a] (a :: D) rfl h c

variable {a : ι} {B B' D D' L L' Y Y' : List ι}

/-- A morphism inside the value under a strand. -/
theorem overArc_comp_left {U W : List ι} (h : L = [flip a] ++ (B ++ (a :: D)))
    (h' : L' = [flip a] ++ (B' ++ (a :: D))) (k : B = U ++ (Y ++ W)) (k' : B' = U ++ (Y' ++ W))
    (e : L = (flip a :: U) ++ (Y ++ (W ++ a :: D)))
    (e' : L' = (flip a :: U) ++ (Y' ++ (W ++ a :: D)))
    (c : listObj o [] ⟶ listObj o B) (d : listObj o [] ⟶ listObj o D)
    (g : listObj o Y ⟶ listObj o Y') :
    P.overArc a h' (c ≫ inWord U W k k' g) d =
      P.overArc a h c d ≫ inWord (flip a :: U) (W ++ a :: D) e e' g := by
  simp only [overArc, inWord_of_comp, inWord_nest, Category.assoc]
  congr 2
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [h]

/-- A morphism inside the value behind a strand. -/
theorem overArc_comp_right {U W : List ι} (h : L = [flip a] ++ (B ++ (a :: D)))
    (h' : L' = [flip a] ++ (B ++ (a :: D'))) (k : D = U ++ (Y ++ W)) (k' : D' = U ++ (Y' ++ W))
    (e : L = (flip a :: (B ++ a :: U)) ++ (Y ++ W))
    (e' : L' = (flip a :: (B ++ a :: U)) ++ (Y' ++ W))
    (c : listObj o [] ⟶ listObj o B) (d : listObj o [] ⟶ listObj o D)
    (g : listObj o Y ⟶ listObj o Y') :
    P.overArc a h' c (d ≫ inWord U W k k' g) =
      P.overArc a h c d ≫ inWord (flip a :: (B ++ a :: U)) W e e' g := by
  simp only [overArc, Category.assoc]
  rw [inWord_swap'_assoc (g := g) (f := P.unit a) (M := U) (eU := by simp) (eW := by simp [k']),
    inWord_swap' (g := g) (f := c) (M := a :: U) (eU := by simp) (eW := by simp [k'])]
  congr 1
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
      simp [h, k]

variable {P}

/-- A value joined to the legs on its left is the value followed by the bent legs. -/
theorem comp_close (hP : P.IsCyclic) {X L M : List ι} (h : L = revFlip flip X ++ M)
    (k : L = [] ++ (revFlip flip X ++ M)) (k' : M = [] ++ ([] ++ M))
    (c : listObj o [] ⟶ listObj o L) (g : listObj o [] ⟶ listObj o X) :
    c ≫ inWord [] M k k' (P.close X rfl g) = g ≫ P.bend X h c := by
  subst h
  have e := glue_comm (P := P) [] X M (A := X) (A' := M ++ revFlip flip X) (M := M ++ []) g c
    (by simp [P.revFlip_revFlip']) (by simp) (by simp) (by simp) (by simp) rfl (by simp) rfl
  have e' := turn_comp_left hP (U := revFlip flip X) (U' := []) (V := M) (L' := M ++ revFlip flip X)
    (M' := M ++ []) (A := []) (B := M) (S := []) rfl rfl (by simp) rfl k k' (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) c (P.close X rfl g)
  rw [P.turn_nil X, P.bend_castIso] at e
  have e'' := e'.trans e.symm
  rw [turn_nil, turn_nil] at e''
  have e3 := (cancel_mono _).1 e''
  rw [e3, inWord_whole]
  simp

/-- A value bent with its last legs first. -/
theorem bend_turn_last (hP : P.IsCyclic) {X A L L' : List ι} (h : L = A ++ revFlip flip X)
    (h' : L' = revFlip flip X ++ A) (k : X = [] ++ ([] ++ X)) (k' : L ++ X = [] ++ (L ++ X))
    (l : L ++ X = A ++ ((revFlip flip X ++ revFlip flip (revFlip flip X)) ++ []))
    (l' : A = A ++ ([] ++ [])) (c : listObj o [] ⟶ listObj o L) :
    P.bend X h' (P.turn A (revFlip flip X) h h' c) =
      inWord [] X k k' c ≫ inWord A [] l l' (P.cap (revFlip flip X)) := by
  rw [← P.bend_turn h' h k k' l l', hP]

/-- A node with an end at a strand and the other ends at the two values that the strand
separates. -/
theorem overArc_comp_close (hP : P.IsCyclic) {a : ι} {A U Y Z G L L' L₁ L₂ M M' N : List ι}
    (h₁ : L₁ = A ++ revFlip flip Y) (h₂ : L₂ = revFlip flip Z ++ U)
    (h : L = [flip a] ++ (L₁ ++ (a :: L₂))) (hG : G = Z ++ flip a :: Y)
    (k : L = (flip a :: A) ++ (revFlip flip G ++ U))
    (k' : L' = (flip a :: A) ++ ([] ++ U)) (hM : M = revFlip flip Y ++ A)
    (l : L₂ = revFlip flip Z ++ ([] ++ U)) (l' : M' = revFlip flip Z ++ (M ++ U))
    (hM' : M' = revFlip flip (Y ++ Z) ++ (A ++ U)) (hN : N = (flip a :: Y) ++ Z)
    (m : N = [flip a] ++ ((Y ++ Z) ++ [])) (m' : L' = [flip a] ++ ((A ++ U) ++ []))
    (c : listObj o [] ⟶ listObj o L₁) (d : listObj o [] ⟶ listObj o L₂)
    (g : listObj o [] ⟶ listObj o G) :
    P.overArc a h c d ≫ inWord (flip a :: A) U k k' (P.close G rfl g) =
      P.turn Z (flip a :: Y) hG hN g ≫ inWord [flip a] [] m m' (P.bend (Y ++ Z) hM'
        (d ≫ inWord (revFlip flip Z) U l l' (P.turn A (revFlip flip Y) h₁ hM c))) := by
  subst hG
  trans d ≫ inWord (L' := flip a :: (Y ++ U)) [] U (by simp [h₂]) (by simp)
      (P.bend (revFlip flip Z) (V := flip a :: Y) (by simp [P.revFlip_revFlip']) g) ≫
    inWord (L' := flip a :: (L₁ ++ (Y ++ U))) [flip a] (Y ++ U) (by simp) (by simp) c ≫
      inWord (flip a :: A) U (by simp [h₁, P.revFlip_revFlip']) k' (P.cap (revFlip flip Y))
  · have e : revFlip flip (Z ++ flip a :: Y) = (revFlip flip Y ++ [a]) ++ revFlip flip Z := by
      simp [revFlip_cons, P.flip_flip]
    have hz : inWord (L := [flip a]) (L' := [flip a, a, flip a]) [] [flip a] (by simp) (by simp)
        (P.unit a) ≫ inWord (X := [a] ++ revFlip flip [a]) (L' := [flip a]) [flip a] [] (by simp)
          (by simp) (P.cap [a]) = 𝟙 _ := by
      rw [P.cap_singleton]
      exact P.zag a
    rw [close, P.bend_congr e _ (by simp [P.revFlip_revFlip', revFlip_cons]),
      P.bend_append _ (by simp [P.revFlip_revFlip', revFlip_cons]) (by simp) (by simp) (by simp)
        (by simp), P.cap_append _ [a] (by simp only [revFlip_append, List.append_assoc]) (by simp),
      P.bend_target (show revFlip flip (revFlip flip Y ++ [a]) ++ [] = flip a :: Y by
        simp [P.revFlip_revFlip']) _ (by simp [P.revFlip_revFlip'])]
    simp only [overArc, inWord_of_comp, inWord_nest, inWord_castIso, Category.assoc,
      castIso_comp_inWord_assoc]
    rw [inWord_swap_assoc (U := [flip a]) (M := [a]) (eU := by simp [h₁]) (eW := by simp [h₂]),
      inWord_swap_assoc (U := []) (M := []) (eU := by simp) (eW := by simp [h₂]),
      inWord_swap_assoc (U := [flip a]) (M := []) (f := c) (g := P.cap [a]) (eU := by simp [h₁])
        (eW := by simp [P.revFlip_revFlip']),
      inWord_lift_assoc [] (Y ++ U) hz (by simp) (by simp) (by simp)
        (by simp [P.revFlip_revFlip']), castIso_comp_inWord_assoc]
    congr 1
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
        simp [h₁, P.revFlip_revFlip']
  · rw [P.bend_insert (V₁ := A) (V₂ := U) h₂ hM l l' hM' (by simp) (by simp) (by simp) (by simp),
      bend_turn_last hP h₁ hM (by simp) (by simp) (by simp [h₁, P.revFlip_revFlip']) (by simp)]
    simp only [inWord_of_comp, inWord_nest, Category.assoc]
    have e : d = P.unbend (P.bend Z h₂ d) ≫ (castIso o h₂.symm).hom := by
      rw [unbend_bend]
      simp
    conv_lhs => rw [e]
    simp only [unbend, turn, Category.assoc, castIso_comp_inWord_assoc]
    rw [inWord_swap'_assoc (U := []) (M := []) (eU := by simp) (eW := by simp),
      inWord_swap'_assoc (U := [flip a]) (M := Y) (eU := by simp) (eW := by simp),
      inWord_swap' (U := flip a :: A) (M := []) (eU := by simp [h₁, P.revFlip_revFlip'])
        (eW := by simp)]
    congr 1
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
        (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))) <;> simp [hN, h₁, k']

variable {N : ν → List (ι × κ)} {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}

/-- The two pictures that a strand separates have different keys. -/
theorem IsPicture.disjoint_of_strand {s t : Multiset ν} {x y : ι × κ} {B D : List (ι × κ)}
    {L L₁ L₂ : List ι} {c : listObj o [] ⟶ listObj o L} {c₁ : listObj o [] ⟶ listObj o L₁}
    {c₂ : listObj o [] ⟶ listObj o L₂} (hF : P.IsPicture N f (s + t) (x :: (B ++ y :: D)) L c)
    (h₁ : P.IsPicture N f s B L₁ c₁) (h₂ : P.IsPicture N f t D L₂ c₂) :
    Disjoint (pictureKeys N s B) (pictureKeys N t D) := by
  classical
  refine Multiset.disjoint_left.2 @fun k hk hk' => ?_
  have e₁ := Multiset.count_pos.2 hk
  have e₂ := Multiset.count_pos.2 hk'
  have e₃ := h₁.count_keys k
  have e₄ := h₂.count_keys k
  have e₅ := hF.count_keys k
  rw [pictureKeys_arc, Multiset.count_add, Multiset.count_add] at e₅
  omega

/-- The legs that meet the legs that meet a word are the word. -/
theorem revKeyed_revKeyed (P : LetterPairing o flip) (l : List (ι × κ)) :
    revKeyed flip (revKeyed flip l) = l := by
  simp [revKeyed, Function.comp_def, P.flip_flip]

/-- A node whose first end is changed twice. -/
theorem exists_turnNode (hP : P.IsCyclic) {v : ν} {U V Y Z : List (ι × κ)} {x : ι × κ}
    (e : N v = U ++ V) (e' : V ++ U = Z ++ x :: Y) :
    ∃ (Y' Z' : List (ι × κ)) (e₁ : N v = Y' ++ x :: Z'), Z' ++ Y' = Y ++ Z ∧
      ∀ {L : List ι} (h : (V ++ U).map Prod.fst = Z.map Prod.fst ++ x.1 :: Y.map Prod.fst)
        (h' : L = (x.1 :: Y.map Prod.fst) ++ Z.map Prod.fst)
        (k : ((x :: Z') ++ Y').map Prod.fst = L),
        P.turn (Z.map Prod.fst) (x.1 :: Y.map Prod.fst) h h' (P.turnNode N f e) =
          P.turnNode N f e₁ ≫ (castIso o k).hom := by
  obtain ⟨U', V', h1, h2, g, g', h3⟩ := IsForest.exists_turn_turn hP (A := U) (B := V) (U := Z)
    (V := x :: Y) (L₀ := (N v).map Prod.fst) (L₁ := (V ++ U).map Prod.fst)
    (L₂ := ((x :: Y) ++ Z).map Prod.fst) (by simp [e]) (by simp) e' (by simp [e']) (by simp) (f v)
  have key : ∀ {L : List ι} (h : (V ++ U).map Prod.fst = Z.map Prod.fst ++ x.1 :: Y.map Prod.fst)
      (h' : L = (x.1 :: Y.map Prod.fst) ++ Z.map Prod.fst)
      (k : L = V'.map Prod.fst ++ U'.map Prod.fst),
      P.turn (Z.map Prod.fst) (x.1 :: Y.map Prod.fst) h h' (P.turnNode N f e) =
        P.turn (U'.map Prod.fst) (V'.map Prod.fst) g k (f v) := by
    intro L h h' k
    have e2 : ((x :: Y) ++ Z).map Prod.fst = L := by simp [h']
    rw [← P.turn_castIso g e2 g' k, ← h3]
    exact (P.turn_castIso _ e2 _ _ _).symm
  rcases V' with _ | ⟨y, V'⟩
  · obtain rfl : U' = x :: (Y ++ Z) := by simpa using h2.symm
    refine ⟨[], Y ++ Z, (e.trans h1).trans (by simp), by simp, ?_⟩
    intro L h h' k
    rw [key h h' (by simpa using k.symm)]
    simp only [turnNode, List.map_nil, turn_nil, IsForest.turn_all hP, Category.assoc,
      castIso_hom_trans]
  · obtain ⟨rfl, h4⟩ := List.cons.inj h2
    refine ⟨U', V', e.trans h1, h4.symm, ?_⟩
    intro L h h' k
    rw [key h h' (by simpa using k.symm), turnNode, P.turn_castIso]

variable (P N f) in
/-- A picture as it is read from its first leg: a strand to another leg separates it, or the first
leg is an end of a node and the other ends of the node are joined to the rest. -/
inductive IsRead : Multiset ν → List (ι × κ) → (L : List ι) → (listObj o [] ⟶ listObj o L) → Prop
  /-- A strand from the first leg to another one. -/
  | strand {s t : Multiset ν} {B D : List (ι × κ)} {a : ι} {k : κ} {L : List ι}
      {c : listObj o [] ⟶ listObj o (B.map Prod.fst)}
      {d : listObj o [] ⟶ listObj o (D.map Prod.fst)}
      (h : L = [flip a] ++ (B.map Prod.fst ++ (a :: D.map Prod.fst))) :
      P.IsPicture N f s B (B.map Prod.fst) c → P.IsPicture N f t D (D.map Prod.fst) d →
      IsRead (s + t) ((flip a, k) :: (B ++ (a, k) :: D)) L (P.overArc a h c d)
  /-- An end of a node as the first leg. -/
  | node {s : Multiset ν} {v : ν} {Y Z B : List (ι × κ)} {x : ι × κ} {L L₀ : List ι}
      {c : listObj o [] ⟶ listObj o L₀} (e : N v = Y ++ x :: Z)
      (h₀ : L₀ = revFlip flip ((Z ++ Y).map Prod.fst) ++ B.map Prod.fst)
      (h : ((x :: Z) ++ Y).map Prod.fst = [x.1] ++ ((Z ++ Y).map Prod.fst ++ []))
      (h' : L = [x.1] ++ (B.map Prod.fst ++ [])) :
      P.IsPicture N f s (revKeyed flip (Z ++ Y) ++ B) L₀ c →
      IsRead (v ::ₘ s) (x :: B) L
        (P.turnNode N f e ≫ inWord [x.1] [] h h' (P.bend ((Z ++ Y).map Prod.fst) h₀ c))

namespace IsRead

variable {s t : Multiset ν} {x : ι × κ} {l l' A U m : List (ι × κ)} {L L' M : List ι}
  {c : listObj o [] ⟶ listObj o L} {d : listObj o [] ⟶ listObj o M}

/-- A picture read with other lists. -/
theorem congr (hR : P.IsRead N f s l L c) (es : s = t) (e : l = l') (e' : L = L')
    {c' : listObj o [] ⟶ listObj o L'} (hc : c ≫ (castIso o e').hom = c') :
    P.IsRead N f t l' L' c' := by
  subst es e e' hc
  simpa using hR

/-- Another picture inserted behind the first leg. -/
theorem insert (hP : P.IsCyclic) (hR : P.IsRead N f s l L c) (e : l = x :: (A ++ U))
    (hd : P.IsPicture N f t m M d) (hdis : Disjoint (pictureKeys N s l) (pictureKeys N t m))
    (h : L = (x :: A).map Prod.fst ++ ([] ++ U.map Prod.fst))
    (h' : L' = (x :: A).map Prod.fst ++ (M ++ U.map Prod.fst)) :
    P.IsRead N f (s + t) (x :: (A ++ (m ++ U))) L'
      (c ≫ inWord ((x :: A).map Prod.fst) (U.map Prod.fst) h h' d) := by
  have hm := hd.letters_eq
  cases hR with
  | @strand s₁ s₂ B D a k L c₁ c₂ hL h₁ h₂ =>
    obtain ⟨rfl, e₁⟩ := List.cons.inj e
    rcases append_eq_append_cons e₁.symm with ⟨R, rfl, rfl⟩ | ⟨R, rfl, rfl⟩
    · have h₃ := h₂.insertAt (L' := (R ++ (m ++ U)).map Prod.fst) hP hd (hdis.mono_left (by
        rw [pictureKeys_arc]
        exact (Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _))) (by simp)
          (by simp [hm])
      refine (IsRead.strand (a := a) (k := k) (L := L') (by simp [h', hm]) h₁ h₃).congr (by abel)
        (by simp) rfl ?_
      rw [castIso_refl, Iso.refl_hom, Category.comp_id,
        P.overArc_comp_right hL _ _ _ (by simp [h]) (by simp [h'])]
      congr 1
      refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp
    · have h₃ := h₁.insertAt (L' := (A ++ (m ++ R)).map Prod.fst) hP hd (hdis.mono_left (by
        rw [pictureKeys_arc, add_assoc]
        exact Multiset.le_add_right _ _)) (by simp) (by simp [hm])
      refine (IsRead.strand (a := a) (k := k) (L := L') (by simp [h', hm]) h₃ h₂).congr (by abel)
        (by simp) rfl ?_
      rw [castIso_refl, Iso.refl_hom, Category.comp_id,
        P.overArc_comp_left hL _ _ _ (by simp [h]) (by simp [h'])]
      congr 1
      refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp
  | @node s v Y Z B y L L₀ c₀ e₀ h₀ g g' hc₀ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    have h₃ := (hc₀.congr (l' := (revKeyed flip (Z ++ Y) ++ A) ++ U) rfl (by simp) rfl rfl).insertAt
      (L' := (revKeyed flip (Z ++ Y) ++ (A ++ (m ++ U))).map Prod.fst) hP hd (hdis.mono_left (by
        rw [pictureKeys_node (flip := flip) _ _ e₀, List.append_assoc]
        exact Multiset.le_add_right _ _)) (by simp [h₀]) (by simp [hm])
    refine (IsRead.node (B := A ++ (m ++ U)) (L := L') e₀ (by simp) g (by simp [h', hm])
      (h₃.congr rfl (by simp) rfl rfl)).congr (by simp) rfl rfl ?_
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
    rw [P.bend_comp h₀ _ (U := A.map Prod.fst) (by simp) _ _ (by simp) (by simp [hm]),
      inWord_of_comp, inWord_nest]
    congr 1
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [g']

/-- A node joined behind the first leg. -/
theorem join (hP : P.IsCyclic) (hR : P.IsRead N f s l L c) (hF : P.IsPicture N f s l M d)
    {v : ν} {V₁ V₂ : List (ι × κ)}
    (e : N v = V₁ ++ V₂) (hl : l = x :: (A ++ (revKeyed flip (V₂ ++ V₁) ++ U)))
    (h : L = (x :: A).map Prod.fst ++ (revFlip flip ((V₂ ++ V₁).map Prod.fst) ++ U.map Prod.fst))
    (h' : L' = (x :: A).map Prod.fst ++ ([] ++ U.map Prod.fst)) :
    P.IsRead N f (v ::ₘ s) (x :: (A ++ U)) L'
      (c ≫ inWord ((x :: A).map Prod.fst) (U.map Prod.fst) h h'
        (P.close ((V₂ ++ V₁).map Prod.fst) rfl (P.turnNode N f e))) := by
  cases hR with
  | @strand s₁ s₂ B D a k L c₁ c₂ hL h₁ h₂ =>
    obtain ⟨rfl, e₁⟩ := List.cons.inj hl
    rcases append_eq_append_cons e₁.symm with ⟨R, rfl, rfl⟩ | ⟨R, e₂, rfl⟩
    · have h₃ := h₂.joinAt (L' := (R ++ U).map Prod.fst) hP e (by simp) (by simp)
      refine (IsRead.strand (a := a) (k := k) (L := L') (by simp [h']) h₁ h₃).congr (by simp)
        (by simp) rfl ?_
      rw [castIso_refl, Iso.refl_hom, Category.comp_id,
        P.overArc_comp_right hL _ _ _ (by simp [h]) (by simp [h'])]
      congr 1
      refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp
    · rcases append_eq_append_cons e₂ with ⟨R', e₃, rfl⟩ | ⟨R', rfl, rfl⟩
      · have e₄ : V₂ ++ V₁ = revKeyed flip R' ++ (flip a, k) :: revKeyed flip R := by
          rw [← revKeyed_revKeyed P (V₂ ++ V₁), e₃]
          simp [revKeyed_cons]
        obtain ⟨Y', Z', e₅, e₆, e₇⟩ := exists_turnNode (f := f) hP e e₄
        have h₃ := h₁.turn (U := A) (V := R) (L' := (R ++ A).map Prod.fst) (by simp) (by simp)
        have h₄ := h₂.insertAt (L' := (R' ++ ((R ++ A) ++ U)).map Prod.fst) hP h₃
          (by
            rw [pictureKeys_perm N s₁ (l := R ++ A) List.perm_append_comm]
            exact (IsPicture.disjoint_of_strand hF h₁ h₂).symm) (by simp) (by simp)
        refine (IsRead.node (x := (flip a, k)) (B := A ++ U) (L := L') e₅
          (by simp [e₆, P.revFlip_revFlip']) (by simp) (by simp [h']) (h₄.congr (by abel)
            (by simp [e₆, revKeyed_revKeyed P]) rfl rfl)).congr rfl rfl rfl ?_
        have hR : R.map Prod.fst = revFlip flip ((revKeyed flip R).map Prod.fst) := by
          simp [P.revFlip_revFlip']
        have hR' : R'.map Prod.fst = revFlip flip ((revKeyed flip R').map Prod.fst) := by
          simp [P.revFlip_revFlip']
        have h₆ : ((Z' ++ Y').map Prod.fst) = (revKeyed flip R).map Prod.fst ++
            (revKeyed flip R').map Prod.fst := by rw [e₆, List.map_append]
        simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
        have key := overArc_comp_close hP (a := a) (A := A.map Prod.fst) (U := U.map Prod.fst)
          (Y := (revKeyed flip R).map Prod.fst) (Z := (revKeyed flip R').map Prod.fst)
          (L' := L') (M := (R ++ A).map Prod.fst) (M' := (R' ++ ((R ++ A) ++ U)).map Prod.fst)
          (N := ((flip a, k) :: (Z' ++ Y')).map Prod.fst)
          (by rw [← hR, List.map_append]) (by rw [← hR', List.map_append]) hL
          (by simp [e₄]) h h' (by rw [← hR, List.map_append]) (by rw [← hR']; simp)
          (by rw [← hR']; simp) (by simp [P.revFlip_revFlip']) (by simp [h₆]) (by simp [h₆])
          (by simp [h']) c₁ c₂ (P.turnNode N f e)
        rw [e₇ (by simp [e₄]) (by rw [List.map_cons, h₆, List.cons_append]) (by simp)] at key
        simp only [← hR, ← hR', Category.assoc, castIso_comp_inWord] at key
        refine Eq.trans ?_ key.symm
        rw [P.bend_congr h₆ _ (by simp [P.revFlip_revFlip']), inWord_of_comp, inWord_castIso,
          castIso_comp_inWord,
          P.bend_target (show (A ++ U).map Prod.fst = A.map Prod.fst ++ U.map Prod.fst by simp) _
            (by simp [P.revFlip_revFlip']), inWord_of_comp, inWord_castIso, inWord_comp_castIso]
      · have h₃ := h₁.joinAt (L' := (A ++ R').map Prod.fst) hP e (by simp) (by simp)
        refine (IsRead.strand (a := a) (k := k) (L := L') (by simp [h']) h₃ h₂).congr (by simp)
          (by simp) rfl ?_
        rw [castIso_refl, Iso.refl_hom, Category.comp_id,
          P.overArc_comp_left hL _ _ _ (by simp [h]) (by simp [h'])]
        congr 1
        refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp
  | @node s w Y Z B y L L₀ c₀ e₀ h₀ g g' hc₀ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    have h₃ := (hc₀.congr
      (l' := (revKeyed flip (Z ++ Y) ++ A) ++ (revKeyed flip (V₂ ++ V₁) ++ U)) rfl (by simp) rfl
        rfl).joinAt (L' := (revKeyed flip (Z ++ Y) ++ (A ++ U)).map Prod.fst) hP e (by simp [h₀])
          (by simp)
    refine (IsRead.node (B := A ++ U) (L := L') e₀ (by simp) g (by simp [h'])
      (h₃.congr rfl (by simp) rfl rfl)).congr (Multiset.cons_swap _ _ _) rfl rfl ?_
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
    rw [P.bend_comp h₀ _ (U := A.map Prod.fst) (by simp) _ _ (by simp) (by simp),
      inWord_of_comp, inWord_nest]
    congr 1
    refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
      (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [g']

/-- All turned pictures are read from their first leg when those are that start in the second
word. -/
theorem turn_of_cons (hP : P.IsCyclic) (H : ∀ (U : List (ι × κ)) (x : ι × κ) (V : List (ι × κ))
      {L' : List ι}, l = U ++ x :: V → ∀ (g : L = U.map Prod.fst ++ (x :: V).map Prod.fst)
        (g' : L' = (x :: V).map Prod.fst ++ U.map Prod.fst), P.IsRead N f s (x :: (V ++ U)) L'
          (P.turn (U.map Prod.fst) ((x :: V).map Prod.fst) g g' c))
    (hl : l ≠ []) (U V : List (ι × κ)) {L' : List ι} (e : l = U ++ V)
    (g : L = U.map Prod.fst ++ V.map Prod.fst) (g' : L' = V.map Prod.fst ++ U.map Prod.fst) :
    P.IsRead N f s (V ++ U) L' (P.turn (U.map Prod.fst) (V.map Prod.fst) g g' c) := by
  rcases V with _ | ⟨x, V⟩
  · rcases U with _ | ⟨x, U⟩
    · exact absurd e hl
    · have := H [] x U (L' := L') (by simpa using e) (by simpa using g) (by simpa using g')
      rw [List.append_nil] at this
      simp only [List.map_nil] at this ⊢
      rw [turn_nil] at this
      rwa [IsForest.turn_all hP]
  · exact H U x V e g g'

end IsRead

namespace IsPicture

variable {s t : Multiset ν} {l : List (ι × κ)} {L : List ι} {c : listObj o [] ⟶ listObj o L}

/-- A turned picture is read from its first leg. -/
theorem isRead_turn (hP : P.IsCyclic) (hF : P.IsPicture N f s l L c) :
    ∀ (U : List (ι × κ)) (x : ι × κ) (V : List (ι × κ)) {L' : List ι}, l = U ++ x :: V →
      ∀ (g : L = U.map Prod.fst ++ (x :: V).map Prod.fst)
        (g' : L' = (x :: V).map Prod.fst ++ U.map Prod.fst),
        P.IsRead N f s (x :: (V ++ U)) L'
          (P.turn (U.map Prod.fst) ((x :: V).map Prod.fst) g g' c) := by
  induction hF with
  | nil => simp
  | arc a k =>
    intro U x V L' e g g'
    rcases U with _ | ⟨y, _ | ⟨z, U⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj e
      refine (IsRead.strand (a := a) (k := k) (L := L') (B := []) (D := []) (by simpa using g')
        .nil .nil).congr (by simp) (by simp) rfl ?_
      simp only [overArc, List.map_nil, turn_nil, Category.id_comp, castIso_refl, Iso.refl_hom,
        Category.comp_id]
      rw [inWord_whole, inWord_id]
      simp
    · obtain ⟨hy, e₁⟩ := List.cons.inj e
      subst hy
      obtain ⟨rfl, rfl⟩ := List.cons.inj e₁
      refine (IsRead.strand (a := flip a) (k := k) (L := L') (B := []) (D := [])
        (by simpa [P.flip_flip] using g') .nil .nil).congr (by simp) (by simp [P.flip_flip]) rfl ?_
      simp only [overArc, List.map_nil, Category.id_comp, castIso_refl, Iso.refl_hom,
        Category.comp_id]
      have key := P.turn_unit a (L₁ := [flip a, a]) (L₂ := L') rfl (by simp) rfl
        (by simpa using g') (by simpa [P.flip_flip] using g')
      rw [inWord_whole] at key
      simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at key
      rw [inWord_id, inWord_comp_castIso]
      exact key.symm
    · simp at e
  | @append s t l m L M K c d h h' hc hd hdis ih₁ ih₂ =>
    intro U x V L' e g g'
    rcases append_eq_append_cons e with ⟨R, rfl, rfl⟩ | ⟨R, rfl, rfl⟩
    · have h1 := (ih₁ U x R (L' := (x :: (R ++ U)).map Prod.fst) rfl (by simpa using hc.letters_eq)
        (by simp)).insert (L' := L') hP rfl hd (by
          rwa [← List.cons_append, pictureKeys_perm N s List.perm_append_comm]) (by simp)
            (by simp [g', hd.letters_eq])
      refine h1.congr rfl (by simp) rfl ?_
      have hm := hd.letters_eq
      have hl := hc.letters_eq
      rw [castIso_refl, Iso.refl_hom, Category.comp_id, P.turn_comp (V := (x :: R).map Prod.fst)
        (L := L) (L' := (x :: (R ++ U)).map Prod.fst) (T := (x :: R).map Prod.fst)
        (B := U.map Prod.fst) (by simpa using hl) (by simp) g g' h h' (by simpa using hl)
        (by simp) (by simp [g', hm]) (by simp) (by simp) (by simp [hm])]
    · have h1 := (ih₂ R x V (L' := (x :: (V ++ R)).map Prod.fst) rfl
        (by simpa using hd.letters_eq) (by simp)).insert (L' := L') hP rfl hc (by
          rw [← List.cons_append, pictureKeys_perm N t List.perm_append_comm]
          exact hdis.symm) (by simp) (by simp [g', hc.letters_eq])
      refine h1.congr (add_comm _ _) (by simp) rfl ?_
      have hm := hd.letters_eq
      have hl := hc.letters_eq
      rw [castIso_refl, Iso.refl_hom, Category.comp_id, inWord_swap_values (eU := rfl) (eW := rfl),
        turn_comp_left hP (U := R.map Prod.fst) (V := (x :: V).map Prod.fst) (L := M)
          (L' := (x :: (V ++ R)).map Prod.fst) (B := (x :: V).map Prod.fst) (S := R.map Prod.fst)
          (by simpa using hm) (by simp) g g' (by simp) (by simp [h']) (by simpa using hm) (by simp)
          (by simp [g', hl]) (by simp) (by simp) (by simp [hl])]
  | @turn s A B L L₁ c h h' _ ih =>
    intro U x V L' e g g'
    obtain ⟨U', V', h1, h2, q, q', e1⟩ := IsForest.exists_turn_turn hP h h' e g g' c
    have := IsRead.turn_of_cons hP ih (by rintro hn; simp [hn] at h1; simp [h1] at h2) U' V' h1 q q'
    rw [← h2] at this
    rw [e1]
    exact this
  | @join s v V₁ V₂ M L L₁ c e h h' hc ih =>
    intro U x V L' e₀ g g'
    subst e₀
    have h1 := (ih (revKeyed flip (V₂ ++ V₁) ++ U) x V
      (L' := (x :: (V ++ (revKeyed flip (V₂ ++ V₁) ++ U))).map Prod.fst) (by simp)
      (by simpa using hc.letters_eq) (by simp)).join (L' := L') hP
        ((hc.congr rfl (by simp) rfl rfl).turn (U := revKeyed flip (V₂ ++ V₁) ++ U) (V := x :: V)
          (by simpa using hc.letters_eq) rfl) e rfl (by simp)
        (by simp [g'])
    refine h1.congr rfl rfl rfl ?_
    rw [castIso_refl, Iso.refl_hom, Category.comp_id,
        turn_comp_left hP (U := (revKeyed flip (V₂ ++ V₁) ++ U).map Prod.fst)
          (V := (x :: V).map Prod.fst) (L := L)
          (L' := (x :: (V ++ (revKeyed flip (V₂ ++ V₁) ++ U))).map Prod.fst)
          (B := (x :: V).map Prod.fst) (S := U.map Prod.fst)
          (by simpa using hc.letters_eq) (by simp) g g' h h' g (by simp)
          (by simp [g']) (by simp) (by simp) (by simp)]

/-- **Every picture with legs is read from its first leg.** -/
theorem isRead (hP : P.IsCyclic) (hF : P.IsPicture N f s l L c) (hl : l ≠ []) :
    P.IsRead N f s l L c := by
  obtain ⟨x, V, rfl⟩ := List.exists_cons_of_ne_nil hl
  have h := hF.letters_eq
  refine (hF.isRead_turn hP [] x V (L' := L) rfl (by simpa using h) (by simpa using h)).congr rfl
    (by simp) rfl ?_
  simp [turn_nil]

end IsPicture

end LetterPairing

end BordismPresentation.StringNets
