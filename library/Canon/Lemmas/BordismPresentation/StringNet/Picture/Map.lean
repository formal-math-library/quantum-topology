/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Basic

/-!
# Planar pictures with renamed keys and other nodes

A planar picture stays one, with its value, when its keys are renamed without two becoming one and
its nodes are replaced by others that are the same up to the choice of a first end.

## Main definitions and results

* `mapKeys`: a keyed word with its keys renamed.
* `LetterPairing.IsTurnedNode`: two nodes are the same up to the names of the keys and the choice of
  a first end.
* `LetterPairing.IsPicture.map`: a picture with renamed keys and other nodes.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z z' t t'

variable {ι : Type w} {κ : Type z} {κ' : Type z'} {ν : Type t} {ν' : Type t'}

/-- A keyed word with its keys renamed. -/
def mapKeys (σ : κ → κ') (l : List (ι × κ)) : List (ι × κ') := l.map fun x => (x.1, σ x.2)

@[simp]
theorem mapKeys_nil (σ : κ → κ') : mapKeys σ ([] : List (ι × κ)) = [] := rfl

@[simp]
theorem mapKeys_cons (σ : κ → κ') (x : ι × κ) (l : List (ι × κ)) :
    mapKeys σ (x :: l) = (x.1, σ x.2) :: mapKeys σ l := rfl

@[simp]
theorem mapKeys_append (σ : κ → κ') (l m : List (ι × κ)) :
    mapKeys σ (l ++ m) = mapKeys σ l ++ mapKeys σ m := List.map_append

@[simp]
theorem map_fst_mapKeys (σ : κ → κ') (l : List (ι × κ)) :
    (mapKeys σ l).map Prod.fst = l.map Prod.fst := by
  simp [mapKeys, Function.comp_def]

@[simp]
theorem map_snd_mapKeys (σ : κ → κ') (l : List (ι × κ)) :
    (mapKeys σ l).map Prod.snd = (l.map Prod.snd).map σ := by
  simp [mapKeys, Function.comp_def]

@[simp]
theorem revKeyed_mapKeys (flip : ι → ι) (σ : κ → κ') (l : List (ι × κ)) :
    revKeyed flip (mapKeys σ l) = mapKeys σ (revKeyed flip l) := by
  simp [mapKeys, revKeyed, Function.comp_def]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C} {flip : ι → ι}

namespace LetterPairing

variable (P : LetterPairing o flip) (N : ν → List (ι × κ)) (N' : ν' → List (ι × κ'))
  (f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst))
  (f' : ∀ v, listObj o [] ⟶ listObj o ((N' v).map Prod.fst)) (σ : κ → κ')

/-- The node `v'` is the node `v` with its keys renamed and perhaps another first end. -/
def IsTurnedNode (v : ν) (v' : ν') : Prop :=
  ∃ (U V : List (ι × κ')) (e : N' v' = U ++ V) (h : (V ++ U).map Prod.fst = (N v).map Prod.fst),
    V ++ U = mapKeys σ (N v) ∧ P.turnNode N' f' e ≫ (castIso o h).hom = f v

/-- The evaluation of the legs that meet an equal word. -/
theorem inWord_close_castIso {X X' L M : List ι} (e : X = X') (g : listObj o [] ⟶ listObj o X)
    (h : L = [] ++ (revFlip flip X ++ M)) (k : L = [] ++ (revFlip flip X' ++ M))
    (h' : M = [] ++ ([] ++ M)) : inWord [] M h h' (P.close X rfl g) =
      inWord [] M k h' (P.close X' rfl (g ≫ (castIso o e).hom)) := by
  subst e
  simp

variable {P N N' f f' σ}

/-- Nodes that are the same up to the choice of a first end agree from every first end. -/
theorem IsTurnedNode.exists_turnNode (hP : P.IsCyclic) {v : ν} {v' : ν'}
    (hv : P.IsTurnedNode N N' f f' σ v v') {U V : List (ι × κ)} (e : N v = U ++ V) :
    ∃ (U' V' : List (ι × κ')) (e' : N' v' = U' ++ V')
      (h : (V' ++ U').map Prod.fst = (V ++ U).map Prod.fst),
      V' ++ U' = mapKeys σ (V ++ U) ∧
        P.turnNode N' f' e' ≫ (castIso o h).hom = P.turnNode N f e := by
  obtain ⟨A, B, e₀, h, h₀, hv⟩ := hv
  obtain ⟨U', V', h1, h2, g, g', h3⟩ := IsForest.exists_turn_turn hP (A := A) (B := B)
    (U := mapKeys σ U) (V := mapKeys σ V) (L₀ := (N' v').map Prod.fst)
    (L₁ := (B ++ A).map Prod.fst) (L₂ := (V ++ U).map Prod.fst) (by simp [e₀]) (by simp)
    (by rw [h₀, e, mapKeys_append]) (by simp [h, e]) (by simp) (f' v')
  have h4 : V' ++ U' = mapKeys σ (V ++ U) := by rw [← h2, mapKeys_append]
  refine ⟨U', V', e₀.trans h1, by rw [h4, map_fst_mapKeys], h4, ?_⟩
  rw [turnNode, P.turn_castIso _ _ _ g', ← h3, turnNode, ← hv, P.turn_castIso_left,
    P.turn_congr (map_fst_mapKeys σ U) (map_fst_mapKeys σ V)]
  rfl

namespace IsPicture

variable {s t : Multiset ν} {s' : Multiset ν'} {l : List (ι × κ)} {L : List ι}
  {c : listObj o [] ⟶ listObj o L}

/-- The keys of a picture with other nodes. -/
theorem pictureKeys_map (hs : Multiset.Rel (P.IsTurnedNode N N' f f' σ) s s')
    (l : List (ι × κ)) :
    pictureKeys N' s' (mapKeys σ l) = (pictureKeys N s l).map σ := by
  have h : (s'.bind fun v => (((N' v).map Prod.snd : List κ') : Multiset κ')) =
      (s.bind fun v => (((N v).map Prod.snd : List κ) : Multiset κ)).map σ := by
    induction hs with
    | zero => rfl
    | @cons v v' s s' hv _ ih =>
      obtain ⟨U, V, e, -, h, -⟩ := hv
      rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.map_add, ih, Multiset.map_coe,
        ← map_snd_mapKeys, ← h, e, Multiset.coe_eq_coe.2 (List.perm_append_comm.map Prod.snd)]
  rw [pictureKeys, pictureKeys, h, Multiset.map_add, map_snd_mapKeys, Multiset.map_coe]

/-- **A picture with renamed keys and other nodes.** -/
theorem map (hP : P.IsCyclic) (hF : P.IsPicture N f s l L c)
    (hs : Multiset.Rel (P.IsTurnedNode N N' f f' σ) s s')
    (hσ : Set.InjOn σ {k | k ∈ pictureKeys N s l}) :
    P.IsPicture N' f' s' (mapKeys σ l) L c := by
  induction hF generalizing s' with
  | nil =>
    obtain rfl := Multiset.rel_zero_left.1 hs
    exact .nil
  | arc a k =>
    obtain rfl := Multiset.rel_zero_left.1 hs
    exact .arc a (σ k)
  | @append s t l m L M K c d h h' hF hG hdis ih₁ ih₂ =>
    obtain ⟨s₁, s₂, h₁, h₂, rfl⟩ := Multiset.rel_add_left.1 hs
    rw [pictureKeys_append] at hσ
    rw [mapKeys_append]
    refine .append h h' (ih₁ h₁ (hσ.mono fun _ h => Multiset.mem_add.2 (.inl h)))
      (ih₂ h₂ (hσ.mono fun _ h => Multiset.mem_add.2 (.inr h))) ?_
    rw [pictureKeys_map h₁, pictureKeys_map h₂, Multiset.disjoint_map_map]
    intro a ha b hb hab
    obtain rfl := hσ (Multiset.mem_add.2 (.inl ha)) (Multiset.mem_add.2 (.inr hb)) hab
    exact Multiset.disjoint_left.1 hdis ha hb
  | @turn s U V L L' c h h' _ ih =>
    have h1 := (ih hs (by rwa [pictureKeys_perm N s List.perm_append_comm]))
    rw [mapKeys_append] at h1 ⊢
    refine (h1.turn (L' := L') (by simpa using h) (by simpa using h')).congr rfl rfl rfl ?_
    rw [P.turn_congr (map_fst_mapKeys σ U) (map_fst_mapKeys σ V) _ _ h h']
    simp
  | @join s v U V M L L' c e h h' hF ih =>
    obtain ⟨v', s'', hv, hs', rfl⟩ := Multiset.rel_cons_left.1 hs
    obtain ⟨U', V', e', h1, h2, h3⟩ := hv.exists_turnNode hP e
    have h4 := (ih hs' (by rwa [← pictureKeys_join e])).congr
      (l' := revKeyed flip (V' ++ U') ++ mapKeys σ M) rfl (by simp [h2]) rfl rfl
    refine (h4.join (L' := L') e' (by rw [h1]; exact h) h').congr rfl rfl rfl ?_
    rw [P.inWord_close_castIso h1 _ _ h, h3]
    simp

end IsPicture

end LetterPairing

end BordismPresentation.StringNets
