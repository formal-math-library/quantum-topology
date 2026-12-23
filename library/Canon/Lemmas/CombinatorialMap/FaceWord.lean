import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.MoveJoined
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Rotate

/-!
# Combinatorial maps from the boundary words of their faces

A list of lists of signed letters, in which every letter that occurs occurs once with each sign,
gives a combinatorial map: the darts are the signed letters, the two signs of a letter are the
ends of one edge, and every list is the boundary of a face, read as it is written. The moves M1
and M2 become two rules on such words.

## Main results

* `CombinatorialMapB.wordMap`: the map of a word.
* `CombinatorialMapB.WordJoined`: two words have joined maps.
* `CombinatorialMapB.WordJoined.of_perm`, `CombinatorialMapB.WordJoined.rotate`: the order of the
  faces and the first side of a face do not matter.
* `CombinatorialMapB.WordJoined.relabel`: the names of the letters do not matter.
* `CombinatorialMapB.WordJoined.subdivide`: the move M1.
* `CombinatorialMapB.WordJoined.merge`: the move M2.
-/

universe u

open Equiv

namespace CombinatorialMapB

/-- A letter with a sign. -/
@[ext]
structure Letter : Type u where
  /-- The letter. -/
  index : ULift.{u} ℕ
  /-- The sign. -/
  side : Bool
deriving DecidableEq

namespace Letter

instance : InvolutiveNeg Letter where
  neg a := ⟨a.index, !a.side⟩
  neg_neg a := by cases a; simp

/-- The inverse of a letter is another letter. -/
theorem neg_ne (a : Letter) : -a ≠ a := fun h => by
  have h1 : (!a.side) = a.side := congrArg Letter.side h
  cases h2 : a.side <;> simp [h2] at h1

/-- A letter is not its inverse. -/
theorem ne_neg (a : Letter) : a ≠ -a := (neg_ne a).symm

/-- Finitely many letters leave a letter over. -/
theorem exists_fresh (s : List Letter) : ∃ p : Letter, p ∉ s ∧ -p ∉ s := by
  let n := (s.map fun a => a.index.down).sum + 1
  have h : ∀ a ∈ s, a.index.down ≠ n := fun a ha h => by
    have := List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩ : a.index.down ∈ s.map fun a =>
      a.index.down)
    omega
  exact ⟨⟨⟨n⟩, true⟩, fun hp => h _ hp rfl, fun hp => h _ hp rfl⟩

end Letter

/-- A word: every letter occurs once, and its negative occurs as well. -/
structure IsWord (W : List (List Letter.{u})) : Prop where
  nodup : W.flatten.Nodup
  neg_mem : ∀ a ∈ W.flatten, -a ∈ W.flatten

variable {W W' : List (List Letter.{u})} {l : List Letter.{u}} {a b : Letter.{u}}

/-- The next letter along the boundary of a face of a word. -/
def wordStep (W : List (List Letter.{u})) : Perm Letter.{u} :=
  (W.map List.formPerm).prod

/-- No face of a word repeats a letter. -/
theorem IsWord.nodup_of_mem (hW : IsWord W) (hl : l ∈ W) : l.Nodup :=
  (List.nodup_flatten.1 hW.nodup).1 l hl

/-- The successor in a word fixes a letter that does not occur. -/
theorem wordStep_of_notMem (h : a ∉ W.flatten) : wordStep W a = a := by
  induction W with
  | nil => rfl
  | cons m R ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at h
    rw [wordStep, List.map_cons, List.prod_cons, Perm.mul_apply]
    rw [show (R.map List.formPerm).prod a = a from ih h.2, List.formPerm_apply_of_notMem h.1]

/-- On a list of a word the step is the cyclic permutation of the list. -/
theorem wordStep_eq_formPerm (hW : W.flatten.Nodup) (hl : l ∈ W) (ha : a ∈ l) :
    wordStep W a = l.formPerm a := by
  induction W with
  | nil => exact absurd hl (List.not_mem_nil)
  | cons m R ih =>
    rw [List.flatten_cons, List.nodup_append] at hW
    rw [wordStep, List.map_cons, List.prod_cons, Perm.mul_apply]
    rcases List.mem_cons.1 hl with rfl | hl'
    · rw [show (R.map List.formPerm).prod a = a from
        wordStep_of_notMem fun h => hW.2.2 a ha a h rfl]
    · rw [show (R.map List.formPerm).prod a = l.formPerm a from ih hW.2.1 hl']
      refine List.formPerm_apply_of_notMem fun h => hW.2.2 _ h _ ?_ rfl
      exact List.mem_flatten.2 ⟨l, hl', List.formPerm_apply_mem_of_mem ha⟩

/-- The successor of a letter occurs in a word exactly when the letter does. -/
theorem IsWord.wordStep_mem_iff (hW : IsWord W) (a : Letter.{u}) :
    wordStep W a ∈ W.flatten ↔ a ∈ W.flatten := by
  refine ⟨fun h => by_contra fun ha => ha (by rwa [wordStep_of_notMem ha] at h), fun h => ?_⟩
  obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 h
  rw [wordStep_eq_formPerm hW.nodup hl ha]
  exact List.mem_flatten.2 ⟨l, hl, List.formPerm_apply_mem_of_mem ha⟩

/-- A letter that is not the last of its list steps to the next one. -/
theorem IsWord.wordStep_mid (hW : IsWord W) (P S : List Letter.{u})
    (hl : P ++ a :: b :: S ∈ W) : wordStep W a = b := by
  rw [wordStep_eq_formPerm hW.nodup hl (by simp)]
  have hn := hW.nodup_of_mem hl
  have hr : P ++ a :: b :: S ~r a :: b :: (S ++ P) := by
    simpa using List.isRotated_append (l := P) (l' := a :: b :: S)
  rw [List.formPerm_eq_of_isRotated hn hr]
  exact List.formPerm_apply_head _ _ _ (hr.perm.nodup_iff.1 hn)

/-- The last letter of a list steps to the first one. -/
theorem IsWord.wordStep_last (hW : IsWord W) (S : List Letter.{u})
    (hl : b :: (S ++ [a]) ∈ W) : wordStep W a = b := by
  rw [wordStep_eq_formPerm hW.nodup hl (by simp)]
  simp

/-- The last letter of a list steps to the first one. -/
theorem IsWord.wordStep_singleton (hW : IsWord W) (hl : [a] ∈ W) : wordStep W a = a := by
  rw [wordStep_eq_formPerm hW.nodup hl (by simp), List.formPerm_singleton]
  rfl

/-- The letters of a word as a type: the darts of its map. -/
abbrev WordDart (W : List (List Letter.{u})) : Type u :=
  {a : Letter.{u} // a ∈ W.flatten}

instance (W : List (List Letter.{u})) : Finite (WordDart W) :=
  (W.flatten.finite_toSet).to_subtype

/-- The other sign of a dart of a word. -/
def IsWord.flipPerm (hW : IsWord W) : Perm (WordDart W) where
  toFun a := ⟨-a.1, hW.neg_mem a.1 a.2⟩
  invFun a := ⟨-a.1, hW.neg_mem a.1 a.2⟩
  left_inv a := Subtype.ext (neg_neg a.1)
  right_inv a := Subtype.ext (neg_neg a.1)

/-- The next dart along the boundary of a face of a word. -/
def IsWord.stepPerm (hW : IsWord W) : Perm (WordDart W) :=
  (wordStep W).subtypePerm hW.wordStep_mem_iff

/-- The map of a word. -/
def wordMap (hW : IsWord W) : CombinatorialMapB (WordDart W)
    (Quotient (Perm.SameCycle.setoid (hW.flipPerm * hW.stepPerm⁻¹)))
    (Quotient (Perm.SameCycle.setoid hW.flipPerm))
    (Quotient (Perm.SameCycle.setoid hW.stepPerm)) where
  rot := hW.flipPerm * hW.stepPerm⁻¹
  flip := hW.flipPerm
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip a := Subtype.ext (neg_neg a.1)
  flip_ne a h := Letter.neg_ne a.1 (congrArg Subtype.val h)
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff a b := Quotient.eq.trans
    (sameCycle_iff_eq_or_eq_apply (fun x => Subtype.ext (neg_neg x.1)) a b)
  face_eq_iff a b := by
    have h : (hW.flipPerm * hW.stepPerm⁻¹)⁻¹ * hW.flipPerm = hW.stepPerm := by
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    rw [h]
    exact Quotient.eq

/-- The flip of the map of a word takes a letter to its inverse. -/
@[simp]
theorem wordMap_flip_val (hW : IsWord W) (a : WordDart W) : ((wordMap hW).flip a).1 = -a.1 :=
  rfl

/-- Around a vertex, the step of a letter turns to its negative. -/
theorem wordMap_rot_val (hW : IsWord W) {z : Letter.{u}} (hz : z ∈ W.flatten) (y : WordDart W)
    (h : wordStep W z = y.1) : ((wordMap hW).rot y).1 = -z := by
  have : hW.stepPerm⁻¹ y = ⟨z, hz⟩ := by
    rw [Perm.inv_eq_iff_eq]
    exact Subtype.ext h.symm
  change (hW.flipPerm (hW.stepPerm⁻¹ y)).1 = -z
  rw [this]
  rfl

/-- Two darts of a word at one vertex lie in every set of letters that the turn keeps. -/
theorem wordMap_vert_ne (hW : IsWord W) (S : List Letter.{u}) {x y : WordDart W}
    (hS : ∀ s ∈ S, ∃ z ∈ W.flatten, wordStep W z = s ∧ -z ∈ S) (hx : x.1 ∈ S) (hy : y.1 ∉ S) :
    (wordMap hW).vert x ≠ (wordMap hW).vert y := by
  intro h
  rw [(wordMap hW).vert_eq_iff] at h
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  refine hy ?_
  clear hy h
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    obtain ⟨z, hz, hzs, hzS⟩ := hS _ ih
    rwa [wordMap_rot_val hW hz _ hzs]

/-- Two words have joined maps. -/
def WordJoined (W W' : List (List Letter.{u})) : Prop :=
  ∃ (hW : IsWord W) (hW' : IsWord W'), (wordMap hW).Joined (wordMap hW')

/-- Flattening commutes with replacing every entry by a list. -/
theorem flatten_map_flatMap {α β : Type*} (f : α → List β) (L : List (List α)) :
    (L.map (List.flatMap f)).flatten = L.flatten.flatMap f := by
  induction L with
  | nil => rfl
  | cons m R ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, ih]

namespace WordJoined

/-- A word is joined to itself. -/
theorem refl (hW : IsWord W) : WordJoined W W := ⟨hW, hW, Joined.refl _⟩

/-- Being joined is symmetric on words. -/
theorem symm (h : WordJoined W W') : WordJoined W' W :=
  let ⟨hW, hW', h⟩ := h
  ⟨hW', hW, h.symm⟩

/-- Being joined is transitive on words. -/
theorem trans {W'' : List (List Letter.{u})} (h : WordJoined W W') (h' : WordJoined W' W'') :
    WordJoined W W'' :=
  let ⟨hW, _, h⟩ := h
  let ⟨_, hW'', h'⟩ := h'
  ⟨hW, hW'', h.trans h'⟩

/-- A word joined to another has that one as a word. -/
theorem isWord_right (h : WordJoined W W') : IsWord W' := h.2.1

/-- Other names for the letters: an odd map, injective on the letters that occur. -/
theorem relabel (hW : IsWord W) (hne : W.flatten ≠ []) (f : Letter.{u} → Letter.{u})
    (hneg : ∀ a ∈ W.flatten, f (-a) = -f a)
    (hinj : ∀ a ∈ W.flatten, ∀ b ∈ W.flatten, f a = f b → a = b) :
    WordJoined W (W.map (List.map f)) := by
  have hfl : (W.map (List.map f)).flatten = W.flatten.map f := (List.map_flatten ..).symm
  have hW' : IsWord (W.map (List.map f)) := by
    constructor
    · rw [hfl]
      exact List.Nodup.map_on hinj hW.nodup
    · rw [hfl]
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, hW.neg_mem a ha, hneg a ha⟩
  have hmem : ∀ x : WordDart W, f x.1 ∈ (W.map (List.map f)).flatten := fun x => by
    rw [hfl]
    exact List.mem_map_of_mem x.2
  let e : WordDart W ≃ WordDart (W.map (List.map f)) :=
    Equiv.ofBijective (fun x => ⟨f x.1, hmem x⟩) ⟨fun x y h => Subtype.ext
      (hinj _ x.2 _ y.2 (congrArg Subtype.val h)), fun y => by
        have hy : y.1 ∈ W.flatten.map f := by simpa only [← hfl] using y.2
        obtain ⟨a, ha, h⟩ := List.mem_map.1 hy
        exact ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  have hstep : ∀ a ∈ W.flatten, wordStep (W.map (List.map f)) (f a) = f (wordStep W a) := by
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
    rw [wordStep_eq_formPerm hW'.nodup (List.mem_map_of_mem hl) (List.mem_map_of_mem hal),
      wordStep_eq_formPerm hW.nodup hl hal]
    have hn := hW.nodup_of_mem hl
    have hn' := hW'.nodup_of_mem (List.mem_map_of_mem (f := List.map f) hl)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hal
    have := List.formPerm_apply_getElem _ hn' i (by simpa using hi)
    simp only [List.getElem_map, List.length_map] at this
    rw [this, List.formPerm_apply_getElem _ hn i hi]
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨hW, hW', (joined_of_equiv (M := wordMap hW') (M' := wordMap hW) (e ⟨b, hb⟩) e
    (fun x => ?_) fun x => Subtype.ext (hneg _ x.2)).symm⟩
  obtain ⟨z, rfl⟩ := hW.stepPerm.surjective x
  refine Subtype.ext ?_
  rw [wordMap_rot_val hW' (hmem z) _ (hstep _ z.2)]
  change f _ = _
  rw [wordMap_rot_val hW z.2 (hW.stepPerm z) rfl]
  exact hneg _ z.2

/-- Words with the same letters and the same step have joined maps. -/
theorem of_wordStep_eq (hW : IsWord W) (hne : W.flatten ≠ [])
    (hp : W.flatten.Perm W'.flatten) (hs : ∀ a ∈ W.flatten, wordStep W' a = wordStep W a) :
    WordJoined W W' := by
  have hW' : IsWord W' := ⟨hp.nodup_iff.1 hW.nodup, fun a ha =>
    hp.mem_iff.1 (hW.neg_mem a (hp.mem_iff.2 ha))⟩
  let e : WordDart W ≃ WordDart W' := Equiv.subtypeEquivRight fun a => hp.mem_iff
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨hW, hW', (joined_of_equiv (e ⟨b, hb⟩) e (fun x => ?_) fun _ => rfl).symm⟩
  obtain ⟨z, rfl⟩ := hW.stepPerm.surjective x
  refine Subtype.ext ?_
  rw [wordMap_rot_val hW' (hp.mem_iff.1 z.2) _ (hs _ z.2)]
  exact wordMap_rot_val hW z.2 _ rfl

/-- The order of the faces does not matter. -/
theorem of_perm (hW : IsWord W) (hne : W.flatten ≠ []) (h : W.Perm W') : WordJoined W W' := by
  refine of_wordStep_eq hW hne h.flatten fun a ha => ?_
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
  rw [wordStep_eq_formPerm hW.nodup hl hal,
    wordStep_eq_formPerm (h.flatten.nodup_iff.1 hW.nodup) (h.mem_iff.1 hl) hal]

/-- The first side of a face does not matter. -/
theorem rotate {m : List Letter.{u}} {R : List (List Letter.{u})} (hW : IsWord (l :: R))
    (hne : (l :: R).flatten ≠ []) (h : l ~r m) : WordJoined (l :: R) (m :: R) := by
  have hp : (l :: R).flatten.Perm (m :: R).flatten := by
    simpa using h.perm.append_right _
  refine of_wordStep_eq hW hne hp fun a ha => ?_
  obtain ⟨k, hk, hak⟩ := List.mem_flatten.1 ha
  rw [wordStep_eq_formPerm hW.nodup hk hak]
  rcases List.mem_cons.1 hk with rfl | hk
  · rw [wordStep_eq_formPerm (hp.nodup_iff.1 hW.nodup) (List.mem_cons_self ..) (h.mem_iff.1 hak),
      List.formPerm_eq_of_isRotated (hW.nodup_of_mem (List.mem_cons_self ..)) h]
  · rw [wordStep_eq_formPerm (hp.nodup_iff.1 hW.nodup) (List.mem_cons_of_mem _ hk) hak]

/-- The substitution of the move M1: the edge of `a` is cut, its first half keeps the letter `a`
and the second half gets the letter `p`. -/
def cutLetter (a p x : Letter.{u}) : List Letter.{u} :=
  if x = a then [a, p] else if x = -a then [-p, -a] else [x]

/-- Cutting a letter turns it into itself and the new letter. -/
theorem cutLetter_self (a p : Letter.{u}) : cutLetter a p a = [a, p] := if_pos rfl

/-- Cutting a letter turns its inverse into the two inverses in reverse order. -/
theorem cutLetter_neg (a p : Letter.{u}) : cutLetter a p (-a) = [-p, -a] := by
  rw [cutLetter, if_neg (Letter.neg_ne a), if_pos rfl]

/-- Cutting a letter keeps every other letter. -/
theorem cutLetter_of_ne {p x : Letter.{u}} (h : x ≠ a) (h' : x ≠ -a) :
    cutLetter a p x = [x] := by
  rw [cutLetter, if_neg h, if_neg h']

/-- Cutting a letter keeps a list in which it does not occur. -/
theorem flatMap_cutLetter_eq_self {p : Letter.{u}} (h : a ∉ l) (h' : -a ∉ l) :
    l.flatMap (cutLetter a p) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h h'
    rw [List.flatMap_cons, ih h.2 h'.2, cutLetter_of_ne (Ne.symm h.1) (Ne.symm h'.1)]
    rfl

/-- After a cut the letters are the old ones, the new letter and its inverse. -/
theorem mem_flatten_cut {p x : Letter.{u}} (hW : IsWord W) (ha : a ∈ W.flatten) :
    x ∈ (W.map (List.flatMap (cutLetter a p))).flatten ↔ x ∈ W.flatten ∨ x = p ∨ x = -p := by
  rw [flatten_map_flatMap, List.mem_flatMap]
  constructor
  · rintro ⟨y, hy, hx⟩
    unfold cutLetter at hx
    split_ifs at hx with h1 h2
    · rcases List.mem_pair.1 hx with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
    · rcases List.mem_pair.1 hx with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hW.neg_mem a ha)
    · exact Or.inl (List.mem_singleton.1 hx ▸ hy)
  · rintro (hx | rfl | rfl)
    · by_cases h1 : x = a
      · exact ⟨a, ha, by simp [cutLetter_self, h1]⟩
      by_cases h2 : x = -a
      · exact ⟨-a, hW.neg_mem a ha, by simp [cutLetter_neg, h2]⟩
      exact ⟨x, hx, by simp [cutLetter_of_ne h1 h2]⟩
    · exact ⟨a, ha, by simp [cutLetter_self]⟩
    · exact ⟨-a, hW.neg_mem a ha, by simp [cutLetter_neg]⟩

/-- The move M1 on words. -/
theorem subdivide (hW : IsWord W) {p : Letter.{u}} (ha : a ∈ W.flatten) (hp : p ∉ W.flatten)
    (hp' : -p ∉ W.flatten) : WordJoined W (W.map (List.flatMap (cutLetter a p))) := by
  set W₂ := W.map (List.flatMap (cutLetter a p)) with hW₂
  have hpa : p ≠ a := fun h => hp (h ▸ ha)
  have hpa' : p ≠ -a := fun h => hp (h ▸ hW.neg_mem a ha)
  have hw : IsWord W₂ := by
    constructor
    · rw [hW₂, flatten_map_flatMap, List.nodup_flatMap]
      refine ⟨fun x hx => ?_, hW.nodup.imp_of_mem fun {x y} hx hy hxy => ?_⟩
      · unfold cutLetter
        split_ifs
        · simp [hpa.symm]
        · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          exact fun h => hpa (neg_injective h)
        · exact List.nodup_singleton x
      · intro z hz hz'
        unfold cutLetter at hz hz'
        split_ifs at hz hz' <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz' <;>
          grind [Letter.neg_ne, neg_neg, neg_injective]
    · intro x hx
      rw [hW₂, mem_flatten_cut hW ha] at hx ⊢
      rcases hx with hx | rfl | rfl
      · exact Or.inl (hW.neg_mem x hx)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (neg_neg _))
  let g : Letter.{u} → Letter.{u} := fun x => if x = -a then -p else x
  have hg : ∀ x ∈ W.flatten, g x ∈ W₂.flatten := fun x hx => by
    rw [hW₂, mem_flatten_cut hW ha]
    by_cases h : x = -a
    · exact Or.inr (Or.inr (if_pos h))
    · exact Or.inl (by simp only [g, if_neg h]; exact hx)
  let ι : WordDart W → WordDart W₂ := fun x => ⟨g x.1, hg x.1 x.2⟩
  have hend : ∀ x, ∃ T T' : List Letter.{u},
      cutLetter a p x = T ++ [-g (-x)] ∧ cutLetter a p x = g x :: T' := by
    intro x
    by_cases h1 : x = a
    · subst h1
      exact ⟨[x], [p], by simp [g, cutLetter_self], by simp [g, cutLetter_self, Letter.ne_neg]⟩
    by_cases h2 : x = -a
    · subst h2
      exact ⟨[-p], [-a], by simp [g, cutLetter_neg, Letter.ne_neg],
        by simp [g, cutLetter_neg]⟩
    · have h3 : -x ≠ -a := fun h => h1 (neg_injective h)
      exact ⟨[], [], by simp [g, cutLetter_of_ne h1 h2, h3],
        by simp [g, cutLetter_of_ne h1 h2, h2]⟩
  have hstep : ∀ x ∈ W.flatten, wordStep W₂ (-g (-x)) = g (wordStep W x) := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := List.mem_flatten.1 hx
    obtain ⟨P, S, rfl⟩ := List.append_of_mem hxm
    have hm₂ : (P ++ x :: S).flatMap (cutLetter a p) ∈ W₂ := List.mem_map_of_mem hm
    obtain ⟨T, -, hT, -⟩ := hend x
    rcases S with _ | ⟨y, S⟩
    · rcases P with _ | ⟨y, P⟩
      · rw [hW.wordStep_singleton hm]
        simp only [List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hm₂
        obtain ⟨-, T', -, hT'⟩ := hend x
        by_cases h : T = []
        · rw [hT, h, List.nil_append] at hm₂
          rw [hw.wordStep_singleton hm₂]
          rw [hT', h, List.nil_append] at hT
          exact (List.cons.inj hT).1.symm
        · obtain ⟨t, T, rfl⟩ := List.exists_cons_of_ne_nil h
          rw [hT] at hm₂
          rw [hw.wordStep_last T hm₂]
          rw [hT'] at hT
          exact ((List.cons.inj hT).1).symm
      · rw [hW.wordStep_last P hm]
        obtain ⟨-, T', -, hT'⟩ := hend y
        refine hw.wordStep_last (T' ++ P.flatMap (cutLetter a p) ++ T) ?_
        simpa [List.flatMap_append, hT, hT'] using hm₂
    · rw [hW.wordStep_mid P S hm]
      obtain ⟨-, T', -, hT'⟩ := hend y
      refine hw.wordStep_mid (P.flatMap (cutLetter a p) ++ T) (T' ++ S.flatMap (cutLetter a p)) ?_
      simpa [List.flatMap_append, hT, hT'] using hm₂
  have hrot : ∀ x, (wordMap hw).rot (ι x) = ι ((wordMap hW).rot x) := by
    intro x
    obtain ⟨z, rfl⟩ := hW.stepPerm.surjective x
    refine Subtype.ext ?_
    have hz : -g (-z.1) ∈ W₂.flatten := hw.neg_mem _ (hg _ (hW.neg_mem _ z.2))
    rw [wordMap_rot_val hw hz _ (hstep _ z.2), neg_neg]
    change g (-z.1) = g _
    rw [wordMap_rot_val hW z.2 (hW.stepPerm z) rfl]
  have hp2 : p ∈ W₂.flatten := by rw [hW₂, mem_flatten_cut hW ha]; exact Or.inr (Or.inl rfl)
  have hna2 : -a ∈ W₂.flatten := by
    rw [hW₂, mem_flatten_cut hW ha]; exact Or.inl (hW.neg_mem a ha)
  have ha2 : a ∈ W₂.flatten := by rw [hW₂, mem_flatten_cut hW ha]; exact Or.inl ha
  have hap : wordStep W₂ a = p := by
    obtain ⟨m, hm, ham⟩ := List.mem_flatten.1 ha
    obtain ⟨P, S, rfl⟩ := List.append_of_mem ham
    refine hw.wordStep_mid (P.flatMap (cutLetter a p)) (S.flatMap (cutLetter a p)) ?_
    have h : (P ++ a :: S).flatMap (cutLetter a p) ∈ W₂ := List.mem_map_of_mem hm
    rw [List.flatMap_append, List.flatMap_cons, cutLetter_self] at h
    exact h
  have hpa2 : wordStep W₂ (-p) = -a := by
    obtain ⟨m, hm, ham⟩ := List.mem_flatten.1 (hW.neg_mem a ha)
    obtain ⟨P, S, rfl⟩ := List.append_of_mem ham
    refine hw.wordStep_mid (P.flatMap (cutLetter a p)) (S.flatMap (cutLetter a p)) ?_
    have h : (P ++ -a :: S).flatMap (cutLetter a p) ∈ W₂ := List.mem_map_of_mem hm
    rw [List.flatMap_append, List.flatMap_cons, cutLetter_neg] at h
    exact h
  let d : WordDart W₂ := ⟨p, hp2⟩
  have hd : ((wordMap hw).rot d).1 = -a := wordMap_rot_val hw ha2 d hap
  refine ⟨hW, hw, (IsVertexErasure.joined (M := wordMap hw) (ι := ι) (d := d) ?_).symm⟩
  refine ⟨Subtype.ext ?_, fun h => ?_, fun h => ?_, fun x y h => ?_, ?_, fun x => (hrot x).symm,
    fun x h1 h2 => ?_, fun x h1 => ?_⟩
  · rw [wordMap_rot_val hw (hw.neg_mem p hp2) _ (hpa2.trans hd.symm), neg_neg]
  · exact hpa' ((congrArg Subtype.val h).symm.trans hd)
  · exact hpa (neg_injective (hd.symm.trans (congrArg Subtype.val h))).symm
  · have h' : g x.1 = g y.1 := congrArg Subtype.val h
    refine Subtype.ext ?_
    simp only [g] at h'
    split_ifs at h' with h3 h4 h4
    · exact h3.trans h4.symm
    · exact absurd (h' ▸ y.2) hp'
    · exact absurd (h'.symm ▸ x.2) hp'
    · exact h'
  · ext ⟨y, hy⟩
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ι,
      Subtype.ext_iff, hd]
    change (∃ x : WordDart W, g x.1 = y) ↔ ¬ (y = p ∨ y = -a)
    constructor
    · rintro ⟨x, rfl⟩ h
      simp only [g] at h
      split_ifs at h with h3
      · rcases h with h | h
        · exact Letter.neg_ne p h
        · exact hpa (neg_injective h)
      · exact h.elim (fun h => hp (h ▸ x.2)) h3
    · intro h
      simp only [not_or] at h
      have := (mem_flatten_cut hW ha).1 hy
      rcases this with h3 | h3 | h3
      · exact ⟨⟨y, h3⟩, if_neg h.2⟩
      · exact absurd h3 h.1
      · exact ⟨⟨-a, hW.neg_mem a ha⟩, by rw [h3]; exact if_pos rfl⟩
  · have h1' : g x.1 ≠ -p := fun h => h1 (Subtype.ext h)
    have h2' : g x.1 ≠ a := fun h => h2 (Subtype.ext (h.trans (by simp [hd])))
    refine Subtype.ext ?_
    change g (-x.1) = -g x.1
    have hxa' : x.1 ≠ -a := fun h => h1' (if_pos h)
    have hxa : x.1 ≠ a := fun h => h2' (by simp [g, h, Letter.ne_neg])
    simp [g, hxa', show -x.1 ≠ -a from fun h => hxa (neg_injective h)]
  · have h1' : g x.1 = -p := congrArg Subtype.val h1
    have hxa : x.1 = -a := by
      by_contra h
      simp only [g, if_neg h] at h1'
      exact hp' (h1' ▸ x.2)
    refine Subtype.ext ?_
    change g (-x.1) = _
    rw [wordMap_flip_val, hd, hxa]
    simp [g, Letter.ne_neg]

/-- The move M2 on words: an edge `d` with two different faces on its two sides is erased. The
list `S` shows that the edge is regular: it has the letter `d`, not `-d`, and is kept by the
turn. -/
theorem merge {X Y : List Letter.{u}} {R : List (List Letter.{u})} {d : Letter.{u}}
    (hW : IsWord ((X ++ [d]) :: (Y ++ [-d]) :: R)) (hX : X ≠ []) (hY : Y ≠ [])
    (S : List Letter.{u}) (hd : d ∈ S) (hd' : -d ∉ S)
    (hS : ∀ s ∈ S, ∃ z ∈ ((X ++ [d]) :: (Y ++ [-d]) :: R).flatten,
      wordStep ((X ++ [d]) :: (Y ++ [-d]) :: R) z = s ∧ -z ∈ S) :
    WordJoined ((X ++ [d]) :: (Y ++ [-d]) :: R) ((X ++ Y) :: R) := by
  set W := (X ++ [d]) :: (Y ++ [-d]) :: R with hWdef
  have hp : W.flatten.Perm (d :: -d :: ((X ++ Y) :: R).flatten) := by
    simp only [hWdef, List.flatten_cons]
    rw [List.perm_iff_count]
    intro z
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hn := hp.nodup_iff.1 hW.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨-, hdR⟩, hdR', hn'⟩ := hn
  have hmem : ∀ z, z ∈ W.flatten ↔ z = d ∨ z = -d ∨ z ∈ ((X ++ Y) :: R).flatten := fun z => by
    rw [hp.mem_iff, List.mem_cons, List.mem_cons]
  have hW' : IsWord ((X ++ Y) :: R) := by
    refine ⟨hn', fun z hz => ?_⟩
    rcases (hmem _).1 (hW.neg_mem z ((hmem z).2 (Or.inr (Or.inr hz)))) with h | h | h
    · exact absurd (neg_eq_iff_eq_neg.1 h ▸ hz) hdR'
    · exact absurd (neg_injective h ▸ hz) hdR
    · exact h
  have hsub : ∀ z ∈ ((X ++ Y) :: R).flatten, z ∈ W.flatten := fun z hz =>
    (hmem z).2 (Or.inr (Or.inr hz))
  have hdm : d ∈ W.flatten := (hmem d).2 (Or.inl rfl)
  have hdm' : -d ∈ W.flatten := (hmem _).2 (Or.inr (Or.inl rfl))
  have h1 : (X ++ [d]) ∈ W := List.mem_cons_self ..
  have h2 : (Y ++ [-d]) ∈ W := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨x₀, X₀, rfl⟩ := List.exists_cons_of_ne_nil hX
  obtain ⟨y₀, Y₀, rfl⟩ := List.exists_cons_of_ne_nil hY
  have hsd : wordStep W d = x₀ := hW.wordStep_last X₀ h1
  have hsd' : wordStep W (-d) = y₀ := hW.wordStep_last Y₀ h2
  let ι : WordDart ((x₀ :: X₀ ++ y₀ :: Y₀) :: R) → WordDart W := fun x => ⟨x.1, hsub _ x.2⟩
  let dd : WordDart W := ⟨d, hdm⟩
  refine ⟨hW, hW', (IsEdgeErasure.joined (M := wordMap hW) (ι := ι) (d := dd) ?_)⟩
  refine ⟨wordMap_vert_ne hW S hS hd hd', fun h => ?_, fun x y h => Subtype.ext
    (congrArg Subtype.val h :), ?_, fun x => rfl, fun y => ?_⟩
  · rw [(wordMap hW).face_eq_iff] at h
    have hS' : Set.MapsTo ((wordMap hW).rot⁻¹ * (wordMap hW).flip)
        {z : WordDart W | z.1 ∈ x₀ :: X₀ ++ [d]} {z : WordDart W | z.1 ∈ x₀ :: X₀ ++ [d]} := by
      intro z hz
      have : ((wordMap hW).rot⁻¹ * (wordMap hW).flip) z = hW.stepPerm z := by
        change ((hW.flipPerm * hW.stepPerm⁻¹)⁻¹ * hW.flipPerm) z = _
        rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [this]
      change wordStep W z.1 ∈ x₀ :: X₀ ++ [d]
      rw [wordStep_eq_formPerm hW.nodup h1 hz]
      exact List.formPerm_apply_mem_of_mem hz
    have hmem' := mem_of_sameCycle_of_mapsTo hS' (a := dd) (by simp [dd]) h
    have hd0 : (-d) ∈ x₀ :: X₀ ++ [d] := hmem'
    rcases List.mem_append.1 hd0 with h3 | h3
    · exact hdR' (List.mem_flatten.2 ⟨_, List.mem_cons_self .., List.mem_append_left _ h3⟩)
    · exact Letter.neg_ne d (List.mem_singleton.1 h3)
  · ext ⟨z, hz⟩
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, ι, dd,
      Subtype.ext_iff]
    change (∃ x : WordDart _, x.1 = z) ↔ ¬ (z = d ∨ z = -d)
    constructor
    · rintro ⟨x, rfl⟩ (h | h)
      · exact hdR (h ▸ x.2)
      · exact hdR' (h ▸ x.2)
    · intro h
      rcases (hmem z).1 hz with h3 | h3 | h3
      · exact absurd (Or.inl h3) h
      · exact absurd (Or.inr h3) h
      · exact ⟨⟨z, h3⟩, rfl⟩
  · obtain ⟨x, rfl⟩ := hW'.stepPerm.surjective y
    have hrot : (ι ((wordMap hW').rot (hW'.stepPerm x))).1 = -x.1 :=
      wordMap_rot_val hW' x.2 (hW'.stepPerm x) rfl
    have hval : (ι (hW'.stepPerm x)).1 = wordStep ((x₀ :: X₀ ++ y₀ :: Y₀) :: R) x.1 := rfl
    have zero : ∀ (w : Letter.{u}), wordStep ((x₀ :: X₀ ++ y₀ :: Y₀) :: R) x.1 = w →
        wordStep W x.1 = w → ∃ n : ℕ, ι ((wordMap hW').rot (hW'.stepPerm x)) =
          (wordMap hW).rot^[n + 1] (ι (hW'.stepPerm x)) ∧
        ∀ m < n, (wordMap hW).rot^[m + 1] (ι (hW'.stepPerm x)) ∈
          ({dd, (wordMap hW).flip dd} : Set (WordDart W)) := fun w h3 h4 =>
      ⟨0, Subtype.ext (hrot.trans (wordMap_rot_val hW (hsub _ x.2) _
        (h4.trans (h3.symm.trans hval.symm))).symm), fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    have one : ∀ (w e : Letter.{u}) (he : e ∈ W.flatten), (e = d ∨ e = -d) →
        wordStep ((x₀ :: X₀ ++ y₀ :: Y₀) :: R) x.1 = w → wordStep W x.1 = e →
        wordStep W (-e) = w → ∃ n : ℕ, ι ((wordMap hW').rot (hW'.stepPerm x)) =
          (wordMap hW).rot^[n + 1] (ι (hW'.stepPerm x)) ∧
        ∀ m < n, (wordMap hW).rot^[m + 1] (ι (hW'.stepPerm x)) ∈
          ({dd, (wordMap hW).flip dd} : Set (WordDart W)) := fun w e he hed h3 h4 h5 => by
      have hr : (wordMap hW).rot (ι (hW'.stepPerm x)) = ⟨e, he⟩ := Subtype.ext
        ((wordMap_rot_val hW (hW.neg_mem e he) _ (h5.trans (h3.symm.trans hval.symm))).trans
          (neg_neg e))
      refine ⟨1, Subtype.ext (hrot.trans ?_), fun m hm => ?_⟩
      · change _ = ((wordMap hW).rot ((wordMap hW).rot (ι (hW'.stepPerm x)))).1
        rw [hr, wordMap_rot_val hW (hsub _ x.2) _ h4]
      · obtain rfl : m = 0 := by omega
        rw [Function.iterate_one, hr]
        rcases hed with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Subtype.ext rfl)
    have hl : (x₀ :: X₀ ++ y₀ :: Y₀) ∈ (x₀ :: X₀ ++ y₀ :: Y₀) :: R := List.mem_cons_self ..
    obtain ⟨k, hk, hxk⟩ := List.mem_flatten.1 x.2
    rcases List.mem_cons.1 hk with rfl | hk
    · rcases List.mem_append.1 hxk with hx | hx
      · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hx
        rcases Q with _ | ⟨w, Q⟩
        · refine one y₀ d hdm (Or.inl rfl) (hW'.wordStep_mid P Y₀ ?_)
            (hW.wordStep_mid P [] ?_) hsd'
          · refine List.mem_cons.2 (Or.inl ?_)
            simp [hPQ]
          · rw [hPQ] at h1
            simpa using h1
        · refine zero w (hW'.wordStep_mid P (Q ++ y₀ :: Y₀) ?_)
            (hW.wordStep_mid P (Q ++ [d]) ?_)
          · refine List.mem_cons.2 (Or.inl ?_)
            simp [hPQ]
          · rw [hPQ] at h1
            simpa using h1
      · obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hx
        rcases Q with _ | ⟨w, Q⟩
        · refine one x₀ (-d) hdm' (Or.inr rfl) (hW'.wordStep_last (X₀ ++ P) ?_)
            (hW.wordStep_mid P [] ?_) (by rwa [neg_neg])
          · refine List.mem_cons.2 (Or.inl ?_)
            simp [hPQ]
          · rw [hPQ] at h2
            simpa using h2
        · refine zero w (hW'.wordStep_mid (x₀ :: X₀ ++ P) Q ?_)
            (hW.wordStep_mid P (Q ++ [-d]) ?_)
          · refine List.mem_cons.2 (Or.inl ?_)
            simp [hPQ]
          · rw [hPQ] at h2
            simpa using h2
    · refine zero _ rfl ?_
      rw [wordStep_eq_formPerm hW'.nodup (List.mem_cons_of_mem _ hk) hxk,
        wordStep_eq_formPerm hW.nodup (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)) hxk]

end WordJoined

end CombinatorialMapB
