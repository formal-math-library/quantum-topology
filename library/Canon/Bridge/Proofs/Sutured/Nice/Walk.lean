/-
Fingers one after the other along a chain of squares.
-/
import Canon.Bridge.Proofs.Sutured.Nice.FingerFaces

/-!
# A finger along a chain of squares

A map with fixed lines of both kinds is changed by fingers that start off the fixed beta lines.
Going on from the tip, fingers along a chain of squares amount to one long finger: it cuts the
face where it starts in two, leaves squares along the chain and gives one corner pair to the face
where it ends and one to the face where it comes from.

## Main definitions

* `Sutured.Nice.LineMap`, `Sutured.Nice.LineMap.Embedding`, `Sutured.Nice.BetaFinger`.
* `Sutured.Nice.IsWalk`, `Sutured.Nice.Walked`: a chain and the map after the fingers along it.

## Main results

* `Sutured.Nice.IsWalk.nonempty_walked`: the fingers exist.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

/-- A combinatorial map with some alpha lines and some beta lines that stay fixed. -/
structure LineMap where
  /-- The map. -/
  toMap : SquareMap
  /-- The dart is on a fixed alpha line. -/
  fixedA : toMap.Dart → Prop
  /-- The dart is on a fixed beta line. -/
  fixedB : toMap.Dart → Prop

namespace LineMap

/-- The map after the edge of `t` is pushed across that of `a`: the new crossings lie on the
alpha line of `a` and on the pushed line, which is free. -/
def poke (L : LineMap) {t a : L.toMap.Dart} (h : L.toMap.CanPush t fun _ : Fin 1 => a) :
    LineMap :=
  ⟨poked h, Sum.elim L.fixedA fun _ => L.fixedA a, Sum.elim L.fixedB fun _ => False⟩

/-- The old map seen in a later one, with its crossings, marking and fixed lines. -/
structure Embedding (L L' : LineMap) where
  /-- The later dart in the place of an old one. -/
  toFun : L.toMap.Dart → L'.toMap.Dart
  /-- Different darts stay different. -/
  injective : Injective toFun
  /-- Crossings keep their alpha axes. -/
  fA : ∀ x, L'.toMap.fA (toFun x) = toFun (L.toMap.fA x)
  /-- Crossings keep their beta axes. -/
  fB : ∀ x, L'.toMap.fB (toFun x) = toFun (L.toMap.fB x)
  /-- The parity stays. -/
  parity : ∀ x, L'.toMap.parity (toFun x) = L.toMap.parity x
  /-- Old faces keep their marking. -/
  marked : ∀ x, L'.toMap.marked (toFun x) ↔ L.toMap.marked x
  /-- The fixed alpha lines are kept. -/
  fixedA : ∀ x, L'.fixedA (toFun x) ↔ L.fixedA x
  /-- The fixed beta lines are kept. -/
  fixedB : ∀ x, L'.fixedB (toFun x) ↔ L.fixedB x

/-- An embedding after another. -/
def Embedding.trans {L L' L'' : LineMap} (g : Embedding L L') (g' : Embedding L' L'') :
    Embedding L L'' where
  toFun := g'.toFun ∘ g.toFun
  injective := g'.injective.comp g.injective
  fA x := (g'.fA _).trans (congrArg g'.toFun (g.fA x))
  fB x := (g'.fB _).trans (congrArg g'.toFun (g.fB x))
  parity x := (g'.parity _).trans (g.parity x)
  marked x := (g'.marked _).trans (g.marked x)
  fixedA x := (g'.fixedA _).trans (g.fixedA x)
  fixedB x := (g'.fixedB _).trans (g.fixedB x)

/-- The map before a finger in the map after it. -/
def pokeEmbedding (L : LineMap) {t a : L.toMap.Dart}
    (h : L.toMap.CanPush t fun _ : Fin 1 => a) : Embedding L (L.poke h) where
  toFun := Sum.inl
  injective := Sum.inl_injective
  fA _ := rfl
  fB _ := rfl
  parity _ := rfl
  marked _ := Iff.rfl
  fixedA _ := Iff.rfl
  fixedB _ := Iff.rfl

/-- A face none of whose edges is changed keeps its size. -/
theorem Embedding.half_eq {L L' : LineMap} (g : Embedding L L') {x : L.toMap.Dart}
    (hA : ∀ y, L.toMap.SameFace x y → L'.toMap.sA (g.toFun y) = g.toFun (L.toMap.sA y))
    (hB : ∀ y, L.toMap.SameFace x y → L'.toMap.sB (g.toFun y) = g.toFun (L.toMap.sB y)) :
    L'.toMap.half (g.toFun x) = L.toMap.half x := by
  have key : ∀ k, L'.toMap.rot^[k] (g.toFun x) = g.toFun (L.toMap.rot^[k] x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih, SquareMap.rot, SquareMap.rot,
        hA _ (sameFace_rot_iterate k x),
        hB _ (sameFace_sA_right.2 (sameFace_rot_iterate k x))]
  exact minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
    show L'.toMap.rot^[k] (g.toFun x) = g.toFun x ↔ L.toMap.rot^[k] x = x
    rw [key, g.injective.eq_iff]

end LineMap

/-- One finger off the fixed beta lines, inside a face. -/
inductive BetaFinger : LineMap → LineMap → Prop
  | mk {L : LineMap} {t a : L.toMap.Dart} (h : L.toMap.CanPush t fun _ : Fin 1 => a)
      (hs : L.toMap.SameFace t a) (free : ¬ L.fixedB t)
      (star : ¬ L.toMap.SameFace t (L.toMap.fB t)) : BetaFinger L (L.poke h)

variable {L : LineMap} {t : L.toMap.Dart} {j N : ℕ}

/-- The face beyond the `i`-th edge of the path from the corner `j` of the face of `t`. -/
abbrev beyond (L : LineMap) (t : L.toMap.Dart) (j i : ℕ) : L.toMap.Dart :=
  L.toMap.fA (L.toMap.next^[i] (L.toMap.corner t j))

/-- A chain of `N` squares from the corner `j` of the face of `t`, along which a finger can go. -/
structure IsWalk (L : LineMap) (t : L.toMap.Dart) (j N : ℕ) : Prop where
  /-- The finger starts off the fixed lines. -/
  free : ¬ L.fixedB t
  /-- It starts in an unmarked face. -/
  not_marked : ¬ L.toMap.marked t
  /-- The face beyond its edge is another one. -/
  star : ¬ L.toMap.SameFace t (L.toMap.fB t)
  /-- The corner is one of the face. -/
  lt : j < L.toMap.half t
  /-- The chain consists of unmarked squares off the two faces at the edge. -/
  square : ∀ i < N, ¬ L.toMap.marked (beyond L t j i) ∧ L.toMap.half (beyond L t j i) = 2 ∧
    ¬ L.toMap.SameFace t (beyond L t j i) ∧
    ¬ L.toMap.SameFace (L.toMap.fB t) (beyond L t j i)
  /-- The squares and the face at the end are different faces. -/
  distinct : ∀ i l, i < l → l ≤ N → ¬ L.toMap.SameFace (beyond L t j i) (beyond L t j l)
  /-- The chain does not come back to its first edge. -/
  end_ne : beyond L t j N ≠ L.toMap.corner t j ∧
    beyond L t j N ≠ L.toMap.sA (L.toMap.corner t j)

/-- The dart is in none of the squares of the chain nor in the face where it starts. -/
def IsUntouched (L : LineMap) (t : L.toMap.Dart) (j N : ℕ) (x : L.toMap.Dart) : Prop :=
  ¬ L.toMap.SameFace t x ∧ ∀ i < N, ¬ L.toMap.SameFace (beyond L t j i) x

/-- The map after fingers along a chain, and what became of the faces. -/
structure Walked (L : LineMap) (t : L.toMap.Dart) (j N : ℕ) where
  /-- The map after the fingers. -/
  result : LineMap
  /-- The old map in it. -/
  emb : L.Embedding result
  /-- It comes from fingers. -/
  steps : Relation.ReflTransGen BetaFinger L result
  /-- The dart at the tip. -/
  tip : result.toMap.Dart
  /-- The tip is new. -/
  tip_free : ¬ result.fixedB tip ∧ ¬ result.fixedB (result.toMap.sB tip)
  /-- The tip follows the edge at the end on one side. -/
  sA_end : result.toMap.sA (emb.toFun (beyond L t j N)) = result.toMap.sB tip
  /-- The tip follows it on the other side. -/
  sA_end' : result.toMap.sA (emb.toFun (L.toMap.sA (beyond L t j N))) = tip
  /-- The inside of the tip is a bigon with no old dart. -/
  tip_bigon : result.toMap.half (result.toMap.fB tip) ≤ 1 ∧
    ∀ x, ¬ result.toMap.SameFace (result.toMap.fB tip) (emb.toFun x)
  /-- Untouched faces stay connected. -/
  lift : ∀ {x y}, IsUntouched L t j N x → L.toMap.SameFace x y →
    result.toMap.SameFace (emb.toFun x) (emb.toFun y)
  /-- An untouched face grows by at most one corner pair at either end of the finger. -/
  half_le : ∀ {x}, IsUntouched L t j N x → ∀ {k₁ k₂ : ℕ},
    (L.toMap.SameFace x (beyond L t j N) → 1 ≤ k₁) →
    (L.toMap.SameFace x (L.toMap.fB t) → 1 ≤ k₂) →
    result.toMap.half (emb.toFun x) ≤ L.toMap.half x + k₁ + k₂
  /-- The squares are cut into bigons and squares. -/
  inner : ∀ i < N, ∀ x, L.toMap.SameFace (beyond L t j i) x →
    result.toMap.half (emb.toFun x) ≤ 2
  /-- Every face is an old one or small. -/
  cover : ∀ z, result.toMap.half z ≤ 2 ∨ ∃ x, result.toMap.SameFace z (emb.toFun x)
  /-- The face of `t` falls into two parts. -/
  part : ∀ x, L.toMap.SameFace t x → result.toMap.SameFace (emb.toFun t) (emb.toFun x) ∨
    result.toMap.SameFace (emb.toFun (L.toMap.sB t)) (emb.toFun x)
  /-- The first part. -/
  low : ∀ k : ℕ, ((∃ i < j, beyond L t j N = L.toMap.corner t i ∨
      beyond L t j N = L.toMap.sA (L.toMap.corner t i)) → 1 ≤ k) →
    result.toMap.half (emb.toFun (L.toMap.sB t)) ≤ j + 1 + k
  /-- The second part. -/
  high : ∀ k : ℕ, ((∃ i, j < i ∧ i < L.toMap.half t ∧ (beyond L t j N = L.toMap.corner t i ∨
      beyond L t j N = L.toMap.sA (L.toMap.corner t i))) → 1 ≤ k) →
    result.toMap.half (emb.toFun t) ≤ L.toMap.half t - j + k
  /-- Faces are not joined. -/
  of_emb : ∀ {x y}, result.toMap.SameFace (emb.toFun x) (emb.toFun y) → L.toMap.SameFace x y
  /-- The two parts are different if the chain starts after the first corner. -/
  separate : 0 < j → ¬ result.toMap.SameFace (emb.toFun t) (emb.toFun (L.toMap.sB t))
  /-- The corners up to the crossed edge are in the first part. -/
  low_corner : ∀ i ≤ j,
    result.toMap.SameFace (emb.toFun (L.toMap.sB t)) (emb.toFun (L.toMap.corner t i))
  /-- The corners from the crossed edge on are in the second part. -/
  high_corner : ∀ i, j ≤ i → i < L.toMap.half t →
    result.toMap.SameFace (emb.toFun t) (emb.toFun (L.toMap.sA (L.toMap.corner t i)))
  /-- Only the crossed edges change among the alpha edges. -/
  sA_eq : ∀ x, (∀ i ≤ N, ∀ e f,
      alphaEnd (fun _ : Fin 1 => L.toMap.next^[i] (L.toMap.corner t j)) (0, e, f) ≠ x) →
    result.toMap.sA (emb.toFun x) = emb.toFun (L.toMap.sA x)
  /-- Only the pushed edge changes among the beta edges. -/
  sB_eq : ∀ x, (¬ ∃ q, betaEnd t q = x) →
    result.toMap.sB (emb.toFun x) = emb.toFun (L.toMap.sB x)

namespace IsWalk

variable (h : IsWalk L t j N)

include h in
/-- The first finger of the chain can be made. -/
theorem canPush : L.toMap.CanPush t fun _ : Fin 1 => L.toMap.corner t j where
  parity_eq _ := parity_corner t j
  separated i l hil := absurd (Fin.ext (by omega)) hil
  not_marked := h.not_marked
  not_marked_near _ hm := h.not_marked ((sameFace_corner t j).marked_iff.2 hm)
  not_marked_far i := i.elim0

/-- The finger that starts a chain. -/
theorem betaFinger (h : IsWalk L t j N) : BetaFinger L (L.poke h.canPush) :=
  .mk h.canPush (sameFace_corner t j) h.free h.star

end IsWalk

attribute [local implicit_reducible] LineMap.poke SquareMap.push LineMap.pokeEmbedding

/-- The ends of edges and the paths are kept where no edge at the start is hit. -/
theorem next_iterate_inl_of_isWalk {N : ℕ} (h : IsWalk L t j (N + 1)) :
    ∀ i ≤ N, (poked h.canPush).next^[i] (.inl (L.toMap.next (L.toMap.corner t j))) =
      .inl (L.toMap.next^[i + 1] (L.toMap.corner t j)) := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    rw [iterate_succ_apply', ih (by omega), SquareMap.next]
    rw [iterate_succ_apply' L.toMap.next (i + 1)]
    refine push_sB_inl h.canPush ?_
    rintro ⟨⟨e, k⟩, hq⟩
    have hs := sameFace_betaEnd (t := t) e k
    rw [hq] at hs
    cases k
    exacts [(h.square (i + 1) (by omega)).2.2.1 hs, (h.square (i + 1) (by omega)).2.2.2 hs]

/-- One finger is a walk of length zero. -/
def walkedZero (h : IsWalk L t j 0) : Walked L t j 0 where
  result := L.poke h.canPush
  emb := L.pokeEmbedding h.canPush
  steps := .single h.betaFinger
  tip := tipDart h.canPush true false
  tip_free := ⟨id, by
    rw [show (L.poke h.canPush).toMap.sB (tipDart h.canPush true false) =
      tipDart h.canPush false false from sB_tipDart h.canPush true false]
    exact id⟩
  sA_end := by
    rw [show (L.poke h.canPush).toMap.sB (tipDart h.canPush true false) =
      tipDart h.canPush false false from sB_tipDart h.canPush true false]
    exact push_sA_alphaEnd h.canPush 0 false true
  sA_end' := by
    show (poked h.canPush).sA (.inl (L.toMap.sA (L.toMap.fA (L.toMap.corner t j)))) = _
    rw [L.toMap.sA_fA]
    exact push_sA_alphaEnd h.canPush 0 true true
  tip_bigon := ⟨half_tipDart_inner h.canPush true, not_sameFace_tipDart_inner h.canPush true⟩
  lift hx hxy := sameFace_inl_of_not_sameFace h.canPush (sameFace_corner t j) hx.1 hxy
  half_le hx _ _ h₁ h₂ := half_inl_le h.canPush (sameFace_corner t j) hx.1 h₁ h₂
  inner i hi := absurd hi (Nat.not_lt_zero i)
  cover z := (half_le_one_or_exists_inl h.canPush z).imp_left fun hz => hz.trans one_le_two
  part _ hx := sameFace_part h.canPush rfl h.lt h.star hx
  low _ hk := half_low_le h.canPush rfl h.lt h.star hk
  high _ hk := half_high_le h.canPush rfl h.lt h.star hk
  of_emb hxy := sameFace_of_inl h.canPush (sameFace_corner t j) hxy
  separate hj := not_sameFace_high_part h.canPush rfl h.lt h.star hj (Or.inl rfl)
  low_corner _ hi := sameFace_low_part h.canPush rfl h.lt h.star hi
  high_corner _ hi hn := sameFace_high_part h.canPush rfl h.lt h.star hi hn
  sA_eq x hx := push_sA_inl h.canPush fun ⟨⟨i, e, f⟩, hq⟩ => hx 0 le_rfl e f <| by
    rw [Fin.fin_one_eq_zero i] at hq
    exact hq
  sB_eq _ hx := push_sB_inl h.canPush hx

section Succ

variable {N : ℕ} (h : IsWalk L t j (N + 1))

/-- The map after the first finger. -/
abbrev stepMap : LineMap := L.poke h.canPush

/-- The tip of the first finger. -/
abbrev stepTip : (stepMap h).toMap.Dart := tipDart h.canPush true false

/-- The chain from the tip goes on at the next edge. -/
theorem corner_stepTip :
    (stepMap h).toMap.corner (stepTip h) 1 = .inl (L.toMap.next (L.toMap.corner t j)) := by
  have hsq := h.square 0 (Nat.succ_pos N)
  show (poked h.canPush).rot ((poked h.canPush).sB (tipDart h.canPush true false)) = _
  rw [SquareMap.rot, sB_tipDart, sA_tipDart_outer]
  refine push_sB_inl h.canPush ?_
  rintro ⟨⟨e, k⟩, hq⟩
  have hs := sameFace_betaEnd (t := t) e k
  rw [hq] at hs
  cases k
  exacts [hsq.2.2.1 hs, hsq.2.2.2 hs]

/-- The face of the tip is that of the first square. -/
theorem sameFace_stepTip :
    (stepMap h).toMap.SameFace (stepTip h) (.inl (beyond L t j 0)) := by
  have h₁ : (poked h.canPush).sA ((poked h.canPush).sB (stepTip h)) = .inl (beyond L t j 0) := by
    rw [sB_tipDart, sA_tipDart_outer]
    rfl
  exact h₁ ▸ (sameFace_sB _).trans (sameFace_sA _)

/-- The faces beyond the edges of the chain that goes on. -/
theorem beyond_stepTip {i : ℕ} (hi : i ≤ N) :
    beyond (stepMap h) (stepTip h) 1 i = .inl (beyond L t j (i + 1)) := by
  show (poked h.canPush).fA ((poked h.canPush).next^[i]
    ((stepMap h).toMap.corner (stepTip h) 1)) = _
  rw [corner_stepTip, next_iterate_inl_of_isWalk h i hi]
  rfl

/-- The alpha edges further along the chain are untouched by the first finger. -/
theorem sA_inl_next {i : ℕ} (hi : i ≤ N) :
    (stepMap h).toMap.sA (.inl (L.toMap.next^[i + 1] (L.toMap.corner t j))) =
      .inl (L.toMap.sA (L.toMap.next^[i + 1] (L.toMap.corner t j))) := by
  refine push_sA_inl h.canPush ?_
  rintro ⟨⟨q, b, f⟩, hq⟩
  rw [Fin.fin_one_eq_zero q] at hq
  have hn : L.toMap.SameFace (beyond L t j i) (L.toMap.next^[i + 1] (L.toMap.corner t j)) := by
    rw [iterate_succ_apply']
    exact sameFace_next _
  cases f
  · exact (h.square i (by omega)).2.2.1 ((sameFace_corner t j).trans
      ((sameFace_near b).trans (hq ▸ hn.symm)))
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · cases b
    · have hp := congrArg L.toMap.parity hq
      simp [alphaEnd, SquareMap.next] at hp
    · refine sA_ne_sB_of_half (x := beyond L t j 0) (h.square 0 (Nat.succ_pos N)).2.1.ge ?_
      show L.toMap.sA (L.toMap.fA (L.toMap.corner t j)) = _
      rw [L.toMap.sA_fA]
      exact hq
  · exact h.distinct 0 i hi0 (by omega) ((sameFace_beyond b).trans (hq ▸ hn.symm))

/-- After the first finger the rest of the chain is a chain from the tip. -/
theorem isWalk_stepTip : IsWalk (stepMap h) (stepTip h) 1 N where
  free := id
  not_marked := (h.square 0 (Nat.succ_pos N)).1
  star hs := not_sameFace_tipDart_inner h.canPush true _ (hs.symm.trans (sameFace_stepTip h))
  lt := by
    refine lt_of_le_of_ne (half_pos (M := (stepMap h).toMap) _) fun he => ?_
    have hfix : (stepMap h).toMap.corner (stepTip h) 1 = (stepMap h).toMap.sB (stepTip h) := by
      rw [he]
      exact corner_half _
    rw [corner_stepTip, show (stepMap h).toMap.sB (stepTip h) = tipDart h.canPush false false
      from sB_tipDart h.canPush true false] at hfix
    exact Sum.inl_ne_inr hfix
  square i hi := by
    obtain ⟨hm, h2, ht, hb⟩ := h.square (i + 1) (by omega)
    rw [beyond_stepTip h hi.le]
    have hE : ¬ L.toMap.SameFace (beyond L t j (i + 1)) (beyond L t j 0) := fun hs =>
      h.distinct 0 (i + 1) (Nat.succ_pos i) (by omega) hs.symm
    refine ⟨hm, ?_, fun hs => hE (sameFace_of_inl h.canPush (sameFace_corner t j)
      (hs.symm.trans (sameFace_stepTip h))), not_sameFace_tipDart_inner h.canPush true _⟩
    refine ((L.pokeEmbedding h.canPush).half_eq (fun y hy => ?_) fun y hy => ?_).trans h2
    · refine push_sA_inl h.canPush ?_
      rintro ⟨⟨q, e, f⟩, rfl⟩
      rw [Fin.fin_one_eq_zero q] at hy
      cases f
      · exact ht ((sameFace_corner t j).trans ((sameFace_near e).trans hy.symm))
      · exact hE (hy.trans (sameFace_beyond e).symm)
    · refine push_sB_inl h.canPush ?_
      rintro ⟨⟨e, k⟩, rfl⟩
      cases k
      exacts [ht ((sameFace_betaEnd e false).trans hy.symm),
        hb ((sameFace_betaEnd e true).trans hy.symm)]
  distinct i l hil hl := by
    rw [beyond_stepTip h (i := i) (by omega), beyond_stepTip h hl]
    exact fun hs => h.distinct (i + 1) (l + 1) (by omega) (by omega)
      (sameFace_of_inl h.canPush (sameFace_corner t j) hs)
  end_ne := by
    rw [beyond_stepTip h le_rfl, corner_stepTip]
    have hd := h.distinct 0 (N + 1) (Nat.succ_pos N) le_rfl
    have hn := sameFace_next (M := L.toMap) (L.toMap.corner t j)
    refine ⟨fun e => hd ?_, fun e => hd ?_⟩
    · rw [Sum.inl_injective e]
      exact hn
    · rw [show (stepMap h).toMap.sA (.inl (L.toMap.next (L.toMap.corner t j))) =
        .inl (L.toMap.sA (L.toMap.next (L.toMap.corner t j))) from
          sA_inl_next h (Nat.zero_le N)] at e
      rw [Sum.inl_injective e]
      exact sameFace_sA_right.2 hn

/-- An old dart off the face of `t` and off the chain is untouched after the first finger. -/
theorem isUntouched_inl {x : L.toMap.Dart} (hx : IsUntouched L t j (N + 1) x) :
    IsUntouched (stepMap h) (stepTip h) 1 N (.inl x) := by
  refine ⟨fun hs => hx.2 0 (Nat.succ_pos N) (sameFace_of_inl h.canPush (sameFace_corner t j)
    ((sameFace_stepTip h).symm.trans hs)), fun i hi hs => ?_⟩
  rw [beyond_stepTip h hi.le] at hs
  exact hx.2 (i + 1) (by omega) (sameFace_of_inl h.canPush (sameFace_corner t j) hs)

/-- The two parts of the face of `t` are untouched after the first finger. -/
theorem isUntouched_part {x : L.toMap.Dart} (hx : L.toMap.SameFace t x) :
    IsUntouched (stepMap h) (stepTip h) 1 N (.inl x) := by
  refine ⟨fun hs => (h.square 0 (Nat.succ_pos N)).2.2.1 (hx.trans (sameFace_of_inl h.canPush
    (sameFace_corner t j) ((sameFace_stepTip h).symm.trans hs)).symm), fun i hi hs => ?_⟩
  rw [beyond_stepTip h hi.le] at hs
  exact (h.square (i + 1) (by omega)).2.2.1
    (hx.trans (sameFace_of_inl h.canPush (sameFace_corner t j) hs).symm)

/-- The face of the tip has at most six darts. -/
theorem half_stepTip_le : (stepMap h).toMap.half (stepTip h) ≤ 3 := by
  obtain ⟨-, h2, ht, hb⟩ := h.square 0 (Nat.succ_pos N)
  rw [← (sameFace_stepTip h).half_eq]
  have := half_inl_le (k₁ := 1) (k₂ := 0) h.canPush (sameFace_corner t j) ht (fun _ => le_rfl)
    fun hs => absurd hs.symm hb
  show (poked h.canPush).half (.inl (beyond L t j 0)) ≤ 3
  omega

/-- The face of the tip of the first finger ends up in bigons and squares. -/
theorem half_tipFace_le (W : Walked (stepMap h) (stepTip h) 1 N) {y : (stepMap h).toMap.Dart}
    (hy : (stepMap h).toMap.SameFace (stepTip h) y) :
    W.result.toMap.half (W.emb.toFun y) ≤ 2 := by
  have h3 := half_stepTip_le h
  have hend : ∀ m, ¬ (beyond (stepMap h) (stepTip h) 1 N =
        (stepMap h).toMap.corner (stepTip h) m ∨
      beyond (stepMap h) (stepTip h) 1 N =
        (stepMap h).toMap.sA ((stepMap h).toMap.corner (stepTip h) m)) := fun m hm => by
    rw [beyond_stepTip h le_rfl] at hm
    have hs : (stepMap h).toMap.SameFace (stepTip h) (.inl (beyond L t j (N + 1))) := by
      rcases hm with e | e <;> rw [e]
      exacts [sameFace_corner _ m, sameFace_sA_right.2 (sameFace_corner _ m)]
    exact h.distinct 0 (N + 1) (Nat.succ_pos N) le_rfl (sameFace_of_inl h.canPush
      (sameFace_corner t j) ((sameFace_stepTip h).symm.trans hs))
  have hlow := W.low 0 fun ⟨m, _, hm⟩ => absurd hm (hend m)
  have hhigh := W.high 0 fun ⟨m, _, _, hm⟩ => absurd hm (hend m)
  rcases W.part y hy with hp | hp <;> rw [hp.half_eq] <;> omega

/-- A walk from the tip completes the first finger to a walk. -/
def walkedSucc (W : Walked (stepMap h) (stepTip h) 1 N) : Walked L t j (N + 1) where
  result := W.result
  emb := (L.pokeEmbedding h.canPush).trans W.emb
  steps := .head h.betaFinger W.steps
  tip := W.tip
  tip_free := W.tip_free
  sA_end := by
    rw [← W.sA_end, beyond_stepTip h le_rfl]
    rfl
  sA_end' := by
    conv_rhs => rw [← W.sA_end', beyond_stepTip h le_rfl]
    rw [show (stepMap h).toMap.sA (.inl (beyond L t j (N + 1))) =
      .inl (L.toMap.sA (beyond L t j (N + 1))) from push_sA_inl h.canPush ?_]
    · rfl
    rintro ⟨⟨q, e, f⟩, hq⟩
    rw [Fin.fin_one_eq_zero q] at hq
    cases f
    · cases e
      exacts [h.end_ne.1 hq.symm, h.end_ne.2 hq.symm]
    · exact h.distinct 0 (N + 1) (Nat.succ_pos N) le_rfl (hq ▸ sameFace_beyond e)
  tip_bigon := ⟨W.tip_bigon.1, fun x => W.tip_bigon.2 (.inl x)⟩
  lift hx hxy := W.lift (isUntouched_inl h hx)
    (sameFace_inl_of_not_sameFace h.canPush (sameFace_corner t j) hx.1 hxy)
  half_le {x} hx k₁ k₂ h₁ h₂ := by
    have hout : ¬ L.toMap.SameFace x (beyond L t j 0) := fun hs =>
      hx.2 0 (Nat.succ_pos N) hs.symm
    have hfirst := half_inl_le (k₁ := 0) h.canPush (sameFace_corner t j) hx.1
      (fun hs => absurd hs hout) h₂
    have hrest := W.half_le (isUntouched_inl h hx) (k₁ := k₁) (k₂ := 0)
      (fun hs => h₁ (by
        rw [beyond_stepTip h le_rfl] at hs
        exact sameFace_of_inl h.canPush (sameFace_corner t j) hs))
      fun hs => absurd hs.symm (not_sameFace_tipDart_inner h.canPush true x)
    show W.result.toMap.half (W.emb.toFun (.inl x)) ≤ _
    exact hrest.trans (by show (poked h.canPush).half (.inl x) + k₁ + 0 ≤ _; omega)
  inner i hi x hx := by
    obtain ⟨-, -, ht, -⟩ := h.square i hi
    have hoff : ¬ L.toMap.SameFace t x := fun hs => ht (hs.trans hx.symm)
    rcases i with - | i
    · exact half_tipFace_le h W ((sameFace_stepTip h).trans
        (sameFace_inl_of_not_sameFace h.canPush (sameFace_corner t j) ht hx))
    · refine W.inner i (by omega) (.inl x) ?_
      rw [beyond_stepTip h (i := i) (by omega)]
      exact sameFace_inl_of_not_sameFace h.canPush (sameFace_corner t j) ht hx
  cover z := by
    rcases W.cover z with hz | ⟨y, hy⟩
    · exact Or.inl hz
    by_cases hu : IsUntouched (stepMap h) (stepTip h) 1 N y
    · rcases half_le_one_or_exists_inl h.canPush y with hy₁ | ⟨x, hx⟩
      · by_cases hx : ∃ x, (stepMap h).toMap.SameFace y (.inl x)
        · obtain ⟨x, hx⟩ := hx
          exact Or.inr ⟨x, hy.trans (W.lift hu hx)⟩
        · left
          rw [← hy.half_eq]
          have := W.half_le hu (k₁ := 0) (k₂ := 1)
            (fun hs => absurd ⟨_, beyond_stepTip h le_rfl ▸ hs⟩ hx) fun _ => le_rfl
          exact this.trans (by show (poked h.canPush).half y + 0 + 1 ≤ 2; omega)
      · exact Or.inr ⟨x, hy.trans (W.lift hu hx)⟩
    · simp only [IsUntouched, not_and_or, not_not, not_forall] at hu
      rcases hu with hu | ⟨i, hi, hu⟩
      · left
        rw [← hy.half_eq]
        exact half_tipFace_le h W hu
      · left
        rw [← hy.half_eq]
        exact W.inner i hi y hu
  part x hx := by
    rcases sameFace_part h.canPush rfl h.lt h.star hx with hp | hp
    exacts [Or.inl (W.lift (isUntouched_part h (.refl _)) hp),
      Or.inr (W.lift (isUntouched_part h (sameFace_sB t)) hp)]
  low k hk := by
    have hfirst := half_low_le h.canPush rfl h.lt h.star (k := 0) fun ⟨i, hij, hi⟩ =>
      absurd (by rcases hi with e | e <;> rw [beyond, iterate_zero_apply, e]
                 exacts [sameFace_corner t i, sameFace_sA_right.2 (sameFace_corner t i)])
        (h.square 0 (Nat.succ_pos N)).2.2.1
    have hrest := W.half_le (isUntouched_part h (sameFace_sB t)) (k₁ := k) (k₂ := 0) (fun hs => ?_)
      fun hs => absurd hs.symm (not_sameFace_tipDart_inner h.canPush true _)
    · show W.result.toMap.half (W.emb.toFun (.inl (L.toMap.sB t))) ≤ _
      exact hrest.trans (by show (poked h.canPush).half (.inl (L.toMap.sB t)) + k + 0 ≤ _; omega)
    rw [beyond_stepTip h le_rfl] at hs
    obtain ⟨i, hi, he⟩ := exists_corner ((sameFace_sB t).trans
      (sameFace_of_inl h.canPush (sameFace_corner t j) hs))
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hk ⟨i, hij, he⟩
    · exact absurd he (not_or.2 ⟨h.end_ne.1, h.end_ne.2⟩)
    · exact absurd hs (not_sameFace_low_part h.canPush rfl h.lt h.star hij hi he)
  high k hk := by
    have hfirst := half_high_le h.canPush rfl h.lt h.star (k := 0) fun ⟨i, _, _, hi⟩ =>
      absurd (by rcases hi with e | e <;> rw [beyond, iterate_zero_apply, e]
                 exacts [sameFace_corner t i, sameFace_sA_right.2 (sameFace_corner t i)])
        (h.square 0 (Nat.succ_pos N)).2.2.1
    have hrest := W.half_le (isUntouched_part h (.refl _)) (k₁ := k) (k₂ := 0) (fun hs => ?_)
      fun hs => absurd hs.symm (not_sameFace_tipDart_inner h.canPush true _)
    · show W.result.toMap.half (W.emb.toFun (.inl t)) ≤ _
      exact hrest.trans (by show (poked h.canPush).half (.inl t) + k + 0 ≤ _; omega)
    rw [beyond_stepTip h le_rfl] at hs
    obtain ⟨i, hi, he⟩ := exists_corner (sameFace_of_inl h.canPush (sameFace_corner t j) hs)
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd hs (not_sameFace_high_part h.canPush rfl h.lt h.star hij he)
    · exact absurd he (not_or.2 ⟨h.end_ne.1, h.end_ne.2⟩)
    · exact hk ⟨i, hij, hi, he⟩
  of_emb hxy := sameFace_of_inl h.canPush (sameFace_corner t j) (W.of_emb hxy)
  separate hj hs :=
    not_sameFace_high_part h.canPush rfl h.lt h.star hj (Or.inl rfl) (W.of_emb hs)
  low_corner _ hi := W.lift (isUntouched_part h (sameFace_sB t))
    (sameFace_low_part h.canPush rfl h.lt h.star hi)
  high_corner _ hi hn := W.lift (isUntouched_part h (.refl _))
    (sameFace_high_part h.canPush rfl h.lt h.star hi hn)
  sA_eq x hx := by
    have hfirst : (stepMap h).toMap.sA (.inl x) = .inl (L.toMap.sA x) := by
      refine push_sA_inl h.canPush ?_
      rintro ⟨⟨q, e, f⟩, hq⟩
      rw [Fin.fin_one_eq_zero q] at hq
      exact hx 0 (Nat.zero_le _) e f hq
    refine (W.sA_eq (.inl x) fun i hi e f hq => ?_).trans (congrArg W.emb.toFun hfirst)
    rw [corner_stepTip] at hq
    erw [next_iterate_inl_of_isWalk h i hi] at hq
    cases e <;> cases f <;> simp only [alphaEnd, sA_inl_next h hi] at hq
    exacts [hx (i + 1) (by omega) false false (Sum.inl_injective hq),
      hx (i + 1) (by omega) false true (Sum.inl_injective hq),
      hx (i + 1) (by omega) true false (Sum.inl_injective hq),
      hx (i + 1) (by omega) true true (Sum.inl_injective hq)]
  sB_eq x hx := by
    refine (W.sB_eq (.inl x) ?_).trans (congrArg W.emb.toFun (push_sB_inl h.canPush hx))
    rintro ⟨⟨e, k⟩, hq⟩
    cases e <;> cases k <;> simp [betaEnd] at hq <;> exact Sum.inr_ne_inl hq

end Succ

/-- The fingers along a chain exist. -/
theorem IsWalk.nonempty_walked (h : IsWalk L t j N) : Nonempty (Walked L t j N) := by
  induction N generalizing L t j with
  | zero => exact ⟨walkedZero h⟩
  | succ N ih => exact (ih (isWalk_stepTip h)).map (walkedSucc h)

end Sutured.Nice
