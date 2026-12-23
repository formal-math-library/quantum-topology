/-
Relations between the sides for a type D structure made of bands.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Relations
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Module.ZMod

/-!
# Band structures

A band structure on a type D structure groups the generators at crossings, each crossing having an
end on two opposite sides of the cut-open torus, and pairs the ends by arcs that carry invertible
linear maps, so that the structure matrix is made of these maps.  The relations of such a structure
along a sequence of sides are the direct sums of those of the single strands.

## Main definitions

* `BorderedFloer.CurveUniqueness.Bands`: band structures.
* `BorderedFloer.CurveUniqueness.Bands.route`: the sides visited by the strand through an end.
* `BorderedFloer.CurveUniqueness.Bands.IsSeparated`: different ends have different routes.

## Main statements

* `BorderedFloer.CurveUniqueness.Bands.exists_matching`: homotopy equivalent separated band
  structures have the same routes, with conjugate returns.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open TorusAlgebra CurveClassification

variable {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G']

/-- The sides `u` that a path from the side `s` to the side `t` may leave earlier without its
vector being seen: those strictly between `t` and `s` in the cyclic order of the sides. -/
def IsBetween (s t u : Fin 4) : Prop :=
  if s < t then u < s ∨ t < u else t < u ∧ u < s

/-- The end of the path is not between. -/
theorem not_isBetween_self (s t : Fin 4) : ¬ IsBetween s t t := by
  unfold IsBetween
  revert s t; decide

/-- A band structure on a type D structure: crossings with their dimensions, their two ends on
opposite sides, the arcs between ends and the linear maps along them, which make up the structure
matrix. -/
structure Bands (N : TypeD G) where
  /-- The crossings. -/
  Crossing : Type
  [fintype : Fintype Crossing]
  [decidableEq : DecidableEq Crossing]
  /-- The dimension of a crossing. -/
  dim : Crossing → ℕ
  /-- The generators at the crossings. -/
  gen : (x : Crossing) × Fin (dim x) ≃ G
  /-- The side of an end. -/
  side : Crossing × Bool → Fin 4
  /-- The two ends of a crossing are on opposite sides. -/
  side_not : ∀ x b, side (x, !b) = side (x, b) + 2
  /-- The idempotent of a crossing is that of its sides. -/
  idem_gen : ∀ x i, N.idem (gen ⟨x, i⟩) = sideIdem (side (x, false))
  /-- The other end of the arc at an end. -/
  link : Crossing × Bool → Crossing × Bool
  /-- The arcs pair the ends. -/
  link_link : ∀ e, link (link e) = e
  /-- An arc joins two sides. -/
  side_link_ne : ∀ e, side (link e) ≠ side e
  /-- The linear map along an arc. -/
  transport : ∀ e e' : Crossing × Bool,
    (Fin (dim e.1) → ZMod 2) →ₗ[ZMod 2] (Fin (dim e'.1) → ZMod 2)
  /-- Going back along an arc inverts the map. -/
  transport_transport : ∀ e e', link e = e' → ∀ u, transport e' e (transport e e' u) = u
  /-- The structure matrix carries vectors up along the arcs. -/
  push_gen : ∀ (v : Fin 4 → G → ZMod 2) (e : Crossing × Bool),
    (fun i => push N.δ v (side e) (gen ⟨e.1, i⟩)) =
      if side (link e) < side e then
        transport (link e) e fun i => v (side (link e)) (gen ⟨(link e).1, i⟩)
      else 0

namespace Bands

variable {N : TypeD G} {N' : TypeD G'} (B : Bands N)

instance : Fintype B.Crossing := B.fintype

instance : DecidableEq B.Crossing := B.decidableEq

/-- An end of a crossing. -/
abbrev End : Type := B.Crossing × Bool

/-- The part of a vector at a crossing. -/
def part (v : G → ZMod 2) (x : B.Crossing) : Fin (B.dim x) → ZMod 2 :=
  fun i => v (B.gen ⟨x, i⟩)

/-- The vector with the given part at one crossing and zero at the others. -/
def single (x : B.Crossing) (u : Fin (B.dim x) → ZMod 2) : G → ZMod 2 :=
  fun a => if h : (B.gen.symm a).1 = x then u (Fin.cast (congrArg B.dim h) (B.gen.symm a).2) else 0

/-- The vector with one part has that part. -/
theorem part_single_self (x : B.Crossing) (u : Fin (B.dim x) → ZMod 2) :
    B.part (B.single x u) x = u := by
  funext i
  have key : ∀ (z : (y : B.Crossing) × Fin (B.dim y)), z = ⟨x, i⟩ →
      (if h : z.1 = x then u (Fin.cast (congrArg B.dim h) z.2) else 0) = u i := by
    rintro z rfl
    simp
  exact key _ (B.gen.symm_apply_apply _)

/-- The vector with one part has no other part. -/
theorem part_single_ne {x y : B.Crossing} (h : y ≠ x) (u : Fin (B.dim x) → ZMod 2) :
    B.part (B.single x u) y = 0 := by
  funext i
  simp [part, single, h]

/-- Vectors with equal parts are equal. -/
theorem ext_part {v w : G → ZMod 2} (h : ∀ x, B.part v x = B.part w x) : v = w := by
  funext a
  obtain ⟨⟨x, i⟩, rfl⟩ := B.gen.surjective a
  exact congrFun (h x) i

/-- A vector is the sum of its parts. -/
theorem sum_single (v : G → ZMod 2) : ∑ x, B.single x (B.part v x) = v := by
  refine B.ext_part fun x => ?_
  have h : B.part (∑ y, B.single y (B.part v y)) x = ∑ y, B.part (B.single y (B.part v y)) x := by
    funext i
    simp [part, Finset.sum_apply]
  rw [h]
  exact (Finset.sum_eq_single x (fun y _ hy => B.part_single_ne (Ne.symm hy) _) (by simp)).trans
    (B.part_single_self x _)

/-- The other end of the crossing. -/
def flip (e : B.End) : B.End := (e.1, !e.2)

/-- The following end of the strand: across the arc and through the crossing. -/
def next (e : B.End) : B.End := B.flip (B.link e)

/-- The other end is on the opposite side. -/
theorem side_flip (e : B.End) : B.side (B.flip e) = B.side e + 2 := B.side_not e.1 e.2

/-- A crossing has the idempotent of each of its sides. -/
theorem idem_gen_side (e : B.End) (i : Fin (B.dim e.1)) :
    N.idem (B.gen ⟨e.1, i⟩) = sideIdem (B.side e) := by
  obtain ⟨x, b⟩ := e
  cases b with
  | false => exact B.idem_gen x i
  | true =>
    rw [B.idem_gen x i, ← sideIdem_add_two (B.side (x, false)), ← B.side_not]
    rfl

/-- Two ends of one crossing on one side are equal. -/
theorem eq_of_side_eq {e e' : B.End} (h : e.1 = e'.1) (hs : B.side e = B.side e') : e = e' := by
  obtain ⟨x, b⟩ := e
  obtain ⟨x', b'⟩ := e'
  change x = x' at h
  subst h
  by_contra hne
  have hb : b' = !b := by cases b <;> cases b' <;> simp_all
  subst hb
  rw [B.side_not] at hs
  revert hs
  generalize B.side (x, b) = k
  revert k
  decide

/-- Either a vector on a side has no part at a crossing or the crossing has an end there. -/
theorem exists_end {s : Fin 4} {v : G → ZMod 2} (hv : IsOnSide N.idem s v) {x : B.Crossing}
    (h : B.part v x ≠ 0) : ∃ e : B.End, e.1 = x ∧ B.side e = s := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h' := (hv _ hi).symm.trans (B.idem_gen x i)
  have key : ∀ a k : Fin 4, sideIdem a = sideIdem k → k = a ∨ k + 2 = a := by decide
  rcases key _ _ h' with h'' | h''
  · exact ⟨(x, false), rfl, h''⟩
  · exact ⟨(x, true), rfl, (B.side_not x false).trans h''⟩

/-- The vector with one part is on the sides of that crossing. -/
theorem isOnSide_single (e : B.End) (u : Fin (B.dim e.1) → ZMod 2) :
    IsOnSide N.idem (B.side e) (B.single e.1 u) := by
  intro a ha
  obtain ⟨⟨x, i⟩, rfl⟩ := B.gen.surjective a
  obtain rfl | hx := eq_or_ne x e.1
  · exact B.idem_gen_side e i
  · exact absurd (congrFun (B.part_single_ne hx u) i) ha

/-- The map along an arc is injective. -/
theorem transport_eq_zero {e : B.End} {u : Fin (B.dim e.1) → ZMod 2}
    (h : B.transport e (B.link e) u = 0) : u = 0 := by
  have := B.transport_transport e (B.link e) rfl u
  rwa [h, map_zero, eq_comm] at this

/-- The push formula at the end of an arc. -/
theorem part_push (v : Fin 4 → G → ZMod 2) (e : B.End) :
    B.part (push N.δ v (B.side e)) e.1 =
      if B.side (B.link e) < B.side e then
        B.transport (B.link e) e (B.part (v (B.side (B.link e))) (B.link e).1)
      else 0 :=
  B.push_gen v e

/-- The image of any vector lies on its sides. -/
theorem isOnSide_push (v : Fin 4 → G → ZMod 2) (l : Fin 4) :
    IsOnSide N.idem l (push N.δ v l) := by
  intro z hz
  by_contra h
  exact hz (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => by
    rw [coe_apply_eq_zero_of_isCompatible isCompatible_δ fun h' => h h'.2, mul_zero])

include B in
/-- The structure matrix of a band structure is strictly upper triangular. -/
theorem isStrictlyUpper : IsStrictlyUpper N := by
  intro a z k
  let v : Fin 4 → G → ZMod 2 := fun k' a' => if k' = k ∧ a' = a then 1 else 0
  have hv : push N.δ v k z = (N.δ a z).1 k k := by
    simp [push, v, ite_and, Finset.sum_ite_eq']
  rw [← hv]
  obtain ⟨⟨x, i⟩, rfl⟩ := B.gen.surjective z
  by_contra h
  obtain ⟨e, rfl, rfl⟩ := B.exists_end (isOnSide_push v k) (Function.ne_iff.2 ⟨i, h⟩)
  apply h
  refine (congrFun (B.part_push v e) i).trans ?_
  split_ifs with hlt
  · have h0 : B.part (v (B.side (B.link e))) (B.link e).1 = 0 := by
      funext j
      simp [part, v, hlt.ne]
    rw [h0, map_zero]
    rfl
  · rfl

/-- The relation of a side with a higher one, part by part. -/
theorem linkedUp_iff {s t : Fin 4} (hst : s < t) {x y : G → ZMod 2}
    (hy : IsOnSide N.idem t y) :
    LinkedUp N s t x y ↔
      (∀ e, B.side e = s → B.part x e.1 ≠ 0 →
        B.side (B.link e) = t ∨ IsBetween s t (B.side (B.link e))) ∧
      (∀ e, B.side e = t → B.part y e.1 ≠ 0 →
        B.side (B.link e) = s ∨ IsBetween t s (B.side (B.link e))) ∧
      ∀ e, B.side e = s → B.side (B.link e) = t →
        B.part y (B.link e).1 = B.transport e (B.link e) (B.part x e.1) := by
  constructor
  · rintro ⟨v, hv, rfl, hw, rfl⟩
    refine ⟨fun e he hne => ?_, fun e he hne => ?_, fun e he he' => ?_⟩
    · by_contra hbad
      obtain ⟨h1, h2⟩ := not_or.1 hbad
      rw [IsBetween, if_pos hst, not_or, not_lt, not_lt] at h2
      have hlt : B.side e < B.side (B.link e) :=
        lt_of_le_of_ne (he.trans_le h2.1) (B.side_link_ne e).symm
      have hz : B.side (B.link e) < t := lt_of_le_of_ne h2.2 h1
      have h0 := B.part_push v (B.link e)
      rw [hw _ hz, B.link_link e, if_pos hlt] at h0
      exact hne (he ▸ B.transport_eq_zero h0.symm)
    · by_contra hbad
      obtain ⟨h1, h2⟩ := not_or.1 hbad
      rw [IsBetween, if_neg hst.not_gt, not_and_or, not_lt, not_lt] at h2
      apply hne
      rw [← he, B.part_push v e]
      split_ifs with hlt
      · rcases h2 with h2 | h2
        · rw [hv _ (lt_of_le_of_ne h2 h1)]
          exact map_zero _
        · exact absurd (he ▸ hlt) h2.not_gt
      · rfl
    · have h0 := B.part_push v (B.link e)
      rw [B.link_link e, if_pos (he.trans_lt (hst.trans_le he'.ge)), he', he] at h0
      exact h0
  · rintro ⟨hx, hy', hxy⟩
    let v : Fin 4 → G → ZMod 2 := fun k =>
      if k = s then x
      else if s < k ∧ k < t then
        ∑ e : B.End, if B.side e = k ∧ B.side (B.link e) = t then
          B.single e.1 (B.transport (B.link e) e (B.part y (B.link e).1)) else 0
      else 0
    have hvmid : ∀ e : B.End, s < B.side e → B.side e < t → B.part (v (B.side e)) e.1 =
        if B.side (B.link e) = t then B.transport (B.link e) e (B.part y (B.link e).1) else 0 := by
      intro e h1 h2
      funext i
      simp only [part, v, if_neg h1.ne', if_pos (And.intro h1 h2), Finset.sum_apply]
      rw [Finset.sum_eq_single e]
      · simp only [true_and]
        split_ifs
        · exact congrFun (B.part_single_self e.1 _) i
        · rfl
      · intro d _ hd
        split_ifs with hc
        · exact congrFun
            (B.part_single_ne (fun h => hd (B.eq_of_side_eq h.symm hc.1)) _) i
        · rfl
      · simp
    refine ⟨v, fun k hk => ?_, by simp [v], fun l hl => ?_, ?_⟩
    · simp [v, hk.ne, hk.not_gt]
    · refine B.ext_part fun c => ?_
      by_contra hne
      obtain ⟨e, rfl, rfl⟩ := B.exists_end (isOnSide_push v l) hne
      apply hne
      rw [B.part_push v e]
      split_ifs with hlt
      · rcases lt_trichotomy (B.side (B.link e)) s with h | h | h
        · simp only [v, if_neg h.ne, h.not_gt, false_and, if_false]
          exact map_zero _
        · have hxe : B.part x (B.link e).1 = 0 := by
            by_contra hx0
            rcases hx _ h hx0 with h' | h'
            · rw [B.link_link e] at h'
              exact hl.ne h'
            · rw [B.link_link e, IsBetween, if_pos hst] at h'
              rcases h' with h' | h'
              · exact absurd (h ▸ hlt) h'.not_gt
              · exact absurd h' hl.not_gt
          simp only [v, if_pos h, hxe]
          exact map_zero _
        · rw [hvmid _ h (hlt.trans hl), if_neg (fun h' => hl.ne (by rwa [B.link_link e] at h'))]
          exact map_zero _
      · rfl
    · refine B.ext_part fun c => ?_
      by_cases hc : ∃ e : B.End, e.1 = c ∧ B.side e = t
      · obtain ⟨e, rfl, rfl⟩ := hc
        rw [B.part_push v e]
        split_ifs with hlt
        · rcases lt_trichotomy (B.side (B.link e)) s with h | h | h
          · have hye : B.part y e.1 = 0 := by
              by_contra hy0
              rcases hy' e rfl hy0 with h' | h'
              · exact h.ne h'
              · rw [IsBetween, if_neg hst.not_gt] at h'
                exact h'.1.not_gt h
            simp only [v, if_neg h.ne, h.not_gt, false_and, if_false, hye]
            exact map_zero _
          · have := hxy _ h (by rw [B.link_link e])
            rw [B.link_link e] at this
            simp only [v, if_pos h]
            exact this.symm
          · have hlink : B.side (B.link (B.link e)) = B.side e := by rw [B.link_link e]
            rw [hvmid _ h hlt, if_pos hlink]
            have key : ∀ e', e' = e → B.transport (B.link e) e
                (B.transport e' (B.link e) (B.part y e'.1)) = B.part y e.1 := by
              rintro e' rfl
              exact B.transport_transport _ _ rfl _
            exact key _ (B.link_link e)
        · refine Eq.symm (not_not.1 fun hy0 => ?_)
          rcases hy' e rfl hy0 with h' | h'
          · exact hlt (h'.trans_lt hst)
          · rw [IsBetween, if_neg hst.not_gt] at h'
            exact hlt h'.2
      · have h0 : ∀ w, IsOnSide N.idem t w → B.part w c = 0 := fun w hw =>
          not_not.1 fun h => hc (B.exists_end hw h)
        rw [h0 _ (isOnSide_push v t), h0 y hy]

/-- The relation of two sides, part by part. -/
theorem linked_iff {s t : Fin 4} (hst : s ≠ t) {x y : G → ZMod 2} :
    Linked N s t x y ↔ IsOnSide N.idem s x ∧ IsOnSide N.idem t y ∧
      (∀ e, B.side e = s → B.part x e.1 ≠ 0 →
        B.side (B.link e) = t ∨ IsBetween s t (B.side (B.link e))) ∧
      (∀ e, B.side e = t → B.part y e.1 ≠ 0 →
        B.side (B.link e) = s ∨ IsBetween t s (B.side (B.link e))) ∧
      ∀ e, B.side e = s → B.side (B.link e) = t →
        B.part y (B.link e).1 = B.transport e (B.link e) (B.part x e.1) := by
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  rcases lt_or_gt_of_ne hst with h | h
  · rw [if_pos h]
    exact B.linkedUp_iff h hy
  · rw [if_neg h.not_gt, B.linkedUp_iff h hx]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h1, fun e he he' => ?_⟩
      have hle : B.side (B.link (B.link e)) = s := by rw [B.link_link e, he]
      have h4 := h3 (B.link e) he' hle
      rw [B.link_link e] at h4
      rw [h4, B.transport_transport (B.link e) e (B.link_link e)]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, h1, fun e he he' => ?_⟩
      have hle : B.side (B.link (B.link e)) = t := by rw [B.link_link e, he]
      have h4 := h3 (B.link e) he' hle
      rw [B.link_link e] at h4
      rw [h4, B.transport_transport (B.link e) e (B.link_link e)]

/-- The composed map along a strand. -/
def carry : ∀ (n : ℕ) (e : B.End),
    (Fin (B.dim e.1) → ZMod 2) →ₗ[ZMod 2] (Fin (B.dim (B.next^[n] e).1) → ZMod 2)
  | 0, _ => LinearMap.id
  | n + 1, e => (carry n (B.next e)).comp (B.transport e (B.link e))

/-- The composed map along a strand is injective. -/
theorem carry_eq_zero : ∀ (n : ℕ) (e : B.End) {u : Fin (B.dim e.1) → ZMod 2},
    B.carry n e u = 0 → u = 0
  | 0, _, _, h => h
  | n + 1, e, _, h => B.transport_eq_zero (carry_eq_zero n (B.next e) (by rw [carry] at h; exact h))

/-- The sides at which the strand through an end arrives. -/
def route (e : B.End) (j : ℕ) : Fin 4 := B.side (B.link (B.next^[j] e))

/-- The route of the following end is the rest of the route. -/
theorem route_next (e : B.End) (j : ℕ) : B.route (B.next e) j = B.route e (j + 1) := rfl

/-- The following end is opposite to the first side of the route. -/
theorem side_next (e : B.End) : B.side (B.next e) = B.side (B.link e) + 2 := B.side_flip _

/-- The first `n` steps of the strand follow the sequence. -/
def Follows (n : ℕ) (f : ℕ → Fin 4) (e : B.End) : Prop :=
  ∀ j < n, B.route e j = f j

/-- The strand leaves the sequence within `n` steps on an unseen side. -/
def Leaves (n : ℕ) (f : ℕ → Fin 4) (e : B.End) : Prop :=
  ∃ j < n, B.Follows j f e ∧ IsBetween (B.side (B.next^[j] e)) (f j) (B.route e j)

/-- A strand that follows does not leave. -/
theorem not_follows_of_leaves {n : ℕ} {f : ℕ → Fin 4} {e : B.End} (h : B.Leaves n f e) :
    ¬ B.Follows n f e := by
  obtain ⟨j, hj, -, hb⟩ := h
  intro hf
  rw [hf j hj] at hb
  exact not_isBetween_self _ _ hb

/-- The sequence crosses from each side to another one. -/
def IsPath : ℕ → Fin 4 → (ℕ → Fin 4) → Prop
  | 0, _, _ => True
  | n + 1, s, f => s ≠ f 0 ∧ IsPath n (f 0 + 2) fun j => f (j + 1)

/-- The route of an end is a path from its side. -/
theorem isPath_route : ∀ (n : ℕ) (e : B.End), IsPath n (B.side e) (B.route e)
  | 0, _ => trivial
  | n + 1, e => ⟨(B.side_link_ne e).symm, B.side_next e ▸ isPath_route n (B.next e)⟩

/-- A part of the start of a chain follows the path or leaves it. -/
theorem follows_or_leaves {n : ℕ} : ∀ {s : Fin 4} {f : ℕ → Fin 4} {x y : G → ZMod 2},
    IsPath n s f → Chain N n s f x y → ∀ e, B.side e = s → B.part x e.1 ≠ 0 →
      B.Follows n f e ∨ B.Leaves n f e := by
  induction n with
  | zero => exact fun _ _ _ _ _ => Or.inl fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    rintro s f x y ⟨hsf, hp⟩ ⟨z, hz, hc⟩ e he hne
    obtain ⟨-, -, h1, -, h3⟩ := (B.linked_iff hsf).1 hz
    rcases h1 e he hne with h | h
    · have hnz : B.part z (B.next e).1 ≠ 0 := fun h0 =>
        hne (B.transport_eq_zero ((h3 e he h).symm.trans h0))
      have hs : B.side (B.next e) = f 0 + 2 := by rw [B.side_next, h]
      rcases ih hp hc (B.next e) hs hnz with hf | ⟨j, hj, hf, hb⟩
      · left
        rintro (_ | j) hj
        · exact h
        · exact hf j (Nat.lt_of_succ_lt_succ hj)
      · refine Or.inr ⟨j + 1, Nat.succ_lt_succ hj, ?_, hb⟩
        rintro (_ | i) hi
        · exact h
        · exact hf i (Nat.lt_of_succ_lt_succ hi)
    · refine Or.inr ⟨0, Nat.succ_pos n, fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
      show IsBetween (B.side e) (f 0) (B.side (B.link e))
      rwa [he]

/-- Along a strand that follows, a chain carries the part of the vector by the composed map. -/
theorem part_eq_carry {n : ℕ} : ∀ {s : Fin 4} {f : ℕ → Fin 4} {x y : G → ZMod 2},
    IsPath n s f → Chain N n s f x y → ∀ e, B.side e = s → B.Follows n f e →
      B.part y (B.next^[n] e).1 = B.carry n e (B.part x e.1) := by
  induction n with
  | zero =>
    rintro s f x y - ⟨-, rfl⟩ e - -
    rfl
  | succ n ih =>
    rintro s f x y ⟨hsf, hp⟩ ⟨z, hz, hc⟩ e he hf
    obtain ⟨-, -, -, -, h3⟩ := (B.linked_iff hsf).1 hz
    have h0 : B.side (B.link e) = f 0 := hf 0 (Nat.succ_pos n)
    have hs : B.side (B.next e) = f 0 + 2 := by rw [B.side_next, h0]
    refine (ih hp hc (B.next e) hs fun j hj => hf (j + 1) (Nat.succ_lt_succ hj)).trans ?_
    show B.carry n (B.next e) (B.part z (B.link e).1) = _
    rw [h3 e he h0, carry]
    rfl

/-- The zero vectors are related. -/
theorem linked_zero (s t : Fin 4) : Linked N s t (0 : G → ZMod 2) 0 := by
  refine ⟨fun _ h => absurd rfl h, fun _ h => absurd rfl h, ?_⟩
  have h : ∀ l, push N.δ (0 : Fin 4 → G → ZMod 2) l = 0 := fun l => by funext z; simp [push]
  split_ifs <;> exact ⟨0, fun _ _ => rfl, rfl, fun l _ => h l, h _⟩

/-- The zero vectors are related along any sequence. -/
theorem chain_zero : ∀ (n : ℕ) (s : Fin 4) (f : ℕ → Fin 4), Chain N n s f (0 : G → ZMod 2) 0
  | 0, _, _ => ⟨fun _ h => absurd rfl h, rfl⟩
  | n + 1, s, f => ⟨0, linked_zero s (f 0), chain_zero n _ _⟩

/-- A following strand carries the vector with one part. -/
theorem chain_single {n : ℕ} : ∀ {f : ℕ → Fin 4} (e : B.End), B.Follows n f e →
    ∀ u, Chain N n (B.side e) f (B.single e.1 u)
      (B.single (B.next^[n] e).1 (B.carry n e u)) := by
  induction n with
  | zero => exact fun e _ u => ⟨B.isOnSide_single e u, rfl⟩
  | succ n ih =>
    intro f e hf u
    have h0 : B.side (B.link e) = f 0 := hf 0 (Nat.succ_pos n)
    have hsf : B.side e ≠ f 0 := h0 ▸ (B.side_link_ne e).symm
    refine ⟨B.single (B.link e).1 (B.transport e (B.link e) u), ?_, ?_⟩
    · refine (B.linked_iff hsf).2 ⟨B.isOnSide_single e u, ?_, ?_, ?_, ?_⟩
      · rw [← h0]
        exact B.isOnSide_single (B.link e) _
      · intro d hd hne
        obtain rfl : d = e :=
          B.eq_of_side_eq (not_not.1 fun h => hne (B.part_single_ne h u)) hd
        exact Or.inl h0
      · intro d hd hne
        obtain rfl : d = B.link e :=
          B.eq_of_side_eq (not_not.1 fun h => hne (B.part_single_ne h _)) (hd.trans h0.symm)
        exact Or.inl (by rw [B.link_link e])
      · intro d hd hd'
        by_cases hde : d = e
        · subst hde
          rw [B.part_single_self, B.part_single_self]
        · rw [B.part_single_ne (fun h => hde (B.eq_of_side_eq h hd)), map_zero,
            B.part_single_ne fun h => hde ?_]
          have := congrArg B.link (B.eq_of_side_eq h (hd'.trans h0.symm))
          rwa [B.link_link, B.link_link] at this
    · have := ih (B.next e) (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
        (B.transport e (B.link e) u)
      rw [B.side_next, h0] at this
      rw [carry]
      exact this

/-- A strand that leaves kills the vector with one part. -/
theorem chain_single_zero {n : ℕ} : ∀ {f : ℕ → Fin 4} (e : B.End), B.Leaves n f e →
    ∀ u, Chain N n (B.side e) f (B.single e.1 u) 0 := by
  induction n with
  | zero => exact fun e ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro f e hl u
    obtain ⟨_ | j, hj, hf, hb⟩ := hl
    · change IsBetween (B.side e) (f 0) (B.side (B.link e)) at hb
      have hsf : B.side e ≠ f 0 := by
        intro h
        rw [IsBetween, ← h, if_neg (lt_irrefl _)] at hb
        exact hb.1.not_gt hb.2
      refine ⟨0, (B.linked_iff hsf).2 ⟨B.isOnSide_single e u, fun a h => absurd rfl h, ?_,
        fun d _ h => absurd rfl h, ?_⟩, chain_zero n _ _⟩
      · intro d hd hne
        obtain rfl : d = e :=
          B.eq_of_side_eq (not_not.1 fun h => hne (B.part_single_ne h u)) hd
        exact Or.inr hb
      · intro d hd hd'
        rw [B.part_single_ne (fun h => ?_), map_zero]
        · rfl
        · obtain rfl := B.eq_of_side_eq h hd
          exact not_isBetween_self _ _ (hd' ▸ hb)
    · have h0 : B.side (B.link e) = f 0 := hf 0 (Nat.succ_pos j)
      have h1 : B.Follows 1 f e := fun i hi => by
        obtain rfl : i = 0 := by omega
        exact h0
      obtain ⟨z, hz, -, rfl⟩ := B.chain_single e h1 u
      refine ⟨_, hz, ?_⟩
      have := ih (B.next e) (f := fun i => f (i + 1))
        ⟨j, Nat.lt_of_succ_lt_succ hj, fun i hi => hf (i + 1) (Nat.succ_lt_succ hi), hb⟩
        (B.transport e (B.link e) u)
      rw [B.side_next, h0] at this
      rw [carry, carry]
      exact this

omit [DecidableEq G] in
/-- The action of a matrix is additive in the vector. -/
theorem push_add_right {G'' : Type*} (A : Matrix G G'' torusSubalgebra)
    (v w : Fin 4 → G → ZMod 2) : push A (v + w) = push A v + push A w := by
  funext l z
  simp [push, add_mul, Finset.sum_add_distrib]

/-- The relation of two sides is additive. -/
theorem linked_add {s t : Fin 4} {x y x' y' : G → ZMod 2} (h : Linked N s t x y)
    (h' : Linked N s t x' y') : Linked N s t (x + x') (y + y') := by
  have hadd : ∀ (k : Fin 4) (a b : G → ZMod 2), IsOnSide N.idem k a → IsOnSide N.idem k b →
      IsOnSide N.idem k (a + b) := fun k a b ha hb c hc => by
    by_cases h : a c = 0
    · exact hb c (by simpa [h] using hc)
    · exact ha c h
  have hup : ∀ {s t a b a' b'}, LinkedUp N s t a b → LinkedUp N s t a' b' →
      LinkedUp N s t (a + a') (b + b') := by
    rintro s t a b a' b' ⟨v, hv, hvs, hw, hwt⟩ ⟨v', hv', hvs', hw', hwt'⟩
    exact ⟨v + v', fun k hk => by simp [hv k hk, hv' k hk], by simp [hvs, hvs'],
      fun l hl => by simp [push_add_right, hw l hl, hw' l hl],
      by simp [push_add_right, hwt, hwt']⟩
  refine ⟨hadd s x x' h.1 h'.1, hadd t y y' h.2.1 h'.2.1, ?_⟩
  have a := h.2.2
  have b := h'.2.2
  split_ifs at a b ⊢ <;> exact hup a b

/-- The relation along a sequence is additive. -/
theorem chain_add : ∀ {n : ℕ} {s : Fin 4} {f : ℕ → Fin 4} {x y x' y' : G → ZMod 2},
    Chain N n s f x y → Chain N n s f x' y' → Chain N n s f (x + x') (y + y') := by
  intro n
  induction n with
  | zero =>
    rintro s f x y x' y' ⟨hx, rfl⟩ ⟨hx', rfl⟩
    exact ⟨fun c hc => by
      by_cases h : x c = 0
      · exact hx' c (by simpa [h] using hc)
      · exact hx c h, rfl⟩
  | succ n ih =>
    rintro s f x y x' y' ⟨z, hz, hc⟩ ⟨z', hz', hc'⟩
    exact ⟨z + z', linked_add hz hz', ih hc hc'⟩

/-- A vector on the start of a chain is killed by the path if all strands at its parts leave. -/
theorem chain_eq_zero {n : ℕ} {s : Fin 4} {f : ℕ → Fin 4} {x : G → ZMod 2}
    (hx : IsOnSide N.idem s x)
    (h : ∀ e, B.side e = s → B.part x e.1 ≠ 0 → B.Leaves n f e) : Chain N n s f x 0 := by
  rw [← B.sum_single x]
  refine Finset.sum_induction _ (fun v => Chain N n s f v 0)
    (fun a b ha hb => by simpa using chain_add ha hb) (chain_zero n s f) fun c _ => ?_
  by_cases hc : B.part x c = 0
  · have : B.single c (0 : Fin (B.dim c) → ZMod 2) = 0 := by
      funext a
      simp [single]
    rw [hc, this]
    exact chain_zero n s f
  · obtain ⟨e, rfl, rfl⟩ := B.exists_end hx hc
    exact B.chain_single_zero e (h e rfl hc) _

/-- The following end as a permutation. -/
def nextPerm : Equiv.Perm B.End where
  toFun := B.next
  invFun e := B.link (B.flip e)
  left_inv e := by
    show B.link (B.flip (B.flip (B.link e))) = e
    simp [flip, B.link_link]
  right_inv e := by
    show B.flip (B.link (B.link (B.flip e))) = e
    rw [B.link_link]
    simp [flip]

/-- The following end comes back after a number of steps that is the same for all ends. -/
theorem exists_period : ∃ L, 0 < L ∧ ∀ (m : ℕ) (e : B.End), B.next^[L * m] e = e := by
  refine ⟨orderOf B.nextPerm, orderOf_pos _, fun m e => ?_⟩
  have h : B.nextPerm ^ (orderOf B.nextPerm * m) = 1 := by
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  have h' := congrArg (fun σ : Equiv.Perm B.End => σ e) h
  simpa [Equiv.Perm.coe_pow, nextPerm] using h'

/-- Ends on one side with the same route are equal. -/
def IsSeparated : Prop :=
  ∀ e e' : B.End, B.side e = B.side e' → B.route e = B.route e' → e = e'

/-- The map `Φ` is the composed map of `p` steps that lead back to the end `e`. -/
def Returns (p : ℕ) (e : B.End)
    (Φ : (Fin (B.dim e.1) → ZMod 2) →ₗ[ZMod 2] (Fin (B.dim e.1) → ZMod 2)) : Prop :=
  B.next^[p] e = e ∧ ∀ u, B.single (B.next^[p] e).1 (B.carry p e u) = B.single e.1 (Φ u)

/-- Equal routes over a common period are equal. -/
theorem route_eq_of_follows {B' : Bands N'} {L : ℕ} (hL : 0 < L)
    (h : ∀ m (d : B.End), B.next^[L * m] d = d) (h' : ∀ m (d : B'.End), B'.next^[L * m] d = d)
    {e : B.End} {e' : B'.End} (hf : B'.Follows L (B.route e) e') :
    B'.route e' = B.route e := by
  funext j
  have hj : j = j % L + L * (j / L) := (Nat.mod_add_div j L).symm
  have key : ∀ {X : Type} (σ : X → X) (o : X → Fin 4), (∀ m d, σ^[L * m] d = d) →
      ∀ d, o (σ^[j] d) = o (σ^[j % L] d) := by
    intro X σ o hC d
    conv_lhs => rw [hj]
    rw [Function.iterate_add_apply, hC]
  refine (key B'.next (B'.side ∘ B'.link) h' e').trans
    (Eq.trans ?_ (key B.next (B.side ∘ B.link) h e).symm)
  exact hf _ (Nat.mod_lt _ hL)

/-- Homotopy equivalent separated band structures: every strand of the first with a nonzero
dimension has a strand of the second with the same route and conjugate returns. -/
theorem exists_matching (B' : Bands N') (hB : B.IsSeparated) (hB' : B'.IsSeparated)
    (h : N.IsHomotopyEquivalent N') (e : B.End) (hdim : 0 < B.dim e.1) :
    ∃ e' : B'.End, B'.side e' = B.side e ∧ B'.route e' = B.route e ∧
      ∃ Λ : (Fin (B.dim e.1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (B'.dim e'.1) → ZMod 2),
        ∀ p Φ, B.Returns p e Φ → B'.next^[p] e' = e' ∧
          ∀ Φ', B'.Returns p e' Φ' → ∀ u, Λ (Φ u) = Φ' (Λ u) := by
  obtain ⟨f, g, hfs, hgs, hgf, hfg, hfc, hgc⟩ :=
    exists_lead_inverse B.isStrictlyUpper B'.isStrictlyUpper h
  obtain ⟨L₁, hL₁, hp₁⟩ := B.exists_period
  obtain ⟨L₂, hL₂, hp₂⟩ := B'.exists_period
  obtain ⟨L, hL, hp, hp'⟩ : ∃ L, 0 < L ∧ (∀ m (d : B.End), B.next^[L * m] d = d) ∧
      ∀ m (d : B'.End), B'.next^[L * m] d = d :=
    ⟨L₁ * L₂, Nat.mul_pos hL₁ hL₂, fun m d => by rw [mul_assoc]; exact hp₁ _ d,
      fun m d => by rw [mul_comm L₁, mul_assoc]; exact hp₂ _ d⟩
  set s := B.side e with hs
  set r := B.route e with hr
  have hpath : IsPath L s r := B.isPath_route L e
  have hfe : B.Follows L r e := fun _ _ => rfl
  -- a strand of a separated structure that follows the route over the period is the only one
  have huniq : ∀ d, B.side d = s → B.Follows L r d → d = e := fun d hd hd' =>
    hB d e hd (B.route_eq_of_follows hL hp hp hd')
  have hlead0 : ∀ k, lead f k (0 : G → ZMod 2) = 0 := fun k => by funext z; simp [lead]
  have hlead0' : ∀ k, lead g k (0 : G' → ZMod 2) = 0 := fun k => by funext z; simp [lead]
  have hkill : ∀ x y, Chain N L s r x y → B.part x e.1 = 0 → Chain N L s r x 0 :=
    fun x y hx h0 => B.chain_eq_zero hx.isOnSide fun d hd hne =>
      (B.follows_or_leaves hpath hx d hd hne).resolve_left fun hd' =>
        hne (huniq d hd hd' ▸ h0)
  have hkilled : ∀ x, Chain N L s r x 0 → B.part x e.1 = 0 := by
    intro x hx
    by_contra hne
    have h1 := B.part_eq_carry hpath hx e rfl hfe
    obtain ⟨u, hu⟩ : ∃ u, u = B.part x e.1 := ⟨_, rfl⟩
    rw [← hu] at h1 hne
    apply hne
    exact B.carry_eq_zero L e h1.symm
  have hsingle : ∀ u, Chain N L s r (B.single e.1 u) (B.single (B.next^[L] e).1 (B.carry L e u)) :=
    B.chain_single e hfe
  obtain ⟨e', he's, he'f⟩ : ∃ e' : B'.End, B'.side e' = s ∧ B'.Follows L r e' := by
    by_contra hnone
    push Not at hnone
    let u : Fin (B.dim e.1) → ZMod 2 := fun _ => 1
    have h1 := hfc (hsingle u)
    have h2 : Chain N' L s r (lead f s (B.single e.1 u)) 0 :=
      B'.chain_eq_zero (hfs _ _) fun d hd hne =>
        (B'.follows_or_leaves hpath h1 d hd hne).resolve_left (hnone d hd)
    have h3 := hgc h2
    rw [hgf s _ (B.isOnSide_single e u), hlead0'] at h3
    have h4 := congrFun (hkilled _ h3) ⟨0, hdim⟩
    rw [B.part_single_self] at h4
    exact one_ne_zero (α := ZMod 2) h4
  have hroute : B'.route e' = r := B.route_eq_of_follows hL hp hp' he'f
  have huniq' : ∀ d, B'.side d = s → B'.Follows L r d → d = e' := fun d hd hd' =>
    hB' d e' (hd.trans he's.symm) ((B.route_eq_of_follows hL hp hp' hd').trans hroute.symm)
  have hkill' : ∀ x y, Chain N' L s r x y → B'.part x e'.1 = 0 → Chain N' L s r x 0 :=
    fun x y hx h0 => B'.chain_eq_zero hx.isOnSide fun d hd hne =>
      (B'.follows_or_leaves hpath hx d hd hne).resolve_left fun hd' =>
        hne (huniq' d hd hd' ▸ h0)
  have hadd : ∀ {M M' : Type _} [Fintype M] [Fintype M'] (A : Matrix M M' torusSubalgebra)
      (k : Fin 4) (a b : M → ZMod 2), lead A k (a + b) = lead A k a + lead A k b :=
    fun A k a b => by funext z; simp [lead, add_mul, Finset.sum_add_distrib]
  have haddg : ∀ (k : Fin 4) (a b : G' → ZMod 2), lead g k (a + b) = lead g k a + lead g k b :=
    fun k a b => by funext z; simp [lead, add_mul, Finset.sum_add_distrib]
  let Λ₀ : (Fin (B.dim e.1) → ZMod 2) →ₗ[ZMod 2] (Fin (B'.dim e'.1) → ZMod 2) :=
    AddMonoidHom.toZModLinearMap 2
      { toFun := fun u => B'.part (lead f s (B.single e.1 u)) e'.1
        map_zero' := by funext i; simp [part, single, lead]
        map_add' := fun u v => by
          funext i
          simp only [part, lead, single, Pi.add_apply, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp [add_mul] }
  let Ψ₀ : (Fin (B'.dim e'.1) → ZMod 2) → (Fin (B.dim e.1) → ZMod 2) :=
    fun v => B.part (lead g s (B'.single e'.1 v)) e.1
  have hsingle' : ∀ v, ∃ y, Chain N' L s r (B'.single e'.1 v) y := fun v =>
    ⟨_, he's ▸ B'.chain_single e' he'f v⟩
  -- a vector and the vector of its part at the chosen end differ by one that is killed
  have hclass : ∀ x y, Chain N' L s r x y → ∀ k : Fin (B.dim e.1),
      B.part (lead g s x) e.1 k = Ψ₀ (B'.part x e'.1) k := by
    intro x y hx k
    obtain ⟨y', hy'⟩ := hsingle' (B'.part x e'.1)
    have hz := chain_add hx hy'
    have h0 : B'.part (x + B'.single e'.1 (B'.part x e'.1)) e'.1 = 0 := by
      funext i
      show x _ + B'.part (B'.single e'.1 (B'.part x e'.1)) e'.1 i = 0
      rw [B'.part_single_self]
      exact CharTwo.add_self_eq_zero _
    have h1 := hgc (hkill' _ _ hz h0)
    rw [hlead0', haddg] at h1
    exact CharTwo.add_eq_zero.1 (congrFun (hkilled _ h1) k)
  have hclass' : ∀ x y, Chain N L s r x y → ∀ k : Fin (B'.dim e'.1),
      B'.part (lead f s x) e'.1 k = Λ₀ (B.part x e.1) k := by
    intro x y hx k
    have hz := chain_add hx (hsingle (B.part x e.1))
    have h0 : B.part (x + B.single e.1 (B.part x e.1)) e.1 = 0 := by
      funext i
      show x _ + B.part (B.single e.1 (B.part x e.1)) e.1 i = 0
      rw [B.part_single_self]
      exact CharTwo.add_self_eq_zero _
    have h1 := hfc (hkill _ _ hz h0)
    rw [hlead0, hadd] at h1
    have h2 := B'.part_eq_carry hpath h1 e' he's he'f
    exact CharTwo.add_eq_zero.1 (congrFun (B'.carry_eq_zero L e' h2.symm) k)
  have hleft : ∀ u, Ψ₀ (Λ₀ u) = u := by
    intro u
    funext k
    refine ((hclass _ _ (hfc (hsingle u)) k).symm).trans ?_
    rw [hgf s _ (B.isOnSide_single e u), B.part_single_self]
  have hright : ∀ v, Λ₀ (Ψ₀ v) = v := by
    intro v
    funext k
    obtain ⟨y, hy⟩ := hsingle' v
    refine ((hclass' _ _ (hgc hy) k).symm).trans ?_
    rw [hfg s _ (he's ▸ B'.isOnSide_single e' v), B'.part_single_self]
  refine ⟨e', he's, hroute, LinearEquiv.ofBijective Λ₀
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩,
    fun p Φ hΦ => ?_⟩
  have hret : B'.next^[p] e' = e' := by
    refine hB' _ _ ?_ ?_
    · cases p with
      | zero => rfl
      | succ q =>
        rw [he's, hs, ← hΦ.1, Function.iterate_succ_apply', Function.iterate_succ_apply',
          B'.side_next, B.side_next]
        exact congrArg (· + 2) (congrFun hroute q)
    · funext j
      simp only [route, ← Function.iterate_add_apply]
      refine (congrFun hroute _).trans (Eq.trans ?_ (congrFun hroute j).symm)
      simp only [hr, route, Function.iterate_add_apply, hΦ.1]
  refine ⟨hret, fun Φ' hΦ' u => ?_⟩
  have hpc : Chain N p s r (B.single e.1 u) (B.single e.1 (Φ u)) :=
    hΦ.2 u ▸ B.chain_single e (fun _ _ => rfl) u
  have h1 := hfc hpc
  have hend : lead f (endSide p s r) = lead f s := by
    suffices H : ∀ (n : ℕ) (d : B.End),
        endSide n (B.side d) (B.route d) = B.side (B.next^[n] d) by
      rw [hs, hr, H, hΦ.1]
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro d
      have := ih (B.next d)
      rw [B.side_next] at this
      exact this
  rw [hend] at h1
  have h2 := B'.part_eq_carry (B.isPath_route p e) h1 e' he's
    fun j _ => congrFun hroute j
  have h3 : B'.single e'.1 (B'.part (lead f s (B.single e.1 (Φ u))) e'.1) =
      B'.single e'.1 (Φ' (B'.part (lead f s (B.single e.1 u)) e'.1)) := by
    rw [← hΦ'.2, ← h2]
    exact congrArg (fun d : B'.End =>
      B'.single d.1 (B'.part (lead f s (B.single e.1 (Φ u))) d.1)) hret.symm
  have h4 := congrArg (fun v => B'.part v e'.1) h3
  rw [B'.part_single_self, B'.part_single_self] at h4
  exact h4

end Bands

end BorderedFloer.CurveUniqueness
