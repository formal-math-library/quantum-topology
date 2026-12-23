/-
Paths of labels up to moves and their values in the group of a list.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Level
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Words
import Canon.Lemmas.LowDimensionalTopology.Tower.MoveClasses

/-!
# Moves and values

Moves keep the value of a walk in the group of the face words of a list, and a closed walk of
value one is contracted by moves: the values on pairs that detect contraction give a homomorphism
on the group.

## Main results

* `LowDimensionalTopology.Tower.edgeWalkVal_eq_of_movesWithin`: moves keep the value.
* `LowDimensionalTopology.Tower.isNullPath_of_walkVal_eq_one`: the value decides contraction.
-/

open Set Function
open LowDimensionalTopology.ListedGroup NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)}

/-- A step of a path is one of a member. -/
theorem sameMember_iff_listFace {a b : Fin (c.1 + 1)} :
    SameMember c a b ↔ listFace c a a b :=
  ⟨fun ⟨_, _, m, hm, ha, hb⟩ => ⟨m, hm, ha, ha, hb⟩, fun ⟨m, hm, ha, _, hb⟩ =>
    ⟨Nat.lt_succ_iff.1 a.isLt, Nat.lt_succ_iff.1 b.isLt, m, hm, ha, hb⟩⟩

/-- A chain of labels is a walk. -/
theorem isWalk_of_isChain {a b : Fin (c.1 + 1)} (ha : SameMember c a a) :
    ∀ {w : List (Fin (c.1 + 1))}, (a :: w).IsChain (fun x y => listFace c x x y) →
      (a :: w).getLast? = some b → isWalk c a b ((a :: w).map Fin.val)
  | [], _, hlast => by
    obtain rfl : a = b := by simpa using hlast
    exact isWalk_singleton.2 ⟨rfl, rfl, ha⟩
  | x :: w, hc, hlast => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hlast
    exact isWalk_cons_cons.2 ⟨rfl, sameMember_iff_listFace.2 hc.1,
      isWalk_of_isChain (sameMember_iff_listFace.2 hc.1).right hc.2 hlast⟩

/-- The value of a pair of labels, one if they do not share a member. -/
def edgeVal (c : ℕ × List (List ℕ)) (a b : ℕ) : wordGroup (faceWords c) :=
  if SameMember c a b then stepVal c a b else 1

/-- Equal labels have value one. -/
theorem edgeVal_self (a : ℕ) : edgeVal c a a = 1 := by
  unfold edgeVal
  split_ifs with h
  exacts [stepVal_self h, rfl]

/-- On a walk the values of the pairs are the steps. -/
theorem walkVal_edgeVal {w : List (Fin (c.1 + 1))}
    (hw : w.IsChain fun x y => listFace c x x y) :
    walkVal (edgeVal c) (w.map Fin.val) = walkVal (stepVal c) (w.map Fin.val) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      rw [List.isChain_cons_cons] at hw
      simp only [List.map_cons, walkVal]
      rw [show edgeVal c (a : ℕ) b = stepVal c a b from if_pos (sameMember_iff_listFace.2 hw.1)]
      exact congrArg _ (ih hw.2)

/-- A value splits at a label. -/
theorem walkVal_append {G : Type*} [Group G] (σ : ℕ → ℕ → G) (x : ℕ) :
    ∀ u v : List ℕ, walkVal σ (u ++ x :: v) = walkVal σ (u ++ [x]) * walkVal σ (x :: v)
  | [], v => by simp [walkVal]
  | [a], v => by simp [walkVal]
  | a :: b :: u, v => by
    simp only [List.cons_append, walkVal]
    rw [← List.cons_append, walkVal_append σ x (b :: u) v, List.cons_append, mul_assoc]

/-- **Moves keep the value.** -/
theorem edgeWalkVal_eq_of_movesWithin {n : ℕ} {w w' : List (Fin (c.1 + 1))}
    (h : MovesWithin (listFace c) n w w') :
    walkVal (edgeVal c) (w.map Fin.val) = walkVal (edgeVal c) (w'.map Fin.val) := by
  have key : ∀ {w w'}, PathMove (listFace c) w w' →
      walkVal (edgeVal c) (w.map Fin.val) = walkVal (edgeVal c) (w'.map Fin.val) := by
    intro w w' hm
    cases hm with
    | face u v a b e hf =>
      obtain ⟨m, hm, ha, hb, he⟩ := hf
      simp only [List.map_append, List.map_cons]
      rw [walkVal_append _ _ _ ((b : ℕ) :: (e : ℕ) :: _), walkVal_append _ _ _ ((e : ℕ) :: _)]
      simp only [walkVal, ← mul_assoc]
      congr 1
      rw [mul_assoc]
      congr 1
      have hl : ∀ z : Fin (c.1 + 1), (z : ℕ) ≤ c.1 := fun z => Nat.lt_succ_iff.1 z.isLt
      rw [edgeVal, if_pos ⟨hl a, hl b, m, hm, ha, hb⟩, edgeVal, if_pos ⟨hl b, hl e, m, hm, hb, he⟩,
        edgeVal, if_pos ⟨hl a, hl e, m, hm, ha, he⟩]
      exact stepVal_mul hm ha hb he (hl a) (hl b) (hl e)
    | repeated u v a =>
      simp only [List.map_append, List.map_cons]
      rw [walkVal_append _ _ _ ((a : ℕ) :: _), walkVal_append _ _ _ (List.map Fin.val v)]
      simp only [walkVal, edgeVal_self, one_mul]
  induction h with
  | refl => rfl
  | head hs _ ih => exact (hs.elim key fun h' => (key h').symm).trans ih

/-- The faces of a list are closed under permutations and repetitions. -/
theorem isFaceRel_listFace : IsFaceRel (listFace c) :=
  ⟨fun ⟨m, hm, ha, hb, he⟩ => ⟨m, hm, hb, ha, he⟩, fun ⟨m, hm, ha, hb, he⟩ => ⟨m, hm, ha, he, hb⟩,
    fun ⟨m, hm, ha, hb, _⟩ => ⟨m, hm, ha, ha, hb⟩⟩

/-- A walk is a track. -/
theorem isTrack_of_isChain {w : List (Fin (c.1 + 1))} {a b : Fin (c.1 + 1)}
    (ha : w.head? = some a) (hb : w.getLast? = some b)
    (hw : w.IsChain fun x y => listFace c x x y) : IsTrack (listFace c) w.length w a b :=
  ⟨ha, hb, hw.imp fun _ _ h => IsWalkMap.track_step isFaceRel_listFace h, le_rfl⟩

/-- The value of a walk as a product over its steps. -/
theorem walkVal_map_val : ∀ w : List (Fin (c.1 + 1)),
    walkVal (stepVal c) (w.map Fin.val) =
      walkProd (fun a b : Fin (c.1 + 1) => stepVal c (a : ℕ) (b : ℕ)) w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    rw [walkProd_cons_cons, ← walkVal_map_val (b :: w)]
    rfl

/-- **A closed walk of value one contracts.** -/
theorem isNullPath_of_walkVal_eq_one {a : Fin (c.1 + 1)} {w : List (Fin (c.1 + 1))}
    (hw : (a :: w).IsChain fun x y => listFace c x x y) (hlast : (a :: w).getLast? = some a)
    (hval : walkVal (stepVal c) ((a :: w).map Fin.val) = 1) : IsNullPath c (a :: w) := by
  rw [walkVal_map_val] at hval
  obtain ⟨G, _, τ, hτ, -, hnull⟩ := exists_faceValues (isFaceRel_listFace (c := c)) a
  let gen : ℕ → G := fun k => τ (Fin.ofNat _ k.unpair.1) (Fin.ofNat _ k.unpair.2)
  have hgen : ∀ x y : Fin (c.1 + 1), gen (Nat.pair x y) = τ x y := fun x y => by
    simp only [gen, Nat.unpair_pair, Fin.ofNat_val_eq_self]
  have hrel : ∀ r ∈ relatorSet (faceWords c), FreeGroup.lift gen r = 1 := by
    rintro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
    obtain ⟨m, hm, x, hx, y, hy, z, hz, ⟨hxc, hyc, hzc⟩, rfl⟩ := mem_faceWords.1 hv
    lift x to Fin (c.1 + 1) using Nat.lt_succ_of_le hxc
    lift y to Fin (c.1 + 1) using Nat.lt_succ_of_le hyc
    lift z to Fin (c.1 + 1) using Nat.lt_succ_of_le hzc
    rw [show FreeGroup.mk (faceWord (x : ℕ) y z) = FreeGroup.of (Nat.pair x y) *
      FreeGroup.of (Nat.pair y z) * (FreeGroup.of (Nat.pair x z))⁻¹ from rfl, map_mul, map_mul,
      map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hgen,
      hgen, hgen, mul_inv_eq_one]
    exact hτ x y z ⟨m, hm, hx, hy, hz⟩
  let φ : wordGroup (faceWords c) →* G := PresentedGroup.toGroup hrel
  refine ⟨a, rfl, hnull _ rfl hlast hw ?_⟩
  rw [← map_one φ, ← hval, walkProd, walkProd, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ =>
    ((PresentedGroup.toGroup.of hrel).trans (hgen p.1 p.2)).symm)

end LowDimensionalTopology.Tower
