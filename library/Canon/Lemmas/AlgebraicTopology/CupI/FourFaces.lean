/-
Functions of four faces of a simplex, their boundary and a contraction.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.ZMod
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Functions of four faces

A function of four finite subsets of a linear order with values modulo 2 is a cochain of degree `0`
and more of the fourfold tensor power of the chains of a simplex: an element of that tensor power
is a linear functional on these functions.  This file has the transpose of the boundary, and the
transpose of the contraction of the tensor power onto a vertex.

## Main definitions

* `AlgebraicTopology.CupI.FourFaces α`: the functions of four faces.
* `AlgebraicTopology.CupI.IsReduced F`: `F` vanishes when one of the faces is empty.
* `AlgebraicTopology.CupI.fourBoundary`, `AlgebraicTopology.CupI.fourCone v`,
  `AlgebraicTopology.CupI.fourVertex c`: the boundary, the cone with vertex `v`, and the functions
  concentrated on the vertices.
* `AlgebraicTopology.CupI.fourExchange`, `AlgebraicTopology.CupI.fourPullback`: the exchange of the
  first two faces with the last two, and the pull-back along a strictly increasing map.

## Main results

* `AlgebraicTopology.CupI.fourCone_fourBoundary`: the cone is a contraction.
-/

namespace AlgebraicTopology

namespace CupI

open Finset

variable {α : Type*} [LinearOrder α]

section OneFace

variable {M : Type*} [AddCommGroup M]

/-- The boundary of a function of a face and of further faces: the sum over the vertices of the
face, and the boundary `d` in the further faces. -/
def extBoundary (d : M →+ M) : (Finset α → M) →+ (Finset α → M) where
  toFun F L := ∑ x ∈ L, F (L.erase x) + d (F L)
  map_zero' := by funext L; simp
  map_add' F G := by
    funext L
    simp only [Pi.add_apply, sum_add_distrib, map_add]
    abel

/-- The cone with vertex `v` in a first face, and, at a single vertex, the contraction `h` in the
further faces. -/
def extCone (v : α) (h : M →+ M) : (Finset α → M) →+ (Finset α → M) where
  toFun F L := (if L.Nonempty ∧ v ∉ L then F (insert v L) else 0) +
    if L.card = 1 then h (F {v}) else 0
  map_zero' := by funext L; simp
  map_add' F G := by
    funext L
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel

/-- The function that is `e` on the single vertices and `0` on the other faces. -/
def extVertex (e : M) (L : Finset α) : M := if L.card = 1 then e else 0

/-- The cone kills a function of the vertices. -/
theorem extCone_extVertex (v : α) (h : M →+ M) (e : M) (he : h e = 0) :
    extCone v h (extVertex e) = 0 := by
  funext L
  simp only [extCone, extVertex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, card_singleton, if_true, he,
    ite_self, add_zero, Pi.zero_apply]
  by_cases hL : L.Nonempty ∧ v ∉ L
  · have := card_pos.2 hL.1
    rw [if_pos hL, card_insert_of_notMem hL.2, if_neg (by omega)]
  · exact if_neg hL

/-- The cone is a contraction: if `h` is a homotopy between the identity and `e` in the further
faces, then the extended one is a homotopy between the identity and `e` at the vertex `v`. -/
theorem extCone_extBoundary [Module (ZMod 2) M] (v : α) (d h : M →+ M) (F : Finset α → M)
    (h0 : F ∅ = 0) (e : M) (he : h (d (F {v})) + d (h (F {v})) = F {v} + e) :
    extCone v h (extBoundary d F) + extBoundary d (extCone v h F) = F + extVertex e := by
  funext L
  simp only [Pi.add_apply, extVertex]
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [extCone, extBoundary, h0]
  have two : ∀ m : M, m + m = 0 := ZModModule.add_self
  simp only [extCone, extBoundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [sum_add_distrib, map_add]
  have hv : ∑ x ∈ ({v} : Finset α), F (({v} : Finset α).erase x) = 0 := by simp [h0]
  rw [hv, map_zero, zero_add]
  by_cases hc : L.card = 1
  · obtain ⟨w, rfl⟩ := card_eq_one.1 hc
    have h1 : ∑ x ∈ ({w} : Finset α), (if (({w} : Finset α).erase x).card = 1 then h (F {v})
        else 0) = 0 := by simp
    have h2 : ∑ x ∈ ({w} : Finset α), (if (({w} : Finset α).erase x).Nonempty ∧
        v ∉ ({w} : Finset α).erase x then F (insert v (({w} : Finset α).erase x)) else 0) = 0 := by
      simp
    rw [h1, h2, if_pos hc, if_pos hc, if_pos hc, map_add]
    by_cases hvw : v = w
    · subst hvw
      rw [if_neg (by simp), if_neg (by simp), map_zero, ← he]
      abel
    · have h3 : ∑ x ∈ insert v ({w} : Finset α), F ((insert v ({w} : Finset α)).erase x) =
          F {w} + F {v} := by
        rw [sum_insert (by simpa using hvw), erase_insert (by simpa using hvw), sum_singleton,
          erase_insert_of_ne hvw]
        simp
      rw [if_pos ⟨hL, by simpa using hvw⟩, if_pos ⟨hL, by simpa using hvw⟩, h3]
      linear_combination (norm := module) he + two (d (F (insert v {w}))) + two (F {v})
  · have h1 : ∑ x ∈ L, (if (L.erase x).card = 1 then h (F {v}) else 0) = 0 := by
      by_cases h2 : L.card = 2
      · rw [sum_congr rfl fun x hx => if_pos (by rw [card_erase_of_mem hx, h2]), sum_const, h2,
          two_nsmul, two]
      · refine sum_eq_zero fun x hx => if_neg ?_
        rw [card_erase_of_mem hx]
        omega
    rw [h1, if_neg hc, if_neg hc, if_neg hc]
    have hL' : ∀ x ∈ L, (L.erase x).Nonempty := fun x hx => by
      rw [← card_pos, card_erase_of_mem hx]
      have := card_pos.2 hL
      omega
    by_cases hvL : v ∈ L
    · rw [if_neg (fun h => h.2 hvL), if_neg (fun h => h.2 hvL), sum_eq_single v]
      · rw [if_pos ⟨hL' v hvL, notMem_erase v L⟩, insert_erase hvL]
        simp
      · intro x hx hxv
        exact if_neg fun h => h.2 (mem_erase.2 ⟨hxv.symm, hvL⟩)
      · exact fun h => absurd hvL h
    · rw [if_pos ⟨hL, hvL⟩, if_pos ⟨hL, hvL⟩, sum_insert hvL, erase_insert hvL]
      have h3 : ∑ x ∈ L, F ((insert v L).erase x) = ∑ x ∈ L, (if (L.erase x).Nonempty ∧
          v ∉ L.erase x then F (insert v (L.erase x)) else 0) := by
        refine sum_congr rfl fun x hx => ?_
        rw [if_pos ⟨hL' x hx, fun h => hvL (mem_of_mem_erase h)⟩,
          erase_insert_of_ne (ne_of_mem_of_not_mem hx hvL).symm]
      rw [h3, add_zero, add_zero, add_zero, add_zero]
      linear_combination (norm := module) two (d (F (insert v L))) + two (∑ x ∈ L,
        (if (L.erase x).Nonempty ∧ v ∉ L.erase x then F (insert v (L.erase x)) else 0))

end OneFace

/-- The functions of four faces with values modulo 2. -/
abbrev FourFaces (α : Type*) : Type _ :=
  Finset α → Finset α → Finset α → Finset α → ZMod 2

/-- A function of four faces that vanishes as soon as one of the faces is empty. -/
structure IsReduced (F : FourFaces α) : Prop where
  first : F ∅ = 0
  second (A : Finset α) : F A ∅ = 0
  third (A B : Finset α) : F A B ∅ = 0
  fourth (A B C : Finset α) : F A B C ∅ = 0

/-- The boundary of a function of four faces: the sum of its values at the quadruples with one
vertex less. -/
def fourBoundary : FourFaces α →+ FourFaces α :=
  extBoundary (extBoundary (extBoundary (extBoundary 0)))

/-- The contraction of the functions of four faces onto the vertex `v`. -/
def fourCone (v : α) : FourFaces α →+ FourFaces α :=
  extCone v (extCone v (extCone v (extCone v 0)))

/-- The function that is `c` on the quadruples of single vertices and `0` elsewhere. -/
def fourVertex (c : ZMod 2) : FourFaces α :=
  extVertex (extVertex (extVertex (extVertex c)))

/-- The exchange of the first two faces with the last two. -/
def fourExchange : FourFaces α →+ FourFaces α where
  toFun F A B C D := F C D A B
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The pull-back of a function of four faces along a strictly increasing map. -/
def fourPullback {β : Type*} [LinearOrder β] (e : α ↪o β) : FourFaces β →+ FourFaces α where
  toFun F A B C D := F (A.map e.toEmbedding) (B.map e.toEmbedding) (C.map e.toEmbedding)
    (D.map e.toEmbedding)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The boundary, written out. -/
theorem fourBoundary_apply (F : FourFaces α) (A B C D : Finset α) :
    fourBoundary F A B C D = ∑ x ∈ A, F (A.erase x) B C D + ∑ x ∈ B, F A (B.erase x) C D +
      ∑ x ∈ C, F A B (C.erase x) D + ∑ x ∈ D, F A B C (D.erase x) := by
  simp [fourBoundary, extBoundary, Finset.sum_apply, add_assoc]

omit [LinearOrder α] in
/-- The exchange, written out. -/
theorem fourExchange_apply (F : FourFaces α) (A B C D : Finset α) :
    fourExchange F A B C D = F C D A B := rfl

/-- The cone, written out. -/
theorem fourCone_apply (v : α) (F : FourFaces α) (A B C D : Finset α) :
    fourCone v F A B C D = (if A.Nonempty ∧ v ∉ A then F (insert v A) B C D else 0) +
      if A.card = 1 then (if B.Nonempty ∧ v ∉ B then F {v} (insert v B) C D else 0) +
        if B.card = 1 then (if C.Nonempty ∧ v ∉ C then F {v} {v} (insert v C) D else 0) +
          if C.card = 1 then if D.Nonempty ∧ v ∉ D then F {v} {v} {v} (insert v D) else 0
          else 0 else 0 else 0 := by
  simp [fourCone, extCone, ite_apply]

/-- **The contraction**: on the reduced functions of four faces the cone is a homotopy between
the identity and the restriction to the vertices. -/
theorem fourCone_fourBoundary (v : α) {F : FourFaces α} (hF : IsReduced F) :
    fourCone v (fourBoundary F) + fourBoundary (fourCone v F) =
      F + fourVertex (F {v} {v} {v} {v}) := by
  have h1 := extCone_extBoundary v (0 : ZMod 2 →+ ZMod 2) 0 (F {v} {v} {v}) (hF.fourth _ _ _)
    (F {v} {v} {v} {v}) (by simp [CharTwo.add_self_eq_zero])
  have h2 := extCone_extBoundary v (extBoundary 0) (extCone v 0) (F {v} {v}) (hF.third _ _) _ h1
  have h3 := extCone_extBoundary v _ _ (F {v}) (hF.second _) _ h2
  exact extCone_extBoundary v _ _ F hF.first _ h3

/-- The cone kills the functions concentrated on the vertices. -/
theorem fourCone_fourVertex (v : α) (c : ZMod 2) : fourCone v (fourVertex c) = 0 :=
  extCone_extVertex _ _ _ (extCone_extVertex _ _ _ (extCone_extVertex _ _ _
    (extCone_extVertex _ _ _ rfl)))

omit [LinearOrder α] in
/-- The functions concentrated on the vertices are symmetric. -/
theorem fourExchange_fourVertex (c : ZMod 2) :
    fourExchange (fourVertex c) = (fourVertex c : FourFaces α) := by
  funext A B C D
  simp only [fourExchange_apply, fourVertex, extVertex, ite_apply]
  by_cases hA : A.card = 1 <;> by_cases hB : B.card = 1 <;> simp [hA, hB]

/-- The exchange commutes with the boundary. -/
theorem fourExchange_fourBoundary (F : FourFaces α) :
    fourExchange (fourBoundary F) = fourBoundary (fourExchange F) := by
  funext A B C D
  simp only [fourExchange_apply, fourBoundary_apply]
  abel

omit [LinearOrder α] in
/-- The exchange is an involution. -/
theorem fourExchange_fourExchange (F : FourFaces α) : fourExchange (fourExchange F) = F := rfl

/-- The contraction is natural. -/
theorem fourPullback_fourCone {β : Type*} [LinearOrder β] (e : α ↪o β) (v : α)
    (F : FourFaces β) : fourPullback e (fourCone (e v) F) = fourCone v (fourPullback e F) := by
  have h1 : ∀ A : Finset α, insert (e v) (A.map e.toEmbedding) =
      (insert v A).map e.toEmbedding := fun A => by simp
  have h2 : ({e v} : Finset β) = ({v} : Finset α).map e.toEmbedding := by simp
  have h3 : ∀ A : Finset α, e v ∈ A.map e.toEmbedding ↔ v ∈ A := fun A => by simp
  funext A B C D
  rw [fourCone_apply]
  simp only [fourPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fourCone_apply, h1, h2, h3,
    map_nonempty, card_map]

namespace IsReduced

variable {F G : FourFaces α}

omit [LinearOrder α] in
/-- A sum of reduced functions is reduced. -/
theorem add (hF : IsReduced F) (hG : IsReduced G) : IsReduced (F + G) where
  first := by rw [Pi.add_apply, hF.first, hG.first, add_zero]
  second A := by rw [Pi.add_apply, Pi.add_apply, hF.second, hG.second, add_zero]
  third A B := by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hF.third, hG.third, add_zero]
  fourth A B C := by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, hF.fourth, hG.fourth, add_zero]

omit [LinearOrder α] in
/-- The exchange of a reduced function is reduced. -/
theorem exchange (hF : IsReduced F) : IsReduced (fourExchange F) where
  first := by funext B C D; exact congrFun (hF.third C D) B
  second A := by funext C D; exact hF.fourth C D A
  third A B := by funext D; exact congrFun (congrFun (congrFun hF.first D) A) B
  fourth A B C := congrFun (congrFun (hF.second C) A) B

/-- The cone of a reduced function is reduced. -/
theorem cone (v : α) (hF : IsReduced F) : IsReduced (fourCone v F) where
  first := by
    funext B C D
    simp [fourCone_apply]
  second A := by
    funext C D
    simp [fourCone_apply, hF.second]
  third A B := by
    funext D
    simp [fourCone_apply, hF.third]
  fourth A B C := by
    simp [fourCone_apply, hF.fourth]

end IsReduced

end CupI

end AlgebraicTopology
