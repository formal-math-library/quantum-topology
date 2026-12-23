/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingDegrees

/-!
# The degrees of the sides at a flip

Degrees of the sides of the triangles before and after a flip that are those of the edges of its
tetrahedron are determined on either side by the other.  So a walk of flips, undone flip by flip,
gives back the degrees it started with.

## Main definitions

* `DefectTQFT.BookPage.IsFlipDegree`: the degrees at a flip.

## Main results

* `DefectTQFT.BookPage.IsFlipDegree.back_eq`: a flip and its undoing.
* `DefectTQFT.BookPage.walks_back`: walks there and back.
* `DefectTQFT.BookPage.IsLetterDegree.of_flips`: the flips of a crossing.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

open SurgeryHQFT.OpenBook (lowerFace upperFace)
open SurgeryHQFT.OpenBook.Stages (Flip lowFlip)

variable {G : Type w'} [Group G] {V W : Type*} {N M : ℕ}

/-- The degrees of the sides before and after a flip are those of the edges of a tetrahedron, and
those of the other triangles stay. -/
structure IsFlipDegree (f : Flip V N) (D D' : Fin N → Fin 3 → Fin 3 → G)
    (T : Fin 4 → Fin 4 → G) : Prop where
  /-- The triangles before. -/
  lower : ∀ b p l, D (f.pair b) p l =
    T ((lowerFace f.order b).succAbove p) ((lowerFace f.order b).succAbove l)
  /-- The triangles after. -/
  upper : ∀ b p l, D' (f.pair b) p l =
    T ((upperFace f.order b).succAbove p) ((upperFace f.order b).succAbove l)
  /-- The other triangles. -/
  keep : ∀ i, (∀ b, f.pair b ≠ i) → D' i = D i
  /-- The edges multiply. -/
  trans : ∀ a b e, T a e = T a b * T b e

variable {f : Flip V N} {D D' D'' : Fin N → Fin 3 → Fin 3 → G} {T T' : Fin 4 → Fin 4 → G}

/-- Multiplying edges of a tetrahedron are determined by two faces. -/
theorem tetra_ext (hT : ∀ a b e, T a e = T a b * T b e) (hT' : ∀ a b e, T' a e = T' a b * T' b e)
    {u u' : Fin 4} (hu : u ≠ u')
    (h : ∀ p l, T (u.succAbove p) (u.succAbove l) = T' (u.succAbove p) (u.succAbove l))
    (h' : ∀ p l, T (u'.succAbove p) (u'.succAbove l) = T' (u'.succAbove p) (u'.succAbove l)) :
    T = T' := by
  obtain ⟨r, hr, hr'⟩ : ∃ r : Fin 4, r ≠ u ∧ r ≠ u' := by clear h h' hu; revert u u'; decide
  have key : ∀ q, T r q = T' r q := fun q => by
    by_cases hq : q = u
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr'
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (hq.trans_ne hu)
      exact h' p l
    · obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq hr
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hq
      exact h p l
  funext a e
  calc
    T a e = (T r a)⁻¹ * T r e := by rw [hT r a e, inv_mul_cancel_left]
    _ = (T' r a)⁻¹ * T' r e := by rw [key, key]
    _ = T' a e := by rw [hT' r a e, inv_mul_cancel_left]

/-- Undone, the degrees before and after change places. -/
theorem IsFlipDegree.of_back (h : IsFlipDegree f.back D D' T) : IsFlipDegree f D' D T where
  lower b p l := by rw [← (f.back_faces b).2]; exact h.upper b p l
  upper b p l := by rw [← (f.back_faces b).1]; exact h.lower b p l
  keep i hi := (h.keep i hi).symm
  trans := h.trans

/-- **A flip and its undoing** give back the degrees. -/
theorem IsFlipDegree.back_eq (h : IsFlipDegree f D D' T) (h' : IsFlipDegree f.back D' D'' T') :
    D'' = D := by
  have g := h'.of_back
  obtain rfl : T = T' := tetra_ext h.trans h'.trans
    (f.order.injective.ne (show (bif false then (3 : Fin 4) else 1) ≠ bif true then 3 else 1 by
      decide))
    (fun p l => (h.upper false p l).symm.trans (g.upper false p l))
    (fun p l => (h.upper true p l).symm.trans (g.upper true p l))
  funext i
  by_cases hi : ∃ b, f.pair b = i
  · obtain ⟨b, rfl⟩ := hi
    funext p l
    exact (g.lower b p l).trans (h.lower b p l).symm
  · rw [not_exists] at hi
    exact (g.keep i hi).symm.trans (h.keep i hi)

/-- A flip in other places. -/
theorem IsFlipDegree.comap {g : V → W} {ι : Fin N → Fin M} (hι : Function.Injective ι)
    {D D' : Fin M → Fin 3 → Fin 3 → G} (h : IsFlipDegree (f.map g ι) D D' T) :
    IsFlipDegree f (fun i => D (ι i)) (fun i => D' (ι i)) T where
  lower := h.lower
  upper := h.upper
  keep i hi := h.keep (ι i) fun b e => hi b (hι e)
  trans := h.trans

section Walks

variable {D : ℕ → Fin N → Fin 3 → Fin 3 → G}

/-- A walk there and back. -/
theorem walk_back : ∀ (E : List (Flip V N)) (k : ℕ),
    (∀ m f, (E ++ E.reverse.map Flip.back)[m]? = some f →
      ∃ T, IsFlipDegree f (D (k + m)) (D (k + m + 1)) T) →
    D (k + (E ++ E.reverse.map Flip.back).length) = D k
  | [], _, _ => rfl
  | f :: E, k, h => by
    have e : f :: E ++ (f :: E).reverse.map Flip.back =
        f :: ((E ++ E.reverse.map Flip.back) ++ [f.back]) := by simp
    rw [e] at h ⊢
    set l := E ++ E.reverse.map Flip.back
    have ih : D (k + 1 + l.length) = D (k + 1) := walk_back E (k + 1) fun m f' hm => by
      rw [show k + 1 + m = k + (m + 1) by omega]
      refine h (m + 1) f' ?_
      rw [List.getElem?_cons_succ, List.getElem?_append_left]
      · exact hm
      · exact (List.getElem?_eq_some_iff.1 hm).1
    obtain ⟨T, hT⟩ := h 0 f rfl
    obtain ⟨T', hT'⟩ := h (l.length + 1) f.back (by simp)
    rw [show k + (l.length + 1) = k + 1 + l.length by omega, ih] at hT'
    rw [List.length_cons, List.length_append, List.length_singleton,
      show k + (l.length + 1 + 1) = k + 1 + l.length + 1 by omega]
    exact hT.back_eq hT'

/-- **Walks there and back**, one after another, give back the degrees. -/
theorem walks_back : ∀ (L : List (List (Flip V N))) (k : ℕ),
    (∀ m f, (L.flatMap fun E => E ++ E.reverse.map Flip.back)[m]? = some f →
      ∃ T, IsFlipDegree f (D (k + m)) (D (k + m + 1)) T) →
    D (k + (L.flatMap fun E => E ++ E.reverse.map Flip.back).length) = D k
  | [], _, _ => rfl
  | E :: L, k, h => by
    rw [List.flatMap_cons] at h ⊢
    rw [List.length_append, ← Nat.add_assoc]
    refine (walks_back L _ fun m f hm => ?_).trans (walk_back E k fun m f hm => ?_)
    rotate_left
    · refine h m f ?_
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hm).1]
      exact hm
    · rw [Nat.add_assoc k]
      refine h _ f ?_
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hm

end Walks

/-- **Degrees at each flip of a crossing** follow the flips. -/
theorem IsLetterDegree.of_flips {W : Fin 10 → Fin 10 → Fin 3 → Fin 3 → G}
    {T : Fin 9 → Fin 4 → Fin 4 → G}
    (h : ∀ m, IsFlipDegree (lowFlip m) (W (Fin.castSucc m)) (W (Fin.succ m)) (T m)) :
    IsLetterDegree W T where
  lower m b p l _ := (h m).lower b p l
  upper m b p l _ := (h m).upper b p l
  keep m i h₁ h₂ p l :=
    congrFun (congrFun ((h m).keep i fun b => by cases b; exacts [h₁, h₂]) p) l
  trans m a b e _ _ := (h m).trans a b e

end DefectTQFT.BookPage

end
