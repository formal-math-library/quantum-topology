/-
Isomorphic complexes of points have the same signed labelled points.
-/
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres

/-!
# Signed points

In a complex of shift equal to the dimension all simplices are points, and an isomorphism keeps
their labels and signs.  So a pair of points around a surface has one negative and one positive
end.

## Main results

* `DefectTQFT.RTDefect.exists_point_of_iso`: an isomorphism keeps labelled signed points.
* `DefectTQFT.RTDefect.twoPointSphere_eq_iff`: the class of a pair of points determines its ends.
* `DefectTQFT.RTDefect.reverse_twoPointSphere`: reversal exchanges the ends.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- An isomorphism of complexes of points keeps labels and signs. -/
theorem exists_point_of_iso {n : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L n}
    (e : Iso P Q) {v : ℕ} {x : Σ i, L i} (hx : P.label {v} = some x) :
    ∃ w, Q.label {w} = some x ∧ Q.orient {w} = P.orient {v} := by
  have hv : v ∈ P.vertices := by
    show (P.label {v}).isSome = true
    rw [hx]; rfl
  let p : P.Space := ⟨_, single_mem_points (P := P) hv⟩
  have hp : P.support p.1 ⊆ {v} := fun q hq => by
    have := (mem_filter.1 hq).2
    rw [mem_singleton]
    by_contra h
    exact this (Pi.single_eq_of_ne h _)
  have hsp : P.support p.1 = {v} := (Finset.subset_singleton_iff.1 hp).resolve_left
    (nonempty_of_mem_faces p.2.2.2.1).ne_empty
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (e.toHomeomorph p).2.2.2.1
  have hyi := y.1.is_le
  have hcard := Q.card_le hy
  have hpos := card_pos.2 (nonempty_of_mem_faces (e.toHomeomorph p).2.2.2.1)
  obtain ⟨w, hw⟩ := card_eq_one.1 (by omega : (Q.support (e.toHomeomorph p).1).card = 1)
  have hlab : Q.label {w} = some x := by
    have h := e.labelAt_eq p
    rw [labelAt, labelAt, hw, hsp, hx] at h
    exact h
  refine ⟨w, hlab, ?_⟩
  have hxn : (x.1 : ℕ) = n := by
    have h1 := P.card_le hx
    have h2 := x.1.is_le
    rw [card_singleton] at h1
    omega
  have hys := eq_single_of_support_subset_singleton (e.toHomeomorph p) hw.subset
  have h := e.orientation_eq {v} {w} 1 (card_singleton v) (card_singleton w) (fun _ => p)
    ⟨x, hx, by rw [card_singleton]; omega⟩ ⟨x, hlab, by rw [card_singleton]; omega⟩
    (fun _ => hp) (fun _ => hw.subset)
    (fun a ha => ⟨p, by simp [show a 0 = 1 by simpa using ha.2],
      by simp [show a 0 = 1 by simpa using ha.2]⟩)
  have e1 : ∀ (u : ℕ) (q : Fin 1 → ℕ → ℝ), q 0 = Pi.single u 1 →
      frameDet {u} (card_singleton u) q = 1 := fun u q hq => by
    simp [frameDet, Matrix.det_unique, hq]
  have h' := h (by rw [e1 v _ rfl]; norm_num) (by rw [e1 w _ hys]; norm_num)
  rw [e1 v _ rfl, e1 w _ hys, mul_one, mul_one] at h'
  rcases Int.units_eq_one_or (P.orient {v}) with h1 | h1 <;>
    rcases Int.units_eq_one_or (Q.orient {w}) with h2 | h2 <;>
    rw [h1, h2] at h' ⊢ <;> norm_num at h'

variable {L : Fin 4 → Type u}

/-- A signed point of a pair of points is one of its ends. -/
theorem twoPointSphere_ends {a b c : L 3} {w : ℕ}
    (h : (twoPointSphere a b).label {w} = some ⟨3, c⟩) :
    ((twoPointSphere a b).orient {w} = -1 ∧ c = a) ∨
      ((twoPointSphere a b).orient {w} = 1 ∧ c = b) := by
  simp only [twoPointSphere] at h ⊢
  split_ifs at h with h0 h1
  · exact Or.inl ⟨if_pos h0, (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2).symm⟩
  · exact Or.inr ⟨if_neg h0, (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2).symm⟩

/-- The class of a pair of points determines its negative and its positive end. -/
theorem twoPointSphere_eq_iff {a b a' b' : L 3} :
    Class.mk (twoPointSphere a b) = Class.mk (twoPointSphere a' b') ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 h
  obtain ⟨v, hv, ho⟩ := exists_point_of_iso e (v := 0) (x := ⟨3, a⟩) (by simp [twoPointSphere])
  obtain ⟨w, hw, ho'⟩ := exists_point_of_iso e (v := 1) (x := ⟨3, b⟩) (by simp [twoPointSphere])
  have h0 : (twoPointSphere a b).orient {0} = -1 := by simp [twoPointSphere]
  have h1 : (twoPointSphere a b).orient {1} = 1 := by simp [twoPointSphere]
  refine ⟨?_, ?_⟩
  · rcases twoPointSphere_ends hv with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · exact absurd (h'.symm.trans (ho.trans h0)) (by decide)
  · rcases twoPointSphere_ends hw with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd (h'.symm.trans (ho'.trans h1)) (by decide)
    · exact h'

/-- Reversal exchanges the ends of a pair of points. -/
theorem reverse_twoPointSphere (a b : L 3) :
    Class.mk (twoPointSphere a b).reverse = Class.mk (twoPointSphere b a) := by
  refine class_mk_eq_mk_iff.2 (equivalent_of_twoPoints (a := 0) (b := 1) (a' := 1) (b' := 0)
    (by norm_num) (by norm_num) (fun s => ?_) (fun s => ?_) ?_ ?_ ?_ ?_)
  · simp only [reverse, twoPointSphere]
    split_ifs with h h' <;> simp_all
  · simp only [twoPointSphere]
    split_ifs with h h' <;> simp_all
  · simp [reverse, twoPointSphere]
  · simp [reverse, twoPointSphere]
  · rw [orient_reverse ⟨⟨3, a⟩, by simp [twoPointSphere], rfl⟩]
    simp [twoPointSphere]
  · rw [orient_reverse ⟨⟨3, b⟩, by simp [twoPointSphere], rfl⟩]
    simp [twoPointSphere]

end DefectTQFT.RTDefect

end
