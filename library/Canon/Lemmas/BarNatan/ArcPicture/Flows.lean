/-
Flows modulo two through the strings of a picture.
-/
import Canon.Lemmas.Perm.SwapCycles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Flows through the strings of a picture

The marked points `d` of finitely many circles `v d` are run through by a permutation `σ` and paired
by an involution `α`.  A flow modulo two assigns a number to every pair such that the numbers on
each circle add up to zero.  If every flow is the difference of a function on the faces, then a new
string between circles that are joined already has its ends on one face.  If every flow is the
difference of a function on labels of the faces and all the circles are joined, then different faces
have different labels.

## Main definitions and results

* `BarNatan.IsFlow`: flows modulo two.
* `BarNatan.sameCycle_of_eqvGen`: the ends of a string between joined circles.
* `BarNatan.IsLabelling.sameCycle`: one label, one face.
-/

open Equiv

namespace BarNatan

variable {D C : Type*} [Fintype D] [DecidableEq C]

/-- A flow modulo two through the strings given by the involution `α`, between marked points `d` of
the circles `v d`; the fixed points of `α` have no string. -/
structure IsFlow (v : D → C) (α : D → D) (z : D → ZMod 2) : Prop where
  flip : ∀ d, z (α d) = z d
  fixed : ∀ d, α d = d → z d = 0
  sum : ∀ c, ∑ d with v d = c, z d = 0

variable {v : D → C} {σ α β : Perm D}

/-- A path between two circles that are joined by strings. -/
theorem exists_path [DecidableEq D] (hβ : ∀ d, β (β d) = d) {c c' : C}
    (h : Relation.EqvGen (fun c c' => ∃ d, v d = c ∧ v (β d) = c') c c') :
    ∃ w : D → ZMod 2, (∀ d, w (β d) = w d) ∧ (∀ d, β d = d → w d = 0) ∧
      ∀ e, ∑ d with v d = e, w d = (if c = e then 1 else 0) + if c' = e then 1 else 0 := by
  induction h with
  | rel c c' h =>
    obtain ⟨d, rfl, rfl⟩ := h
    by_cases hd : β d = d
    · exact ⟨0, fun _ => rfl, fun _ _ => rfl, fun e => by simp [hd, CharTwo.add_self_eq_zero]⟩
    · refine ⟨fun x => (if x = d then 1 else 0) + if x = β d then 1 else 0, fun x => ?_,
        fun x hx => ?_, fun e => ?_⟩
      · have h1 : β x = d ↔ x = β d := ⟨fun h => by rw [← h, hβ], fun h => by rw [h, hβ]⟩
        simp only [h1, β.injective.eq_iff]
        exact add_comm _ _
      · have h1 : x ≠ d := fun h => hd (h ▸ hx)
        have h2 : x ≠ β d := fun h => hd (by rw [h, hβ] at hx; exact hx.symm)
        simp [h1, h2]
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
  | refl c => exact ⟨0, fun _ => rfl, fun _ _ => rfl, fun e => by simp [CharTwo.add_self_eq_zero]⟩
  | symm c c' _ ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    exact ⟨w, h1, h2, fun e => (h3 e).trans (add_comm _ _)⟩
  | trans c c' c'' _ _ ih ih' =>
    obtain ⟨w, h1, h2, h3⟩ := ih
    obtain ⟨w', h1', h2', h3'⟩ := ih'
    refine ⟨w + w', fun d => ?_, fun d hd => ?_, fun e => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, h1, h1']
    · rw [Pi.add_apply, h2 d hd, h2' d hd, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, h3, h3']
      rw [add_assoc, ← add_assoc (if c' = e then (1 : ZMod 2) else 0), CharTwo.add_self_eq_zero,
        zero_add]

/-- **The ends of a string between joined circles.**  Let every flow be the difference of a function
on the faces.  If the circles of the marked points `a` and `α a` are joined by some of the other
strings, those of `β`, then these strings leave both points on one face. -/
theorem sameCycle_of_eqvGen [DecidableEq D] (hα : ∀ d, α (α d) = d)
    (hpot : ∀ z, IsFlow v α z → ∃ F : D → ZMod 2, (∀ d, F (σ (α d)) = F d) ∧
      ∀ d, F d + F (α d) = z d)
    (hβ : ∀ d, β (β d) = d) (hβα : ∀ d, β d = d ∨ β d = α d) {a : D} (ha : β a = a)
    (haα : α a ≠ a)
    (h : Relation.EqvGen (fun c c' => ∃ d, v d = c ∧ v (β d) = c') (v a) (v (α a))) :
    (σ * β).SameCycle a (α a) := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := exists_path hβ h
  have hwα : ∀ d, w (α d) = w d := by
    intro d
    rcases hβα d with h4 | h4
    · rcases hβα (α d) with h5 | h5
      · rw [h2 d h4, h2 _ h5]
      · rw [← h1 (α d), h5, hα]
    · rw [← h4, h1]
  have hflip : ∀ d, α d = a ↔ d = α a := fun d =>
    ⟨fun h => by rw [← h, hα], fun h => by rw [h, hα]⟩
  obtain ⟨F, hF, hFz⟩ := hpot
    (fun d => w d + ((if d = a then 1 else 0) + if d = α a then 1 else 0)) {
      flip := fun d => by
        simp only [hwα, hflip, α.injective.eq_iff]
        rw [add_comm (if d = α a then (1 : ZMod 2) else 0)]
      fixed := fun d hd => by
        have h4 : β d = d := (hβα d).elim id fun h => h.trans hd
        have h5 : d ≠ a := fun h => haα (h ▸ hd)
        have h6 : d ≠ α a := fun h => h5 ((hflip d).2 h ▸ hd.symm)
        simp [h2 d h4, h5, h6]
      sum := fun c => by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.sum_ite_eq', h3]
        simp [CharTwo.add_self_eq_zero] }
  by_contra hs
  -- around the face of `a` the function changes at `a` only
  have hβb : β (α a) = α a := by
    rcases hβα (α a) with h4 | h4
    · exact h4
    · rw [hα] at h4
      exact absurd (β.injective (h4.trans ha.symm)) haα
  have hstep : ∀ d, (σ * β).SameCycle a d → F ((σ * β) d) = F d + if d = a then 1 else 0 := by
    intro d hd
    have hda : d ≠ α a := fun h => hs (h ▸ hd)
    rw [Perm.mul_apply]
    have h5 := hF (α d)
    rw [hα] at h5
    have h6 := hFz d
    simp only [hda, if_false, add_zero] at h6
    rcases hβα d with h4 | h4
    · rw [h4, h5]
      rw [h2 d h4, zero_add] at h6
      rw [← h6, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · have h7 : d ≠ a := fun h => haα (by rw [h, ha] at h4; exact h4.symm)
      rw [h4, hF, if_neg h7, add_zero]
  have h4 := Equiv.sum_comp (σ * β) fun d => if (σ * β).SameCycle a d then F d else 0
  simp only [Perm.sameCycle_apply_right] at h4
  have h5 : ∑ d, (if (σ * β).SameCycle a d then F ((σ * β) d) else 0) =
      ∑ d, (if (σ * β).SameCycle a d then F d else 0) + ∑ d, if d = a then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : (σ * β).SameCycle a d
    · rw [if_pos hd, if_pos hd, hstep d hd]
    · have h6 : d ≠ a := fun h => hd (h ▸ Perm.SameCycle.refl _ _)
      rw [if_neg hd, if_neg hd, if_neg h6, add_zero]
  rw [h4, Finset.sum_ite_eq', if_pos (Finset.mem_univ a)] at h5
  exact one_ne_zero (left_eq_add.1 h5)

/-- The labels `ρ` of the marked points, the last ends of the pieces of the circles, are constant
along the faces, and every flow is the difference of a function on the labels. -/
structure IsLabelling {R : Type*} (v : D → C) (σ α : Perm D) (ρ : D → R) : Prop where
  flip : ∀ d, α (α d) = d
  face : ∀ d, ρ (σ (α d)) = ρ d
  potential : ∀ z, IsFlow v α z → ∃ f : R → ZMod 2, ∀ d, f (ρ d) + f (ρ (α d)) = z d

/-- **One label, one face.**  If the circles are all joined by strings, then the marked points with
one label lie on one face. -/
theorem IsLabelling.sameCycle [DecidableEq D] {R : Type*} {ρ : D → R} (hL : IsLabelling v σ α ρ)
    (hσ : ∀ d, v (σ d) = v d)
    (hconn : ∀ h : D → ZMod 2, (∀ d, h (σ d) = h d) → (∀ d, h (α d) = h d) → ∀ d e, h d = h e)
    {d e : D} (h : ρ d = ρ e) : (σ * α).SameCycle d e := by
  classical
  set g : D → ZMod 2 := fun x => if (σ * α).SameCycle d x then 1 else 0 with hg
  have hgσ : ∀ x, g ((σ * α) x) = g x := fun x => by
    simp only [hg, Perm.sameCycle_apply_right]
  have hgα : ∀ x, g (α x) = g (σ x) := fun x => by
    rw [← hgσ, Perm.mul_apply, hL.flip]
  obtain ⟨f, hf⟩ := hL.potential (fun x => g x + g (α x)) {
    flip := fun x => by rw [hL.flip, add_comm]
    fixed := fun x hx => by rw [hx, CharTwo.add_self_eq_zero]
    sum := fun c => by
      have h1 : ∑ x with v x = c, g (σ x) = ∑ x with v x = c, g x :=
        Finset.sum_equiv σ (fun x => by simp [hσ]) fun x _ => rfl
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hgα x, h1,
        CharTwo.add_self_eq_zero] }
  have hα : ∀ x, f (ρ (α x)) + g (α x) = f (ρ x) + g x := fun x => by
    linear_combination hf x + (g (α x) - f (ρ x)) * CharTwo.two_eq_zero (R := ZMod 2)
  have h1 := hconn (fun x => f (ρ x) + g x) (fun x => by
    have h3 := hL.face (α x)
    rw [hL.flip] at h3
    rw [← hgα, h3, hα]) hα d e
  rw [h, add_right_inj] at h1
  have h2 : g d = 1 := if_pos (Perm.SameCycle.refl _ _)
  by_contra h3
  have h4 : g e = 0 := if_neg h3
  rw [h2, h4] at h1
  exact one_ne_zero h1

end BarNatan
