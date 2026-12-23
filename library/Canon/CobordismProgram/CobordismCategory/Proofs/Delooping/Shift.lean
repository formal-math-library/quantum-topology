import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Bend
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Homotopic
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Squash
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# Adding a slab member

Adding a fixed member between the heights `a ≤ b` takes the families below `a` to those below
`b`.  As slab members have inverses up to paths, this is a weak equivalence.

## Main definitions

* `CobordismProgram.Delooping.shiftHom`: adding the member.

## Main results

* `CobordismProgram.Delooping.isWeakEquivalence_shiftHom`
-/

open CategoryTheory Set CobordismProgram.Submanifolds
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ} {a b : ℝ}
  {W : Member D}

/-- Unions of a family below a height and one between this height and a higher one. -/
theorem isMember_below_join {P : Type} [TopologicalSpace P] {v w : P → Member D} (hab : a ≤ b)
    (hv : (belowClass D i d a).IsMember v) (hw : (slotClass D i d a b).IsMember w) :
    (belowClass D i d b).IsMember fun s => joinMember (v s) (w s) := by
  refine ⟨isMember_joinMember hv.1 hw.1 fun s => Set.disjoint_left.2 fun e he he' =>
    ((hv.2 s e he).trans (hw.2 s e he').1).false, fun s e he => ?_⟩
  rw [carrier_joinMember] at he
  rcases he with he | he
  exacts [(hv.2 s e he).trans_le hab, (hw.2 s e he).2]

variable (hab : a ≤ b) (hW : (slotClass D i d a b).IsMember fun _ : Unit => W)

/-- Adding a member between `a` and `b`. -/
def shiftHom : (belowClass D i d a).space ⟶ (belowClass D i d b).space :=
  (belowClass D i d a).pushHom (belowClass D i d b) (fun μ => joinMember μ W) fun _ hv =>
    isMember_below_join hab hv (FamilyClass.comp _ hW (ContinuousMap.const _ ()))

/-- Adding a member and then its inverse is homotopic to forgetting. -/
theorem isWeakEquivalence_shiftHom_comp {c : ℝ} (hbc : b ≤ c) {W' : Member D}
    (hW' : (slotClass D i d b c).IsMember fun _ : Unit => W')
    (h : IsJoined (slotClass D i d a c) (joinMember W W') (emptyMember D)) :
    Canon.IsWeakEquivalence (shiftHom hab hW ≫ shiftHom hbc hW') := by
  obtain ⟨w, hw, hw₀, hw₁⟩ := h
  have hac : a ≤ c := hab.trans hbc
  refine (isWeakEquivalence_iff_of_homotopy ?_).2
    (isWeakEquivalence_below_below D i d hac)
  exact FamilyClass.pushHomotopy (F := belowClass D i d a) (G := belowClass D i d c)
    (f := fun μ => joinMember (joinMember μ W) W') (g := id)
    (fun v hv => isMember_below_join hbc (isMember_below_join hab hv
      (FamilyClass.comp _ hW (ContinuousMap.const _ ())))
      (FamilyClass.comp _ hW' (ContinuousMap.const _ ())))
    (fun v hv => ⟨hv.1, fun s e he => (hv.2 s e he).trans_le hac⟩)
    (fun μ t => joinMember μ (w t))
    (fun {P} _ v hv => isMember_below_join hac
      (FamilyClass.comp _ hv (ContinuousMap.fst : C(P × I, P)))
      (FamilyClass.comp _ hw (ContinuousMap.snd : C(P × I, I))))
    (fun v _ s => by rw [hw₀, joinMember_assoc])
    (fun v _ s => by rw [hw₁, joinMember_emptyMember]; rfl)

/-- Adding a slab member is a weak equivalence. -/
theorem isWeakEquivalence_shiftHom (hi : 0 < (i : ℕ)) :
    Canon.IsWeakEquivalence (shiftHom hab hW) := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hW₀ : W = emptyMember D := funext fun e => eq_none_of_notMem fun he =>
      ((hW.2 () e he).1.trans (hW.2 () e he).2).false
    convert isWeakEquivalence_below_below D i d (le_refl a) using 1
    ext L v
    exact Subtype.ext (funext fun s => by
      show joinMember (v.1 s) W = v.1 s
      rw [hW₀, joinMember_emptyMember])
  · obtain ⟨W', hW', hj⟩ := exists_isJoined_join_empty hi hlt hW
    have hlt' : b < b + (b - a) := by linarith
    obtain ⟨W'', hW'', hj'⟩ := exists_isJoined_join_empty hi hlt' hW'
    exact Canon.IsWeakEquivalence.of_comp_comp
      (isWeakEquivalence_shiftHom_comp hab hW hlt'.le hW' hj)
      (isWeakEquivalence_shiftHom_comp hlt'.le hW' (by linarith) hW'' hj')

end CobordismProgram.Delooping
