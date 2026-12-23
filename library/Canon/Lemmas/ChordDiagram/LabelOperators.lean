import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Operators on the free module on a set of labels

On the free module with basis a set `L` of labels, the projection `labelProj k a` on the line of
a label `a` and the endomorphism `labelMove k f` that moves the basis along a map `f : L → L`.
Conjugating a projection by an injective move gives the projection on the moved line, and any two
projections commute. These operators give representations that separate chord symbols with
different labels.

The labels of chords are homotopy classes of paths; the file starts with the rules for the
reverse of such a class.
-/

namespace ChordDiagram

section PathClass

variable {X : Type*} [TopologicalSpace X]

/-- Reversing a homotopy class of paths twice gives it back. -/
theorem pathClass_symm_symm {x y : X} (a : Path.Homotopic.Quotient x y) : a.symm.symm = a := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk a =>
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- The reverse of the class of a constant path is that class. -/
theorem pathClass_symm_refl (x : X) :
    (Path.Homotopic.Quotient.refl x).symm = Path.Homotopic.Quotient.refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]

/-- The reverse of a concatenation is the concatenation of the reverses in the other order. -/
theorem pathClass_symm_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) : (a.trans b).symm = b.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with
  | mk a =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk b =>
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_symm]

/-- A class followed by its reverse cancels on the left of a concatenation. -/
theorem pathClass_trans_symm_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient x z) : a.trans (a.symm.trans b) = b := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- The reverse of a class followed by the class cancels on the left of a concatenation. -/
theorem pathClass_symm_trans_trans {x y z : X} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) : a.symm.trans (a.trans b) = b := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

end PathClass

variable (k : Type*) [CommRing k] {L : Type*}

/-- The projection of the free module on a set `L` of labels onto the line of the label `a`. -/
noncomputable def labelProj (a : L) : Module.End k (L →₀ k) :=
  Finsupp.lsingle a ∘ₗ Finsupp.lapply a

/-- The endomorphism of the free module on `L` that moves the labels along the map `f`. -/
noncomputable def labelMove (f : L → L) : Module.End k (L →₀ k) :=
  Finsupp.lmapDomain k k f

variable {k}

/-- The projection on the line of the label `a` sends the basis vector at `b` with coefficient `r`
to the basis vector at `a` with coefficient `r` if `b = a`, and to zero otherwise. -/
theorem labelProj_single [DecidableEq L] (a b : L) (r : k) :
    labelProj k a (Finsupp.single b r) = if b = a then Finsupp.single a r else 0 := by
  simp only [labelProj, LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply,
    Finsupp.single_apply]
  split_ifs <;> simp

/-- Moving the labels along `f` sends the basis vector at `b` with coefficient `r` to the basis
vector at `f b` with the same coefficient. -/
theorem labelMove_single (f : L → L) (b : L) (r : k) :
    labelMove k f (Finsupp.single b r) = Finsupp.single (f b) r := by
  simp [labelMove]

variable (k) in
/-- Moving the labels along the identity map is the identity endomorphism. -/
theorem labelMove_id : labelMove k (id : L → L) = 1 := by
  refine Finsupp.lhom_ext fun b r => ?_
  rw [labelMove_single]
  rfl

variable (k) in
/-- Moving the labels along a composite `f ∘ g` is the product of the moves along `f` and along `g`.
-/
theorem labelMove_comp (f g : L → L) : labelMove k (f ∘ g) = labelMove k f * labelMove k g := by
  refine Finsupp.lhom_ext fun b r => ?_
  rw [Module.End.mul_apply, labelMove_single, labelMove_single, labelMove_single]
  rfl

variable (k) in
/-- Moving the labels by an injective map carries the projection on the line of `a` to the
projection on the line of the image of `a`. -/
theorem labelMove_mul_labelProj {f : L → L} (hf : Function.Injective f) (a : L) :
    labelMove k f * labelProj k a = labelProj k (f a) * labelMove k f := by
  classical
  refine Finsupp.lhom_ext fun b r => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, labelProj_single, labelMove_single,
    labelProj_single]
  by_cases h : b = a
  · rw [if_pos h, if_pos (congrArg f h), labelMove_single]
  · rw [if_neg h, if_neg fun h' => h (hf h'), map_zero]

variable (k) in
/-- The projections on the lines of two labels commute. -/
theorem labelProj_mul_labelProj_comm (a b : L) :
    labelProj k a * labelProj k b = labelProj k b * labelProj k a := by
  classical
  refine Finsupp.lhom_ext fun c r => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, labelProj_single, labelProj_single]
  by_cases hb : c = b <;> by_cases ha : c = a
  · subst hb
    subst ha
    rfl
  · rw [if_pos hb, if_neg ha, map_zero, labelProj_single, if_neg (hb ▸ ha)]
  · rw [if_neg hb, if_pos ha, map_zero, labelProj_single, if_neg (ha ▸ hb)]
  · rw [if_neg hb, if_neg ha, map_zero, map_zero]

variable (k) in
/-- The projections on the lines of two different labels are different. -/
theorem labelProj_injective [Nontrivial k] : Function.Injective (labelProj k (L := L)) := by
  classical
  intro a b h
  have h1 := congrArg (fun φ : Module.End k (L →₀ k) => φ (Finsupp.single a 1) a) h
  by_contra hab
  simp only [labelProj_single, if_true, if_neg hab, Finsupp.single_eq_same, Finsupp.zero_apply,
    one_ne_zero] at h1

end ChordDiagram
