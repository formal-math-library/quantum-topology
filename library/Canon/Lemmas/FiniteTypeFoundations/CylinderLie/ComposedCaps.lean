/-
Composites of classes with caps under their last arcs.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.Pairs

/-!
# Composites of classes with caps

A composite of two classes with caps under their last arcs is one class with the two caps side by
side under it: the upper class on the lower one beside the identity of its capped arcs.

## Main results

* `FiniteTypeFoundations.comp_withCap`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g m n : ℕ}

/-- **Caps pass to the bottom of a composite**, side by side. -/
theorem comp_withCap (R : LagrangianClass g (g + m)) (R' : LagrangianClass g (g + n))
    (X : LagrangianClass m 0) (Y : LagrangianClass n 0) :
    LagrangianClass.comp (withCap R' Y) (withCap R X) =
      withCap (cast (congrArg (LagrangianClass g) (Nat.add_assoc g m n))
        (LagrangianClass.comp R' (LagrangianClass.tensor R (idClass n))))
        (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0) := by
  have assoc : ∀ {a b c d : ℕ} (x : LagrangianClass a b) (y : LagrangianClass b c)
      (z : LagrangianClass c d), LagrangianClass.comp (LagrangianClass.comp x y) z =
        LagrangianClass.comp x (LagrangianClass.comp y z) :=
    fun x y z => Subtype.ext (CobordismClass.comp_assoc x.1 y.1 z.1)
  have left : ∀ {a b : ℕ} (x : LagrangianClass a b), LagrangianClass.comp (idClass a) x = x :=
    fun x => Subtype.ext (CobordismClass.identity_comp x.1)
  have right : ∀ {a b : ℕ} (x : LagrangianClass a b), LagrangianClass.comp x (idClass b) = x :=
    fun x => Subtype.ext (CobordismClass.comp_identity x.1)
  have unit : ∀ {a b : ℕ} (x : LagrangianClass a b), x.tensor (idClass 0) = x := fun x => by
    rw [idClass_zero]
    exact LagrangianClass.tensor_cube x
  -- the lower class beside the upper cap
  have e₁ : LagrangianClass.comp ((idClass g).tensor Y) R =
      LagrangianClass.comp (R.tensor (idClass n)) ((idClass (g + m)).tensor Y) := by
    have h₁ := LagrangianClass.comp_tensor (idClass g) Y R (idClass 0)
    rw [left, right, unit] at h₁
    rw [LagrangianClass.comp_tensor, left, right]
    exact h₁
  -- the two caps beside the product
  have e₂ : LagrangianClass.comp ((idClass (g + m)).tensor Y) ((idClass g).tensor X) =
      ((idClass g).tensor X).tensor Y := by
    have h₁ := LagrangianClass.comp_tensor (idClass (g + m)) Y ((idClass g).tensor X) (idClass 0)
    rw [left, right, unit] at h₁
    exact h₁
  calc LagrangianClass.comp (withCap R' Y) (withCap R X)
      = LagrangianClass.comp R' (LagrangianClass.comp
          (LagrangianClass.comp ((idClass g).tensor Y) R) ((idClass g).tensor X)) := by
        rw [assoc ((idClass g).tensor Y) R]
        exact assoc R' _ _
    _ = LagrangianClass.comp R' (LagrangianClass.comp (R.tensor (idClass n))
          (((idClass g).tensor X).tensor Y)) := by rw [e₁, assoc, e₂]
    _ = LagrangianClass.comp (LagrangianClass.comp R' (R.tensor (idClass n)))
          (((idClass g).tensor X).tensor Y) := (assoc _ _ _).symm
    _ = _ := by
        rw [withCap, ← LagrangianClass.tensor_assoc (idClass g) X Y]
        exact (LagrangianClass.comp_cast rfl (Nat.add_assoc g m n) rfl _ _).symm

end FiniteTypeFoundations

end
