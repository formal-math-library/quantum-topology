import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Spheres
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Shift.Pullback

/-!
# The shifts of the category of representation spheres

The shift by `a + b σ` is the smash product with the sphere of this representation.
-/

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.EquivariantStems

namespace Sphere

variable {g : Bool}

lemma eqToHom_eq {X Y : Sphere g} (h : X = Y) :
    eqToHom h = Stem.one g (sub_eq_zero.2 (congrArg Sphere.dim h)) := by
  subst h; rfl

/-- The isomorphism between two spheres of the same dimension, composed with `k.1` reflections of a
coordinate with trivial action and `k.2` reflections of a coordinate with sign. -/
def twistIso {X Y : Sphere g} (k : ℤ × ℤ) (h : X.dim = Y.dim) : X ≅ Y where
  hom := Stem.twist k (Stem.one g (sub_eq_zero.2 h))
  inv := Stem.twist k (Stem.one g (sub_eq_zero.2 h.symm))
  hom_inv_id := by simp [comp_def, id_def]
  inv_hom_id := by simp [comp_def, id_def]

lemma twistIso_hom {X Y : Sphere g} (k : ℤ × ℤ) (h : X.dim = Y.dim) :
    (twistIso k h).hom = Stem.twist k (Stem.one g (sub_eq_zero.2 h)) := rfl

/-- The shifts by the spheres of a family of representations `ι a`; the identification of the sphere
of a sum with the smash product involves the reflections `β a b`. -/
def shiftCore {A : Type} [AddCommGroup A] (ι : A →+ ℤ × ℤ) (β : A →+ A →+ ℤ × ℤ) :
    ShiftMkCore (Sphere g) A where
  F a := tensorRight ⟨ι a⟩
  zero := NatIso.ofComponents (fun X => isoOfEq (by simp [tensorObj_dim])) fun f => by
    simp [comp_def, whiskerRight_def, isoOfEq_hom]
  add a b := NatIso.ofComponents
    (fun X => twistIso (β a b) (by simp [tensorObj_dim, add_assoc])) fun f => by
    simp [comp_def, whiskerRight_def, twistIso_hom]
  assoc_hom_app a b c X := by
    simp [comp_def, whiskerRight_def, twistIso_hom, eqToHom_eq]
    rw [Stem.twist_twist, Stem.twist_twist]
    congr 1
    abel
  zero_add_hom_app a X := by
    simp [comp_def, whiskerRight_def, twistIso_hom, eqToHom_eq, isoOfEq]
  add_zero_hom_app a X := by
    simp [comp_def, twistIso_hom, eqToHom_eq, isoOfEq]

/-- The reflections in the identification of the sphere of `τ + τ'` with the smash product of the
spheres of `τ` and `τ'`. They make the shifts compatible with the restriction to the trivial
group. -/
def shiftTwist : ℤ × ℤ →+ ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (0, b.2 * (a.1 + a.2))) fun b c => by
    refine Prod.ext ?_ ?_ <;> simp [add_mul]) fun a b => AddMonoidHom.ext fun c => by
    refine Prod.ext ?_ ?_
    · simp
    · simp; ring

/-- The shifts of the equivariant spheres by `a + b σ`. -/
instance : HasShift (Sphere true) (ℤ × ℤ) :=
  hasShiftMk _ _ (shiftCore (AddMonoidHom.id _) shiftTwist)

/-- The shifts of the ordinary spheres by integers. -/
instance : HasShift (Sphere false) ℤ := hasShiftMk _ _ (shiftCore (AddMonoidHom.inl ℤ ℤ) 0)

end Sphere

end ComplementaryLemmas.EquivariantStems
