import Canon.FiniteTypeFoundations.CylinderLie.Stacking

/-!
# The product of homology cylinders

The monoid of homology cylinders is the only one in which every composite of two homology cylinders
represents the product of their classes.

## Main results

* `FiniteTypeFoundations.CylinderLie.eq_stackingMonoid_iff`
-/

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- **Stacking is the only product.**  A monoid structure on the classes of homology cylinders is
the one by stacking exactly when the class of every cobordism `P` that is composed of `N` at the top
and `M` at the bottom is the product of the classes of `M` and `N`. -/
theorem eq_stackingMonoid_iff {m : Monoid (Cylinder g)} :
    m = stackingMonoid g ↔
      ∀ (M N P : Cobordism g g) (hM : M.IsHomologyCylinder) (hN : N.IsHomologyCylinder)
        (hP : P.IsHomologyCylinder), Cobordism.IsComposite N M P →
          m.mul (Cylinder.mk M hM) (Cylinder.mk N hN) = Cylinder.mk P hP := by
  constructor
  · rintro rfl M N P hM hN hP h
    exact Subtype.ext (CobordismClass.comp_mk h)
  · refine fun h => Monoid.ext (funext fun x => funext fun y => ?_)
    obtain ⟨_, M, rfl, hM⟩ := x
    obtain ⟨_, N, rfl, hN⟩ := y
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite N M
    exact (h M N P hM hN (hP.isHomologyCylinder hN hM) hP).trans
      (Subtype.ext (CobordismClass.comp_mk hP).symm)

end FiniteTypeFoundations.CylinderLie
