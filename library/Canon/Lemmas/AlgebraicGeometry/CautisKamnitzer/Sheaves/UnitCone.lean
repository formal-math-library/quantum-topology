/-
The cones of the unit and of the counit at a cap, as kernels of crossings.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CounitCone
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.KernelForms
import Canon.Lemmas.FurtherTheory.KernelCones.UnitCones

/-!
# The cones of the unit and of the counit at a cap

The shifted sheaf of a crossing is a cone of the unit at the kernel of a cap.  So the cones of the
unit and of the counit are the kernels of the crossings of the types 1 and 2, shifted and twisted.

## Main results

* `CautisKamnitzer.isUnitCone_of_iso_crossingObject`
* `CautisKamnitzer.isCounitCone_capKernel`, `CautisKamnitzer.isUnitCone_capKernel`
-/

noncomputable section

open CategoryTheory Pretriangulated AlgebraicGeometry GradedRingDiagram

open FurtherTheory EquivariantSheaf FurtherNotions.EquivariantSheaf

open StatementNotions.CautisKamnitzer (ofSheafToModules)

namespace CautisKamnitzer

attribute [local instance] wordOrder

variable {w : Fin 2 → ℤ} {N n : ℕ} {hn : n + 2 ≤ N} {hn' : n ≤ N} {i : Fin (n + 1)}

/-- **`O_Z[1]` is a cone of the unit at a cap.** -/
theorem isUnitCone_of_iso_crossingObject
    {R : BoundedDerived ((chartDiagram hn' 2 w).prod (chartDiagram hn 2 w))}
    {C : BoundedDerived ((chartDiagram hn 2 w).prod (chartDiagram hn 2 w))}
    (r : (toModules _).obj R ≅ capKernel w hn' hn i)
    (c : (toModules _).obj C ≅ (crossingObject hn 2 w i)⟦(1 : ℤ)⟧) : IsUnitCone R C := by
  have hΔ := isCoherent_diagonalSheaf hn 2 w
  obtain ⟨_, _, adj, hadj⟩ := exists_adjunction_convolution_capKernel w hn hn' i
  obtain ⟨s, t, hC⟩ := hadj ⟨_, isBoundedCoherent_diagonalObject hn⟩
  obtain ⟨P, ⟨p⟩⟩ := mem_essImage_toModules (isBoundedCoherent_leftAdjointKernel w hn hn' i)
  obtain ⟨τ, -, hτ⟩ := exists_adjunction_convolve p r adj
  obtain ⟨e, he⟩ := hτ _ ⟨_, isBoundedCoherent_diagonalObject hn⟩ (ofSheafZeroToModules _ hΔ 0)
  obtain ⟨T, g, h, hT⟩ := distinguished_cocone_triangle (τ.unit.app (ofSheaf _ hΔ 0 0))
  obtain ⟨u⟩ :=
    nonempty_obj_iso_of_distTriang (toModules _) hT hC (ofSheafZeroToModules _ hΔ 0) e he
  exact ⟨P, τ, exists_distTriang_of_iso_third hT ((toModules _).preimageIso (u ≪≫
    (convolutionDiagonalSheafLeftIso hn 2 w _).app
      ⟨_, isBoundedCoherent_shift (isBoundedCoherent_crossingObject i) 1⟩ ≪≫ c.symm))⟩

section Kernels

variable {d k m t : ℤ} (hd : d = 2) (hk : k = i)

include hd hk

/-- The cone of the counit at a cap, in terms of sheaves. -/
theorem isCounitCone_ofSheaf (hm : m = -3) (ht : t = 1) :
    IsCounitCone (ofSheaf (capSheaf hn' d w hn i) (isCoherent_capSheaf hn' d w hn i) 0 k)
      ((twist t).obj ((ofSheaf (twistedCrossingSheaf d w hn i)
        (isCoherent_twistedCrossingSheaf d w hn i) 1 m)⟦(1 : ℤ)⟧)) := by
  subst hd hk hm ht
  let Z := (chartDiagram hn 2 w).prod (chartDiagram hn 2 w)
  exact isCounitCone_of_iso_twistedObject (ofSheafToModules _ _ _ _)
    ((twistToModules 1).app _ ≪≫ (Z.derivedTwist (-1)).mapIso
      (((toModules Z).commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso
        (ofSheafToModules _ _ _ _ ≪≫ crossingKernelOneIso w hn i)) ≪≫
      (shiftTwistAddIso Z (neg_add_cancel 1) (add_neg_cancel 1)).app _ ≪≫ Z.shiftTwistZeroIso.app _)

/-- The cone of the unit at a cap, in terms of sheaves. -/
theorem isUnitCone_ofSheaf (hm : m = 1) (ht : t = -1) :
    IsUnitCone (ofSheaf (capSheaf hn' d w hn i) (isCoherent_capSheaf hn' d w hn i) 0 k)
      ((twist t).obj (ofSheaf (crossingSheaf d w hn i) (isCoherent_crossingSheaf d w hn i) (-1)
        m)) := by
  subst hd hk hm ht
  let Z := (chartDiagram hn 2 w).prod (chartDiagram hn 2 w)
  exact isUnitCone_of_iso_crossingObject (ofSheafToModules _ _ _ _)
    ((twistToModules (-1)).app _ ≪≫ (Z.derivedTwist (- -1)).mapIso
      (ofSheafToModules _ _ _ _ ≪≫ crossingKernelZeroIso w hn i) ≪≫
      (derivedTwistAddIso Z (add_neg_cancel (-1))).app _ ≪≫ (derivedTwistZeroIso Z).app _)

end Kernels

/-- **The cone of the counit at a cap is the kernel of a crossing** of the type 2, shifted and
twisted. -/
theorem isCounitCone_capKernel : IsCounitCone (TangleKernel.capKernel (-1) w hn' hn rfl i)
    ((EquivariantSheaf.twist (-1 * -1)).obj
      ((TangleKernel.crossingKernel (-1) w hn hn rfl rfl 1 i)⟦(1 : ℤ)⟧)) :=
  isCounitCone_ofSheaf (d := -2 * -1) (k := -1 * -i) (m := -1 * 3) (by norm_num) (by ring)
    (by norm_num) (by norm_num)

/-- **The cone of the unit at a cap is the kernel of a crossing** of the type 1, twisted. -/
theorem isUnitCone_capKernel : IsUnitCone (TangleKernel.capKernel (-1) w hn' hn rfl i)
    ((EquivariantSheaf.twist (-1 * 1)).obj
      (TangleKernel.crossingKernel (-1) w hn hn rfl rfl 0 i)) :=
  isUnitCone_ofSheaf (d := -2 * -1) (k := -1 * -i) (m := -1 * -1) (by norm_num) (by ring)
    (by norm_num) (by norm_num)

end CautisKamnitzer

end
