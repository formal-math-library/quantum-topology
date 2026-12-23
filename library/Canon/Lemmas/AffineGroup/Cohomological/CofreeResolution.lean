/-
Comodules of finite injective dimension are built from cofree comodules.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Dimension
import Canon.Lemmas.Comodule.Cofree

/-!
# Comodules from cofree ones

A comodule of finite injective dimension has a finite resolution by summands of cofree
comodules, its cosyzygies under the coaction.  So a property of comodules that holds for cofree
comodules, passes to summands and passes from the middle and last terms of a short exact
sequence to the first holds for all of them, in particular for all representations of an affine
group of finite type in characteristic zero.

## Main results

* `Comod.induction_cofree`: the induction along the resolution.
* `AffineGroup.induction_cofree`: the case of affine groups.
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace Comod

variable {k A : Type u} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A property of comodules that holds for cofree comodules, passes to summands, and passes from
the middle and last terms of a short exact sequence to the first, holds for every comodule of
finite injective dimension. -/
theorem induction_cofree (P : ObjectProperty (Comod.{u, u, u} k A))
    (hcofree : ∀ W : ModuleCat.{u} k, P ((cofree k A).obj W))
    (hretract : ∀ {X Y : Comod.{u, u, u} k A}, Retract X Y → P Y → P X)
    (hkernel : ∀ S : ShortComplex (Comod.{u, u, u} k A), S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    (n : ℕ) (V : Comod.{u, u, u} k A) [hV : HasInjectiveDimensionLT V (n + 1)] : P V := by
  induction n generalizing V with
  | zero =>
    have : Injective V := injective_iff_hasInjectiveDimensionLT_one.mpr hV
    exact hretract { i := coactHom k A V, r := Injective.factorThru (𝟙 V) (coactHom k A V) }
      (hcofree _)
  | succ n ih =>
    have hinj : Injective ((cofree k A).obj ((forget k A).obj V)) := injective_cofree _
    have hS : (ShortComplex.mk (coactHom k A V) (cokernel.π (coactHom k A V))
        (cokernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    have := (hS.hasInjectiveDimensionLT_X₃_iff n hinj).mpr hV
    exact hkernel _ hS (hcofree _) (ih (cokernel (coactHom k A V)))

end Comod

namespace AffineGroup

/-- For an affine group of finite type in characteristic zero, a property of representations
that holds for cofree ones, passes to summands, and passes from the middle and last terms of a
short exact sequence to the first, holds for all representations. -/
theorem induction_cofree (k H : Type u) [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (P : ObjectProperty (Comod.{u, u, u} k H))
    (hcofree : ∀ W : ModuleCat.{u} k, P ((Comod.cofree k H).obj W))
    (hretract : ∀ {X Y : Comod.{u, u, u} k H}, Retract X Y → P Y → P X)
    (hkernel : ∀ S : ShortComplex (Comod.{u, u, u} k H), S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁)
    (V : Comod.{u, u, u} k H) : P V := by
  obtain ⟨N, hN⟩ := exists_hasInjectiveDimensionLT k H
  have := hN V
  exact Comod.induction_cofree P hcofree hretract hkernel N V

end AffineGroup
