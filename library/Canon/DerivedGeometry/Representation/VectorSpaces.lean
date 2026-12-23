import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.DerivedGeometry.Representation.Tuple

/-!
# Complexes of vector spaces as complexes of comodules over the field

Over the ground field as bialgebra a comodule is a vector space, so a dg module over the ground
algebra is a complex of comodules over `k`, and the operator category of semifree modules over
the ground algebra maps to that of complexes of comodules over `k`.

## Main definitions

* `DerivedGeometry.ComoduleComplex.ofDGModule`: a complex of vector spaces as a complex of
  comodules over the field;
* `DerivedGeometry.SemifreeOperators.toComoduleTuple k`: the functor on operator categories.
-/

universe u

open CategoryTheory Simplicial InfinityCat
open scoped TensorProduct

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- A dg module over the ground algebra is a vector space. -/
@[instance_reducible]
def DGModule.groundModule (N : DGModule (groundAlgebra k).obj) : Module k N.carrier :=
  N.module

attribute [local instance] DGModule.groundModule

/-- The pieces of a dg module over the ground algebra are linear subspaces. -/
def DGModule.groundPiece (N : DGModule (groundAlgebra k).obj) (n : ℤ) :
    Submodule k N.carrier where
  __ := N.deg n
  smul_mem' c x hx := by
    have h := N.smul_mem (m := 0) (a := c) (by simp [groundDeg]) hx
    rwa [zero_add] at h

/-- A dg module over the ground algebra, that is a complex of vector spaces, as a complex of
comodules over the field, with the trivial coaction.

See more: standard textbooks -/
noncomputable def ComoduleComplex.ofDGModule (N : DGModule (groundAlgebra k).obj) :
    ComoduleComplex k k where
  toComod :=
    { carrier := N.carrier
      coact := (TensorProduct.mk k N.carrier k).flip 1
      coassoc := by
        ext v
        simp
      counit := by
        ext v
        simp }
  deg := N.groundPiece
  isInternal := N.isInternal
  coact_mem {n x} hx := ⟨(⟨x, hx⟩ : N.groundPiece n) ⊗ₜ[k] (1 : k), rfl⟩
  d := Comod.ofHom
    { toFun := N.d
      map_add' := map_add N.d
      map_smul' := fun c x => by
        rw [N.d_smul x (m := 0) (by simp [groundDeg])]
        simp }
    (LinearMap.ext fun _ => rfl)
  d_mem := N.d_mem
  d_d := Comod.hom_ext (LinearMap.ext N.d_d)

variable (k) in
/-- The functor from tuples of semifree complexes of vector spaces to tuples of complexes of
comodules over the field.

See more: standard textbooks -/
noncomputable def SemifreeOperators.toComoduleTuple :
    SemifreeOperators (groundAlgebra k) ⥤ ComoduleTuple k k where
  obj X := ⟨X.index, fun a => ComoduleComplex.ofDGModule (X.obj a).toDGModule⟩
  map {X Y} F := ⟨F.1, fun j =>
    isEquivariant_self (M := fun a => ComoduleComplex.ofDGModule (X.obj a).toDGModule)
      (N := ComoduleComplex.ofDGModule (Y.obj j).toDGModule) (F.1.maps j)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end DerivedGeometry
