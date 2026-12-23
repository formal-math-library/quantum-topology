import Canon.DerivedGeometry.DG.Module

/-!
# Restriction of scalars of dg modules

A dg module over a dg algebra `B` is a dg module over `A` along a map `A → B`.

## Main definitions

* `DerivedGeometry.DGModule.restrictScalars φ N`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

/-- The *restriction of scalars* of a dg module over `B` along a map `φ : A → B` of dg algebras:
the same graded group and differential, with `a` acting as `φ a`.

See more: standard textbooks -/
def restrictScalars (φ : A ⟶ B) (N : DGModule B) : DGModule A where
  carrier := N.carrier
  module := Module.compHom N.carrier φ.toAlgHom.toRingHom
  deg := N.deg
  isInternal := N.isInternal
  smul_mem ha hx := N.smul_mem (φ.map_mem ha) hx
  d := N.d
  d_mem := N.d_mem
  d_d := N.d_d
  d_smul {m a} x ha := by
    change N.d (φ.toAlgHom a • x) =
      φ.toAlgHom (A.d a) • x + (m.negOnePow : ℤ) • (φ.toAlgHom a • N.d x)
    rw [N.d_smul x (φ.map_mem ha), φ.map_d]

end DerivedGeometry.DGModule
