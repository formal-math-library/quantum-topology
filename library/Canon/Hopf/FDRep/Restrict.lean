/-
Restriction of finite-dimensional representations along a morphism of algebras.
-/
import Canon.Hopf.FDRep

/-!
# Restriction of finite-dimensional representations

## Main definitions

* `Hopf.FDRep.underlyingMap f`: the linear map under a morphism.
* `Hopf.FDRep.restrict φ`: restriction along a morphism of algebras `φ`.
-/

namespace Hopf

universe u v w

open CategoryTheory

namespace FDRep

/-- The linear map of underlying vector spaces of a morphism of representations: Mathlib's
`LinearMapClass.linearMap` of the morphism, written out so that the type of the morphism is known.

See more: standard textbooks -/
abbrev underlyingMap {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A] {M N : FDRep k A}
    (f : M ⟶ N) : M.V →ₗ[k] N.V :=
  LinearMapClass.linearMap f

section Restrict

variable {k : Type u} {A : Type v} {B : Type w} [Field k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] (φ : A →ₐ[k] B)

/-- Restriction of representations along a morphism of algebras `φ : A → B`: the same space, on
which `a` acts as `φ a`.

See more: standard textbooks -/
@[simps, reducible]
def restrict : FDRep k B ⥤ FDRep k A where
  obj M := { V := M.V, ρ := M.ρ.comp φ }
  map f := ⟨f.1, fun a => f.2 (φ a)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end Restrict

end FDRep

end Hopf
