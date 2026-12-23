/-
Functors of cochain complexes that preserve quasi-isomorphisms.
-/
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Functors of cochain complexes that preserve quasi-isomorphisms

## Main definitions

* `CochainComplex.MapsQuasiIsos`: the image of every quasi-isomorphism is a quasi-isomorphism.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- The functor `F` between categories of cochain complexes preserves quasi-isomorphisms. -/
class MapsQuasiIsos (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ) : Prop where
  quasiIso_map {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] : QuasiIso (F.map f)

end CochainComplex
