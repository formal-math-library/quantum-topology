import Canon.Comodule.Basic
import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Representations of the powers of an affine group

A finite-dimensional representation `V` of a power `Gⁿ` of an affine group `G = Spec H` has at
every algebra `R` the module `R ⊗ V`, with the action of `G(R)ⁿ`.  A map of trivial torsors, an
element of `G(R)ⁿ` over a map to `R`, takes vectors of `V` to elements of `R ⊗ V`.

## Main definitions

* `LanglandsStatement.PowerRepresentation k H n`: a representation of `Gⁿ`, with `action`;
* `LanglandsStatement.powerGroup k H n`: the functor of groups of `Gⁿ`;
* `LanglandsStatement.PowerTorsor k H n`: its trivial torsors;
* `LanglandsStatement.PowerRepresentation.frameChange`: the effect of a map of trivial torsors.
-/

universe u

open CategoryTheory DerivedGeometry
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

/-- A finite-dimensional representation of the power `Gⁿ` of `G = Spec H`: a vector space with `n`
coactions of `H`, one for each factor, that commute.

See more: standard textbooks
Convention: a representation of a product is given by the commuting representations of the factors. -/
structure PowerRepresentation (k H : Type u) [Field k] [CommRing H] [Bialgebra k H] (n : ℕ) where
  /-- The vector space. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finiteDimensional : FiniteDimensional k carrier]
  /-- The coaction of each factor. -/
  coact : Fin n → carrier →ₗ[k] carrier ⊗[k] H
  coassoc (i : Fin n) :
    (TensorProduct.assoc k carrier H H).toLinearMap ∘ₗ (coact i).rTensor H ∘ₗ coact i =
      (Coalgebra.comul (R := k) (A := H)).lTensor carrier ∘ₗ coact i
  counit (i : Fin n) : (Coalgebra.counit (R := k) (A := H)).lTensor carrier ∘ₗ coact i =
    (TensorProduct.mk k carrier k).flip 1
  commute {i j : Fin n} : i ≠ j → (coact i).rTensor H ∘ₗ coact j =
    (TensorProduct.rightComm k carrier H H).toLinearMap ∘ₗ (coact j).rTensor H ∘ₗ coact i

namespace PowerRepresentation

variable {k H : Type u} [Field k] [CommRing H]

instance instAddCommGroup [Bialgebra k H] {n : ℕ} (V : PowerRepresentation k H n) :
    AddCommGroup V.carrier :=
  V.addCommGroup

instance instModule [Bialgebra k H] {n : ℕ} (V : PowerRepresentation k H n) :
    Module k V.carrier :=
  V.module

instance instFiniteDimensional [Bialgebra k H] {n : ℕ} (V : PowerRepresentation k H n) :
    FiniteDimensional k V.carrier :=
  V.finiteDimensional

variable [HopfAlgebra k H] {n : ℕ}
  (V : PowerRepresentation k H n) (R : CommAlgCat.{u} k)

/-- The action of an `R`-point of one factor on `R ⊗ V`: it takes `v` to `∑ g(hᵢ) ⊗ vᵢ` if the
coaction takes it to `∑ vᵢ ⊗ hᵢ`. -/
def factorAction (i : Fin n) (g : HopfAlgebra.Points k H R) :
    Module.End R (R ⊗[k] V.carrier) :=
  LinearMap.liftBaseChange R
    ((TensorProduct.comm k V.carrier R).toLinearMap ∘ₗ
      g.1.ofConv.toLinearMap.lTensor V.carrier ∘ₗ V.coact i)

/-- The action of an `R`-point of `Gⁿ` on `R ⊗ V`. -/
def action (g : Fin n → HopfAlgebra.Points k H R) : Module.End R (R ⊗[k] V.carrier) :=
  (List.ofFn fun i => V.factorAction R i (g i)).prod

/-- A representation of `G` as one of the first power. -/
def ofComodule (M : FDComod.{u, u} k H) : PowerRepresentation k H 1 where
  carrier := M
  coact _ := M.coact
  coassoc _ := M.coassoc
  counit _ := M.counit
  commute h := absurd (Subsingleton.elim _ _) h

end PowerRepresentation

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (n : ℕ)

/-- The functor of groups of the power `Gⁿ`.

See more: standard textbooks -/
def powerGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Fin n → HopfAlgebra.Points k H R)
  map f := GrpCat.ofHom
    { toFun := fun g i => (affineGroupFunctor k H).map f (g i)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  map_id R := GrpCat.hom_ext (MonoidHom.ext fun g => funext fun i =>
    Functor.map_id_apply (affineGroupFunctor k H) R (g i))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun g => funext fun i =>
    Functor.map_comp_apply (affineGroupFunctor k H) f f' (g i))

/-- The trivial torsors of `Gⁿ`, over all algebras. -/
abbrev PowerTorsor (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] (n : ℕ) : Type (u + 1) :=
  ActedFunctor.QuotientPoint (ActedFunctor.point (powerGroup k H n))

variable {k H n}

/-- A change of trivial torsors takes `v` to `g (1 ⊗ v)`, where `g` is its element of the group.

See more: standard textbooks -/
def PowerRepresentation.frameChange (V : PowerRepresentation k H n) {o o' : PowerTorsor k H n}
    (m : o ⟶ o') : V.carrier →ₗ[k] o'.base ⊗[k] V.carrier :=
  (V.action o'.base m.elem).restrictScalars k ∘ₗ TensorProduct.mk k o'.base V.carrier 1

end LanglandsStatement

end
