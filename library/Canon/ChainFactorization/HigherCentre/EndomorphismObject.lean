import Canon.ChainFactorization.HigherCentre.LeftModules
import Canon.InfinityCat.AltSlice

/-!
# The centralizer of the identity of an algebra

An algebra `A` over an ∞-operad `O` is a module over itself.  A map `Z ⊗ A ⟶ A` of modules over
`A`, for an object `Z` of the ambient symmetric monoidal ∞-category, is given by maps
`Z ⊗ A(Y) ⟶ A(Y)` for all objects `Y` of `O` with a point chosen, the point at which `Z` acts,
that are compatible with the operations of `O`.  The universal object `Z` under the unit with such
a map that extends the identity of `A` is the centralizer of the identity of `A` in the modules over
`A`.  Where `A` has an endomorphism object as a module over itself, it is this centralizer.

## Main definitions

* `ChainFactorization.selfActions p q A X`: the ∞-category of objects `Z` under the unit with such
  a map.
* `ChainFactorization.IsModuleCentralizer p q A X f`: the action `f` of an object on `A(X)` makes
  it the centralizer of the identity of `A`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace ChainFactorization

/-- The part of the ∞-operad `LM` on the objects with at most one point of each colour.  A functor
on it is an object `Z` with a map from the unit, an object `M` and a map `Z ⊗ M ⟶ M` that
extends the identity of `M`; there is no multiplication of `Z`. -/
def pointedModules : (moduleOperad.{u} : SSet.{u}).Subcomplex :=
  fullSubcomplex _ {x | ∀ i j,
    (i ∈ (nerveEquiv x.1).points.2 ↔ j ∈ (nerveEquiv x.1).points.2) → i = j}

/-- The module colour `𝔪`, an object with at most one point of each colour. -/
def pointedModules.module : (pointedModules.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨moduleOperad.module, (vertex_mem_fullSubcomplex_iff _).2
    fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩

variable {O V : SSet.{u}} (p : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (A : O ⟶ V) (X : O _⦋0⦌)

/-- The identity of `X`, as an object of the ∞-category of arrows out of `X`. -/
def identityArrow : (altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)) _⦋0⦌ :=
  ⟨(SSet.const X, SSet.const X), rfl, rfl⟩

/-- The ∞-category of objects `Z` under the unit with a map `Z ⊗ A ⟶ A` of modules over the algebra
`A` that extends the identity of `A`.  An arrow `X ⟶ Y` of `O` chooses the point of `Y` at which
`Z` acts.  An object is a functor of two variables, in the part `pointedModules` of `LM` and in the
arrows out of `X`, that lies over the smash product, sends pairs of inert edges to inert edges, is
`A(Y)` at the module colour and an arrow `X ⟶ Y`, and is carried along by the arrows out of `X`
where no module colour occurs: there it is `Z` at the chosen point and the unit at all others. -/
def selfActions : ((ihom ((pointedModules.{u} : SSet.{u}) ⊗
    altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O))).obj V).Subcomplex :=
  fibre ((ihom _).map q) (homVertexEquiv _ NFin.{u}
      (smashProj (pointedModules.ι ≫ moduleOperad.proj) (altSlice.forget _ ≫ p))) ⊓
    fullSubcomplex _ {x | (∀ e l, IsInertEdgeOver moduleOperad.proj e.1 →
        IsInertEdgeOver p ((altSlice.forget _).app _ l) →
          IsInertEdgeOver q (((homVertexEquiv _ V).symm x).app _ (e, l))) ∧
      ∀ w : (pointedModules.{u} : SSet.{u}) _⦋0⦌, (nerveEquiv w.1.1).points.2 = ∅ → ∀ l,
        IsCoCartesianEdge q
          (((homVertexEquiv _ V).symm x).app _ ((pointedModules : SSet.{u}).σ 0 w, l))} ⊓
    fibre ((MonoidalClosed.pre (lift (SSet.const pointedModules.module) (𝟙 _))).app V)
      (homVertexEquiv _ V (altSlice.forget _ ≫ A))

/-- The functor `f` on `pointedModules`, an object `Z` under the unit with a map
`Z ⊗ A(X) ⟶ A(X)`, *exhibits `Z` as the centralizer of the identity of `A` in the modules over `A`*,
read at the colour `X`: it is the value at the identity of `X` of a map `Z ⊗ A ⟶ A` of modules over
`A` that extends the identity of `A` and is final among all such maps.  So `Z` classifies the maps
of modules over `A` from `A` to itself.  Here `A` is an algebra over `p : O ⟶ N(Fin_*)` in the
symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)`.

The centralizer of any map `1 ⊗ M ⟶ N`, in an ∞-category left-tensored over a monoidal one, is
`IsCentralizer`; that of the identity of `A`, as a module over `A`, is the one defined here, by
`ChainFactorization.isModuleCentralizer_iff_isCentralizer`.

See more: lurie-ha p.883
See more: lurie-ha p.890
See more: lurie-ha p.390
Convention: the centralizer of f only for f the identity of A, as a module over A, and no other centralizers; it is the endomorphism object of A where there is one. Modules are written on all arrows out of X, which over a coherent ∞-operad are semi-inert; defined for all maps p to the nerve of pointed finite sets. -/
def IsModuleCentralizer (f : (pointedModules.{u} : SSet.{u}) ⟶ V) : Prop :=
  IsSymmetricMonoidal q ∧ IsOperadMap p q A ∧
    ∃ z : (selfActions p q A X : SSet.{u}) _⦋0⦌,
      lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ V).symm z.1 = f ∧
        IsHomTerminal (selfActions p q A X : SSet.{u}) z

end ChainFactorization
