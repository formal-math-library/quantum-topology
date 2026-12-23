import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial

noncomputable section

namespace SSet

variable {X : SSet.{w}}

variable (X) in
/-- The *group completion functor* `L : Mon_{E∞}(X) ⟶ Grp_{E∞}(X)`, the left adjoint of the
inclusion: a functor with a unit `η : ι ⟹ ι ∘ L` (a homotopy `Mon_{E∞}(X) × Δ¹ ⟶ Fun(Fin_*, X)`)
whose component `M → L(M)` at every `E∞`-monoid `M` is a group completion.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Remark 4.5.
Catalogue: ht-def-group-completion-2. -/
structure GroupCompletion where
  /-- The functor `L : Mon_{E∞}(X) ⟶ Grp_{E∞}(X)`. -/
  toFun : (commMonoidObjects X : SSet.{w}) ⟶ commGroupObjects X
  /-- The unit, a homotopy from the inclusion of `Mon_{E∞}(X)` to `ι ∘ L`. -/
  unit : (commMonoidObjects X : SSet.{w}) ⊗ Δ[1] ⟶
    (ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X
  unit_zero :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ unit = (commMonoidObjects X).ι
  unit_one :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ unit = toFun ≫ (commGroupObjects X).ι
  isGroupCompletion (M : (commMonoidObjects X : SSet.{w}) _⦋0⦌) :
    IsGroupCompletion (Edge.mk (yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ unit)) rfl rfl)

namespace SymmMonQCat

/-- `Mon⊗_{E∞}(X)`: the canonical closed symmetric monoidal structure on `Mon_{E∞}(X)` for `C⊗`
with `e : C⟨1⟩ ≃ X`, making the free functor `free : X ⟶ Mon_{E∞}(X)` (left adjoint of the
forgetful functor) symmetric monoidal.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §7,
p. 17, prose.
Catalogue: ht-not-notation-mon-e-c-and-grp-e-c. -/
structure CommMonoidTensor (C : SymmMonQCat.{w}) {X : SSet.{w}}
    (e : C.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ X)
    (free : X ⟶ (commMonoidObjects X : SSet.{w})) extends C.CanonicalStructure e free where
  /-- `free` is the free `E∞`-monoid functor. -/
  isFree : IsFreeFunctor (fun M => IsSegalCommMonoid (homOfVertex M))
    (free ≫ (commMonoidObjects X).ι)

/-- `Grp⊗_{E∞}(X)`: the canonical closed symmetric monoidal structure on `Grp_{E∞}(X)` for `C⊗`
with `e : C⟨1⟩ ≃ X`, making the free functor `free : X ⟶ Grp_{E∞}(X)` (left adjoint of the
forgetful functor) symmetric monoidal.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §7,
p. 17, prose.
Catalogue: ht-not-notation-mon-e-c-and-grp-e-c. -/
structure CommGroupTensor (C : SymmMonQCat.{w}) {X : SSet.{w}}
    (e : C.obj.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ X)
    (free : X ⟶ (commGroupObjects X : SSet.{w})) extends C.CanonicalStructure e free where
  /-- `free` is the free `E∞`-group functor. -/
  isFree : IsFreeFunctor (fun M => IsSegalCommGroup (homOfVertex M))
    (free ≫ (commGroupObjects X).ι)

end SymmMonQCat

end SSet
