import Canon.HigherCat.Duals

/-!
# 2-dualizable and 3-dualizable symmetric monoidal 3-categories

Dualizability of a symmetric monoidal 3-category is asked degree by degree: it is 1-dualizable
when its objects have duals, 2-dualizable when moreover its 1-morphisms have left and right
adjoints, and 3-dualizable when moreover its 2-morphisms have left and right adjoints. Nothing
is asked of the 3-morphisms.

Here a symmetric monoidal 3-category is a functor `A` from Segal's category `Γ` to 3-uple
simplicial spaces. The objects of `A` are the 1-morphisms of its delooping `B A`, where the
tensor product composes them, and a dual of an object is an adjoint there, the unit and the
counit being 1-morphisms of `A` up to equivalence. The adjoints of the 1-morphisms and of the
2-morphisms are those of `HigherCat.AdmitsAdjoints` in the underlying 3-uple simplicial space
`A⟨1⟩`, whose units and counits are morphisms of the next degree up to the paths of their
space.

## Main definitions

* `HigherCat.IsTwoDualizableCategory A`: the objects of `A` have duals and its 1-morphisms
  have adjoints.
* `HigherCat.IsThreeDualizableCategory A`: moreover the 2-morphisms of `A` have adjoints.
-/

universe u

open CategoryTheory

namespace HigherCat

/-- A functor `A` from Segal's category `Γ` to 3-uple simplicial spaces, read as a symmetric
monoidal 3-category, is 2-dualizable when it is 1-dualizable and every 1-morphism of it has a
left and a right adjoint. Being 1-dualizable means that every object of `A⟨1⟩` has a left and
a right dual: the underlying 4-uple simplicial space `(B A)⟨1⟩` of the delooping of `A`, whose
1-morphisms are the objects of `A` composed by the tensor product and whose 2-morphisms are
the 1-morphisms of `A` up to the paths of their space, admits adjoints for 1-morphisms. The
second condition is on the underlying 3-uple simplicial space `A⟨1⟩`: it admits adjoints for
1-morphisms, with units and counits among its 2-morphisms up to the paths of their space.
Nothing is asked of the 2-morphisms.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
Convention: duals for objects are adjoints for the 1-morphisms of the delooping, taken at `⟨1⟩`; the classes of morphisms in the source's homotopy categories are those of `AdmitsAdjoints`, up to paths, which in a complete 3-fold Segal space are the invertible morphisms of the next degree; `A` may be any functor from `Γ`, the source's being symmetric monoidal. -/
def IsTwoDualizableCategory (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) : Prop :=
  AdmitsAdjoints 1 ((delooping A).obj (1 : ℕ)) ∧ AdmitsAdjoints 1 (A.obj (1 : ℕ))

/-- A functor `A` from Segal's category `Γ` to 3-uple simplicial spaces, read as a symmetric
monoidal 3-category, is 3-dualizable when it is 2-dualizable, so that its objects have duals
and its 1-morphisms have left and right adjoints, and moreover every 2-morphism of it has a
left and a right adjoint:
the underlying 3-uple simplicial space `A⟨1⟩` admits adjoints for 2-morphisms, which are
composed in the second direction, with units and counits among the 3-morphisms up to the paths
of their space. Nothing is asked of the 3-morphisms.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
Convention: adjoints of 2-morphisms are those of `AdmitsAdjoints` in `A⟨1⟩`, with 3-morphisms taken up to paths, which in a complete 3-fold Segal space are the invertible 4-morphisms; being 1-dualizable is part of being 2-dualizable; `A` may be any functor from `Γ`, the source's being symmetric monoidal. -/
def IsThreeDualizableCategory (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3) : Prop :=
  IsTwoDualizableCategory A ∧ AdmitsAdjoints 2 (A.obj (1 : ℕ))

end HigherCat
