import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Finite spaces and pointed finite spaces

The ∞-category of spaces, as a full sub-simplicial set of the coherent nerve of simplicial sets,
with its finite spaces, pointed spaces, pointed finite spaces and pointed spheres.

## Main definitions

* `SSet.spaces`, `SSet.pointedSpaces`: spaces and pointed spaces.
* `SSet.IsFiniteSpace`, `SSet.finiteSpaces`, `SSet.pointedFiniteSpaces`: the finite ones.
* `SSet.IsPointedSphere`: a pointed space of the homotopy type of a sphere.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- The ∞-category `S` of spaces: the coherent nerve of simplicial sets, cut down to the simplices
all of whose vertices are Kan complexes.
See more: Lurie, Higher Algebra, Notation 1.4.2.5.
Catalogue: qt-not-pointed-spaces-finite-spaces-pointed-finite-spaces-and-spher. -/
noncomputable def spaces : (SimplicialNerve SSet.{u}).Subcomplex :=
  fullSubcomplex _ fun v ↦ KanComplex (v.obj ⟨⟨0⟩⟩)

/-- `S^fin`, the finite spaces: the smallest class of objects of `S` containing the final objects
and stable under colimits of diagrams indexed by finite simplicial sets.
See more: Lurie, Higher Algebra, Notation 1.4.2.5.
See more: lurie-ha p.141
Catalogue: qt-not-pointed-spaces-finite-spaces-pointed-finite-spaces-and-spher. -/
inductive IsFiniteSpace : (spaces.{u} : SSet.{u + 1}) _⦋0⦌ → Prop
  /-- Final objects are finite spaces. -/
  | final (x : (spaces.{u} : SSet.{u + 1}) _⦋0⦌) : IsHomTerminal _ x → IsFiniteSpace x
  /-- A colimit of a finite diagram of finite spaces is a finite space. -/
  | colimit {K : SSet.{u + 1}} [K.Finite] (p : K ⟶ (spaces.{u} : SSet.{u + 1}))
      (c : (coconeSpace p) _⦋0⦌) :
      (∀ k : K _⦋0⦌, IsFiniteSpace (p.app _ k)) → IsColimitCocone c →
        IsFiniteSpace (coconeApex c)

/-- `S^fin`, the ∞-category of finite spaces: the full sub-simplicial set of `S` spanned by the
finite spaces (`SSet.IsFiniteSpace`).
See more: Lurie, Higher Algebra, Notation 1.4.2.5.
See more: lurie-ha p.141
Catalogue: qt-not-pointed-spaces-finite-spaces-pointed-finite-spaces-and-spher. -/
noncomputable def finiteSpaces : (spaces.{u} : SSet.{u + 1}).Subcomplex :=
  fullSubcomplex _ IsFiniteSpace

/-- `S_*`, the pointed spaces: the full sub-simplicial set of `Fun(Δ¹, S)` spanned by the edges
`X → Y` whose source `X` is a final object.
See more: Lurie, Higher Algebra, Notation 1.4.2.5.
Catalogue: qt-not-pointed-spaces-finite-spaces-pointed-finite-spaces-and-spher. -/
noncomputable def pointedSpaces : ((ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})).Subcomplex :=
  fullSubcomplex _ fun f ↦
    IsHomTerminal _ ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

/-- `S^fin_*`, the pointed finite spaces: the edges `X → Y` of `S` with `X` final and `Y` a finite
space, a full sub-simplicial set of `S_*`.
See more: Lurie, Higher Algebra, Notation 1.4.2.5.
See more: lurie-ha p.141
Catalogue: qt-not-pointed-spaces-finite-spaces-pointed-finite-spaces-and-spher. -/
noncomputable def pointedFiniteSpaces :
    ((ihom Δ[1]).obj (spaces.{u} : SSet.{u + 1})).Subcomplex :=
  fullSubcomplex _ fun f ↦
    IsHomTerminal _ ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsFiniteSpace ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))

/-- `x ∈ S_*` *represents the pointed `n`-sphere* `S^n`: its underlying Kan complex receives a weak
equivalence from the boundary `∂Δ[n+1]` of the `(n+1)`-simplex.
See more: Lurie, Higher Algebra, Notation 1.4.2.5.
See more: lurie-ha p.141
Convention: a sphere is any pointed space of that homotopy type; the basepoint is free.
Catalogue: qt-not-pointed-spaces-finite-spaces-pointed-finite-spaces-and-spher. -/
def IsPointedSphere (n : ℕ) (x : (pointedSpaces.{u} : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ f : (∂Δ[n + 1] : SSet.{u}) ⟶
      ((homOfVertex x.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1.obj ⟨⟨0⟩⟩,
    IsWeakEquivalence f

/-- `Sp(D) = Exc_*(S^fin_*, D)`: the spectrum objects of `D`, a full sub-simplicial set of the
functors from pointed finite spaces to `D`.
See more: Lurie, Higher Algebra, §6.1.2, unnumbered (following Corollary 6.1.2.8).
Catalogue: qt-con-evaluation-functor-e-k-on-spectrum-objects. -/
noncomputable def excSpectrumObjects (D : SSet.{u + 1}) :
    ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj D).Subcomplex :=
  excZero _ D

/-- The evaluation functor `e_K : Sp(D) → D`, `X ↦ X(K)`, for a pointed finite space `K`.
See more: Lurie, Higher Algebra, §6.1.2, unnumbered (following Corollary 6.1.2.8).
Catalogue: qt-con-evaluation-functor-e-k-on-spectrum-objects. -/
noncomputable def spectrumEvaluation (D : SSet.{u + 1})
    (K : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (excSpectrumObjects.{u} D : SSet.{u + 1}) ⟶ D :=
  (excSpectrumObjects D).ι ≫ evalAt D K

end SSet
