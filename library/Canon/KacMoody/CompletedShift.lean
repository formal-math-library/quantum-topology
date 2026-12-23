/-
The grading shifts of the categories of 1-morphisms of the completed Kac–Moody 2-category.
-/
import Canon.Bicategory.Shifted
import Canon.KacMoody.Grading
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The shifts `x ↦ x{t}` of the completed categories `U̇(λ, μ)`

A 1-morphism from `λ` to `μ` of the Karoubi envelope `U̇` of Khovanov and Lauda is a formal
finite direct sum of shifted 1-morphisms of `U` together with an idempotent matrix of 2-morphisms
of degree zero on it. Such an object is shifted by translating each summand, the matrix being
left as it is.

* `KacMoody.U.completedShift`: the functor `x ↦ x{t}` on `U̇(λ, μ)`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The grading shift `x ↦ x{t}` of the category `U̇(lam, mu)` of 1-morphisms from `lam` to `mu`
of the completed 2-category, that is, of the idempotent completion of the formal finite direct
sums of shifted 1-morphisms: the extension to images of idempotents of the translation by `t`
of every summand. It sends `f{s}` to `f{s + t}` and does not change 2-morphisms.

See more: khovanov-lauda-iii p.39
Convention: `t` is added to the shift of every summand, so that a 2-morphism `x{t} ⟶ y` of degree zero is one `x ⟶ y` of degree `t` in (3.50); stated over any commutative ring and for every homogeneous `Q` with zero diagonal, the source's case being included. -/
noncomputable def completedShift (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (lam mu : X) (t : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    Idempotents.Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu))) ⥤
      Idempotents.Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu))) :=
  letI := grading k α h Q c C hα hQ0 hQ
  letI T : ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (obj k α h Q c mu)) ⥤ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu)) :=
    { obj := fun f => Shifted.Hom.mk f.hom (f.shift + t)
      map := fun η => ⟨η.1, Grading.mem_of_eq (by ring) η.2⟩ }
  haveI : T.Additive := ⟨Subtype.ext rfl⟩
  (Idempotents.functorExtension₂ _ _).obj T.mapMat_

end KacMoody.U
