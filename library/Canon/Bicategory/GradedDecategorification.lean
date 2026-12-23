/-
The split Grothendieck category of a graded bicategory, linear over Laurent polynomials.
-/
import Canon.Bicategory.Decategorification
import Canon.Bicategory.Shifted
import Canon.Lemmas.Bicategory.Decategorification
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Center.Linear

/-!
# Decategorification of a graded additive 2-category

For a graded locally preadditive bicategory `B`, the split Grothendieck category of the
bicategory `Shifted B` of shifted 1-morphisms is linear over the ring `ℤ[T;T⁻¹]` of Laurent
polynomials: the variable `T` acts by the grading shift, `T • [f{t}, e] = [f{t + 1}, e]`.

* `CategoryTheory.Bicategory.SplitGrothendieck.laurentToCenter`: the ring homomorphism from
  the Laurent polynomials to the centre of the split Grothendieck category.
* `CategoryTheory.Bicategory.SplitGrothendieck.laurentLinear`: the linear structure.
* `CategoryTheory.Bicategory.SplitGrothendieck.classOfShiftedIdem`: the class `[f{t}, e]`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace SplitGrothendieck

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The ring homomorphism from the Laurent polynomials with integer coefficients to the
centre of the split Grothendieck category of the bicategory of shifted 1-morphisms of a
graded bicategory `B`.  It sends the variable `T` to the central element whose component at
an object `a` is the class of the identity 1-morphism of `a` shifted by one; composing with
this class shifts the grading by one. -/
noncomputable def laurentToCenter :
    LaurentPolynomial ℤ →+* CatCenter (SplitGrothendieck (Shifted B)) :=
  (AddMonoidAlgebra.lift ℤ (CatCenter (SplitGrothendieck (Shifted B))) ℤ
    ((Units.coeHom _).comp (zpowersHom _ (shiftCenter B)))).toRingHom

/-- The split Grothendieck category of the bicategory of shifted 1-morphisms of a graded
bicategory `B` is linear over the Laurent polynomials with integer coefficients.  A Laurent
polynomial acts on a morphism by composition with its image under the ring homomorphism
`laurentToCenter` to the centre; the variable `T` goes to the classes of the identity
1-morphisms shifted by one, so it acts by the grading shift by one, `T • [f{t}, e] =
[f{t + 1}, e]`, and composition is bilinear.

See more: khovanov-lauda-iii p.42
See more: khovanov-lauda-iii p.43
See more: rouquier-2-kac-moody p.46 -/
@[instance_reducible]
noncomputable def laurentLinear : Linear (LaurentPolynomial ℤ) (SplitGrothendieck (Shifted B)) :=
  Linear.ofRingMorphism (laurentToCenter B)

noncomputable instance instLinearLaurent :
    Linear (LaurentPolynomial ℤ) (SplitGrothendieck (Shifted B)) :=
  laurentLinear B

variable {B}

/-- The class `[f{t}, e]` in the split Grothendieck category of the bicategory of shifted
1-morphisms: the class of the 1-morphism `f` of `B` with grading shift `t` and an idempotent
2-endomorphism `e` of `f` of degree zero.

See more: khovanov-lauda-iii p.42 -/
noncomputable def classOfShiftedIdem {a b : B} (f : a ⟶ b) (t : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) :
    (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b) :=
  classOfIdem (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b))
    ⟨e, Grading.mem_of_eq (sub_self t).symm hdeg⟩ (Subtype.ext he)

end SplitGrothendieck

end CategoryTheory.Bicategory
