/-
The category of split Grothendieck groups of the 2-Kac–Moody algebra of a root datum.
-/
import Canon.Bicategory.Decategorification
import Canon.KacMoody.Grading
import Canon.KacMoody.RootDatumAlgebra

/-!
# The category `[A^i_{≤1}]` of the 2-Kac–Moody algebra of a root datum

Rouquier decategorifies the 2-Kac–Moody algebra `A = A(𝔤)` of a root datum to a category
written `[A^i_{≤1}]`.  It has the weights as objects.  A morphism from `λ` to `μ` is an element
of the split Grothendieck group of the category of 1-morphisms of `A` from `λ` to `μ`, once
formal finite direct sums and images of idempotents have been adjoined to it, and morphisms are
composed by composing 1-morphisms.  The divided powers `Eₛ^{(r)} 1_λ` and `Fₛ^{(r)} 1_λ` live in
the completed categories, so they have classes in `[A^i_{≤1}]`; these are `KacMoody.A.divClass`
for the simple roots and the pairings with the simple coroots of the root datum.

## Main definitions

* `Matrix.RootDatumOfType.grothendieckCategory D k Q`: the category `[A^i_{≤1}]` of the
  2-Kac–Moody algebra of the root datum `D` over `k` with the parameters `Q`.
* `Matrix.RootDatumOfType.grothendieckCategory.obj D k Q lam`: the object of a weight.
* `Matrix.RootDatumOfType.grothendieckCategory.wordClass D k Q w lam mu hw`: the class of the
  1-morphism from `lam` to `mu` given by a word in the letters `Eₛ` and `Fₛ`.
-/

universe u v w

open CategoryTheory

namespace Matrix.RootDatumOfType

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]

/-- Horizontal composition of 2-morphisms of the 2-Kac–Moody algebra is additive in each
variable. -/
instance twoKacMoodyAlgebra.locallyPreadditive (D : C.RootDatumOfType X Y) (k : Type w)
    [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) :
    Bicategory.LocallyPreadditive (D.twoKacMoodyAlgebra k Q) :=
  KacMoody.A.locallyPreadditive k D.root D.corootPairing Q

open Bicategory in
/-- The category `[A^i_{≤1}]` of Rouquier for a root datum `D = (X, Y, ⟨-, -⟩, αₛ, αₛ^∨)` of
type `C`, a commutative ring `k` and a matrix `Q` of polynomials in two variables over `k`: the
decategorification of the 2-Kac–Moody algebra `A = A(𝔤)` of `D` over `k` with the parameters
`Q`, a preadditive category.

Its objects are the weights `λ ∈ X`, each standing for the object `λ` of `A`.  The morphisms
from `λ` to `μ` are the elements of the split Grothendieck group of the idempotent completion
of the additive category of 1-morphisms of `A` from `λ` to `μ`, so that every 1-morphism `f`
from `λ` to `μ`, and every direct summand of `f` cut out by an idempotent 2-endomorphism, has a
class there, and the class of a direct sum is the sum of the classes.  Composition is induced by
the composition of the 1-morphisms of `A`: the class of `f` followed by the class of `g` is the
class of the composite of `f` and `g`, and the identity of `λ` is the class of the identity
1-morphism `1_λ`.

It is the split Grothendieck category `CategoryTheory.Bicategory.SplitGrothendieck.category` of
the 2-category `D.twoKacMoodyAlgebra k Q`.  The value is the type of the objects bundled with
the category structure and with the abelian group structures on the morphisms, for which
composition is biadditive.

See more: standard textbooks
See more: rouquier-2-kac-moody p.46
Convention: formal finite direct sums are adjoined to the 1-morphisms before the images of idempotents, the source's categories of 1-arrows being additive; `x ≫ y` is `x` first, the class of the source's product `y x`; `C` and `Q` are as general as for `twoKacMoodyAlgebra`. -/
noncomputable def grothendieckCategory (D : C.RootDatumOfType X Y) (k : Type w) [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) :
    Bundled fun 𝒦 : Type v => (_ : Category.{max 1 u v w} 𝒦) ×' Preadditive 𝒦 :=
  ⟨SplitGrothendieck (D.twoKacMoodyAlgebra k Q), SplitGrothendieck.category _,
    SplitGrothendieck.instPreadditive _⟩

namespace grothendieckCategory

variable (D : C.RootDatumOfType X Y) (k : Type w) [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The category structure of `[A^i_{≤1}]`: morphisms are composed by composing 1-morphisms of
the 2-Kac–Moody algebra and taking classes. -/
noncomputable instance category : Category (D.grothendieckCategory k Q) :=
  (D.grothendieckCategory k Q).str.1

/-- The morphisms of `[A^i_{≤1}]` between two weights form an abelian group, a split
Grothendieck group, and composition is biadditive. -/
noncomputable instance preadditive : Preadditive (D.grothendieckCategory k Q) :=
  (D.grothendieckCategory k Q).str.2

/-- The weight `λ` as an object of the category `[A^i_{≤1}]`. -/
def obj (lam : X) : D.grothendieckCategory k Q :=
  Bicategory.SplitGrothendieck.mk (PresentedBicategory.mk lam)

/-- The class in `[A^i_{≤1}]` of the 1-morphism of the 2-Kac–Moody algebra from the weight `λ`
to the weight `μ` given by a word `w` in the letters `Eₛ = (1, s)` and `Fₛ = (-1, s)` that
carries `λ` to `μ`; the last letter of the word acts first. -/
noncomputable def wordClass (w : List (KacMoody.Letter I)) (lam mu : X)
    (hw : PresentedBicategory.wordAct (KacMoody.act D.root) w lam = mu) :
    obj D k Q lam ⟶ obj D k Q mu :=
  Bicategory.SplitGrothendieck.classOf (PresentedBicategory.homMk w hw)

end grothendieckCategory

end Matrix.RootDatumOfType
