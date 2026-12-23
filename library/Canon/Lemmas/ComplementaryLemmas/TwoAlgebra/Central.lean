/-
Products of modules over commutative algebras and over algebras with central homomorphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.OfHom

/-!
# Products of modules over commutative algebras

Let `A` and `B` be commutative algebras. The multiplication of `A` makes it a bimodule that
multiplies left `A`-modules. An algebra `N` with homomorphisms from `B` and `A` into its centre has
two bimodules by which modules over `B` and over `A` act on left `N`-modules.

## Main definitions

* `ComplementaryLemmas.TwoAlgebraCells.leftAct f`, `ComplementaryLemmas.TwoAlgebraCells.rightAct g`: the two
  bimodules of `N`; for `N = A` both are the multiplication of `A`.
* `ComplementaryLemmas.TwoAlgebraCells.leftAssoc`, `ComplementaryLemmas.TwoAlgebraCells.middleAssoc`,
  `ComplementaryLemmas.TwoAlgebraCells.rightAssoc`: their associators, which carry `1` to `1`.
* `ComplementaryLemmas.TwoAlgebraCells.leftOne`, `ComplementaryLemmas.TwoAlgebraCells.rightOne`: their unitors.
-/

universe u

open CategoryTheory Bicategory Morita Morita.Alg2
open scoped TensorProduct

namespace ComplementaryLemmas.TwoAlgebraCells

variable {k : Type u} [CommRing k]

section Pair

variable {X Y N : Type u} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y] [Ring N] [Algebra k N]

/-- The homomorphism `x ⊗ y ↦ f x * g y` of two homomorphisms with commuting images. -/
def pairHom (f : X →ₐ[k] N) (g : Y →ₐ[k] N) (h : ∀ x y, Commute (f x) (g y)) :
    ((tensorAssociator k).tensorObj (of k X) (of k Y)).carrier →ₐ[k] (of k N).carrier :=
  Algebra.TensorProduct.lift f g h

end Pair

/-- The unit of an algebra, as a homomorphism. -/
def unitHom (A : Alg2.{u} k) : (tensorUnit k).unit.carrier →ₐ[k] A.carrier :=
  Algebra.ofId k A.carrier

variable {A B N : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Ring N]
  [Algebra k N]

/-- The `(N, B ⊗ N)`-bimodule `N` of a homomorphism from `B` to the centre of `N`. -/
abbrev leftAct (f : B →ₐ[k] N) (hf : ∀ b n, Commute (f b) n) :
    of k N ⟶ (tensorAssociator k).tensorObj (of k B) (of k N) :=
  ofHom (pairHom f (AlgHom.id k N) hf)

/-- The `(N, N ⊗ A)`-bimodule `N` of a homomorphism from `A` to the centre of `N`. -/
abbrev rightAct (g : A →ₐ[k] N) (hg : ∀ a n, Commute (g a) n) :
    of k N ⟶ (tensorAssociator k).tensorObj (of k N) (of k A) :=
  ofHom (pairHom (AlgHom.id k N) g fun n a => (hg a n).symm)

/-- The identity maps a commutative algebra to its centre. -/
theorem commute_id (a b : A) : Commute (AlgHom.id k A a) b :=
  Commute.all a b

variable (k A) in
/-- The `(A, A ⊗ A)`-bimodule `A` of the multiplication of a commutative algebra. -/
abbrev mulCell : of k A ⟶ (tensorAssociator k).tensorObj (of k A) (of k A) :=
  leftAct (AlgHom.id k A) commute_id

variable (k A) in
/-- The left `A`-module `A`. -/
abbrev oneCell : of k A ⟶ (tensorUnit k).unit :=
  ofHom (unitHom (of k A))

variable (f : B →ₐ[k] N) (hf : ∀ b n, Commute (f b) n) (g : A →ₐ[k] N)
  (hg : ∀ a n, Commute (g a) n)

/-- The associator of the left action: it carries `1 ⊗ 1` to `1 ⊗ 1`. -/
def leftAssoc : leftAct f hf ≫ (tensorAssociator k).tensorHom (𝟙 (of k B)) (leftAct f hf) ≅
    leftAct f hf ≫ (tensorAssociator k).tensorHom (mulCell k B) (𝟙 (of k N)) ≫
      (tensorAssociator k).assocApp (of k B) (of k B) (of k N) :=
  assocCell _ _ _ _ <| AlgHom.toLinearMap_injective <| TensorProduct.ext <|
    LinearMap.ext fun (x : B) => TensorProduct.ext' fun (y : B) (z : N) => by
      show f x * (f y * z) = f (x * y) * z
      rw [map_mul, mul_assoc]

/-- The isomorphism by which the two actions commute: it carries `1 ⊗ 1` to `1 ⊗ 1`. -/
def middleAssoc : leftAct f hf ≫ (tensorAssociator k).tensorHom (𝟙 (of k B)) (rightAct g hg) ≅
    rightAct g hg ≫ (tensorAssociator k).tensorHom (leftAct f hf) (𝟙 (of k A)) ≫
      (tensorAssociator k).assocApp (of k B) (of k N) (of k A) :=
  assocCell _ _ _ _ <| AlgHom.toLinearMap_injective <| TensorProduct.ext <|
    LinearMap.ext fun (x : B) => TensorProduct.ext' fun (y : N) (z : A) =>
      (mul_assoc (f x) y (g z)).symm

/-- The associator of the right action: it carries `1 ⊗ 1` to `1 ⊗ 1`. -/
def rightAssoc : rightAct g hg ≫ (tensorAssociator k).tensorHom (𝟙 (of k N)) (mulCell k A) ≅
    rightAct g hg ≫ (tensorAssociator k).tensorHom (rightAct g hg) (𝟙 (of k A)) ≫
      (tensorAssociator k).assocApp (of k N) (of k A) (of k A) :=
  assocCell _ _ _ _ <| AlgHom.toLinearMap_injective <| TensorProduct.ext <|
    LinearMap.ext fun (x : N) => TensorProduct.ext' fun (y : A) (z : A) => by
      show x * g (y * z) = x * g y * g z
      rw [map_mul, mul_assoc]

/-- The unitor of the left action: it carries `1 ⊗ 1` to `1`. -/
def leftOne : leftAct f hf ≫ (tensorAssociator k).tensorHom (oneCell k B) (𝟙 (of k N)) ≫
    (tensorUnit k).lApp (of k N) ≅ 𝟙 (of k N) :=
  leftUnitCell _ _ <| AlgHom.ext fun (x : N) => by
    show f (algebraMap k B 1) * x = x
    rw [map_one, map_one, one_mul]

/-- The unitor of the right action: it carries `1 ⊗ 1` to `1`. -/
def rightOne : rightAct g hg ≫ (tensorAssociator k).tensorHom (𝟙 (of k N)) (oneCell k A) ≫
    (tensorUnit k).rApp (of k N) ≅ 𝟙 (of k N) :=
  rightUnitCell _ _ <| AlgHom.ext fun (x : N) => by
    show x * g (algebraMap k A 1) = x
    rw [map_one, map_one, mul_one]

instance preserves_leftAssoc : Preserves (leftAssoc f hf).hom :=
  preserves_assocCell _ _ _ _ _

instance preserves_middleAssoc : Preserves (middleAssoc f hf g hg).hom :=
  preserves_assocCell _ _ _ _ _

instance preserves_rightAssoc : Preserves (rightAssoc g hg).hom :=
  preserves_assocCell _ _ _ _ _

instance preserves_leftOne : Preserves (leftOne f hf).hom :=
  preserves_leftUnitCell _ _ _

instance preserves_rightOne : Preserves (rightOne g hg).hom :=
  preserves_rightUnitCell _ _ _

end ComplementaryLemmas.TwoAlgebraCells
