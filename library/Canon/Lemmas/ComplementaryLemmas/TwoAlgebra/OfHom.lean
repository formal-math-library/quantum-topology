/-
Bimodules of homomorphisms of algebras in the Morita bicategory.
-/
import Canon.Lemmas.Morita.Coherence
import Canon.Morita.HomBimodule

/-!
# Bimodules of homomorphisms of algebras

A homomorphism `h : B → A` of algebras makes `A` an `(A, B)`-bimodule. In the Morita bicategory the
identities, the composites and the tensor products of such bimodules, and the associativity and unit
equivalences, are again of this form, by isomorphisms that carry `1` to `1`.

## Main definitions

* `ComplementaryLemmas.TwoAlgebraCells.ofHom h`: the bimodule of `h`, marked by `1`.
* `ComplementaryLemmas.TwoAlgebraCells.ofHomComp`, `ComplementaryLemmas.TwoAlgebraCells.ofHomTensor`: composites
  and tensor products.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule
open scoped TensorProduct

namespace ComplementaryLemmas.TwoAlgebraCells

variable {k : Type u} [CommRing k] {A B C A' B' : Alg2.{u} k}

/-- The bimodule `A_h` of a homomorphism `h : B → A`, as a 1-cell from `A` to `B`. -/
def ofHom (h : B.carrier →ₐ[k] A.carrier) : A ⟶ B :=
  BimoduleCat.ofAlgHom h

instance based_ofHom (h : B.carrier →ₐ[k] A.carrier) : Based (ofHom h) :=
  ⟨(1 : A.carrier)⟩

instance cyclic_ofHom (h : B.carrier →ₐ[k] A.carrier) : Cyclic (ofHom h) :=
  ⟨fun (y : A.carrier) => ⟨y, mul_one y⟩⟩

/-- The bimodules of equal homomorphisms are isomorphic. -/
def ofHomCongr {h h' : B.carrier →ₐ[k] A.carrier} (e : h = h') : ofHom h ≅ ofHom h' :=
  BimoduleCat.isoMk (LinearEquiv.refl k A.carrier) ⟨fun _ _ => rfl, fun b x => by
    subst e
    rfl⟩

instance preserves_ofHomCongr {h h' : B.carrier →ₐ[k] A.carrier} (e : h = h') :
    Preserves (ofHomCongr e).hom :=
  ⟨rfl⟩

/-- The identity 1-cell is the bimodule of the identity. -/
def idOfHom (A : Alg2.{u} k) : 𝟙 A ≅ ofHom (AlgHom.id k A.carrier) :=
  BimoduleCat.isoMk (LinearEquiv.refl k A.carrier) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

instance preserves_idOfHom (A : Alg2.{u} k) : Preserves (idOfHom A).hom :=
  ⟨rfl⟩

/-- The composite of the bimodules of two homomorphisms is the bimodule of their composite. -/
def ofHomComp (h : B.carrier →ₐ[k] A.carrier) (h' : C.carrier →ₐ[k] B.carrier) :
    ofHom h ≫ ofHom h' ≅ ofHom (h.comp h') :=
  BimoduleCat.isoMk (Tensor.rid (ofHom h).str)
    (Tensor.isHom_of_tmul
      (fun a (x : A.carrier) (y : B.carrier) => mul_assoc a x (h y))
      fun c (x : A.carrier) (y : B.carrier) => by
        show x * h (y * h' c.unop) = x * h y * h (h' c.unop)
        rw [map_mul, mul_assoc])

instance preserves_ofHomComp (h : B.carrier →ₐ[k] A.carrier) (h' : C.carrier →ₐ[k] B.carrier) :
    Preserves (ofHomComp h h').hom :=
  ⟨show (1 : A.carrier) * h (1 : B.carrier) = 1 by rw [map_one, mul_one]⟩

/-- The tensor product of two homomorphisms of algebras. -/
def mapHom (h : B.carrier →ₐ[k] A.carrier) (h' : B'.carrier →ₐ[k] A'.carrier) :
    ((tensorAssociator k).tensorObj B B').carrier →ₐ[k]
      ((tensorAssociator k).tensorObj A A').carrier :=
  Algebra.TensorProduct.map h h'

/-- The tensor product of the bimodules of two homomorphisms is the bimodule of their tensor
product. -/
def ofHomTensor (h : B.carrier →ₐ[k] A.carrier) (h' : B'.carrier →ₐ[k] A'.carrier) :
    (tensorAssociator k).tensorHom (ofHom h) (ofHom h') ≅ ofHom (mapHom h h') :=
  BimoduleCat.isoMk (LinearEquiv.refl k (A.carrier ⊗[k] A'.carrier))
    (isHom_of_tmul
      (fun (a : A.carrier) (a' : A'.carrier) =>
        TensorProduct.ext' fun (x : A.carrier) (x' : A'.carrier) => by
          show (a * x) ⊗ₜ[k] (a' * x') = (a ⊗ₜ[k] a') * (x ⊗ₜ[k] x')
          exact (Algebra.TensorProduct.tmul_mul_tmul a x a' x').symm)
      fun (b : B.carrier) (b' : B'.carrier) =>
        TensorProduct.ext' fun (x : A.carrier) (x' : A'.carrier) => by
          show (x * h b) ⊗ₜ[k] (x' * h' b') = (x ⊗ₜ[k] x') * (h b ⊗ₜ[k] h' b')
          exact (Algebra.TensorProduct.tmul_mul_tmul x (h b) x' (h' b')).symm)

instance preserves_ofHomTensor (h : B.carrier →ₐ[k] A.carrier) (h' : B'.carrier →ₐ[k] A'.carrier) :
    Preserves (ofHomTensor h h').hom :=
  ⟨rfl⟩

/-- The homomorphism from `A ⊗ (B ⊗ C)` to `(A ⊗ B) ⊗ C`. -/
def assocHom (A B C : Alg2.{u} k) :
    ((tensorAssociator k).tensorObj A ((tensorAssociator k).tensorObj B C)).carrier →ₐ[k]
      ((tensorAssociator k).tensorObj ((tensorAssociator k).tensorObj A B) C).carrier :=
  (Algebra.TensorProduct.assoc k k k A.carrier B.carrier C.carrier).symm.toAlgHom

/-- The associativity equivalence is the bimodule of a homomorphism. -/
def assocOfHom (A B C : Alg2.{u} k) :
    (tensorAssociator k).assocApp A B C ≅ ofHom (assocHom A B C) :=
  Iso.refl _

instance preserves_assocOfHom (A B C : Alg2.{u} k) : Preserves (assocOfHom A B C).hom :=
  ⟨rfl⟩

/-- The homomorphism from `A` to `k ⊗ A`. -/
def leftHom (A : Alg2.{u} k) :
    A.carrier →ₐ[k] ((tensorAssociator k).tensorObj (tensorUnit k).unit A).carrier :=
  (Algebra.TensorProduct.lid k A.carrier).symm.toAlgHom

/-- The left unit equivalence is the bimodule of a homomorphism. -/
def leftOfHom (A : Alg2.{u} k) : (tensorUnit k).lApp A ≅ ofHom (leftHom A) :=
  Iso.refl _

instance preserves_leftOfHom (A : Alg2.{u} k) : Preserves (leftOfHom A).hom :=
  ⟨rfl⟩

/-- The homomorphism from `A` to `A ⊗ k`. -/
def rightHom (A : Alg2.{u} k) :
    A.carrier →ₐ[k] ((tensorAssociator k).tensorObj A (tensorUnit k).unit).carrier :=
  (Algebra.TensorProduct.rid k k A.carrier).symm.toAlgHom

/-- The right unit equivalence is the bimodule of a homomorphism. -/
def rightOfHom (A : Alg2.{u} k) : (tensorUnit k).rApp A ≅ ofHom (rightHom A) :=
  Iso.refl _

instance preserves_rightOfHom (A : Alg2.{u} k) : Preserves (rightOfHom A).hom :=
  ⟨rfl⟩

/-! ### Products of modules over commutative algebras -/

variable {X Y Z P Q T : Alg2.{u} k}

/-- The two bracketings of a product of three factors are isomorphic when the homomorphisms are
associative. -/
def assocCell (xy : ((tensorAssociator k).tensorObj X Y).carrier →ₐ[k] P.carrier)
    (yz : ((tensorAssociator k).tensorObj Y Z).carrier →ₐ[k] Q.carrier)
    (xy_z : ((tensorAssociator k).tensorObj P Z).carrier →ₐ[k] T.carrier)
    (x_yz : ((tensorAssociator k).tensorObj X Q).carrier →ₐ[k] T.carrier)
    (h : x_yz.comp (mapHom (AlgHom.id k X.carrier) yz) =
      xy_z.comp ((mapHom xy (AlgHom.id k Z.carrier)).comp (assocHom X Y Z))) :
    ofHom x_yz ≫ (tensorAssociator k).tensorHom (𝟙 X) (ofHom yz) ≅
      ofHom xy_z ≫ (tensorAssociator k).tensorHom (ofHom xy) (𝟙 Z) ≫
        (tensorAssociator k).assocApp X Y Z :=
  whiskerLeftIso _ ((tensorAssociator k).tensorHomIso (idOfHom X) (Iso.refl (ofHom yz)) ≪≫
      ofHomTensor _ _) ≪≫ ofHomComp _ _ ≪≫ ofHomCongr h ≪≫ (ofHomComp _ _).symm ≪≫
    whiskerLeftIso _ ((ofHomComp _ _).symm ≪≫ whiskerRightIso ((ofHomTensor _ _).symm ≪≫
      (tensorAssociator k).tensorHomIso (Iso.refl (ofHom xy)) (idOfHom Z).symm) _ ≪≫
      whiskerLeftIso _ (assocOfHom X Y Z).symm)

instance preserves_assocCell (xy : ((tensorAssociator k).tensorObj X Y).carrier →ₐ[k] P.carrier)
    (yz : ((tensorAssociator k).tensorObj Y Z).carrier →ₐ[k] Q.carrier)
    (xy_z : ((tensorAssociator k).tensorObj P Z).carrier →ₐ[k] T.carrier)
    (x_yz : ((tensorAssociator k).tensorObj X Q).carrier →ₐ[k] T.carrier) (h) :
    Preserves (assocCell xy yz xy_z x_yz h).hom := by
  unfold assocCell
  infer_instance

/-- The bimodule of `e : k → Y` is neutral for an action of `Y` on `Z` from the left when `e` is. -/
def leftUnitCell (e : (tensorUnit k).unit.carrier →ₐ[k] Y.carrier)
    (yz : ((tensorAssociator k).tensorObj Y Z).carrier →ₐ[k] Z.carrier)
    (h : yz.comp ((mapHom e (AlgHom.id k Z.carrier)).comp (leftHom Z)) = AlgHom.id k Z.carrier) :
    ofHom yz ≫ (tensorAssociator k).tensorHom (ofHom e) (𝟙 Z) ≫ (tensorUnit k).lApp Z ≅ 𝟙 Z :=
  whiskerLeftIso _ (whiskerRightIso ((tensorAssociator k).tensorHomIso (Iso.refl (ofHom e))
      (idOfHom Z) ≪≫ ofHomTensor _ _) _ ≪≫ whiskerLeftIso _ (leftOfHom Z) ≪≫ ofHomComp _ _) ≪≫
    ofHomComp _ _ ≪≫ ofHomCongr h ≪≫ (idOfHom Z).symm

instance preserves_leftUnitCell (e : (tensorUnit k).unit.carrier →ₐ[k] Y.carrier)
    (yz : ((tensorAssociator k).tensorObj Y Z).carrier →ₐ[k] Z.carrier) (h) :
    Preserves (leftUnitCell e yz h).hom := by
  unfold leftUnitCell
  infer_instance

/-- The bimodule of `e : k → Y` is neutral for an action of `Y` on `X` from the right when `e`
is. -/
def rightUnitCell (e : (tensorUnit k).unit.carrier →ₐ[k] Y.carrier)
    (xy : ((tensorAssociator k).tensorObj X Y).carrier →ₐ[k] X.carrier)
    (h : xy.comp ((mapHom (AlgHom.id k X.carrier) e).comp (rightHom X)) = AlgHom.id k X.carrier) :
    ofHom xy ≫ (tensorAssociator k).tensorHom (𝟙 X) (ofHom e) ≫ (tensorUnit k).rApp X ≅ 𝟙 X :=
  whiskerLeftIso _ (whiskerRightIso ((tensorAssociator k).tensorHomIso (idOfHom X)
      (Iso.refl (ofHom e)) ≪≫ ofHomTensor _ _) _ ≪≫ whiskerLeftIso _ (rightOfHom X) ≪≫
      ofHomComp _ _) ≪≫ ofHomComp _ _ ≪≫ ofHomCongr h ≪≫ (idOfHom X).symm

instance preserves_rightUnitCell (e : (tensorUnit k).unit.carrier →ₐ[k] Y.carrier)
    (xy : ((tensorAssociator k).tensorObj X Y).carrier →ₐ[k] X.carrier) (h) :
    Preserves (rightUnitCell e xy h).hom := by
  unfold rightUnitCell
  infer_instance

end ComplementaryLemmas.TwoAlgebraCells
