/-
The monoidal unit of a monoidal bicategory with all its coherence data.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# The monoidal unit of a monoidal bicategory

The unit object `I` of a monoidal bicategory comes with data in dimensions 1, 2 and 3 that record
how `I` is cancelled from a tensor product: the two unitors, the three 2-unitors, and four
equations, one for each position of `I` among four objects.

* `CategoryTheory.Bicategory.TensorUnit S π`: a unit object with its unitors, 2-unitors and
  the four unit equations, for a tensor product with associator `S` and pentagonator `π`.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

namespace TwoUnitors

variable {S : TensorAssociator M} {U : TensorUnit S}

open TensorAssociator TensorUnit in
/-- The unit equation for the objects `I, B, C, D`: the two pastings from
`((l_B ⊗ C) ⊗ D) ≫ a_{B,C,D}` to `(a_{I,B,C} ⊗ D) ≫ a_{I,BC,D} ≫ (I ⊗ a_{B,C,D}) ≫ l_{B(CD)}`
agree.  One consists of `λ_{B,C} ⊗ D`, then `λ_{BC,D}`, then the inverse of the naturality square
of `l` at `a_{B,C,D}`; the other of the naturality square of `a` at `(l_B, 1, 1)`, then
`λ_{B,CD}`, then the inverse of `π_{I,B,C,D}`. -/
def UnitPrism₁ (ν : TwoUnitors U) (π : Pentagonator S) : Prop :=
  ∀ B C D : M,
    (tensorator S.tensor (S.assocApp U.unit B C) (U.lApp (S.tensorObj B C)) (𝟙 D) (𝟙 D) ≪≫
          S.tensorHomIso (ν.lambda B C).symm (λ_ (𝟙 D))).inv ▷ S.assocApp B C D ⊗≫
      S.tensorHom (S.assocApp U.unit B C) (𝟙 D) ◁ (ν.lambda (S.tensorObj B C) D).hom ▷
        S.assocApp B C D ⊗≫
      (S.tensorHom (S.assocApp U.unit B C) (𝟙 D) ≫ S.assocApp U.unit (S.tensorObj B C) D) ◁
        (U.lNat (S.assocApp B C D)).inv ⊗≫
      𝟙 (S.tensorHom (S.assocApp U.unit B C) (𝟙 D) ≫ S.assocApp U.unit (S.tensorObj B C) D ≫
        S.tensorHom (𝟙 U.unit) (S.assocApp B C D) ≫ U.lApp (S.tensorObj B (S.tensorObj C D))) =
    (S.assocNat (U.lApp B) (𝟙 C) (𝟙 D)).hom ⊗≫
      S.assocApp (S.tensorObj U.unit B) C D ◁
        ((S.tensorHomIso (Iso.refl (U.lApp B)) (S.tensorIdIso C D)).hom ≫
          (ν.lambda B (S.tensorObj C D)).hom) ⊗≫
      (π.app U.unit B C D).inv ▷ U.lApp (S.tensorObj B (S.tensorObj C D)) ⊗≫
      𝟙 (S.tensorHom (S.assocApp U.unit B C) (𝟙 D) ≫ S.assocApp U.unit (S.tensorObj B C) D ≫
        S.tensorHom (𝟙 U.unit) (S.assocApp B C D) ≫ U.lApp (S.tensorObj B (S.tensorObj C D)))

open TensorAssociator TensorUnit in
/-- The unit equation for the objects `A, B, C, I`: the two pastings from
`r_{(AB)C} ≫ a_{A,B,C}` to `(a_{A,B,C} ⊗ I) ≫ a_{A,BC,I} ≫ (A ⊗ a_{B,C,I}) ≫ (A ⊗ (B ⊗ r_C))`
agree.  One consists of the inverse of the naturality square of `r` at `a_{A,B,C}`, then
`ρ_{A,BC}`, then `A ⊗ ρ_{B,C}`; the other of `ρ_{AB,C}`, then the naturality square of `a` at
`(1, 1, r_C)`, then the inverse of `π_{A,B,C,I}`. -/
def UnitPrism₄ (ν : TwoUnitors U) (π : Pentagonator S) : Prop :=
  ∀ A B C : M,
    (U.rNat (S.assocApp A B C)).inv ⊗≫
      S.tensorHom (S.assocApp A B C) (𝟙 U.unit) ◁ (ν.rho A (S.tensorObj B C)).hom ⊗≫
      (S.tensorHom (S.assocApp A B C) (𝟙 U.unit) ≫ S.assocApp A (S.tensorObj B C) U.unit) ◁
        (tensorator S.tensor (𝟙 A) (𝟙 A) (S.assocApp B C U.unit)
            (S.tensorHom (𝟙 B) (U.rApp C)) ≪≫
          S.tensorHomIso (λ_ (𝟙 A)) (ν.rho B C).symm).inv ⊗≫
      𝟙 (S.tensorHom (S.assocApp A B C) (𝟙 U.unit) ≫ S.assocApp A (S.tensorObj B C) U.unit ≫
        S.tensorHom (𝟙 A) (S.assocApp B C U.unit) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (U.rApp C))) =
    (ν.rho (S.tensorObj A B) C).hom ▷ S.assocApp A B C ⊗≫
      S.assocApp (S.tensorObj A B) C U.unit ◁
        ((S.tensorHomIso (S.tensorIdIso A B).symm (Iso.refl (U.rApp C))).hom ▷ S.assocApp A B C ≫
          (S.assocNat (𝟙 A) (𝟙 B) (U.rApp C)).hom) ⊗≫
      (π.app A B C U.unit).inv ▷ S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (U.rApp C)) ⊗≫
      𝟙 (S.tensorHom (S.assocApp A B C) (𝟙 U.unit) ≫ S.assocApp A (S.tensorObj B C) U.unit ≫
        S.tensorHom (𝟙 A) (S.assocApp B C U.unit) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (U.rApp C)))

end TwoUnitors

/-- The **monoidal unit** of a bicategory `M` with tensor product `⊗`, associator `a` (the data
`S`) and pentagonator `π`: a distinguished object `I` of `M` together with its coherence data in
dimensions 1, 2 and 3, which record how `I` is cancelled from a tensor product.

* In dimension 1, the two unitors `l_A : I ⊗ A ⟶ A` and `r_A : A ⊗ I ⟶ A`, adjoint equivalences
  that are pseudonatural in `A`.
* In dimension 2, the three 2-unitors, invertible modifications in the objects `A`, `B` with
  components `λ_{A,B} : l_A ⊗ B ⇒ l_{A ⊗ B} ∘ a_{I,A,B}`,
  `μ_{A,B} : r_A ⊗ B ⇒ (A ⊗ l_B) ∘ a_{A,I,B}` and `ρ_{A,B} : r_{A ⊗ B} ⇒ (A ⊗ r_B) ∘ a_{A,B,I}`.
* In dimension 3, four equations between pasted composites of these cells, of `π` and of
  pseudonaturality 2-morphisms, one for each position of `I` among four objects: `unitPrism₁`
  for `I, B, C, D`, `unitPrism₂` for `A, I, C, D`, `unitPrism₃` for `A, B, I, D` and `unitPrism₄`
  for `A, B, C, I`.

Convention: the pentagonator is not required here to satisfy the associahedron axiom, so all four equations are fields; `unitPrism₂`, `unitPrism₃`, `unitPrism₁`, `unitPrism₄` are the source's (SM2.i)–(SM2.iv), the first two written with the inverse components of `λ`, `μ`, `ρ`.

See more: schommer-pries-thesis-2d-extended-tqft p.299
See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.300 -/
structure TensorUnit (S : TensorAssociator M) (π : Pentagonator S) extends
    CategoryTheory.TensorUnit S where
  /-- The 2-unitors `λ`, `μ`, `ρ`. -/
  twoUnitors : TwoUnitors toTensorUnit
  /-- The unit equation for the objects `I, B, C, D`. -/
  unitPrism₁ : twoUnitors.UnitPrism₁ π
  /-- The unit equation for the objects `A, I, C, D`. -/
  unitPrism₂ : twoUnitors.UnitPrism₂ π
  /-- The unit equation for the objects `A, B, I, D`. -/
  unitPrism₃ : twoUnitors.UnitPrism₃ π
  /-- The unit equation for the objects `A, B, C, I`. -/
  unitPrism₄ : twoUnitors.UnitPrism₄ π

end CategoryTheory.Bicategory
