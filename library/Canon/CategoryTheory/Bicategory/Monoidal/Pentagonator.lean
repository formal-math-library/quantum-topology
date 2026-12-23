/-
The pentagonator of a tensor product with an associator, and the associahedron axiom.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Associator

/-!
# The pentagonator and the associahedron axiom

Let `T : M × M ⥤ᵖ M` be a tensor product on a bicategory with an associator `a`. The five
bracketings of a fourfold product are the vertices of a pentagon of associators, and a
pentagonator fills it; the fourteen bracketings of a fivefold product are the vertices of the
associahedron, whose faces are filled by a pentagonator and by the naturality 2-cells of `a`.

* `CategoryTheory.Pseudofunctor.Associator.Pentagonator a`: the pentagonators of `a`, the
  invertible modifications `π : (a ⊗ 1) ≫ a ≫ (1 ⊗ a) ⇒ a ≫ a`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor.Associator

variable {M : Type u} [Bicategory.{w, v} M] {T : M × M ⥤ᵖ M}

/-- A tensor product together with an associator for it. -/
abbrev toTensorAssociator (a : T.Associator) : TensorAssociator M := ⟨T, a.toEquivalence⟩

/-- The component `a_{A,B,C} : (A ⊗ B) ⊗ C ⟶ A ⊗ (B ⊗ C)` of an associator. -/
abbrev app (a : T.Associator) (A B C : M) : T.obj (T.obj (A, B), C) ⟶ T.obj (A, T.obj (B, C)) :=
  a.toTensorAssociator.assocApp A B C

/-- The pseudonaturality 2-cell `a_{f,g,h}` of an associator. -/
abbrev natIso (a : T.Associator) {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    T.map (T.map (f ×ₘ g) ×ₘ h) ≫ a.app A' B' C' ≅ a.app A B C ≫ T.map (f ×ₘ T.map (g ×ₘ h)) :=
  a.toTensorAssociator.assocNat f g h

/-- A **pentagonator** for an associator `a` of a tensor product `⊗ : M × M ⥤ᵖ M` on a
bicategory `M`: an invertible modification

`π : (A ⊗ a_{B,C,D}) ∘ a_{A,B⊗C,D} ∘ (a_{A,B,C} ⊗ D) ⇒ a_{A,B,C⊗D} ∘ a_{A⊗B,C,D}`

between the two composites of associators from `((A ⊗ B) ⊗ C) ⊗ D` to `A ⊗ (B ⊗ (C ⊗ D))`: the
one with three steps through `(A ⊗ (B ⊗ C)) ⊗ D` and `A ⊗ ((B ⊗ C) ⊗ D)`, and the one with two
steps through `(A ⊗ B) ⊗ (C ⊗ D)`. Both composites are pseudonatural in the objects `A`, `B`,
`C`, `D` of `M`.

The modification is given by its components `app A B C D`, invertible 2-cells of `M`, and the
law `naturality`: for 1-cells `f : A ⟶ A'`, `g : B ⟶ B'`, `h : C ⟶ C'`, `k : D ⟶ D'` the
components at the two quadruples of objects commute with the pseudonaturality 2-cells of the
two composites, which are pasted from those of `a` and the constraints of `⊗`. The pentagonator
of a monoidal bicategory is a pentagonator for its associator; it is part of the data.

Convention: composites are written in diagrammatic order, so the source of `app A B C D` is
`(a_{A,B,C} ⊗ 𝟙 D) ≫ a_{A,B⊗C,D} ≫ (𝟙 A ⊗ a_{B,C,D})` and its target is
`a_{A⊗B,C,D} ≫ a_{A,B,C⊗D}`.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.288
See more: schommer-pries-thesis-2d-extended-tqft p.298 -/
structure Pentagonator (a : T.Associator) where
  /-- The component `π_{A,B,C,D}`. -/
  app (A B C D : M) :
    T.map (a.app A B C ×ₘ 𝟙 D) ≫ a.app A (T.obj (B, C)) D ≫ T.map (𝟙 A ×ₘ a.app B C D) ≅
      a.app (T.obj (A, B)) C D ≫ a.app A B (T.obj (C, D))
  /-- The modification law. -/
  naturality {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D') :
    T.map (T.map (T.map (f ×ₘ g) ×ₘ h) ×ₘ k) ◁ (app A' B' C' D').hom ≫
        (a.toTensorAssociator.pentagonTargetNat f g h k).hom =
      (a.toTensorAssociator.pentagonSourceNat f g h k).hom ≫
        (app A B C D).hom ▷ T.map (f ×ₘ T.map (g ×ₘ T.map (h ×ₘ k)))

namespace Pentagonator

variable {a : T.Associator} (π : a.Pentagonator) (A B C D E : M)

variable (a) in
/-- The composite of six associators from `(((A ⊗ B) ⊗ C) ⊗ D) ⊗ E` to
`A ⊗ (B ⊗ (C ⊗ (D ⊗ E)))` through `((A ⊗ (B ⊗ C)) ⊗ D) ⊗ E`, `(A ⊗ ((B ⊗ C) ⊗ D)) ⊗ E`,
`(A ⊗ (B ⊗ (C ⊗ D))) ⊗ E`, `A ⊗ ((B ⊗ (C ⊗ D)) ⊗ E)` and `A ⊗ (B ⊗ ((C ⊗ D) ⊗ E))`. -/
abbrev longPath :
    T.obj (T.obj (T.obj (T.obj (A, B), C), D), E) ⟶
      T.obj (A, T.obj (B, T.obj (C, T.obj (D, E)))) :=
  (T.map (T.map (a.app A B C ×ₘ 𝟙 D) ×ₘ 𝟙 E) ≫ T.map (a.app A (T.obj (B, C)) D ×ₘ 𝟙 E) ≫
      T.map (T.map (𝟙 A ×ₘ a.app B C D) ×ₘ 𝟙 E)) ≫
    a.app A (T.obj (B, T.obj (C, D))) E ≫ T.map (𝟙 A ×ₘ a.app B (T.obj (C, D)) E) ≫
    T.map (𝟙 A ×ₘ T.map (𝟙 B ×ₘ a.app C D E))

variable (a) in
/-- The composite of three associators from `(((A ⊗ B) ⊗ C) ⊗ D) ⊗ E` to
`A ⊗ (B ⊗ (C ⊗ (D ⊗ E)))` through `((A ⊗ B) ⊗ C) ⊗ (D ⊗ E)` and `(A ⊗ B) ⊗ (C ⊗ (D ⊗ E))`. -/
abbrev shortPath :
    T.obj (T.obj (T.obj (T.obj (A, B), C), D), E) ⟶
      T.obj (A, T.obj (B, T.obj (C, T.obj (D, E)))) :=
  (a.app (T.obj (T.obj (A, B), C)) D E ≫ a.app (T.obj (A, B)) C (T.obj (D, E))) ≫
    a.app A B (T.obj (C, T.obj (D, E)))

/-- The pasting (SM1.a) of one half of the boundary of the associahedron: two naturality
2-cells of the associator and the instances `A ⊗ π_{B,C,D,E}`, `π_{A,B⊗C,D,E}` and
`π_{A,B,C,D⊗E}` of the pentagonator. -/
def sm1a : longPath a A B C D E ⟶ shortPath a A B C D E :=
  𝟙 _ ⊗≫
    (T.map (T.map (a.app A B C ×ₘ 𝟙 D) ×ₘ 𝟙 E) ≫ T.map (a.app A (T.obj (B, C)) D ×ₘ 𝟙 E)) ◁
      (a.natIso (𝟙 A) (a.app B C D) (𝟙 E)).hom ▷
      (T.map (𝟙 A ×ₘ a.app B (T.obj (C, D)) E) ≫ T.map (𝟙 A ×ₘ T.map (𝟙 B ×ₘ a.app C D E))) ⊗≫
    (T.map (T.map (a.app A B C ×ₘ 𝟙 D) ×ₘ 𝟙 E) ≫ T.map (a.app A (T.obj (B, C)) D ×ₘ 𝟙 E) ≫
        a.app A (T.obj (T.obj (B, C), D)) E) ◁
      (a.toTensorAssociator.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C D E)).hom ⊗≫
    T.map (T.map (a.app A B C ×ₘ 𝟙 D) ×ₘ 𝟙 E) ◁ (π.app A (T.obj (B, C)) D E).hom ▷
      T.map (𝟙 A ×ₘ a.app B C (T.obj (D, E))) ⊗≫
    ((a.natIso (a.app A B C) (𝟙 D) (𝟙 E)).hom ≫
        a.app (T.obj (T.obj (A, B), C)) D E ◁
          (a.toTensorAssociator.tensorHomIso (Iso.refl (a.app A B C))
            (a.toTensorAssociator.tensorIdIso D E)).hom) ▷
      (a.app A (T.obj (B, C)) (T.obj (D, E)) ≫ T.map (𝟙 A ×ₘ a.app B C (T.obj (D, E)))) ⊗≫
    a.app (T.obj (T.obj (A, B), C)) D E ◁ (π.app A B C (T.obj (D, E))).hom ⊗≫
    𝟙 _

/-- The pasting (SM1.b) of the other half of the boundary of the associahedron: the instances
`π_{A,B,C,D} ⊗ E`, `π_{A,B,C⊗D,E}` and `π_{A⊗B,C,D,E}` of the pentagonator and one naturality
2-cell of the associator. -/
def sm1b : longPath a A B C D E ⟶ shortPath a A B C D E :=
  (a.toTensorAssociator.tensorIso3 (π.app A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E)))).hom ▷
      (a.app A (T.obj (B, T.obj (C, D))) E ≫ T.map (𝟙 A ×ₘ a.app B (T.obj (C, D)) E) ≫
        T.map (𝟙 A ×ₘ T.map (𝟙 B ×ₘ a.app C D E))) ⊗≫
    T.map (a.app (T.obj (A, B)) C D ×ₘ 𝟙 E) ◁ (π.app A B (T.obj (C, D)) E).hom ▷
      T.map (𝟙 A ×ₘ T.map (𝟙 B ×ₘ a.app C D E)) ⊗≫
    T.map (a.app (T.obj (A, B)) C D ×ₘ 𝟙 E) ◁ a.app (T.obj (A, B)) (T.obj (C, D)) E ◁
      ((a.natIso (𝟙 A) (𝟙 B) (a.app C D E)).inv ≫
        (a.toTensorAssociator.tensorHomIso (a.toTensorAssociator.tensorIdIso A B)
          (Iso.refl (a.app C D E))).hom ▷ a.app A B (T.obj (C, T.obj (D, E)))) ⊗≫
    (π.app (T.obj (A, B)) C D E).hom ▷ a.app A B (T.obj (C, T.obj (D, E)))

end Pentagonator




end CategoryTheory.Pseudofunctor.Associator
