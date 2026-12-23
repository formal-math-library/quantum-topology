import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.CategoryTheory.Bicategory.Morita.MonoidalCore
import Canon.Lemmas.Bicategory.DualizableComponents

/-!
# Evaluation of symmetric monoidal homomorphisms at an object

For symmetric monoidal bicategories `B` and `M` and an object `x` of `B`, evaluation at `x` is a
homomorphism from the bicategory of symmetric monoidal homomorphisms `B → M` to `M`. If `x` is
fully dualizable, its values are fully dualizable objects, equivalences and invertible 2-cells, so
it takes values in the 2-groupoid of fully dualizable objects of `M`.

## Main definitions

* `CobordismLow.evaluation`: the homomorphism `SymBicat(B, M) → M` of evaluation at `x`.
* `CobordismLow.evaluationToCore`: for fully dualizable `x`, the same homomorphism into the core
  of the fully dualizable objects.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory CategoryTheory.Bicategory

namespace CobordismLow

variable (B : SymMonBicat.{w₁, v₁, u₁}) (M : SymMonBicat.{w, v, u}) (x : B.carrier)

/-- *Evaluation* at the object `x` of `B`: the homomorphism from the bicategory of symmetric
monoidal homomorphisms `B → M` to `M` that sends a homomorphism to its value at `x`, and a
transformation and a modification to their components at `x`. Its constraints are identities,
because identities, composites and whiskerings in the source are computed componentwise.

See more: pstragowski-dualizable-objects-bicategories p.116 -/
def evaluation : Pseudofunctor (SymmetricMonoidalHomomorphism B M) M.carrier where
  obj Z := Z.obj x
  map θ := θ.app x
  map₂ m := m.app x
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator θ θ' θ'' :=
    show (α_ (θ.app x) (θ'.app x) (θ''.app x)).hom =
      𝟙 ((θ.app x ≫ θ'.app x) ≫ θ''.app x) ≫ 𝟙 (θ.app x ≫ θ'.app x) ▷ θ''.app x ≫
        (α_ (θ.app x) (θ'.app x) (θ''.app x)).hom ≫ θ.app x ◁ 𝟙 (θ'.app x ≫ θ''.app x) ≫
        𝟙 (θ.app x ≫ θ'.app x ≫ θ''.app x) by simp
  map₂_left_unitor θ :=
    show (λ_ (θ.app x)).hom =
      𝟙 (𝟙 (_ : M.carrier) ≫ θ.app x) ≫ 𝟙 (𝟙 _) ▷ θ.app x ≫ (λ_ (θ.app x)).hom by simp
  map₂_right_unitor θ :=
    show (ρ_ (θ.app x)).hom =
      𝟙 (θ.app x ≫ 𝟙 (_ : M.carrier)) ≫ θ.app x ◁ 𝟙 (𝟙 _) ≫ (ρ_ (θ.app x)).hom by simp

/-- Evaluation at a fully dualizable object `x` as a homomorphism into the core `K` of the fully
dualizable objects of `M`: a homomorphism takes `x` to a fully dualizable object, and at `x` a
transformation has an equivalence and a modification an invertible 2-cell as component. Its cells
are the values of `CobordismLow.evaluation`, and its constraints are again identities.

See more: pstragowski-dualizable-objects-bicategories p.116
Convention: defined for every `B` and every fully dualizable `x` of it; that the positively framed point is fully dualizable is part of the theorem. -/
noncomputable def evaluationToCore (hx : B.monoidal.IsFullyDualizableObject x) :
    Pseudofunctor (SymmetricMonoidalHomomorphism B M) M.monoidal.CoreOfFullyDualizable where
  obj Z := ⟨⟨⟨(evaluation B M x).obj Z, Z.isFullyDualizableObject_obj hx⟩⟩⟩
  map θ := ⟨⟨InducedBicategory.mkHom ((evaluation B M x).map θ),
    let ⟨g, ⟨η⟩, ⟨ε⟩⟩ := SymmetricMonoidalTransformation.isEquivalence_app θ hx
    ⟨InducedBicategory.mkHom g, ⟨InducedBicategory.isoMk η⟩, ⟨InducedBicategory.isoMk ε⟩⟩⟩⟩
  map₂ m := CoreHom.mk
    (PredicateSubbicategory.isoMk (InducedBicategory.isoMk (@asIso _ _ _ _
      ((evaluation B M x).map₂ m)
      (SymmetricMonoidalTransformation.Modification.isIso_app m hx))))
  mapId _ := Core.isoMk (Iso.refl _)
  mapComp _ _ := Core.isoMk (Iso.refl _)
  map₂_id _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_id _))
  map₂_comp _ _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_comp _ _))
  map₂_whisker_left _ _ _ _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_whisker_left _ _))
  map₂_whisker_right _ _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_whisker_right _ _))
  map₂_associator _ _ _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_associator _ _ _))
  map₂_left_unitor _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_left_unitor _))
  map₂_right_unitor _ :=
    Pith.hom₂_ext _ (InducedBicategory.hom₂_ext ((evaluation B M x).map₂_right_unitor _))

end CobordismLow
