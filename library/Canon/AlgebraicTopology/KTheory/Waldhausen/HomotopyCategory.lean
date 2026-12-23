import Canon.AlgebraicTopology.KTheory.Waldhausen.Basic
import Canon.AlgebraicTopology.KTheory.Waldhausen.Cylinder
import Mathlib.CategoryTheory.Localization.Construction

universe v u

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]

/-- The functor `MOR V → MOR V`, `(f : A → B) ↦ (i₁ ∪ i₂ : A ∪ B → Tf)`, of a functor
`T : MOR V → V` with natural face maps `i₁ : A → Tf` and `i₂ : B → Tf`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Ullmann, Controlled Algebra for Simplicial Rings and Algebraic K-theory, arXiv:1401.7852,
§6.2, (Cyl 1)–(Cyl 2); Lemma 6.4.2 (cylinder axiom) (cf. [71, 1.6]).
Catalogue: ht-def-cylinder-functor-waldhausen. -/
@[simps]
noncomputable def cylinderEnds (T : Arrow C ⥤ C) (i₁ : Arrow.leftFunc ⟶ T)
    (i₂ : Arrow.rightFunc ⟶ T) : Arrow C ⥤ Arrow C where
  obj f := Arrow.mk (coprod.desc (i₁.app f) (i₂.app f))
  map {f g} φ := Arrow.homMk (coprod.map (Arrow.leftFunc.map φ) (Arrow.rightFunc.map φ))
    (T.map φ) (by
      apply coprod.hom_ext <;> simp only [Arrow.mk_hom, coprod.inl_map_assoc, coprod.inl_desc,
        coprod.inl_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc,
        NatTrans.naturality])
  map_id f := Arrow.hom_ext _ _ (by
      change coprod.map (Arrow.leftFunc.map (𝟙 f)) (Arrow.rightFunc.map (𝟙 f)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact coprod.map_id_id) (T.map_id f)
  map_comp φ ψ := Arrow.hom_ext _ _ (by
      change coprod.map (Arrow.leftFunc.map (φ ≫ ψ)) (Arrow.rightFunc.map (φ ≫ ψ)) =
        coprod.map _ _ ≫ coprod.map _ _
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      exact (coprod.map_map _ _ _ _).symm) (T.map_comp φ ψ)

variable (C) [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] [HasZeroObject C]

/-- A cylinder functor on a Waldhausen category `V`: a functor `T : MOR V → V` with natural face
maps `i₁ : A → Tf`, `i₂ : B → Tf` and collapse `p : Tf → B` (for `f : A → B`) such that
`p ∘ i₁ = f` and `p ∘ i₂ = 1`, and (i) `i₁ ∪ i₂ : A ∪ B → Tf` is a w-cofibration; (ii)
`f ↦ (A ∪ B ↣ Tf)` is an exact functor, together with a normalisation condition under which
`p` and `i₂` are the identity (here: `i₂` is only required to be an isomorphism there).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Ullmann, Controlled Algebra for Simplicial Rings and Algebraic K-theory, arXiv:1401.7852,
§6.2, (Cyl 1)–(Cyl 2); Lemma 6.4.2 (cylinder axiom) (cf. [71, 1.6]).
Catalogue: ht-def-cylinder-functor-waldhausen. -/
structure CylinderFunctor where
  /-- the cylinder `Tf` of `f : A → B` -/
  T : Arrow C ⥤ C
  /-- the first face map `i₁ : A → Tf` -/
  i₁ : Arrow.leftFunc ⟶ T
  /-- the second face map `i₂ : B → Tf` -/
  i₂ : Arrow.rightFunc ⟶ T
  /-- the collapse map `p : Tf → B` -/
  p : T ⟶ Arrow.rightFunc
  i₁_p : ∀ f : Arrow C, i₁.app f ≫ p.app f = f.hom
  i₂_p : ∀ f : Arrow C, i₂.app f ≫ p.app f = 𝟙 f.right
  /-- (i) `i₁ ∪ i₂ : A ∪ B → Tf` is a w-cofibration -/
  cofibration_ends : ∀ f : Arrow C, cofibrations C ((cylinderEnds T i₁ i₂).obj f).hom
  /-- (ii) `MOR V → CMOR V` preserves w-cofibrations -/
  map_cofibrations ⦃f g : Arrow C⦄ (φ : f ⟶ g) : (cofibrations C).arrow φ →
    cofibrations (CofibrationArrow C)
      ((ObjectProperty.lift (fun a : Arrow C ↦ cofibrations C a.hom) (cylinderEnds T i₁ i₂)
        cofibration_ends).map φ)
  /-- (ii) `MOR V → CMOR V` preserves weak equivalences -/
  map_weakEquivalences ⦃f g : Arrow C⦄ (φ : f ⟶ g) : (weakEquivalences C).arrow φ →
    weakEquivalences (CofibrationArrow C)
      ((ObjectProperty.lift (fun a : Arrow C ↦ cofibrations C a.hom) (cylinderEnds T i₁ i₂)
        cofibration_ends).map φ)
  /-- (ii) `MOR V → CMOR V` sends zero objects to zero objects -/
  isZero_obj ⦃f : Arrow C⦄ : IsZero f →
    IsZero ((ObjectProperty.lift (fun a : Arrow C ↦ cofibrations C a.hom) (cylinderEnds T i₁ i₂)
        cofibration_ends).obj f)
  /-- (ii) `MOR V → CMOR V` preserves pushouts along w-cofibrations -/
  isPushout_map {a b b' q : Arrow C} {ι : a ⟶ b} {φ : a ⟶ b'} {u : b ⟶ q} {u' : b' ⟶ q}
    (sq : IsPushout φ ι u' u) (hι : (cofibrations C).arrow ι) :
    letI F := ObjectProperty.lift (fun a : Arrow C ↦ cofibrations C a.hom) (cylinderEnds T i₁ i₂)
        cofibration_ends
    IsPushout (F.map φ) (F.map ι) (F.map u') (F.map u)
  /-- (iii) `T(* → B) = B` with `i₂` (hence `p`) the identity, up to isomorphism -/
  isIso_i₂_zero : ∀ B : C, IsIso (i₂.app (Arrow.mk ((isZero_zero C).to_ B)))

namespace CylinderFunctor

variable {C} (T : CylinderFunctor C)

/-- The cylinder axiom: the collapse map `p : Tf → B` is a weak equivalence for every `f`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Ullmann, Controlled Algebra for Simplicial Rings and Algebraic K-theory, arXiv:1401.7852,
§6.2, (Cyl 1)–(Cyl 2); Lemma 6.4.2 (cylinder axiom) (cf. [71, 1.6]).
Catalogue: ht-def-cylinder-functor-waldhausen. -/
def CylinderAxiom : Prop :=
  ∀ f : Arrow C, weakEquivalences C (T.p.app f)

/-- The restriction of `T` to identity arrows, `IX = T(1_X)`, with `i₁, i₂, p` restricted: the
cylinder data from which EKMM build cylinder objects and homotopies.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Ullmann, Controlled Algebra for Simplicial Rings and Algebraic K-theory, arXiv:1401.7852,
§6.2, (Cyl 1)–(Cyl 2); Lemma 6.4.2 (cylinder axiom).
Catalogue: ht-def-cylinder-functor-waldhausen. -/
@[simps]
def toCylinderData : CylinderData C where
  I := { obj X := T.T.obj (Arrow.mk (𝟙 X))
         map f := T.T.map (Arrow.homMk f f)
         map_id X := by rw [← T.T.map_id]; rfl
         map_comp f g := by rw [← T.T.map_comp]; rfl }
  i₁ := { app X := T.i₁.app (Arrow.mk (𝟙 X))
          naturality _ _ f :=
            T.i₁.naturality (Arrow.homMk f f : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _)) }
  i₂ := { app X := T.i₂.app (Arrow.mk (𝟙 X))
          naturality _ _ f :=
            T.i₂.naturality (Arrow.homMk f f : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _)) }
  p := { app X := T.p.app (Arrow.mk (𝟙 X))
         naturality _ _ f :=
           T.p.naturality (Arrow.homMk f f : Arrow.mk (𝟙 _) ⟶ Arrow.mk (𝟙 _)) }
  i₁_p X := T.i₁_p (Arrow.mk (𝟙 X))
  i₂_p X := T.i₂_p (Arrow.mk (𝟙 X))

end CylinderFunctor

/-- The homotopy equivalences for cylinder data: maps `f : X ⟶ Y` with a homotopy inverse
`g : Y ⟶ X`, `g ∘ f ≃ 1` and `f ∘ g ≃ 1` (homotopy through generalized cylinder objects).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Miller, Lectures on Algebraic Topology, Definition 5.5; Lurie, Kerodon, Definition 3.1.6.1.
Catalogue: ht-def-homotopy-equivalence.
Catalogue: ht-def-waldhausen-homotopy-category-wh-category. -/
def CylinderData.homotopyEquivalences {D : Type u} [Category.{v} D] (c : CylinderData D) :
    MorphismProperty D :=
  fun X Y f ↦ ∃ g : Y ⟶ X, c.Homotopic (f ≫ g) (𝟙 X) ∧ c.Homotopic (g ≫ f) (𝟙 Y)

variable {C}

/-- A WH category (category with w-cofibrations and homotopy equivalences): a saturated
Waldhausen category with a cylinder functor satisfying the cylinder axiom, whose weak
equivalences are exactly the homotopy equivalences.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Miller, Lectures on Algebraic Topology, Definition 5.5; Lurie, Kerodon, Definition 3.1.6.1.
Catalogue: ht-def-waldhausen-homotopy-category-wh-category. -/
class IsWaldhausenHomotopyCategory (T : CylinderFunctor C) : Prop
    extends IsSaturatedWaldhausenCategory C where
  /-- the cylinder axiom -/
  cylinderAxiom : T.CylinderAxiom
  /-- the weak equivalences are exactly the homotopy equivalences -/
  weakEquivalences_eq : weakEquivalences C = T.toCylinderData.homotopyEquivalences

namespace CylinderFunctor

variable (T : CylinderFunctor C)

/-- The derived category of a WH category: formally invert the homotopy equivalences (Mathlib's
localization `MorphismProperty.Localization`).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Blumberg–Mandell, Algebraic K-theory and abstract homotopy theory, arXiv:0708.0206, §1.
Catalogue: ht-def-derived-category-localization-at-the-equivalences. -/
abbrev DerivedCategory [IsWaldhausenHomotopyCategory T] :=
  T.toCylinderData.homotopyEquivalences.Localization

/-- The localization functor `C ⥤ DerivedCategory`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VI.
See more: Blumberg–Mandell, Algebraic K-theory and abstract homotopy theory, arXiv:0708.0206, §1.
Catalogue: ht-def-derived-category-localization-at-the-equivalences. -/
def toDerivedCategory [IsWaldhausenHomotopyCategory T] : C ⥤ T.DerivedCategory :=
  MorphismProperty.Q _

end CylinderFunctor

end HomotopicalAlgebra
