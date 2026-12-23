import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.CupMap
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLane.OmegaInfinity

/-!
# Cup products in the homotopy category of spaces

The cup product `K(A, d) × K(B, e) → K(D, d + e)` of a pairing, as a morphism of the homotopy
category of the infinity-category of spaces, where `K(A, d)` is `Ω^∞` of the abelian group `A` in
cohomological degree `-d`.  It is natural in the three abelian groups and determines the pairing.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.cup`: the cup product, with `cup_compr₂`, `cup_compl₂` and
  `cup_injective`.
-/

universe w

open CategoryTheory Limits Simplicial MonoidalCategory InfinityCat
open InfinityCat.SpacesProduct (edgeOfHom homotopyHom_edgeOfHom_comp map_app_vertexOf tensor)
open DerivedGeometry (homotopyHom_edgeOfHom_eq_iff)

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

variable {X X' Y Y' Z Z' : InfinityCat.Kan.{0}}

/-- The class of a map out of a product of Kan complexes. -/
def prodClass (f : X.obj ⊗ Y.obj ⟶ Z.obj) :
    productFunctor.obj (homotopyObj (CoherentNerve.vertexOf X),
      homotopyObj (CoherentNerve.vertexOf Y)) ⟶ homotopyObj (CoherentNerve.vertexOf Z) :=
  eqToHom (congrArg homotopyObj (map_app_vertexOf X Y)) ≫ mapClass (X := tensor X Y) f

/-- The class of a composite with a map of Kan complexes. -/
theorem prodClass_comp (f : X.obj ⊗ Y.obj ⟶ Z.obj) (g : Z.obj ⟶ Z'.obj) :
    prodClass (f ≫ g) = prodClass f ≫ mapClass g := by
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact (homotopyHom_edgeOfHom_comp _ _).symm

/-- The product of the classes of two maps is the class of their product. -/
theorem productFunctor_map_comp (f : X.obj ⟶ X'.obj) (g : Y.obj ⟶ Y'.obj)
    (h : X'.obj ⊗ Y'.obj ⟶ Z.obj) :
    productFunctor.map (Prod.mkHom (mapClass f) (mapClass g)) ≫ prodClass h =
      prodClass ((f ⊗ₘ g) ≫ h) := by
  have h₁ : productFunctor.map (Prod.mkHom (mapClass f) (mapClass g)) ≫
      eqToHom (congrArg homotopyObj (map_app_vertexOf X' Y')) =
      eqToHom (congrArg homotopyObj (map_app_vertexOf X Y)) ≫
        mapClass (X := tensor X Y) (Y := tensor X' Y') (f ⊗ₘ g) :=
    (congrArg (· ≫ _) (productFunctor_map_mapClass f g)).trans
      (homotopyHom_comp_eqToHom (map_app_vertexOf X Y) (map_app_vertexOf X' Y') (productEdge f g)
        (edgeOfHom _) rfl)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact homotopyHom_edgeOfHom_comp _ _

/-! ### The cup product of the simplicial sets of cocycles -/

variable {A A' B B' D D' : AddCommGrpCat.{0}}

/-- The class of the cup product of the simplicial sets of cocycles. -/
def cupClass (β : A →+ B →+ D) (d e : ℕ) :
    productFunctor.obj (homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted A d))),
      homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted B e)))) ⟶
        homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted D (d + e)))) :=
  prodClass (X := spaceKan (shifted A d)) (Y := spaceKan (shifted B e))
    (Z := spaceKan (shifted D (d + e))) (cupMap β d e)

/-- The class of the cup product is natural in the target of the pairing. -/
theorem cupClass_compr₂ (β : A →+ B →+ D) (g : D ⟶ D') (d e : ℕ) :
    cupClass (β.compr₂ g.hom) d e = cupClass β d e ≫
      mapClass (X := spaceKan (shifted D (d + e))) (Y := spaceKan (shifted D' (d + e)))
        (space.map (shiftedMap g (d + e))) := by
  rw [cupClass, cupMap_compr₂]
  exact prodClass_comp (X := spaceKan (shifted A d)) (Y := spaceKan (shifted B e))
    (Z := spaceKan (shifted D (d + e))) (Z' := spaceKan (shifted D' (d + e))) _ _

/-- The class of the cup product is natural in the two factors. -/
theorem cupClass_compl₂ (β : A →+ B →+ D) (a : A' ⟶ A) (b : B' ⟶ B) (d e : ℕ) :
    cupClass ((β.comp a.hom).compl₂ b.hom) d e =
      productFunctor.map (Prod.mkHom
        (mapClass (X := spaceKan (shifted A' d)) (Y := spaceKan (shifted A d))
          (space.map (shiftedMap a d)))
        (mapClass (X := spaceKan (shifted B' e)) (Y := spaceKan (shifted B e))
          (space.map (shiftedMap b e)))) ≫ cupClass β d e := by
  rw [cupClass, cupMap_compl₂]
  exact (productFunctor_map_comp (X := spaceKan (shifted A' d)) (Y := spaceKan (shifted B' e))
    (X' := spaceKan (shifted A d)) (Y' := spaceKan (shifted B e))
    (Z := spaceKan (shifted D (d + e))) _ _ _).symm

/-- The homotopy class of the cup product determines the pairing. -/
theorem cupClass_injective (β β' : A →+ B →+ D) (d e : ℕ)
    (h : cupClass β d e = cupClass β' d e) : β = β' := by
  have h' := (cancel_epi (eqToIso (congrArg homotopyObj
    (map_app_vertexOf (spaceKan (shifted A d)) (spaceKan (shifted B e))))).hom).1 h
  obtain ⟨H⟩ := (homotopyHom_edgeOfHom_eq_iff _ _).1 h'
  exact eq_of_homotopy_cupMap H

/-! ### The cup product of the spaces of the derived category -/

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- The abelian group `A` in cohomological degree `-d`, in the derived category. -/
abbrev derivedShifted (A : AddCommGrpCat.{0}) (d : ℕ) : DerivedCategory AddCommGrpCat.{0} :=
  (DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).obj A

/-- The space of the abelian group `A` in cohomological degree `-d` is the simplicial set of
`d`-cocycles. -/
def shiftedIso (A : AddCommGrpCat.{0}) (d : ℕ) :
    homotopyObj (CoherentNerve.vertexOf (omegaInfinity (derivedShifted A d))) ≅
      homotopyObj (CoherentNerve.vertexOf (spaceKan (shifted A d))) where
  hom := spaceHom (J := shifted A d) (representativeIso (derivedShifted A d)).hom
  inv := spaceHom (I := shifted A d) (representativeIso (derivedShifted A d)).inv
  hom_inv_id := (spaceHom_comp _ _).symm.trans
    ((congrArg spaceHom (representativeIso (derivedShifted A d)).hom_inv_id).trans (spaceHom_id _))
  inv_hom_id := (spaceHom_comp _ _).symm.trans
    ((congrArg spaceHom (representativeIso (derivedShifted A d)).inv_hom_id).trans (spaceHom_id _))

/-- The identification with the simplicial set of cocycles is natural in the abelian group. -/
theorem omegaHom_comp_shiftedIso_hom (a : A ⟶ A') (d : ℕ) :
    omegaHom ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).map a) ≫
        (shiftedIso A' d).hom =
      (shiftedIso A d).hom ≫
        mapClass (X := spaceKan (shifted A d)) (Y := spaceKan (shifted A' d))
          (space.map (shiftedMap a d)) := by
  refine (spaceHom_comp _ _).symm.trans (Eq.trans (congrArg spaceHom ?_)
    ((spaceHom_comp _ _).trans (congrArg (_ ≫ ·) (spaceHom_Q_map (shiftedMap a d)))))
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)

/-- The identification with the simplicial set of cocycles is natural in the abelian group. -/
theorem shiftedIso_inv_comp_omegaHom (a : A ⟶ A') (d : ℕ) :
    (shiftedIso A d).inv ≫
        omegaHom ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).map a) =
      mapClass (X := spaceKan (shifted A d)) (Y := spaceKan (shifted A' d))
        (space.map (shiftedMap a d)) ≫ (shiftedIso A' d).inv :=
  (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 (omegaHom_comp_shiftedIso_hom a d)).trans
    (Category.assoc _ _ _))

/-- The cup product `K(A, d) × K(B, e) → K(D, d + e)` of a pairing. -/
def cup (β : A →+ B →+ D) (d e : ℕ) :
    productFunctor.obj (homotopyObj (CoherentNerve.vertexOf (omegaInfinity (derivedShifted A d))),
      homotopyObj (CoherentNerve.vertexOf (omegaInfinity (derivedShifted B e)))) ⟶
        homotopyObj (CoherentNerve.vertexOf (omegaInfinity (derivedShifted D (d + e)))) :=
  productFunctor.map (Prod.mkHom (shiftedIso A d).hom (shiftedIso B e).hom) ≫
    cupClass β d e ≫ (shiftedIso D (d + e)).inv

/-- The cup product is natural in the target of the pairing. -/
theorem cup_compr₂ (β : A →+ B →+ D) (g : D ⟶ D') (d e : ℕ) :
    cup (β.compr₂ g.hom) d e = cup β d e ≫
      omegaHom ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-((d + e : ℕ) : ℤ))).map g) := by
  rw [cup, cup, cupClass_compr₂]
  simp only [Category.assoc]
  rw [shiftedIso_inv_comp_omegaHom]

/-- The cup product is natural in the two factors. -/
theorem cup_compl₂ (β : A →+ B →+ D) (a : A' ⟶ A) (b : B' ⟶ B) (d e : ℕ) :
    cup ((β.comp a.hom).compl₂ b.hom) d e =
      productFunctor.map (Prod.mkHom
        (omegaHom ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(d : ℤ))).map a))
        (omegaHom ((DerivedCategory.singleFunctor AddCommGrpCat.{0} (-(e : ℤ))).map b))) ≫
        cup β d e := by
  rw [cup, cup, cupClass_compl₂]
  simp only [← Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (fun f => (productFunctor.map f ≫ _) ≫ _) ?_
  exact Prod.ext (omegaHom_comp_shiftedIso_hom a d).symm (omegaHom_comp_shiftedIso_hom b e).symm

/-- The cup product determines the pairing. -/
theorem cup_injective (β β' : A →+ B →+ D) (d e : ℕ) (h : cup β d e = cup β' d e) : β = β' := by
  have h₁ := (cancel_epi (productFunctor.mapIso
    (Iso.prod (shiftedIso A d) (shiftedIso B e))).hom).1 h
  exact cupClass_injective β β' d e ((cancel_mono (shiftedIso D (d + e)).inv).1 h₁)

end ComplementaryLemmas.EilenbergMacLane
