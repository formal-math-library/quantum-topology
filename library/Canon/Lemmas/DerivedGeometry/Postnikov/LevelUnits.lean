import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelHomology

/-!
# Levels of the families of Postnikov cones and of their squares

Every level of the family of Postnikov towers and of the families of their squares is connective,
receives the algebra by a map bijective on `H₀` and keeps flat maps flat.  So it carries Čech
conerves of étale coverings to such conerves.

## Main definitions and results

* `DerivedGeometry.levelUnit`: the maps to the levels from one to the apex.
* `DerivedGeometry.towerUnit`, `DerivedGeometry.squareUnit`: the maps to the apexes.
* `DerivedGeometry.isPushout_towerUnit`, `DerivedGeometry.isPushout_squareUnit`,
  `DerivedGeometry.isFlatMap_towerCones`, `DerivedGeometry.isFlatMap_squareCones`.
-/

universe u

open CategoryTheory Limits CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DGQuotient SquareZeroIdeals

variable {k : Type u} [CommRing k]

/-- A quotient of a connective algebra is connective. -/
theorem DGQuotient.commQuotient_connective {A : CommDGAlgCat.{u} k}
    {I : TwoSidedIdeal A.obj.carrier} (h : IsDGIdeal A.obj I) (hA : ∀ i < 0, A.obj.deg i = ⊥)
    (i : ℤ) (hi : i < 0) : (commQuotient h).obj.deg i = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun q hq => by
    obtain ⟨x, hx, rfl⟩ := exists_commQuotientMap_eq hq
    rw [eq_zero_of_connective hA hi hx, map_zero]

variable {J : Type} [SmallCategory J] {S₀ : StrictSemifree k}
  {C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k)}

/-- A map to the apex of a family of cones gives one to every level. -/
def levelUnit (η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star) (l : WithInitial J) :
    underInclusion S₀ ⟶ C.flip.obj l :=
  η ≫ C.flip.map (WithInitial.starInitial.to l)

variable (S₀)

/-- The family of Postnikov cones under `S₀`. -/
abbrev towerFamily : Under S₀ ⥤ (WithInitial ℕᵒᵖ ⥤ CommDGAlgCat.{u} k) :=
  Under.forget S₀ ⋙ towerCones

/-- The family of the cones of the squares of step `n` under `S₀`. -/
abbrev squareFamily (n : ℕ) : Under S₀ ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) :=
  Under.forget S₀ ⋙ squareCones n

/-- The identity to the apex of the tower. -/
def towerUnit : underInclusion S₀ ⟶ (towerFamily S₀).flip.obj WithInitial.star where
  app c := 𝟙 c.right.obj
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The map to the apex of the square of step `n`. -/
def squareUnit (n : ℕ) : underInclusion S₀ ⟶ (squareFamily S₀ n).flip.obj WithInitial.star where
  app c := postnikovMap c.right.deg_eq_bot (n + 1)
  naturality _ _ f := (postnikovMap_postnikovNat _ _ f.right.hom (n + 1)).symm

/-- The levels of the tower are connective. -/
theorem towerFamily_connective (l : WithInitial ℕᵒᵖ) (c : Under S₀) :
    ∀ i < 0, (((towerFamily S₀).flip.obj l).obj c).obj.deg i = ⊥ := by
  match l with
  | WithInitial.star => exact c.right.deg_eq_bot
  | WithInitial.of m => exact fun i hi => postnikov_connective _ m.unop i hi

/-- The maps to the levels of the tower are bijective on `H₀`. -/
theorem bijective_towerUnit (l : WithInitial ℕᵒᵖ) (c : Under S₀) :
    Function.Bijective (homologyZeroMap ((levelUnit (towerUnit S₀) l).app c)) := by
  match l with
  | WithInitial.star =>
    show Function.Bijective (homologyZeroMap (𝟙 c.right.obj ≫ 𝟙 c.right.obj))
    rw [Category.id_comp]
    exact bijective_homologyZeroMap_of_isHomologyBijective (isHomologyBijective_id _)
  | WithInitial.of m =>
    show Function.Bijective (homologyZeroMap (𝟙 c.right.obj ≫ postnikovMap _ m.unop))
    rw [Category.id_comp]
    exact bijective_homologyZeroMap_postnikovMap c.right.deg_eq_bot m.unop

/-- The levels of the tower keep flat maps flat. -/
theorem isFlatMap_towerCones (l : WithInitial ℕᵒᵖ) {c c' : Under S₀} (f : c ⟶ c')
    (hf : IsFlatMap f.right.hom) : IsFlatMap (((towerFamily S₀).flip.obj l).map f) := by
  match l with
  | WithInitial.star => exact hf
  | WithInitial.of m => exact isFlatMap_postnikovNat _ _ f.right.hom m.unop hf

/-- The levels of a square are connective. -/
theorem squareFamily_connective (n : ℕ) (l : WithInitial WalkingCospan) (c : Under S₀) :
    ∀ i < 0, (((squareFamily S₀ n).flip.obj l).obj c).obj.deg i = ⊥ := by
  have h := fun i hi => postnikov_connective c.right.deg_eq_bot (n + 1) i hi
  match l with
  | WithInitial.star => exact h
  | WithInitial.of WalkingCospan.left => exact cover_connective _ h
  | WithInitial.of WalkingCospan.right => exact commQuotient_connective _ h
  | WithInitial.of WalkingCospan.one => exact commQuotient_connective _ (cover_connective _ h)

/-- The maps to the levels of a square are bijective on `H₀`. -/
theorem bijective_squareUnit (n : ℕ) (l : WithInitial WalkingCospan) (c : Under S₀) :
    Function.Bijective (homologyZeroMap ((levelUnit (squareUnit S₀ n) l).app c)) := by
  let hA := c.right.deg_eq_bot
  let S := postnikovSquareZero hA n
  match l with
  | WithInitial.star =>
    show Function.Bijective (homologyZeroMap (postnikovMap hA (n + 1) ≫ 𝟙 _))
    rw [Category.comp_id]
    exact bijective_homologyZeroMap_postnikovMap hA (n + 1)
  | WithInitial.of WalkingCospan.left =>
    show Function.Bijective (homologyZeroMap (postnikovMap hA (n + 1) ≫ S.incl))
    have e : (postnikovMap hA (n + 1) ≫ S.incl) ≫ S.toQuot ≫ postnikovForget hA n =
        postnikovMap hA n := by
      rw [Category.assoc, S.incl_toQuot_assoc, commQuotientMap_postnikovForget, postnikovMap_step]
    have hb := bijective_homologyZeroMap_of_isHomologyBijective
      (isHomologyBijective_toQuot_forget hA n)
    refine (Function.Bijective.of_comp_iff' hb _).1 ?_
    rw [← RingHom.coe_comp, ← homologyZeroMap_comp]
    rw [e]
    exact bijective_homologyZeroMap_postnikovMap hA n
  | WithInitial.of WalkingCospan.right => exact bijective_homologyZeroMap_annMap hA n
  | WithInitial.of WalkingCospan.one =>
    show Function.Bijective (homologyZeroMap (postnikovMap hA (n + 1) ≫ S.incl ≫ S.toBase))
    have e : postnikovMap hA (n + 1) ≫ S.incl ≫ S.toBase = baseMap hA n :=
      (congrArg (postnikovMap hA (n + 1) ≫ ·) S.incl_toBase).trans (Category.assoc _ _ _).symm
    rw [e]
    exact bijective_homologyZeroMap_baseMap hA n

/-- The levels of a square keep flat maps flat. -/
theorem isFlatMap_squareCones (n : ℕ) (l : WithInitial WalkingCospan) {c c' : Under S₀}
    (f : c ⟶ c') (hf : IsFlatMap f.right.hom) :
    IsFlatMap (((squareFamily S₀ n).flip.obj l).map f) := by
  match l with
  | WithInitial.star => exact isFlatMap_postnikovNat _ _ f.right.hom (n + 1) hf
  | WithInitial.of WalkingCospan.left => exact isFlatMap_coverNat _ _ f.right.hom n hf
  | WithInitial.of WalkingCospan.right => exact isFlatMap_quotientNat_ann _ _ f.right.hom n hf
  | WithInitial.of WalkingCospan.one => exact isFlatMap_baseNat _ _ f.right.hom n hf


/-- The levels of the tower send flat maps to pushouts on `H₀`. -/
theorem isPushout_towerUnit (l : WithInitial ℕᵒᵖ) {c c' : Under S₀} (f : c ⟶ c') :
    IsPushout (zeroRingMap ((levelUnit (towerUnit S₀) l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap (((towerFamily S₀).flip.obj l).map f))
      (zeroRingMap ((levelUnit (towerUnit S₀) l).app c')) :=
  CellExtension.isPushout_zeroRingMap_of_bijective
    ((levelUnit (towerUnit S₀) l).naturality f).symm (bijective_towerUnit S₀ l c)
    (bijective_towerUnit S₀ l c')

/-- The levels of a square send flat maps to pushouts on `H₀`. -/
theorem isPushout_squareUnit (n : ℕ) (l : WithInitial WalkingCospan) {c c' : Under S₀}
    (f : c ⟶ c') :
    IsPushout (zeroRingMap ((levelUnit (squareUnit S₀ n) l).app c)) (zeroRingMap f.right.hom)
      (zeroRingMap (((squareFamily S₀ n).flip.obj l).map f))
      (zeroRingMap ((levelUnit (squareUnit S₀ n) l).app c')) :=
  CellExtension.isPushout_zeroRingMap_of_bijective
    ((levelUnit (squareUnit S₀ n) l).naturality f).symm (bijective_squareUnit S₀ n l c)
    (bijective_squareUnit S₀ n l c')

end DerivedGeometry

end
