/-
The monoidal structure of the oriented bordism bicategory, as natural families of squares.
-/
import Canon.Lemmas.Bordism.Oriented.NaturalSquares
import Canon.Lemmas.Bordism.Oriented.TightSum
import Canon.Lemmas.Bicategory.Companions.Monoidal

/-!
# Associativity and units of the bordism bicategory

The empty manifold is a unit for disjoint unions, and disjoint unions are associative: the
canonical diffeomorphisms of manifolds and of bordisms are inverse natural families of squares,
canonical on companions, which satisfy the pentagon and triangle equations.

## Main definitions

* `Oriented.CobBicat.assocFamily m`, `leftUnitFamily m`, `rightUnitFamily m`: the three
  families of diffeomorphisms.
* `Oriented.CobBicat.monoidalCompanions m`: the data of the monoidal bicategory.
-/

open scoped ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace Oriented

noncomputable section

open BordismB BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X X' Y Y' Z Z' : CobBicat m}

/-- A disjoint union of mapping cylinders followed by a mapping cylinder is one mapping
cylinder. -/
theorem sum_comp_ofDiffeo {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    {k : BordismB (X.sum X') (Y.sum Y')} {η : f ⟶ f'} {θ : g ⟶ g'} (p : CollarDiffeo f f')
    (p' : CollarDiffeo g g') (hη : η = (mapCyl p).hom) (hθ : θ = (mapCyl p').hom)
    (q : CollarDiffeo (BordismB.sum f' g') k) :
    Class.vcomp (Class.sum η θ) (Class.ofDiffeo q) = Class.ofDiffeo ((p.sum p').trans q) := by
  subst hη hθ
  exact (congrArg (fun c => Class.vcomp c (Class.ofDiffeo q)) (Class.sum_ofDiffeo p p')).trans
    (Class.vcomp_ofDiffeo _ _)

/-- The comparison of an identity with a left bracketing of identities. -/
def leftAssocIdDiffeo (X : (CobBicat m × CobBicat m) × CobBicat m) :
    CollarDiffeo (((BordismB.cylinder X.1.1).sum (BordismB.cylinder X.1.2)).sum
      (BordismB.cylinder X.2)) (BordismB.cylinder ((X.1.1.sum X.1.2).sum X.2)) :=
  ((cylinderSumIso X.1.1 X.1.2).sum (CollarDiffeo.refl _)).trans
    (cylinderSumIso (X.1.1.sum X.1.2) X.2)

/-- The comparison of an identity with a right bracketing of identities. -/
def rightAssocIdDiffeo (X : (CobBicat m × CobBicat m) × CobBicat m) :
    CollarDiffeo ((BordismB.cylinder X.1.1).sum ((BordismB.cylinder X.1.2).sum
      (BordismB.cylinder X.2))) (BordismB.cylinder (X.1.1.sum (X.1.2.sum X.2))) :=
  ((CollarDiffeo.refl _).sum (cylinderSumIso X.1.2 X.2)).trans
    (cylinderSumIso X.1.1 (X.1.2.sum X.2))

theorem leftAssoc_mapId_hom (X : (CobBicat m × CobBicat m) × CobBicat m) :
    ((tensorLeftAssoc (CobBicat.tensor m)).mapId X).hom = Class.ofDiffeo (leftAssocIdDiffeo X) :=
  (congrArg (Class.vcomp _) (tensorMapId_hom _ _)).trans
    (sum_comp_ofDiffeo (cylinderSumIso X.1.1 X.1.2) (CollarDiffeo.refl _) (tensorMapId_hom _ _)
      (Class.ofDiffeo_refl _).symm _)

theorem rightAssoc_mapId_hom (X : (CobBicat m × CobBicat m) × CobBicat m) :
    ((tensorRightAssoc (CobBicat.tensor m)).mapId X).hom = Class.ofDiffeo (rightAssocIdDiffeo X) :=
  ((congrArg (· ≫ _) ((((Pseudofunctor.id (CobBicat m)).prod (CobBicat.tensor m)).comp
      (CobBicat.tensor m)).map₂_id _)).trans (Category.id_comp _)).trans
    ((congrArg (Class.vcomp _) (tensorMapId_hom _ _)).trans
      (sum_comp_ofDiffeo (CollarDiffeo.refl _) (cylinderSumIso X.1.2 X.2)
        (Class.ofDiffeo_refl _).symm (tensorMapId_hom _ _) _))

variable {P Q R : (CobBicat m × CobBicat m) × CobBicat m}

/-- The comparison of a composite with a left bracketing of composites, backwards. -/
def leftAssocCompDiffeo (f : P ⟶ Q) (g : Q ⟶ R) :
    CollarDiffeo (((glue f.1.1 g.1.1).sum (glue f.1.2 g.1.2)).sum (glue f.2 g.2))
      (glue (BordismB.sum (BordismB.sum f.1.1 f.1.2) f.2)
        (BordismB.sum (BordismB.sum g.1.1 g.1.2) g.2)) :=
  ((sumGlueDiffeo f.1.1 f.1.2 g.1.1 g.1.2).symm.sum (CollarDiffeo.refl _)).trans
    (sumGlueDiffeo (BordismB.sum f.1.1 f.1.2) f.2 (BordismB.sum g.1.1 g.1.2) g.2).symm

/-- The comparison of a composite with a right bracketing of composites, backwards. -/
def rightAssocCompDiffeo (f : P ⟶ Q) (g : Q ⟶ R) :
    CollarDiffeo ((glue f.1.1 g.1.1).sum ((glue f.1.2 g.1.2).sum (glue f.2 g.2)))
      (glue (BordismB.sum f.1.1 (BordismB.sum f.1.2 f.2))
        (BordismB.sum g.1.1 (BordismB.sum g.1.2 g.2))) :=
  ((CollarDiffeo.refl _).sum (sumGlueDiffeo f.1.2 f.2 g.1.2 g.2).symm).trans
    (sumGlueDiffeo f.1.1 (BordismB.sum f.1.2 f.2) g.1.1 (BordismB.sum g.1.2 g.2)).symm

theorem leftAssocCompDiffeo_symm_apply (f : P ⟶ Q) (g : Q ⟶ R) (y) :
    (leftAssocCompDiffeo f g).symm y =
      Sum.map (sumGlueDiffeo f.1.1 f.1.2 g.1.1 g.1.2) id
        (sumGlueDiffeo (BordismB.sum f.1.1 f.1.2) f.2 (BordismB.sum g.1.1 g.1.2) g.2 y) :=
  rfl

theorem rightAssocCompDiffeo_symm_apply (f : P ⟶ Q) (g : Q ⟶ R) (y) :
    (rightAssocCompDiffeo f g).symm y =
      Sum.map id (sumGlueDiffeo f.1.2 f.2 g.1.2 g.2)
        (sumGlueDiffeo f.1.1 (BordismB.sum f.1.2 f.2) g.1.1 (BordismB.sum g.1.2 g.2) y) :=
  rfl

theorem leftAssoc_mapComp_hom (f : P ⟶ Q) (g : Q ⟶ R) :
    ((tensorLeftAssoc (CobBicat.tensor m)).mapComp f g).hom =
      Class.ofDiffeo (leftAssocCompDiffeo f g) :=
  sum_comp_ofDiffeo (sumGlueDiffeo f.1.1 f.1.2 g.1.1 g.1.2).symm (CollarDiffeo.refl _) rfl
    (Class.ofDiffeo_refl _).symm _

theorem rightAssoc_mapComp_hom (f : P ⟶ Q) (g : Q ⟶ R) :
    ((tensorRightAssoc (CobBicat.tensor m)).mapComp f g).hom =
      Class.ofDiffeo (rightAssocCompDiffeo f g) :=
  ((congrArg (· ≫ _) ((((Pseudofunctor.id (CobBicat m)).prod (CobBicat.tensor m)).comp
      (CobBicat.tensor m)).map₂_id _)).trans (Category.id_comp _)).trans
    (sum_comp_ofDiffeo (CollarDiffeo.refl _) (sumGlueDiffeo f.1.2 f.2 g.1.2 g.2).symm
      (Class.ofDiffeo_refl _).symm rfl _)

/-- The associativity of disjoint unions, as a family of diffeomorphisms. -/
def assocFamily (m : ℕ) :
    SquareFamily (tensorLeftAssoc (CobBicat.tensor m)) (tensorRightAssoc (CobBicat.tensor m)) where
  app X := Tight.sumAssoc X.1.1 X.1.2 X.2
  core f := sumAssocBordism f.1.1 f.1.2 f.2
  isOver f := isOver_sumAssocBordism f.1.1 f.1.2 f.2
  related η := exists_related_sumAssoc η.1.1 η.1.2 η.2
  mapId X := ⟨leftAssocIdDiffeo X, rightAssocIdDiffeo X, leftAssoc_mapId_hom X,
    rightAssoc_mapId_hom X, sumAssocBordism_cylinder⟩
  mapComp f g := ⟨leftAssocCompDiffeo f g, rightAssocCompDiffeo f g, leftAssoc_mapComp_hom f g,
    rightAssoc_mapComp_hom f g,
    fun w => (congrArg _ (leftAssocCompDiffeo_symm_apply f g _)).trans
      ((sumAssocBordism_sumGlueDiffeo_glueL f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2 w).trans
        (rightAssocCompDiffeo_symm_apply f g _).symm),
    fun w => (congrArg _ (leftAssocCompDiffeo_symm_apply f g _)).trans
      ((sumAssocBordism_sumGlueDiffeo_glueR f.1.1 g.1.1 f.1.2 g.1.2 f.2 g.2 w).trans
        (rightAssocCompDiffeo_symm_apply f g _).symm)⟩

/-- The removal of an empty first summand, as a family of diffeomorphisms. -/
def leftUnitFamily (m : ℕ) :
    SquareFamily ((Bicategory.Prod.sectR (emptyObj m)
      (CobBicat m)).toPseudofunctor.comp (CobBicat.tensor m)) (Pseudofunctor.id (CobBicat m)) where
  app X := Tight.emptySum X
  core f := emptySumBordism f
  isOver f := isOver_emptySumBordism f
  related η := exists_related_emptySum η
  mapId X :=
    ⟨cylinderSumIso (ClosedOrientedManifold.empty m) X, CollarDiffeo.refl _,
      ((congrArg (· ≫ _) ((CobBicat.tensor m).map₂_id _)).trans (Category.id_comp _)).trans
        (tensorMapId_hom _ _),
      (Class.ofDiffeo_refl _).symm, emptySumBordism_cylinder⟩
  mapComp f g :=
    ⟨((rightUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1 one_pos).symm.sum
        (CollarDiffeo.refl _)).trans (sumGlueDiffeo
            (BordismB.cylinder (ClosedOrientedManifold.empty m)) f
          (BordismB.cylinder (ClosedOrientedManifold.empty m)) g).symm,
      CollarDiffeo.refl _,
      sum_comp_ofDiffeo (rightUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1
          one_pos).symm
        (CollarDiffeo.refl _) rfl (Class.ofDiffeo_refl _).symm _,
      (Class.ofDiffeo_refl _).symm, emptySumBordism_sumGlueDiffeo_glueL f g _,
      emptySumBordism_sumGlueDiffeo_glueR f g _⟩

/-- The removal of an empty second summand, as a family of diffeomorphisms. -/
def rightUnitFamily (m : ℕ) :
    SquareFamily ((Bicategory.Prod.sectL (CobBicat m)
      (emptyObj m)).toPseudofunctor.comp (CobBicat.tensor m))
      (Pseudofunctor.id (CobBicat m)) where
  app X := Tight.sumEmpty X
  core f := sumEmptyBordism f
  isOver f := isOver_sumEmptyBordism f
  related η := exists_related_sumEmpty η
  mapId X :=
    ⟨cylinderSumIso X (ClosedOrientedManifold.empty m), CollarDiffeo.refl _,
      ((congrArg (· ≫ _) ((CobBicat.tensor m).map₂_id _)).trans (Category.id_comp _)).trans
        (tensorMapId_hom _ _),
      (Class.ofDiffeo_refl _).symm, sumEmptyBordism_cylinder⟩
  mapComp f g :=
    ⟨((CollarDiffeo.refl _).sum
        (leftUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1 one_pos).symm).trans
          (sumGlueDiffeo f (BordismB.cylinder (ClosedOrientedManifold.empty m)) g
            (BordismB.cylinder (ClosedOrientedManifold.empty m))).symm,
      CollarDiffeo.refl _,
      sum_comp_ofDiffeo (CollarDiffeo.refl _)
        (leftUnitDiffeo (BordismB.cylinder (ClosedOrientedManifold.empty m)) 1 one_pos).symm
        (Class.ofDiffeo_refl _).symm rfl _,
      (Class.ofDiffeo_refl _).symm, sumEmptyBordism_sumGlueDiffeo_glueL f g _,
      sumEmptyBordism_sumGlueDiffeo_glueR f g _⟩

/-- The associativity, as inverse natural families of squares. -/
def assocEquiv (m : ℕ) :
    (tensorCompanions m).toCompanions.NaturalEquiv (tensorLeftAssoc (tensorCompanions m).tensor)
      (tensorRightAssoc (tensorCompanions m).tensor) :=
  (assocFamily m).naturalEquiv

/-- The marking of a left bracketing of three companions. -/
def leftMarkingDiffeo (φ : Tight X X') (ψ : Tight Y Y') (χ : Tight Z Z') :
    CollarDiffeo (BordismB.sum (homSum (companion φ) (companion ψ)) (companion χ))
      (companion ((φ.sum ψ).sum χ)) :=
  ((companionSumDiffeo φ ψ).sum (CollarDiffeo.refl _)).trans (companionSumDiffeo (φ.sum ψ) χ)

/-- The marking of a right bracketing of three companions. -/
def rightMarkingDiffeo (φ : Tight X X') (ψ : Tight Y Y') (χ : Tight Z Z') :
    CollarDiffeo (BordismB.sum (companion φ) (homSum (companion ψ) (companion χ)))
      (companion (φ.sum (ψ.sum χ))) :=
  ((CollarDiffeo.refl _).sum (companionSumDiffeo ψ χ)).trans (companionSumDiffeo φ (ψ.sum χ))

/-- The marking of a left bracketing is a mapping cylinder. -/
theorem isTwoCell_leftMarking (φ : (tensorCompanions m).Tight X X') (ψ : (tensorCompanions m).Tight
    Y Y') (χ : (tensorCompanions m).Tight Z Z') :
    (companions m).IsTwoCell (Companions.Marked.iso (K := (tensorCompanions m).toCompanions)
        (self := TensorCompanions.markedLeftAssoc (tensorCompanions m)
            ((tensorCompanions m).companion φ) ((tensorCompanions m).companion ψ)
          ((tensorCompanions m).companion χ)))
      (leftMarkingDiffeo φ ψ χ : _ → _) :=
  isTwoCell_of_hom (f := BordismB.sum (homSum (companion φ) (companion ψ)) (companion χ))
    (g := companion ((Tight.sum φ ψ).sum χ)) (leftMarkingDiffeo φ ψ χ)
    ((congrArg (Class.vcomp _) (companionSum_hom (φ.sum ψ) χ)).trans
      (sum_comp_ofDiffeo (companionSumDiffeo φ ψ) (CollarDiffeo.refl _)
        ((congrArg (· ≫ (companionSum φ ψ).hom) ((CobBicat.tensor m).map₂_id _)).trans
            ((Category.id_comp _).trans (companionSum_hom φ ψ)))
        (Class.ofDiffeo_refl _).symm _))

/-- The marking of a right bracketing is a mapping cylinder. -/
theorem isTwoCell_rightMarking (φ : (tensorCompanions m).Tight X X') (ψ : (tensorCompanions m).Tight
    Y Y') (χ : (tensorCompanions m).Tight Z Z') :
    (companions m).IsTwoCell (Companions.Marked.iso (K := (tensorCompanions m).toCompanions)
        (self := TensorCompanions.markedRightAssoc (tensorCompanions m)
            ((tensorCompanions m).companion φ) ((tensorCompanions m).companion ψ)
          ((tensorCompanions m).companion χ)))
      (rightMarkingDiffeo φ ψ χ : _ → _) :=
  isTwoCell_of_hom (f := BordismB.sum (companion φ) (homSum (companion ψ) (companion χ)))
    (g := companion (Tight.sum φ (Tight.sum ψ χ))) (rightMarkingDiffeo φ ψ χ)
    ((congrArg (Class.vcomp _) (companionSum_hom φ (ψ.sum χ))).trans
      (sum_comp_ofDiffeo (CollarDiffeo.refl _) (companionSumDiffeo ψ χ)
        (Class.ofDiffeo_refl _).symm
        ((congrArg (· ≫ (companionSum ψ χ).hom) ((CobBicat.tensor m).map₂_id _)).trans
            ((Category.id_comp _).trans (companionSum_hom ψ χ))) _))

/-- The associator is canonical on companions. -/
theorem assoc_canonical (φ : (tensorCompanions m).Tight X X') (ψ : (tensorCompanions m).Tight Y Y')
    (χ : (tensorCompanions m).Tight Z Z') :
    letI := TensorCompanions.markedLeftAssoc (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ)
    letI := TensorCompanions.markedRightAssoc (tensorCompanions m) ((tensorCompanions m).companion
        φ) ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ)
    (tensorCompanions m).toCompanions.IsCanonical ((tensorCompanions m).cell _ _
      ((assocEquiv m).hom.core
        (((tensorCompanions m).companion φ ×ₘ (tensorCompanions m).companion ψ) ×ₘ (tensorCompanions
            m).companion χ))
      ((assocEquiv m).hom.isOver _)).hom :=
  isCanonical_cell
    (mf := TensorCompanions.markedLeftAssoc (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ))
    (mg := TensorCompanions.markedRightAssoc (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ))
    _ (isTwoCell_leftMarking φ ψ χ) (isTwoCell_rightMarking φ ψ χ)
    (ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with (x | x) | x <;> rfl)
    (funext fun x => sumAssocBordism_cylinder x)

/-- The inverse associator is canonical on companions. -/
theorem assocInv_canonical (φ : (tensorCompanions m).Tight X X') (ψ : (tensorCompanions m).Tight Y
    Y') (χ : (tensorCompanions m).Tight Z Z') :
    letI := TensorCompanions.markedLeftAssoc (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ)
    letI := TensorCompanions.markedRightAssoc (tensorCompanions m) ((tensorCompanions m).companion
        φ) ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ)
    (tensorCompanions m).toCompanions.IsCanonical ((tensorCompanions m).cell _ _
      ((assocEquiv m).inv.core
        (((tensorCompanions m).companion φ ×ₘ (tensorCompanions m).companion ψ) ×ₘ (tensorCompanions
            m).companion χ))
      ((assocEquiv m).inv.isOver _)).hom :=
  isCanonical_cell
    (mf := TensorCompanions.markedRightAssoc (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ))
    (mg := TensorCompanions.markedLeftAssoc (tensorCompanions m) ((tensorCompanions m).companion φ)
        ((tensorCompanions m).companion ψ)
      ((tensorCompanions m).companion χ))
    _ (isTwoCell_rightMarking φ ψ χ) (isTwoCell_leftMarking φ ψ χ)
    (ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with x | x | x <;> rfl)
    (funext fun x => by rcases x with x | x | x <;> rfl)

/-- **The monoidal structure of the bordism bicategory**: the empty manifold, the associativity
of disjoint unions and the removal of empty summands. -/
def monoidalCompanions (m : ℕ) : MonoidalCompanions (tensorCompanions m) where
  unit := emptyObj m
  assoc := assocEquiv m
  left := (leftUnitFamily m).naturalEquiv
  right := (rightUnitFamily m).naturalEquiv
  assoc_hom_canonical φ ψ χ := assoc_canonical φ ψ χ
  assoc_inv_canonical φ ψ χ := assocInv_canonical φ ψ χ
  pentagon_app _ _ _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by rcases x with
      ((x | x) | x) | x <;> rfl
  left_triangle_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with (x | x) | x
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl
    · rfl
  middle_triangle_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl
  right_triangle_app _ _ := ClosedOrientedManifold.OrientedDiffeo.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
  pentagon_core _ _ _ _ := funext fun x => by rcases x with ((x | x) | x) | x <;> rfl
  left_triangle_core _ _ := funext fun x => by
    rcases x with (x | x) | x
    · exact ((isEmpty_cylinder_empty m).false x).elim
    · rfl
    · rfl
  middle_triangle_core _ _ := funext fun x => by
    rcases x with (x | x) | x
    · rfl
    · exact ((isEmpty_cylinder_empty m).false x).elim
    · rfl
  right_triangle_core _ _ := funext fun x => by
    rcases x with (x | x) | x
    · rfl
    · rfl
    · exact ((isEmpty_cylinder_empty m).false x).elim

end CobBicat

end

end Oriented
