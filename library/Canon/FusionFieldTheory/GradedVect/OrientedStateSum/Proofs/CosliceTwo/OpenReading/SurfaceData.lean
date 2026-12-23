/-
The families of points at rectangles given by the surfaces of the total spaces of the levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowPoints

/-!
# Surfaces of the levels as families of points at rectangles

A surface is a simplex of the total space of the arrows of the levels with paths from both ends
to the constant simplex on a point.  Restricted to a rectangle it is an arrow with both ends at
one point, naturally in the simplex and in the rectangle, so it is a family of points at the
rectangles, and faces of surfaces give restrictions of families.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.surfaces`: the simplicial space of surfaces.
* `FusionFieldTheory.CosliceTwo.surfaceData`: **the family of a surface.**
* `FusionFieldTheory.CosliceTwo.surfaceData_map`: faces give restrictions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow restrict levMap lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Pairs of maps of diagrams move along a map of values with both components. -/
theorem lift_app_comp_tensorHom {J K : Type*} [Category J] [Category K] {A B : J ⥤ SSet.{0}}
    {A' B' : K ⥤ SSet.{0}} {f g : A ⟶ B} {f' g' : A' ⟶ B'} {j : J} {k : K}
    {a : A.obj j ⟶ A'.obj k} {R : B.obj j ⟶ B'.obj k} (hf : f.app j ≫ R = a ≫ f'.app k)
    (hg : g.app j ≫ R = a ≫ g'.app k) :
    (lift f g).app j ≫ (R ⊗ₘ R) = a ≫ (lift f' g').app k := by
  have e₀ : (lift f g).app j ≫ fst (B.obj j) (B.obj j) = f.app j :=
    NatTrans.congr_app (CartesianMonoidalCategory.lift_fst f g) j
  have e₁ : (lift f g).app j ≫ snd (B.obj j) (B.obj j) = g.app j :=
    NatTrans.congr_app (CartesianMonoidalCategory.lift_snd f g) j
  have e₀' : (lift f' g').app k ≫ fst (B'.obj k) (B'.obj k) = f'.app k :=
    NatTrans.congr_app (CartesianMonoidalCategory.lift_fst f' g') k
  have e₁' : (lift f' g').app k ≫ snd (B'.obj k) (B'.obj k) = g'.app k :=
    NatTrans.congr_app (CartesianMonoidalCategory.lift_snd f' g') k
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (congrArg (_ ≫ ·) (CartesianMonoidalCategory.tensorHom_fst R R)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) e₀).trans
        (hf.trans (congrArg (a ≫ ·) e₀'.symm))))
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (congrArg (_ ≫ ·) (CartesianMonoidalCategory.tensorHom_snd R R)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) e₁).trans
        (hg.trans (congrArg (a ≫ ·) e₁'.symm))))

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The total spaces of the levels of one length. -/
abbrev levelsTotal (n : SimplexCategory) : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  Codiagonal.total ((levels Z).obj (op n)) m

/-- An end of an arrow of the total spaces. -/
def totalEnd (e : Fin 2) : levelsTotal Z m ⦋1⦌ ⟶ levelsTotal Z m ⦋0⦌ :=
  Functor.whiskerLeft lineFunctor.op
    ((Codiagonal.map ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)).app (m : SegalGamma))

/-- Restriction to a rectangle is natural in the end. -/
theorem totalEnd_restrict (e : Fin 2) {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (totalEnd Z m e).app (op n) ≫ restrict ((levels Z).obj (op ⦋0⦌)) m f g h =
      restrict ((levels Z).obj (op ⦋1⦌)) m f g h ≫
        (vertexModel Z m e).app (op (pairIndex a b)) := by
  ext l φ
  rfl

variable (z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- The constant simplices on a point. -/
def constantSimplex : 𝟙_ _ ⟶ levelsTotal Z m ⦋0⦌ where
  app n := SSet.const z ≫ (levelsTotal Z m ⦋0⦌).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
  naturality n n' u := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, show (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ u =
      (SimplexCategory.const n'.unop ⦋0⦌ 0).op from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))

/-- **The surfaces at a point**: simplices of arrows with paths from both ends to it. -/
def surfaces : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (lift (totalEnd Z m 0) (totalEnd Z m 1))
    (lift (constantSimplex Z m z) (constantSimplex Z m z))

/-- The pair of two indices as a place over the empty place. -/
def zeroToPair : zeroIndex 2 ⟶ pairIndex ⦋0⦌ ⦋0⦌ := fun i ↦ match i with
  | 0 => 𝟙 ⦋0⦌
  | 1 => 𝟙 ⦋0⦌

/-- The point of the levels under a point of the total space. -/
def totalPoint : ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  ((levelsModel Z m ⦋0⦌).map zeroToPair.op).app (op ⦋0⦌)
    ((restrict ((levels Z).obj (op ⦋0⦌)) m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).app
      (op ⦋0⦌) z)

/-- A constant simplex restricts to the point of the levels. -/
theorem constantSimplex_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (constantSimplex Z m z).app (op n) ≫ restrict ((levels Z).obj (op ⦋0⦌)) m f g h =
      (pointMapOf (levelsModel Z m ⦋0⦌) (totalPoint Z m z)).app (op (pairIndex a b)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (SSet.const z ≫ ·)
    ((Codiagonal.map_restrict (SimplexCategory.const n ⦋0⦌ 0) f g h).trans
      (Codiagonal.restrict_levMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)
        (f ≫ SimplexCategory.const n ⦋0⦌ 0) (g ≫ SimplexCategory.const n ⦋0⦌ 0)).symm)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (SSet.const_comp _ _)).trans ?_)
  change _ = SSet.const _ ≫ _
  refine Eq.trans ?_ ((congrArg (· ≫ _) (SSet.const_comp _ _)).symm.trans
    (Category.assoc _ _ _)).symm
  rw [← Functor.map_comp]
  refine congrArg (_ ≫ (levelsModel Z m ⦋0⦌).map ·) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- Restriction of surfaces to a rectangle. -/
def surfaceRestrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (surfaces Z m z).obj (op n) ⟶
      (endsDomain Z m (totalPoint Z m z)).obj (op (pairIndex a b)) :=
  let R := restrict ((levels Z).obj (op ⦋0⦌)) m f g h
  hoPullback.map (restrict ((levels Z).obj (op ⦋1⦌)) m f g h) (𝟙 _) (R ⊗ₘ R)
    (lift_app_comp_tensorHom (totalEnd_restrict Z m 0 f g h) (totalEnd_restrict Z m 1 f g h))
    (lift_app_comp_tensorHom
      ((constantSimplex_restrict Z m z f g h).trans (Category.id_comp _).symm)
      ((constantSimplex_restrict Z m z f g h).trans (Category.id_comp _).symm))

/-- Restriction of surfaces is natural in the rectangle. -/
theorem surfaceRestrict_map {n a b a' b' : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) (s : a' ⟶ a) (t : b' ⟶ b) :
    surfaceRestrict Z m z f g h ≫
        (endsDomain Z m (totalPoint Z m z)).map (pairHom s t).op =
      surfaceRestrict Z m z (s ≫ f) (t ≫ g) (h.precomp s t) := by
  unfold surfaceRestrict endsDomain
  dsimp only [hoPullbackFunctor]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ ?_ ?_ ?_)
  · exact Codiagonal.restrict_levMap _ _ _ _ _
  · exact Category.comp_id _
  · exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (· ⊗ₘ ·) (Codiagonal.restrict_levMap _ _ _ _ _)
        (Codiagonal.restrict_levMap _ _ _ _ _))

/-- Restriction of surfaces is natural in the simplex. -/
theorem map_surfaceRestrict {n n' a b : SimplexCategory} (φ : n ⟶ n') (f : a ⟶ n) (g : b ⟶ n)
    (h : IsBelow f g) :
    (surfaces Z m z).map φ.op ≫ surfaceRestrict Z m z f g h =
      surfaceRestrict Z m z (f ≫ φ) (g ≫ φ) (h.postcomp φ) := by
  unfold surfaceRestrict surfaces
  dsimp only [hoPullbackFunctor]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ ?_ ?_ ?_)
  · exact Codiagonal.map_restrict _ _ _ _
  · exact Category.id_comp _
  · exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg₂ (· ⊗ₘ ·) (Codiagonal.map_restrict _ _ _ _) (Codiagonal.map_restrict _ _ _ _))

variable {Z m z}

/-- **The family of points at the rectangles of a surface.** -/
def surfaceData {n : SimplexCategory} (φ : ((surfaces Z m z).obj (op n)) _⦋0⦌) :
    RectangleData (endsDomain Z m (totalPoint Z m z)) n where
  point f g h := (surfaceRestrict Z m z f g h).app (op ⦋0⦌) φ
  map_point f g h s t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (surfaceRestrict_map Z m z f g h s t) (op ⦋0⦌)) φ

/-- The points of a face of a surface are those of the surface. -/
theorem surfaceData_map_point {n n' a b : SimplexCategory} (φ : n ⟶ n')
    (t : ((surfaces Z m z).obj (op n')) _⦋0⦌) (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (surfaceData (((surfaces Z m z).map φ.op).app (op ⦋0⦌) t)).point f g h =
      (surfaceData t).point (f ≫ φ) (g ≫ φ) (h.postcomp φ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (map_surfaceRestrict Z m z φ f g h) (op ⦋0⦌)) t

/-- **Faces of surfaces give restrictions of families.** -/
theorem surfaceData_map {n n' : SimplexCategory} (φ : n ⟶ n')
    (t : ((surfaces Z m z).obj (op n')) _⦋0⦌) :
    surfaceData (((surfaces Z m z).map φ.op).app (op ⦋0⦌) t) = (surfaceData t).comap φ := by
  have h : ∀ {D D' : RectangleData (endsDomain Z m (totalPoint Z m z)) n},
      (∀ {a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g),
        D.point f g h = D'.point f g h) → D = D' := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ e
    have : @p = @q := by
      funext a b f g h
      exact e f g h
    subst this
    rfl
  exact h fun f g hb ↦ surfaceData_map_point φ t f g hb

end FusionFieldTheory.CosliceTwo
