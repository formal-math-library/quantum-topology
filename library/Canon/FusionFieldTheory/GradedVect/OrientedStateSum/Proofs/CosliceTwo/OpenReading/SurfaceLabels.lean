/-
Changes of label on the surfaces of the levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceData
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap

/-!
# Changes of label on surfaces

A change of label carries surfaces at a point to surfaces at its image, and their families of
points at rectangles to the images of these families.

* `FusionFieldTheory.CosliceTwo.surfacesLabel`: **a change of label on surfaces.**
* `FusionFieldTheory.CosliceTwo.surfaceData_surfacesLabel`: the families of points follow it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairHom IsBelow restrict lineFunctor lineIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {m m' : ℕ}
  (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))

/-- A change of label on the total spaces of the levels. -/
abbrev levelsTotalLabel (n : SimplexCategory) : levelsTotal Z m n ⟶ levelsTotal Z m' n :=
  Functor.whiskerLeft lineFunctor.op ((Codiagonal.obj ((levels Z).obj (op n))).map f)

/-- A change of label commutes with the ends of arrows. -/
theorem totalEnd_levelsTotalLabel (e : Fin 2) :
    totalEnd Z m e ≫ levelsTotalLabel f ⦋0⦌ = levelsTotalLabel f ⦋1⦌ ≫ totalEnd Z m' e :=
  ((Functor.whiskerLeft_comp _ _ _).symm.trans (congrArg (Functor.whiskerLeft lineFunctor.op)
    ((Codiagonal.map _).naturality f).symm)).trans (Functor.whiskerLeft_comp _ _ _)

variable {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {z' : ((levelsTotal Z m' ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  (hz : ((levelsTotalLabel f ⦋0⦌).app (op ⦋0⦌)).app (op ⦋0⦌) z = z')

include hz in
/-- A change of label carries constant simplices to constant simplices. -/
theorem constantSimplex_levelsTotalLabel :
    constantSimplex Z m z ≫ levelsTotalLabel f ⦋0⦌ = constantSimplex Z m' z' := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (SSet.const z ≫ ·)
    ((levelsTotalLabel f ⦋0⦌).naturality (SimplexCategory.const a.unop ⦋0⦌ 0).op)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((SSet.const_comp _ _).trans (congrArg SSet.const hz)))))

/-- **A change of label on surfaces.** -/
def surfacesLabel : surfaces Z m z ⟶ surfaces Z m' z' :=
  hoPullbackFunctor.map (levelsTotalLabel f ⦋1⦌) (𝟙 _)
    (levelsTotalLabel f ⦋0⦌ ⊗ₘ levelsTotalLabel f ⦋0⦌)
    (by rw [CartesianMonoidalCategory.lift_map, totalEnd_levelsTotalLabel,
      totalEnd_levelsTotalLabel, CartesianMonoidalCategory.comp_lift])
    (by rw [CartesianMonoidalCategory.lift_map, constantSimplex_levelsTotalLabel f hz,
      Category.id_comp])

variable {x : ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {x' : ((levelsModel Z m' ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (hx : (((levelsFamily Z ⦋0⦌).map f).app (op (zeroIndex 2))).app (op ⦋0⦌) x = x')

/-- A change of label on the arrows with ends at a point. -/
def endsLabel : endsDomain Z m x ⟶ endsDomain Z m' x' :=
  hoPullbackFunctor.map ((levelsFamily Z ⦋1⦌).map f) (𝟙 _)
    ((levelsFamily Z ⦋0⦌).map f ⊗ₘ (levelsFamily Z ⦋0⦌).map f)
    (by
      have h : ∀ e, vertexModel Z m e ≫ (levelsFamily Z ⦋0⦌).map f =
          (levelsFamily Z ⦋1⦌).map f ≫ vertexModel Z m' e := fun e ↦
        ((vertexFamily Z e).naturality f).symm
      rw [CartesianMonoidalCategory.lift_map, h, h, CartesianMonoidalCategory.comp_lift])
    (by rw [CartesianMonoidalCategory.lift_map, pointMapOf_comp, hx, Category.id_comp])

include hz in
/-- A change of label carries the points of constant simplices to those of their images. -/
theorem levelsFamily_map_totalPoint :
    (((levelsFamily Z ⦋0⦌).map f).app (op (zeroIndex 2))).app (op ⦋0⦌) (totalPoint Z m z) =
      totalPoint Z m' z' := by
  subst hz
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (((levelsFamily Z ⦋0⦌).map f).naturality
    zeroToPair.op) (op ⦋0⦌)) _).symm.trans (congrArg (((levelsModel Z m' ⦋0⦌).map
      zeroToPair.op).app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (map_label_restrict (C := (levels Z).obj (op ⦋0⦌)) f (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
          (Codiagonal.isBelow_point _ _)) (op ⦋0⦌)) z).symm)

/-- **Restriction of surfaces follows a change of label.** -/
theorem surfacesLabel_surfaceRestrict {n a b : SimplexCategory} (g : a ⟶ n) (g' : b ⟶ n)
    (h : IsBelow g g') :
    (surfacesLabel f hz).app (op n) ≫ surfaceRestrict Z m' z' g g' h =
      surfaceRestrict Z m z g g' h ≫
        (endsLabel f (levelsFamily_map_totalPoint f hz)).app (op (Codiagonal.pairIndex a b)) := by
  unfold surfaceRestrict surfacesLabel endsLabel endsDomain surfaces
  dsimp only [hoPullbackFunctor.map]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  have h' : ∀ k : SimplexCategory, (levelsTotalLabel (Z := Z) f k).app (op n) ≫
      restrict ((levels Z).obj (op k)) m' g g' h =
      restrict ((levels Z).obj (op k)) m g g' h ≫
        ((levelsFamily Z k).map f).app (op (Codiagonal.pairIndex a b)) :=
    fun k ↦ map_label_restrict (C := (levels Z).obj (op k)) f g g' h
  exact hoPullback.map_congr _ _ (h' ⦋1⦌) rfl ((tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ (· ⊗ₘ ·) (h' ⦋0⦌) (h' ⦋0⦌)).trans (tensorHom_comp_tensorHom _ _ _ _).symm))

/-- **The family of the image of a surface is the image of its family.** -/
theorem surfaceData_surfacesLabel {n : SimplexCategory} (φ : ((surfaces Z m z).obj (op n)) _⦋0⦌) :
    surfaceData (((surfacesLabel f hz).app (op n)).app (op ⦋0⦌) φ) =
      (surfaceData φ).map (endsLabel f (levelsFamily_map_totalPoint f hz)) := by
  have h : ∀ {D D' : RectangleData (endsDomain Z m' (totalPoint Z m' z')) n},
      (∀ {a b : SimplexCategory} (g : a ⟶ n) (g' : b ⟶ n) (h : IsBelow g g'),
        D.point g g' h = D'.point g g' h) → D = D' := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ e
    have : @p = @q := by
      funext a b g g' h
      exact e g g' h
    subst this
    rfl
  exact h fun g g' hb ↦ ConcreteCategory.congr_hom
    (NatTrans.congr_app (surfacesLabel_surfaceRestrict f hz g g' hb) (op ⦋0⦌)) φ

end FusionFieldTheory.CosliceTwo
