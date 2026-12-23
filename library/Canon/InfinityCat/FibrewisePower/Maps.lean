import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.InfinityCat.FibrewisePower
import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Maps of fibrewise powers

A map into a fibrewise power is a family of maps into the fibres.  The powers are functorial in
both arguments, and the power of a left fibration is a left fibration.

## Main definitions

* `InfinityCat.fibrewisePower.ev`, `InfinityCat.fibrewisePower.lift`: the two directions.
* `InfinityCat.fibrewisePower.precomp`, `InfinityCat.fibrewisePower.map`: functoriality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Limits

noncomputable section

namespace InfinityCat

variable {B : SSet.{u}}

namespace fibrewisePower

/-- The family of maps from `K` that a power consists of. -/
def maps (K : SSet.{u}) (X : Over B) : (fibrewisePower K X).left ⟶ (ihom K).obj X.left :=
  pullback.fst _ _

/-- The defining square of the fibrewise power. -/
theorem isPullback (K : SSet.{u}) (X : Over B) :
    IsPullback (maps K X) (fibrewisePower K X).hom ((ihom K).map X.hom)
      (MonoidalClosed.curry (snd K B)) :=
  IsPullback.of_hasPullback _ _

/-- Evaluation of a power. -/
def ev (K : SSet.{u}) (X : Over B) : K ⊗ (fibrewisePower K X).left ⟶ X.left :=
  MonoidalClosed.uncurry (maps K X)

/-- Evaluation stays over the base. -/
@[reassoc]
theorem ev_hom (K : SSet.{u}) (X : Over B) :
    ev K X ≫ X.hom = snd _ _ ≫ (fibrewisePower K X).hom := by
  rw [ev, ← uncurry_natural_right, (isPullback K X).w, uncurry_natural_left,
    uncurry_curry, whiskerLeft_snd]

/-- The map classified by a family of points parametrised by `K` in one fibre at a time. -/
def lift {K : SSet.{u}} {X T : Over B} (Φ : K ⊗ T.left ⟶ X.left)
    (h : Φ ≫ X.hom = snd _ _ ≫ T.hom) : T ⟶ fibrewisePower K X :=
  Over.homMk ((isPullback K X).lift (MonoidalClosed.curry Φ) T.hom (by
      rw [← curry_natural_right, h, ← whiskerLeft_snd, curry_natural_left]))
    ((isPullback K X).lift_snd _ _ _)

/-- Evaluation of the map classified by a family gives the family back. -/
@[reassoc]
theorem lift_ev {K : SSet.{u}} {X T : Over B} (Φ : K ⊗ T.left ⟶ X.left)
    (h : Φ ≫ X.hom = snd _ _ ≫ T.hom) : K ◁ (lift Φ h).left ≫ ev K X = Φ := by
  rw [ev, ← uncurry_natural_left]
  erw [(isPullback K X).lift_fst]
  rw [uncurry_curry]

/-- Maps into a power are determined by their evaluations. -/
theorem hom_ext {K : SSet.{u}} {X T : Over B} {f g : T ⟶ fibrewisePower K X}
    (h : K ◁ f.left ≫ ev K X = K ◁ g.left ≫ ev K X) : f = g := by
  ext1
  refine (isPullback K X).hom_ext ?_ ((Over.w f).trans (Over.w g).symm)
  rw [ev, ← uncurry_natural_left, ← uncurry_natural_left] at h
  exact uncurry_injective h

/-- Precomposition of powers with a map of simplicial sets. -/
def precomp {K K' : SSet.{u}} (g : K ⟶ K') (X : Over B) :
    fibrewisePower K' X ⟶ fibrewisePower K X :=
  lift (g ▷ _ ≫ ev K' X) (by rw [Category.assoc, ev_hom, whiskerRight_snd_assoc])

/-- The map of powers induced by a map over the base. -/
def map (K : SSet.{u}) {X Y : Over B} (f : X ⟶ Y) : fibrewisePower K X ⟶ fibrewisePower K Y :=
  lift (ev K X ≫ f.left) (by rw [Category.assoc, Over.w f, ev_hom])

/-- The family constant in `K` at each point. -/
def const (K : SSet.{u}) (X : Over B) : X ⟶ fibrewisePower K X :=
  lift (snd _ _) rfl

/-- A fibrewise power of a left fibration is a left fibration. -/
theorem leftFibrations_hom {X : Over B} (hX : SSet.leftFibrations X.hom) (K : SSet.{u}) :
    SSet.leftFibrations (fibrewisePower K X).hom :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback K X)
    (SSet.leftFibrations_pullbackObjObjπ hX
      (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to K) X.hom
        initialIsInitial))

end fibrewisePower

end InfinityCat
