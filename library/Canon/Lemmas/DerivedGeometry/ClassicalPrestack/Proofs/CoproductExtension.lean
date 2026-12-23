import Canon.DerivedGeometry.CechPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Coproduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.FurtherNotions.WeaklyAffine.UnionSheaves

/-!
# Maps out of the extension of a coproduct

The left Kan extension of a coproduct of prestacks in groupoids on ordinary algebras has the maps of
the disjoint union of the extensions of the summands.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.fromUnion X'`: the map from the disjoint union.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_fromUnion`: maps out of both agree.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

section Union

variable {ι : Type (u + 1)}

/-- A disjoint union of left anodyne maps is left anodyne. -/
theorem leftAnodyne_familyUnion {F G : ι → SSet.{u + 1}} {f : familyUnion F ⟶ familyUnion G}
    (g : ∀ i, F i ⟶ G i) (hg : ∀ i, leftAnodyne (g i))
    (hf : ∀ i n x, f.app n ⟨i, x⟩ = ⟨i, (g i).app n x⟩) : leftAnodyne f := by
  intro A B p hp
  refine ⟨fun {top bot} sq => ?_⟩
  let inF (i) : F i ⟶ familyUnion F :=
    { app := fun _ => ↾fun x => ⟨i, x⟩
      naturality := fun _ _ _ => rfl }
  let inG (i) : G i ⟶ familyUnion G :=
    { app := fun _ => ↾fun x => ⟨i, x⟩
      naturality := fun _ _ _ => rfl }
  have h (i) : inF i ≫ f = g i ≫ inG i := by
    ext n x
    exact hf i n x
  have sq' (i) : CommSq (inF i ≫ top) (g i) p (inG i ≫ bot) :=
    ⟨by rw [Category.assoc, sq.w, ← Category.assoc, h, Category.assoc]⟩
  have hl : ∀ i, HasLiftingProperty (g i) p := fun i => hg i p hp
  refine ⟨⟨⟨familyUnion.desc fun i => (sq' i).lift, ?_, ?_⟩⟩⟩
  · ext n ⟨i, x⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (sq' i).fac_left n) x)
    exact congrArg ((familyUnion.desc fun i => (sq' i).lift).app n) (hf i n x)
  · ext n ⟨i, x⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (sq' i).fac_right n) x

variable {B : SSet.{u + 1}} {F G : ι → Over B} {A C : Over B} (a : ∀ i, F i ⟶ A)
  (ha : ∀ n, Function.Bijective fun p : Σ i, (F i).left.obj n => (a p.1).left.app n p.2)
  (g : ∀ i, F i ⟶ G i) (hg : ∀ i, leftAnodyne (g i).left) (c : ∀ i, G i ⟶ C) (η : A ⟶ C)
  (hη : leftAnodyne η.left) (h : ∀ i, a i ≫ η = g i ≫ c i)

include ha hg hη h in
/-- Left anodyne maps of the members of a disjoint union and of the union itself. -/
theorem isLocalAlong_familyUnion {f : Over.mk (familyUnion.desc fun i => (G i).hom) ⟶ C}
    (hf : f.left = familyUnion.desc fun i => (c i).left) {V : Over B} (hV : leftFibrations V.hom) :
    IsLocalAlong f V := by
  let α : Over.mk (familyUnion.desc fun i => (F i).hom) ⟶
      Over.mk (familyUnion.desc fun i => (G i).hom) := Over.homMk
    { app := fun n => ↾fun x => ⟨x.1, (g x.1).left.app n x.2⟩
      naturality := fun n m φ => ConcreteCategory.hom_ext _ _ fun x =>
        congrArg (Sigma.mk x.1) (NatTrans.naturality_apply (g x.1).left φ x.2) } (by
    ext n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (g x.1)) n) x.2)
  let β : Over.mk (familyUnion.desc fun i => (F i).hom) ⟶ A := Over.homMk
    (familyUnion.desc fun i => (a i).left) (by
    ext n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (a x.1)) n) x.2)
  have hα : IsLocalAlong α V := isLocalAlong_of_leftAnodyne α
    (leftAnodyne_familyUnion (fun i => (g i).left) hg fun _ _ _ => rfl) hV
  have hβ : IsLocalAlong β V := by
    have : IsIso ((Over.forget B).map β) := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n =>
      (isIso_iff_bijective _).2 (ha n)
    have : IsIso β := isIso_of_reflects_iso β (Over.forget B)
    exact isLocalAlong_of_isIso hV β
  have e : β ≫ η = α ≫ f := by
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, Over.comp_left, hf]
    ext n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.left) (h x.1)) n) x.2
  exact hα.of_comp_left (e ▸ hβ.comp (isLocalAlong_of_leftAnodyne η hη hV))

end Union

namespace ClassicalPrestack

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} (X' : ι → ClassicalPrestack k)

/-- The map from the disjoint union of the extensions to the extension of the coproduct. -/
def fromUnion :
    Prestack.disjointUnion (fun i => (X' i).toPrestack) ⟶ (coproduct X').toPrestack :=
  Prestack.disjointUnion.desc fun i => toPrestackMap (coproductι i)

/-- **Maps out of the extension of a coproduct** are those out of the disjoint union. -/
theorem isLocalAlong_fromUnion {V : Over (animatedAlgebras k)} (hV : leftFibrations V.hom) :
    IsLocalAlong (fromUnion X').hom V :=
  isLocalAlong_familyUnion (fun i => animatedPointsMap (coproductι i))
    bijective_pointsMap_coproductι (fun i => (X' i).toPrestackUnit)
    (fun i => leftFactorization.hi (Arrow.mk (X' i).animatedPoints.hom))
    (fun i => (toPrestackMap (coproductι i)).hom) (coproduct X').toPrestackUnit
    (leftFactorization.hi (Arrow.mk (coproduct X').animatedPoints.hom))
    (fun i => (toPrestackUnit_naturality (coproductι i)).symm) rfl hV

variable {X'} {X : ClassicalPrestack k}
  (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- The extension of a morphism on a coproduct restricts to those of its components. -/
theorem unionInclusion_fromUnion_comp (i : ι) :
    FurtherNotions.unionInclusion (fun i => (X' i).toPrestack) i ≫ fromUnion X' ≫
      toPrestackMap (coproductDesc F) = toPrestackMap (F i) := by
  have h : FurtherNotions.unionInclusion (fun i => (X' i).toPrestack) i ≫ fromUnion X' =
      toPrestackMap (coproductι i) := rfl
  have h' : (coproductι i).comp (coproductDesc F) = F i := rfl
  rw [← Category.assoc, h, ← toPrestackMap_comp, h']

end ClassicalPrestack

end DerivedGeometry
