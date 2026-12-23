import Canon.Lemmas.DerivedGeometry.RanContractible.Vanishing
import Canon.Lemmas.InfinityCat.NerveBarTrivialFibration
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Points with the morphisms in the universe of the points

The points of a functor on finitely generated algebras form a category with small hom-sets; after
lifting the morphisms it is small one universe up.  A simplicial diagram on it whose homology
functors are `A ↦ A ⊗ W` is acyclic at any nontrivial point as soon as those functors have no
higher derived limits and only constant families.

## Main results

* `DerivedGeometry.RanContractible.isAcyclicAt_of_homology`
-/

universe u

open CategoryTheory Limits Opposite Abelian InfinityCat.RelativeNerve
  CategoryTheory.SimplicialObject

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [Field k]

attribute [local instance 2000] CommRing.toRing Functor.hasLimits_moduleCat_succ

variable (G : Algebras k ⥤ Type u)

/-- The category of points, made small one universe up. -/
abbrev SmallPoints : Type (u + 1) := ULiftHom.{u + 1} (Points G)

/-- Functors on points are functors on the small category of points. -/
def toSmall :
    (Points G ⥤ ModuleCat.{u + 1} k) ≌ (SmallPoints G ⥤ ModuleCat.{u + 1} k) :=
  ULiftHom.equiv.congrLeft

instance additive_toSmall : (toSmall G).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

instance additive_toSmall_inverse : (toSmall G).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

instance enoughProjectives_small : EnoughProjectives (SmallPoints G ⥤ ModuleCat.{u + 1} k) :=
  (toSmall G).enoughProjectives_iff.1 inferInstance

instance hasExt_small : HasExt.{u + 1} (SmallPoints G ⥤ ModuleCat.{u + 1} k) :=
  hasExt_of_enoughProjectives _

variable {G}

/-- Higher derived limits vanish on the small category of points as they do on the points. -/
theorem subsingleton_ext_toSmall (W : ModuleCat.{u + 1} k) (q : ℕ)
    [Subsingleton (Cohomology G W q)] :
    Subsingleton (Ext.{u + 1} (constantRing k (SmallPoints G))
      ((toSmall G).functor.obj ((sections G).obj W)) q) := by
  have h := Ext.bijective_unit_comp_map (toSmall G).toAdjunction (one G)
    ((toSmall G).functor.obj ((sections G).obj W)) q
  have h' : Subsingleton (Ext.{u + 1} (one G)
      ((toSmall G).inverse.obj ((toSmall G).functor.obj ((sections G).obj W))) q) :=
    @Equiv.subsingleton _ _ ((extFunctorObj (one G) q).mapIso
      ((toSmall G).unitIso.app ((sections G).obj W))).symm.addCommGroupIsoToAddEquiv.toEquiv ‹_›
  exact @Function.Injective.subsingleton _ _ _ h.injective h'

/-- A natural family of classes that vanishes at a nontrivial point vanishes. -/
theorem detected_toSmall (hG : HasConstantFamilies G) (a₀ : Points G) [Nontrivial a₀.1.1]
    (W : ModuleCat.{u + 1} k)
    (φ : constantRing k (SmallPoints G) ⟶ (toSmall G).functor.obj ((sections G).obj W))
    (hφ : φ.app (ULiftHom.objUp a₀) (ULift.up 1) = 0) : φ = 0 := by
  let s : one G ⟶ (sections G).obj W :=
    { app := fun a => φ.app (ULiftHom.objUp a)
      naturality := fun _ _ f => φ.naturality (ULiftHom.up.map f) }
  obtain ⟨w, hw⟩ := (bijective_constant hG a₀ W).2 s
  have hw0 : w = 0 := by
    refine constant_unique a₀ (forget₂ _ AddCommGrpCat) ?_
    refine ((sectionOf_app W w a₀).symm.trans ?_).trans (map_zero (unit a₀.1 W).hom).symm
    exact (congrArg (fun t : one G ⟶ _ => t.app a₀ (ULift.up 1)) hw).trans hφ
  subst hw0
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun ⟨r⟩ => ?_))
  have hr : (ULift.up r : ULift.{u + 1} k) = r • ULift.up 1 := ULift.ext _ _ (mul_one r).symm
  change φ.app a (ULift.up r) = 0
  have h1 : φ.app a (ULift.up 1) = 0 :=
    ((congr($(hw.symm).app a.objDown (ULift.up 1))).trans (sectionOf_app W 0 a.objDown)).trans
      (map_zero (unit a.objDown.1 W).hom)
  rw [hr]
  exact (LinearMap.ker (φ.app a).hom).smul_mem r h1

/-- A diagram on points whose homology is `A ⊗ W` is acyclic at every nontrivial point. -/
theorem isAcyclicAt_of_homology (hG : HasConstantFamilies G) (a₀ : Points G) [Nontrivial a₀.1.1]
    (hvanish : ∀ (W : ModuleCat.{u + 1} k) (q : ℕ), Subsingleton (Cohomology G W (q + 1)))
    (F : SimplicialObject (SmallPoints G ⥤ ModuleCat.{u + 1} k)) (W : ℕ → ModuleCat.{u + 1} k)
    (e : ∀ n, (mooreChains F).homology n ≅
      (toSmall G).functor.obj ((sections G).obj (W n))) :
    IsAcyclicAt.{u + 1} F (ULiftHom.objUp a₀) where
  subsingleton_ext n q :=
    have := hvanish (W n) q
    have := subsingleton_ext_toSmall (G := G) (W n) (q + 1)
    subsingleton_ext_of_iso (e n).symm
  detected n φ hφ := by
    rw [← cancel_mono (e n).hom, zero_comp]
    refine detected_toSmall hG a₀ (W n) _ ?_
    exact (congrArg ((e n).hom.app (ULiftHom.objUp a₀)) hφ).trans
      (map_zero ((e n).hom.app (ULiftHom.objUp a₀)).hom)

end DerivedGeometry.RanContractible
