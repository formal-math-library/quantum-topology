import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FibreComparison
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelDiagram
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.StrictArrows

/-!
# Rigidity of levels

Natural families of classes of edges out of a level diagram are those of its value at the
one-point set.  So if the rings of a diagram `z` are pushouts of that at the one point along the
levels, a natural map from `z` is bijective on rings as soon as it is so at the one point and its
composite from the levels makes the rings quotients by the ideals generated at the one point.

## Main definitions and results

* `InfinityCat.componentClassTransformation`: the classes of the components of a homotopy,
  naturally.
* `DerivedGeometry.tuplePower.IsLevelDiagram.natTrans_ext`: rigidity.
* `DerivedGeometry.SupportConditions.bijective_map_app_of_isPushout`: the bijection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

variable {J : Type (u + 1)} [SmallCategory J] {X : SSet.{u + 1}} [Quasicategory X]
  {F G : nerve J ⟶ X}

/-- The classes of the components of a homotopy of diagrams, naturally. -/
def componentClassTransformation (h : nerve J ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) :
    nerveClasses F ⟶ nerveClasses G where
  app j := homMk (component h h₀ h₁ (nerveEquiv.symm j)).toTruncated
  naturality _ _ f := (homMk_component_square h h₀ h₁ (nerve.edgeMk f)).symm

theorem componentClassTransformation_app (h : nerve J ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = F)
    (h₁ : ι₁ ≫ h = G) (j : J) : (componentClassTransformation h h₀ h₁).app j =
      homMk (component h h₀ h₁ (nerveEquiv.symm j)).toTruncated :=
  rfl

end InfinityCat

namespace DerivedGeometry

open tuplePower (SmallIndex singleton IsLevelDiagram)

variable {K : SSet.{u + 1}} [Quasicategory K] {L : nerve SmallIndex.{u} ⟶ K}

/-- **Natural families of edges out of levels agree when they agree at the one-point set.** -/
theorem tuplePower.IsLevelDiagram.natTrans_ext (hL : IsLevelDiagram L)
    {z : nerve SmallIndex.{u} ⟶ K} {g g' : nerveClasses L ⟶ nerveClasses z}
    (h : g.app singleton = g'.app singleton) : g = g' := by
  ext T
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (g.app T)
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (g'.app T)
  refine he.symm.trans ((hL.homMk_ext T _ e e' fun θ => ?_).trans he')
  refine Eq.trans (congrArg (_ ≫ ·) he) (Eq.trans ?_ (congrArg (_ ≫ ·) he').symm)
  exact (g.naturality θ).trans ((congrArg (· ≫ _) h).trans (g'.naturality θ).symm)

namespace SupportConditions

variable {k : Type u} [CommRing k] (p : K ⟶ nerve (CommAlgCat.{u} k))
  {z y : nerve SmallIndex.{u} ⟶ K}

/-- **A map out of pushouts of the levels is bijective on rings** when it is at the one point and
the rings of its target are quotients of those of the levels by ideals generated there. -/
theorem bijective_map_app_of_isPushout (hL : IsLevelDiagram L)
    (c : nerveClasses L ⟶ nerveClasses z) (η : nerveClasses z ⟶ nerveClasses y)
    (g : nerveClasses L ⟶ nerveClasses y)
    (h : c.app singleton ≫ η.app singleton = g.app singleton) {T : SmallIndex.{u}}
    (θ : singleton ⟶ T)
    (sq : IsPushout ((indexFunctor p).map (c.app singleton))
      ((indexFunctor p).map ((nerveClasses L).map θ))
      ((indexFunctor p).map ((nerveClasses z).map θ)) ((indexFunctor p).map (c.app T)))
    (hη : Function.Bijective ((indexFunctor p).map (η.app singleton)).hom)
    (hg₀ : Function.Surjective ((indexFunctor p).map (g.app singleton)).hom)
    (hg : Function.Surjective ((indexFunctor p).map (g.app T)).hom)
    (hker : RingHom.ker ((indexFunctor p).map (g.app T)).hom ≤
      (RingHom.ker ((indexFunctor p).map (g.app singleton)).hom).map
        ((indexFunctor p).map ((nerveClasses L).map θ)).hom) :
    Function.Bijective ((indexFunctor p).map (η.app T)).hom := by
  obtain rfl : c ≫ η = g := hL.natTrans_ext h
  simp only [NatTrans.comp_app, Functor.map_comp] at hg₀ hg hker
  exact bijective_of_isPushout sq hη hg₀ hg hker

end SupportConditions

end DerivedGeometry
