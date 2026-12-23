import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Mathlib.CategoryTheory.Limits.Over

/-!
# Colimits of prestacks with universal points

A cocone of prestacks whose maps are discrete left fibrations is a colimit as soon as every vertex
of its end is the image of a universal one: all others with this image are its images in the
diagram.  Simplices need not be looked at, as they lift uniquely from their first vertex.  The same
holds for every cocone pulled back from such a one.

So the Ran space of a curve is the colimit of its powers, the universal tuple of a finite subset
being the subset indexed by itself, and a prestack over the Ran space is the colimit of its
restrictions to the powers.

## Main results

* `DerivedGeometry.Prestack.nonempty_isColimit_of_universal_point`
* `DerivedGeometry.Prestack.nonempty_isColimit_of_isPullback`
-/

universe v₁ u₁ w u

open CategoryTheory Limits Simplicial Opposite InfinityCat

namespace DerivedGeometry

/-- A cocone of sets is a colimit if each element of its vertex is the image of an element of which
all others with this image are images. -/
theorem nonempty_isColimit_of_universal_element {J : Type u₁} [Category.{v₁} J] {F : J ⥤ Type w}
    (c : Cocone F)
    (h : ∀ z : c.pt, ∃ (j : J) (s : F.obj j), c.ι.app j s = z ∧
      ∀ (i : J) (t : F.obj i), c.ι.app i t = z → ∃ f : j ⟶ i, F.map f s = t) :
    Nonempty (IsColimit c) := by
  choose j s hs hu using h
  refine ⟨{ desc := fun d => ↾fun z => d.ι.app (j z) (s z), fac := fun d i => ?_,
            uniq := fun d m hm => ?_ }⟩
  · ext t
    obtain ⟨f, hf⟩ := hu _ i t rfl
    exact (ConcreteCategory.congr_hom (d.w f) _).symm.trans (congrArg (d.ι.app i) hf)
  · ext z
    exact (congrArg m (hs z)).symm.trans (ConcreteCategory.congr_hom (hm (j z)) (s z))

namespace Prestack

variable {k : Type u} [CommRing k] {J : Type u₁} [Category.{v₁} J] {F F' : J ⥤ Prestack k}
  (c : Cocone F)

/-- **A cocone of prestacks with universal points is a colimit**, if its maps are discrete left
fibrations. -/
theorem nonempty_isColimit_of_universal_point
    (hc : ∀ j, IsDiscreteLeftFibration (Hom.points (c.ι.app j)))
    (h : ∀ z : c.pt.points _⦋0⦌, ∃ (j : J) (s : (F.obj j).points _⦋0⦌),
      (Hom.points (c.ι.app j)).app _ s = z ∧
      ∀ (i : J) (t : (F.obj i).points _⦋0⦌), (Hom.points (c.ι.app i)).app _ t = z →
        ∃ f : j ⟶ i, (Hom.points (F.map f)).app _ s = t) :
    Nonempty (IsColimit c) := by
  have key : ∀ n : SimplexCategoryᵒᵖ, Nonempty (IsColimit (((evaluation _ _).obj n).mapCocone
      ((Over.forget _).mapCocone ((ObjectProperty.ι _).mapCocone c)))) := by
    rintro ⟨n⟩
    induction n using SimplexCategory.rec with
    | _ n =>
    refine nonempty_isColimit_of_universal_element _ fun z => ?_
    obtain ⟨j, s, hs, hu⟩ := h (vertexOf (X := c.pt.points) z 0)
    obtain ⟨y, ⟨hy, hys⟩, -⟩ := hc j n z s hs
    refine ⟨j, y, hy, fun i t ht => ?_⟩
    obtain ⟨f, hf⟩ := hu i (vertexOf (X := (F.obj i).points) t 0)
      ((vertexOf_app _ t 0).symm.trans (congrArg (vertexOf · 0) ht))
    refine ⟨f, (hc i).eq_of_app_eq ?_ ?_⟩
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (c.w f)) _)
        y).trans hy).trans ht.symm
    · exact (vertexOf_app _ y 0).trans ((congrArg _ hys).trans hf)
  exact ⟨isColimitOfReflects (ObjectProperty.ι _) (isColimitOfReflects (Over.forget _)
    (evaluationJointlyReflectsColimits _ fun n => (key n).some))⟩

/-- **A cocone pulled back from one with universal points is a colimit.** -/
theorem nonempty_isColimit_of_isPullback
    (hc : ∀ j, IsDiscreteLeftFibration (Hom.points (c.ι.app j)))
    (h : ∀ z : c.pt.points _⦋0⦌, ∃ (j : J) (s : (F.obj j).points _⦋0⦌),
      (Hom.points (c.ι.app j)).app _ s = z ∧
      ∀ (i : J) (t : (F.obj i).points _⦋0⦌), (Hom.points (c.ι.app i)).app _ t = z →
        ∃ f : j ⟶ i, (Hom.points (F.map f)).app _ s = t)
    (c' : Cocone F') (a : F' ⟶ F) (b : c'.pt ⟶ c.pt)
    (sq : ∀ j, IsPullback (Hom.points (c'.ι.app j)) (Hom.points (a.app j)) (Hom.points b)
      (Hom.points (c.ι.app j))) :
    Nonempty (IsColimit c') := by
  refine nonempty_isColimit_of_universal_point c' (fun j => (hc j).of_isPullback (sq j).flip)
    fun z => ?_
  have hsq : ∀ j, IsPullback ((Hom.points (c'.ι.app j)).app (op ⦋0⦌))
      ((Hom.points (a.app j)).app (op ⦋0⦌)) ((Hom.points b).app (op ⦋0⦌))
      ((Hom.points (c.ι.app j)).app (op ⦋0⦌)) := fun j => (sq j).map ((evaluation _ _).obj _)
  simp only [Types.isPullback_iff] at hsq
  obtain ⟨j, s, hs, hu⟩ := h ((Hom.points b).app _ z)
  obtain ⟨p, hp, hp'⟩ := (hsq j).2.2 z s hs.symm
  refine ⟨j, p, hp, fun i t ht => ?_⟩
  obtain ⟨f, hf⟩ := hu i ((Hom.points (a.app i)).app _ t)
    ((ConcreteCategory.congr_hom (hsq i).1 t).symm.trans (congrArg ((Hom.points b).app _) ht))
  refine ⟨f, (hsq i).2.1 _ _ ⟨?_, ?_⟩⟩
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (c'.w f)) _)
      p).trans hp).trans ht.symm
  · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points (a.naturality f))
      _) p).trans (congrArg ((Hom.points (F.map f)).app _) hp')).trans hf

end Prestack

end DerivedGeometry
