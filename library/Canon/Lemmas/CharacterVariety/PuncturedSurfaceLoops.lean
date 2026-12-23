/-
Loops of winding number one on a punctured torus and on the punctured plane.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Surface.SimpleLoopTwoPoints

/-!
# Loops of winding number one on a punctured torus and on the punctured plane

Two families of surfaces with punctures in which a class of loops with a prescribed winding
number is at hand.

* On the torus `Circle × Circle` without a set `V` of punctures that misses a circle
  `{(z, w) | z}`, the class of this circle in the complement of `V` has winding number one
  along the first coordinate of the torus
  (`FundamentalGroup.exists_hom_map_subtypeVal_eq_ofAdd_one_torus`): a class of loops of the
  punctured torus on which a homomorphism from the fundamental group of the torus itself, to
  the integers, takes the value one.
* On the plane without the origin, the class of the unit circle has winding number one around
  the origin (`FundamentalGroup.exists_hom_eq_ofAdd_one_puncturedPlane`).
-/

namespace FundamentalGroup

/-- On the torus without a set `V` of punctures that misses the circle of the points `(z, w)`,
for a fixed `w`: a class of loops of the complement of `V` and a homomorphism from the
fundamental group of the torus to the integers that takes the value one on the image of this
class.  The class is that of the circle, and the homomorphism is the winding number along the
first coordinate. -/
theorem exists_hom_map_subtypeVal_eq_ofAdd_one_torus (V : Set (Circle × Circle)) (w : Circle)
    (h : ∀ z : Circle, (z, w) ∉ V) :
    ∃ (g : FundamentalGroup (Vᶜ : Set (Circle × Circle)) ⟨(1, w), h 1⟩)
      (W : FundamentalGroup (Circle × Circle) (1, w) →* Multiplicative ℤ),
      W (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ g) =
        Multiplicative.ofAdd 1 := by
  let c : C(Circle, (Vᶜ : Set (Circle × Circle))) :=
    ⟨fun z => ⟨(z, w), h z⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let i : C((Vᶜ : Set (Circle × Circle)), Circle × Circle) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨circleClass c, (Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
    (FundamentalGroup.map ContinuousMap.fst (1, w)), ?_⟩
  have h1 := (Circle.representsLoop_iff (ContinuousMap.fst.comp (i.comp c)) _).1
    (((representsLoop_circleClass c).map i).map ContinuousMap.fst)
  rw [show ContinuousMap.fst.comp (i.comp c) = ContinuousMap.id Circle from rfl,
    Circle.degree_id] at h1
  exact h1

/-- On the plane without the origin, with base point `1`: a class of loops and a homomorphism
from the fundamental group to the integers that takes the value one on it.  The class is that
of the unit circle, and the homomorphism is the winding number around the origin. -/
theorem exists_hom_eq_ofAdd_one_puncturedPlane :
    ∃ (g : FundamentalGroup (({0} : Set ℂ)ᶜ : Set ℂ) ⟨1, one_ne_zero⟩)
      (W : FundamentalGroup (({0} : Set ℂ)ᶜ : Set ℂ) ⟨1, one_ne_zero⟩ →* Multiplicative ℤ),
      W g = Multiplicative.ofAdd 1 := by
  let ι : C((({0} : Set ℂ)ᶜ : Set ℂ), ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hp : ∀ y, ι y ≠ 0 := fun y => y.2
  let c : C(Circle, (({0} : Set ℂ)ᶜ : Set ℂ)) :=
    ⟨fun z => ⟨(z : ℂ), Circle.coe_ne_zero z⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let d : C((({0} : Set ℂ)ᶜ : Set ℂ), Circle) := Surface.Disc.directionFrom 0 ι hp
  refine ⟨circleClass c, (Circle.fundamentalGroupEquiv (d (c 1))).toMonoidHom.comp
    (FundamentalGroup.map d (c 1)), ?_⟩
  have h1 := (Circle.representsLoop_iff (d.comp c) _).1 ((representsLoop_circleClass c).map d)
  rw [Surface.SimpleLoop.degree_directionFrom_comp_of_eq_add ι 0 hp (α := c)
    (fun z => (add_zero _).symm)] at h1
  exact h1

end FundamentalGroup
