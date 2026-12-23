import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Knot.CobordismCategory
import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarRest
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Cylinder
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Mathlib.CategoryTheory.Functor.Category

/-!
# The two categories of link cobordisms

A cobordism of links of period `2π`, cut to the slab, has product collars, and this gives a functor
from `Knot.LinkCob` to the category of links of period one and cobordisms up to isotopy fixed near
the ends.

## Main definitions

* `Knot.LinkCobordism.toCollared`: the collared cobordism in the slab.
* `Knot.LinkCob.toPeriodOne`: the functor.
-/

noncomputable section

open scoped Manifold ContDiff
open Set CategoryTheory

namespace Knot

namespace LinkCobordism

open Canon (SpaceTime)

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- In the slab a cobordism is a cylinder on its links near the ends. -/
theorem isCollared_toSlab (S : LinkCobordism L₀ L₁) : S.toSlab.IsCollared := by
  obtain ⟨a, ha, hbot⟩ := S.bottom'
  obtain ⟨b, hb, htop⟩ := S.top'
  set η := min (min a b) 1 / 2 with hη
  have h1 := min_le_left (min a b) 1
  have h2 := min_le_right (min a b) 1
  have hpos : 0 < min (min a b) 1 := lt_min (lt_min ha hb) one_pos
  refine ⟨η, half_pos hpos, fun x t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    rw [L₀.image_toPeriodOne]
    exact ⟨fun h => ((hbot t (by linarith [ht.2, min_le_left a b])).1 x).1 h.1,
      fun h => ⟨((hbot t (by linarith [ht.2, min_le_left a b])).1 x).2 h, hI⟩⟩
  · have hI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [L₁.image_toPeriodOne]
    exact ⟨fun h => ((htop t (show 1 - b < t by linarith [ht.1, min_le_right a b])).1 x).1 h.1,
      fun h => ⟨((htop t (show 1 - b < t by linarith [ht.1, min_le_right a b])).1 x).2 h, hI⟩⟩

/-- The collared cobordism in the slab. -/
def toCollared (S : LinkCobordism L₀ L₁) :
    Canon.CollaredCobordism L₀.toPeriodOne L₁.toPeriodOne :=
  ⟨S.toSlab, S.isCollared_toSlab⟩

@[simp] theorem toLinkCobordism_toCollared (S : LinkCobordism L₀ L₁) :
    S.toCollared.toLinkCobordism = S.toSlab := rfl

/-- Isotopic cobordisms have the same class in the slab. -/
theorem toHom_toCollared_eq {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    S.toCollared.toHom = S'.toCollared.toHom :=
  Quotient.sound ((isIsotopicRelBoundary_toSlab h).isIsotopicRelCollars S.isCollared_toSlab
    S'.isCollared_toSlab)

/-- The product cobordism is the product in the slab. -/
theorem toSlab_cylinder (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀) :
    (cylinder L).toSlab = Canon.LinkCobordism.product L.toPeriodOne :=
  (isCylinder_toSlab L).eq_product

/-- A stack is the stack in the slab. -/
theorem toSlab_stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    (S.stack S').toSlab =
      Canon.LinkCobordism.stack S.toSlab S'.toSlab S.isCollared_toSlab S'.isCollared_toSlab := by
  obtain ⟨hcar, hlow, hup⟩ := toSlab_stack_spec S S'
  have hlo : ∀ p : SpaceTime, (((Canon.LinkCobordism.rescale 0) p).1,
      ((Canon.LinkCobordism.rescale 0) p).2 / 2) = p := fun p => by
    simp [Canon.LinkCobordism.rescale_apply]
  have hhi : ∀ p : SpaceTime, (((Canon.LinkCobordism.rescale 1) p).1,
      (1 + ((Canon.LinkCobordism.rescale 1) p).2) / 2) = p := fun p => by
    simp [Canon.LinkCobordism.rescale_apply]
  have hst : ∀ u : SpaceTime,
      ((Canon.LinkCobordism.stretch u).1, (Canon.LinkCobordism.stretch u).2 / 2) = u := fun u => by
    simp [Canon.LinkCobordism.stretch_apply]
  refine (Canon.LinkCobordism.eq_of_isPositiveFrame_imp ?_ fun p u v h => ?_).symm
  · ext p
    rw [hcar]
    show p ∈ Canon.LinkCobordism.stackCarrier S.toSlab S'.toSlab ↔ _
    rw [Canon.LinkCobordism.mem_stackCarrier]
    constructor
    · rintro (h | h)
      exacts [Or.inl ⟨_, h, hlo p⟩, Or.inr ⟨_, h, hhi p⟩]
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl (by simpa [Canon.LinkCobordism.rescale_apply, mul_div_cancel₀] using hq)
      · exact Or.inr (by simpa [Canon.LinkCobordism.rescale_apply, mul_div_cancel₀] using hq)
  · rcases h with h | h
    · simpa only [hlo, hst] using hlow _ _ _ h
    · simpa only [hhi, hst] using hup _ _ _ h

/-- The class of a stack in the slab is the composite of the classes. -/
theorem toHom_toCollared_stack (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    (S.stack S').toCollared.toHom = S.toCollared.toHom ≫ S'.toCollared.toHom :=
  congrArg Canon.CollaredCobordism.toHom
    (show (⟨_, (S.stack S').isCollared_toSlab⟩ : Canon.CollaredCobordism _ _) =
        S.toCollared.stack S'.toCollared by
      simp only [toSlab_stack]; rfl)

end LinkCobordism

namespace LinkCob

/-- Link cobordisms up to isotopy, read in the category of links of period one. -/
def toPeriodOne : LinkCob ⥤ Canon.Link where
  obj X := X.2.toPeriodOne
  map f := Quot.lift (fun S : LinkCobordism _ _ => S.toCollared.toHom)
    (fun _ _ h => LinkCobordism.toHom_toCollared_eq h) f
  map_id X := congrArg Canon.CollaredCobordism.toHom
    (show (LinkCobordism.cylinder X.2).toCollared = Canon.CollaredCobordism.product _ by
      simp only [LinkCobordism.toCollared, LinkCobordism.toSlab_cylinder]; rfl)
  map_comp := by
    rintro X Y Z ⟨S⟩ ⟨S'⟩
    exact LinkCobordism.toHom_toCollared_stack S S'

@[simp] theorem toPeriodOne_map_homMk {X Y : LinkCob} (S : LinkCobordism X.2 Y.2) :
    toPeriodOne.map (homMk S) = S.toCollared.toHom := rfl

end LinkCob

end Knot

end
