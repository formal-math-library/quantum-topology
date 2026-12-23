/-
The extension of the points of a prestack along arrows is unique up to homotopy.
-/
import Canon.DerivedGeometry.DModFamily
import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointExtension
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy

/-!
# Uniqueness of the extension of points along arrows

Points of a prestack extend along the arrows out of their algebras, and any two extensions are
homotopic.  So the maps of dg points that they induce are homotopic too.

## Main results

* `DerivedGeometry.Prestack.IsPointExtension.exists_homotopy`
* `DerivedGeometry.Prestack.IsPointExtension.exists_homotopy_deRhamPointsMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack.IsPointExtension

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}} {Y : Prestack k} {f : K ⟶ Y.points}
  {ev ev' : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points}

/-- **Uniqueness.**  Two extensions of the same points are homotopic over the ends of the arrows, by
a homotopy that does not move the points. -/
theorem exists_homotopy (h : IsPointExtension f ev) (h' : IsPointExtension f ev') :
    ∃ H : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points,
      ι₀ ≫ H = ev ∧ ι₁ ≫ H = ev' ∧ H ≫ Y.proj = fst _ _ ≫ arrowsFrom.target _ ∧
        arrowsFrom.identity _ ▷ Δ[1] ≫ H = fst _ _ ≫ f := by
  have := mono_of_mono_fac (arrowsFrom.identity_base (f ≫ Y.proj))
  obtain ⟨H, H₀, H₁, hH, hi⟩ := Y.property.exists_homotopy_of_leftAnodyne _
    (arrowsFrom.leftAnodyne_identity (f ≫ Y.proj)) ev ev' (h.2.trans h'.2.symm)
    (h.1.trans h'.1.symm)
  exact ⟨H, H₀, H₁, by rw [hH, h.1], by rw [hi, h.2]⟩

/-- The maps of dg points that two extensions induce are homotopic over the dg algebras. -/
theorem exists_homotopy_deRhamPointsMap [Algebra ℚ k] (h : IsPointExtension f ev)
    (h' : IsPointExtension f ev') :
    ∃ W : (deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj)) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        dgPoints (deRham Y),
      ι₀ ≫ W = deRhamPointsMap ev h.1 ∧ ι₁ ≫ W = deRhamPointsMap ev' h'.1 ∧
        W ≫ dgPoints.algebra _ = fst _ _ ≫ deRhamPointsOfFamily.algebra _ := by
  obtain ⟨H, rfl, rfl, hH, -⟩ := exists_homotopy h h'
  let P := deRhamPointsOfFamily (arrowsFrom.target (f ≫ Y.proj))
  let W₀ : (P : SSet.{u + 1}) ⊗ Δ[1] ⟶ (deRham Y).points := Subcomplex.lift
    (lift ((P.ι ≫ fst _ _) ▷ Δ[1] ≫ H) (fst _ _ ≫ P.ι ≫ snd _ _ ≫ toAnimated k)) (by
      rintro d _ ⟨z, rfl⟩
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
        (((P.ι ≫ fst _ _) ▷ Δ[1]).app d z)
      exact h₁.trans z.1.2)
  refine ⟨Subcomplex.lift (lift W₀ (fst _ _ ≫ deRhamPointsOfFamily.algebra _)) ?_, rfl, rfl, rfl⟩
  rintro d _ ⟨z, rfl⟩
  rfl

end DerivedGeometry.Prestack.IsPointExtension
