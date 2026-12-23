import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCoproduct

/-!
# Quasi-coherent sheaves on a coproduct of prestacks

Let `f i : Y' i ⟶ Y` be maps of prestacks such that every simplex of points of `Y` comes from
exactly one simplex of points of one `Y' i`. Then the same holds for dg points, so a simplex of
quasi-coherent sheaves on `Y` is the same as a family of simplices of quasi-coherent sheaves on
the `Y' i` with one parameter: sheaves on a coproduct are families of sheaves on the summands,
as for the components of a Picard stack.

## Main results

* `DerivedGeometry.Prestack.bijective_dgPointsMap`: dg points of a coproduct.
* `DerivedGeometry.Prestack.pullback_jointly_injective`,
  `DerivedGeometry.Prestack.exists_pullback_eq`: quasi-coherent sheaves on a coproduct.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} {Y : Prestack k} {Y' : ι → Prestack k}
  (f : ∀ i, Y' i ⟶ Y)

/-- If the points of `Y` are the disjoint union of the points of the `Y' i`, so are the dg
points. -/
theorem bijective_dgPointsMap
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n => (Hom.points (f p.1)).app n p.2)
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (dgPoints (Y' i) : SSet.{u + 1}).obj n =>
      (dgPointsMap (f p.1)).app n p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, ⟨x, R⟩, hx⟩ ⟨j, ⟨y, S⟩, hy⟩ h
    have h' := congrArg Subtype.val h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 ((hf n).1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) h₁)
    obtain rfl := eq_of_heq h₃
    obtain rfl : R = S := h₂
    rfl
  · rintro ⟨⟨x, R⟩, hx⟩
    obtain ⟨⟨i, x'⟩, rfl⟩ := (hf n).2 x
    refine ⟨⟨i, (x', R), ?_⟩, rfl⟩
    change (Y' i).proj.app n x' = (toAnimated k).app n R
    rw [← Hom.points_proj (f i), NatTrans.comp_app_apply]
    exact hx

variable [Algebra ℚ k]

/-- A simplex of quasi-coherent sheaves on a coproduct is determined by its pullbacks to the
summands and its parameter. -/
theorem pullback_jointly_injective
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n => (Hom.points (f p.1)).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) {y y' : (QCohTensor Y : SSet.{u + 1}).obj Δ}
    (hτ : (qcohProj Y).app Δ y = (qcohProj Y).app Δ y')
    (h : ∀ i, (pullback (f i)).app Δ y = (pullback (f i)).app Δ y') : y = y' :=
  InfinityCat.coCartesianSectionsRestrict_jointly_injective (fun i => dgPointsMap (f i)) _ _
    (bijective_dgPointsMap f hf) Δ hτ fun i => Subtype.ext (congrArg Subtype.val (h i) :)

/-- A family of simplices of quasi-coherent sheaves on the summands with one parameter glues to
a simplex of quasi-coherent sheaves on the coproduct. -/
theorem exists_pullback_eq
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n => (Hom.points (f p.1)).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) (τ : InfinityCat.NFin.{u + 1}.obj Δ)
    (x : ∀ i, (QCohTensor (Y' i) : SSet.{u + 1}).obj Δ)
    (hx : ∀ i, (qcohProj (Y' i)).app Δ (x i) = τ) :
    ∃ y : (QCohTensor Y : SSet.{u + 1}).obj Δ,
      (qcohProj Y).app Δ y = τ ∧ ∀ i, (pullback (f i)).app Δ y = x i := by
  have e : ∀ i, QCohTensor (Y' i) = InfinityCat.coCartesianSections (moduleFamilyProj k)
      (dgPointsMap (f i) ▷ InfinityCat.NFin.{u + 1} ≫
        dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) := fun i => by
    rw [QCohTensor, ← comp_whiskerRight, dgPointsMap_algebra]
  obtain ⟨y, hy, hy'⟩ := InfinityCat.exists_coCartesianSectionsRestrict_eq
    (fun i => dgPointsMap (f i)) (moduleFamilyProj k)
    (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) (bijective_dgPointsMap f hf) Δ τ
    (fun i => ⟨(x i).1, e i ▸ (x i).2⟩) hx
  exact ⟨y, hy, fun i => Subtype.ext (congrArg Subtype.val (hy' i) :)⟩

end DerivedGeometry.Prestack
