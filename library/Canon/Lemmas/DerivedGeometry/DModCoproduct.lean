import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.QCohCoproduct

/-!
# D-modules on a coproduct of prestacks

If the points of `Y` are the disjoint union of the points of the `Y' i`, so are those of the de
Rham prestacks, which only evaluate the same functors at reduced quotients. So D-modules on a
coproduct are families of D-modules on the summands, as for the components of a Picard stack.

## Main results

* `DerivedGeometry.Prestack.bijective_deRhamMap`: de Rham prestacks commute with coproducts.
* `DerivedGeometry.Prestack.dmodPullback_jointly_injective`,
  `DerivedGeometry.Prestack.exists_dmodPullback_eq`: D-modules on a coproduct.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} {Y : Prestack k} {Y' : ι → Prestack k}
  (f : ∀ i, Y' i ⟶ Y)

/-- If the points of `Y` are the disjoint union of the points of the `Y' i`, so are those of the
de Rham prestacks. -/
theorem bijective_deRhamMap
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n => (Hom.points (f p.1)).app n p.2)
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (deRham (Y' i)).points.obj n =>
      (Hom.points (deRhamMap (f p.1))).app n p.2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, ⟨x, a⟩, hx⟩ ⟨j, ⟨y, b⟩, hy⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨rfl, h₃⟩ := Sigma.mk.inj_iff.1 ((hf n).1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) h₁)
    obtain rfl := eq_of_heq h₃
    obtain rfl : a = b := h₂
    rfl
  · rintro ⟨⟨x, a⟩, hx⟩
    obtain ⟨⟨i, x'⟩, rfl⟩ := (hf n).2 x
    refine ⟨⟨i, (x', a), ?_⟩, rfl⟩
    change (Y' i).proj.app n x' = (animatedAlgebras.reducedPoints k).app n a
    rw [← Hom.points_proj (f i), NatTrans.comp_app_apply]
    exact hx

variable [Algebra ℚ k]

/-- A simplex of D-modules on a coproduct is determined by its pullbacks to the summands and its
parameter. -/
theorem dmodPullback_jointly_injective
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n => (Hom.points (f p.1)).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) {y y' : (DModTensor Y : SSet.{u + 1}).obj Δ}
    (hτ : (dmodProj Y).app Δ y = (dmodProj Y).app Δ y')
    (h : ∀ i, (dmodPullback (f i)).app Δ y = (dmodPullback (f i)).app Δ y') : y = y' :=
  pullback_jointly_injective (fun i => deRhamMap (f i)) (bijective_deRhamMap f hf) Δ hτ h

/-- A family of simplices of D-modules on the summands with one parameter glues to a simplex of
D-modules on the coproduct. -/
theorem exists_dmodPullback_eq
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n => (Hom.points (f p.1)).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) (τ : InfinityCat.NFin.{u + 1}.obj Δ)
    (x : ∀ i, (DModTensor (Y' i) : SSet.{u + 1}).obj Δ)
    (hx : ∀ i, (dmodProj (Y' i)).app Δ (x i) = τ) :
    ∃ y : (DModTensor Y : SSet.{u + 1}).obj Δ,
      (dmodProj Y).app Δ y = τ ∧ ∀ i, (dmodPullback (f i)).app Δ y = x i :=
  exists_pullback_eq (fun i => deRhamMap (f i)) (bijective_deRhamMap f hf) Δ τ x hx

end DerivedGeometry.Prestack
