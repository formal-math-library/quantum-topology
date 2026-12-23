/-
Different morphisms over the circle.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms

/-!
# Different morphisms over the circle

When morphisms over the circle are detected at the base point, two families have two different
morphisms exactly when their values have two different morphisms which both commute with the
monodromies.

* `FusionFieldTheory.isEquivalence_hoCat_map`: isomorphisms give equivalences.
* `FusionFieldTheory.nontrivial_map_iff`: the criterion.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (zeroFunctor)
open CobordismLow.DimensionOne (evalPower)

noncomputable section

namespace FusionFieldTheory

/-- The functor of an isomorphism on homotopy categories is an equivalence. -/
theorem isEquivalence_hoCat_map {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (φ : X ⟶ Y)
    [IsIso φ] : (hoCat.map φ).IsEquivalence := by
  have h₁ : hoCat.map φ ⋙ hoCat.map (inv φ) = 𝟭 _ := by
    rw [← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]
  have h₂ : hoCat.map (inv φ) ⋙ hoCat.map φ = 𝟭 _ := by
    rw [← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]
  exact (CategoryTheory.Equivalence.mk (hoCat.map φ) (hoCat.map (inv φ))
    (eqToIso h₁.symm) (eqToIso h₂)).isEquivalence_functor

/-- The functor of an isomorphism on homotopy categories is fully faithful. -/
theorem full_faithful_hoCat_map {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (φ : X ⟶ Y)
    [IsIso φ] : (hoCat.map φ).Full ∧ (hoCat.map φ).Faithful :=
  ⟨(isEquivalence_hoCat_map φ).full, (isEquivalence_hoCat_map φ).faithful⟩

/-- Morphisms between images of families in a space isomorphic to theirs, when the values at the
base point detect them: two exist exactly when two commute with the monodromies. -/
theorem nontrivial_map_iff {W T : NUpleSimplicialSpace.{0} 1}
    [SSet.KanComplex (W.zeroSlice _⦋0⦌)] {hW : IsCompleteNFoldSegal W}
    (hWc : IsCompleteNFoldSegal (powerSpace circle W)) (φ : powerSpace circle W ⟶ T) [IsIso φ]
    (B : T ⟶ W) (hB : φ ≫ B = evalPower W circleBase) (hfaith : (hoCat.map B).Faithful)
    {a b : (powerSpace circle W).Obj}
    {μ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
      hoCat.mk (objMap (evalPower W circleBase) a)}
    {ν : hoCat.mk (objMap (evalPower W circleBase) b) ⟶
      hoCat.mk (objMap (evalPower W circleBase) b)}
    (hμ : HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice))
    (hν : HoPoint.arrow ((zeroFunctor hW).map ν) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero b))).map (constMap W.zeroSlice)) :
    Nontrivial (hoCat.mk (objMap φ a) ⟶ hoCat.mk (objMap φ b)) ↔
      ∃ θ θ', θ ≠ θ' ∧ μ ≫ θ = θ ≫ ν ∧ μ ≫ θ' = θ' ≫ ν := by
  let G := hoCat.map φ
  let F := hoCat.map (evalPower W circleBase)
  obtain ⟨hfull, hG⟩ := full_faithful_hoCat_map φ
  have hF : F.Faithful := by
    change (hoCat.map _).Faithful
    rw [← hB, hoCat.map_comp]
    exact Functor.Faithful.comp _ _
  constructor
  · rintro ⟨f, g, hne⟩
    obtain ⟨f', rfl⟩ := G.map_surjective (X := hoCat.mk a) (Y := hoCat.mk b) f
    obtain ⟨g', rfl⟩ := G.map_surjective (X := hoCat.mk a) (Y := hoCat.mk b) g
    exact ⟨F.map f', F.map g', fun e ↦ hne (congrArg G.map (F.map_injective e)),
      (exists_map_eq_iff hWc hμ hν _).1 ⟨f', rfl⟩, (exists_map_eq_iff hWc hμ hν _).1 ⟨g', rfl⟩⟩
  · rintro ⟨θ, θ', hne, h, h'⟩
    obtain ⟨f, rfl⟩ := (exists_map_eq_iff hWc hμ hν θ).2 h
    obtain ⟨g, rfl⟩ := (exists_map_eq_iff hWc hμ hν θ').2 h'
    exact ⟨G.map f, G.map g, fun e ↦ hne (congrArg _ (G.map_injective e))⟩

end FusionFieldTheory
