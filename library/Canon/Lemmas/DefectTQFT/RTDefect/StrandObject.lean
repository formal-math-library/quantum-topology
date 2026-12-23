/-
The objects at the punctures on walls.
-/
import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing

/-!
# The objects at the punctures on walls

## Main results

* `DefectTQFT.RTDefect.StrandLabel.nonempty_obj_wall_iso`: at a puncture on a wall with the algebra
  `Y ⊠ Z` there is the object `Y ⊗ Z`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- At a puncture on a wall with the algebra `Y ⊠ Z` there is the object `Y ⊗ Z` of the product of
the regions, `Y` from the region that the normal of the wall leaves and `Z` from the one that it
enters. -/
theorem StrandLabel.nonempty_obj_wall_iso {I : Finset ι} {w : WallAmong P I} {Y : C w.1.source}
    {Z : C w.1.target} (e : w.1.surface.obj ≅ (P _ _).pairing.obj (Y, Z)) (s : ℤˣ) :
    Nonempty (StrandLabel.obj (.inr (w, s) : StrandLabel P E I) ≅
      (regionFunctor E I w.2.1).obj Y ⊗ (regionFunctor E I w.2.2).obj Z) :=
  ⟨(wallFunctor P E I w.2.1 w.2.2).mapIso e ≪≫ (wallFunctorIso P E I w.2.1 w.2.2).app (Y, Z)⟩

end DefectTQFT.RTDefect
