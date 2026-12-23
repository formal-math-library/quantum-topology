import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal

/-!
# Maps out of an attached cell over a given map of the old diagram

Let a diagram be, up to a map along which restriction is a weak equivalence, the cobase change of a
cell.  Then the maps out of it with given restriction to the old diagram are the maps out of the
cell with the boundary this prescribes.

## Main results

* `CobordismLow.Local.exists_isWeakEquivalence_fibre_of_attached`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.Local

variable {N : ℕ} {O B X P Y : Diagram N} {w : O ⟶ X} {i : O ⟶ B} {a : X ⟶ P} {c : B ⟶ P}

/-- **Fibres over the old diagram.**  Restriction to the cell is a weak equivalence from the maps
out of `Y` over `o` to the maps out of the cell over the boundary of `o`. -/
theorem exists_isWeakEquivalence_fibre_of_attached {Z : Diagram N}
    (hZ : Canon.IsInjectivelyFibrant Z) (sq : IsPushout w i a c) (e : P ⟶ Y) [Mono a]
    [Mono (a ≫ e)] (he : Canon.IsWeakEquivalence (mapSpace.precomp e Z))
    (o : (Δ[0] : SSet.{0}) ⟶ mapSpace X Z) :
    ∃ r : pullback (mapSpace.precomp (a ≫ e) Z) o ⟶
        pullback (mapSpace.precomp i Z) (o ≫ mapSpace.precomp w Z),
      Canon.IsWeakEquivalence r ∧
        r ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.precomp (c ≫ e) Z := by
  have := Canon.mapSpace.fibration_precomp a hZ
  have := Canon.mapSpace.fibration_precomp (a ≫ e) hZ
  have := Canon.mapSpace.kanComplex hZ (X := X)
  have := Canon.kanComplex_point.{0}
  have h₁ := Canon.IsWeakEquivalence.pullback_map_left (f := mapSpace.precomp (a ≫ e) Z)
    (f' := mapSpace.precomp a Z) he (Canon.mapSpace.precomp_comp _ _ _).symm o
  let k := ((IsPullback.of_hasPullback (mapSpace.precomp a Z) o).paste_horiz
      (Canon.mapSpace.isPullback_precomp sq Z).flip).isoPullback
  refine ⟨_ ≫ k.hom, h₁.comp (.of_isIso k.hom), ?_⟩
  simp [k, pullback.map, Canon.mapSpace.precomp_comp, pullback.lift_fst_assoc]

end CobordismLow.Local
