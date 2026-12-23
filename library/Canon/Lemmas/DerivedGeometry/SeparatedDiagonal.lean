/-
The diagonals of separated maps of prestacks.
-/
import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ClosedDiagonal

/-!
# The diagonals of separated maps

## Main results

* `DerivedGeometry.Prestack.isSeparatedMap_iff_diagonal`: a map is separated exactly if its diagonal
  is a closed immersion.
-/

universe u

open CategoryTheory Limits Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {V X : Prestack k} {f : V ⟶ X}

/-- A map `f : V ⟶ X` of prestacks is separated exactly if its diagonal `V ⟶ V ×_X V` is a closed
immersion, that is, affine and surjective on `π₀`. -/
theorem isSeparatedMap_iff_diagonal (hf : SSet.leftFibrations (Hom.points f)) : IsSeparatedMap f ↔
    IsAffineMorphismWith (pullback.fst (Hom.points f) (Hom.points f) ≫ V.proj)
      {e : (animatedAlgebras k) _⦋1⦌ | Function.Surjective (animatedAlgebras.piZeroMap e)}
      (pullback.diagonal (Hom.points f)) := by
  have h := FurtherNotions.isAffineMorphismWith_diagonal_iff_forall hf X.property
  rw [FurtherNotions.isAffineMorphismWith_diagonal_iff hf X.property, Hom.points_proj] at h
  exact ⟨fun H => h.2 fun x _ hb => hb ▸ H x, fun H x => h.1 H x _ rfl⟩

end DerivedGeometry.Prestack
