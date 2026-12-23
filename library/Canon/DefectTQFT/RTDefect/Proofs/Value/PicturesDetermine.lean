/-
Pictures determine the maps of wall models.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureExists
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureMap
import Canon.DefectTQFT.RTDefect.Proofs.Value.ModelValue

/-!
# Pictures determine maps

Every wall model has a picture, and in a Reshetikhin–Turaev theory of a modular category all its
pictures have one map.

## Main results

* `FieldTheoryResults.RTDefect.picturesDetermine`.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- **Pictures determine the maps of wall models.** -/
theorem picturesDetermine (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) : PicturesDetermine Z :=
  ⟨fun M => exists_isPicture M, fun _ _ _ hG hG' n => IsPicture.map_eq hθ hd Z hG hG' n⟩

end FieldTheoryResults.RTDefect

end
