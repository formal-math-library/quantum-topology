/-
Models compose along gluings.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.WaitingStep
import Canon.DefectTQFT.RTDefect.Proofs.Value.GlueModels
import Canon.DefectTQFT.RTDefect.Proofs.Value.GluedNetworks

/-!
# Models compose along gluings

The two inputs of `FieldTheoryResults.RTDefect.glueModels_of_nearlyFRS` hold: straight networks glue through
bubbles to nearly prescribed networks, and waiting squares give way to fragments.

## Main results

* `FieldTheoryResults.RTDefect.glueModels`: the maps of models compose along gluings.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT DefectTQFT.RTDefect

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- **Models compose along gluings.** -/
theorem glueModels (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) :
    GlueModels Z :=
  glueModels_of_nearlyFRS hθ hd Z
    (fun _ _ _ _ _ hgl _ _ _ _ _ _ _ h halg hdiff _ _ hG hG' =>
      exists_composedPicture hθ hd Z hgl
        (gluesStraightNetworks hgl.1 h halg hdiff) hG hG')
    (fun hY D _ hH _ hB => exists_isFRS_haveEqualVectors Z hθ hd hY D hH hB)

end FieldTheoryResults.RTDefect

end
