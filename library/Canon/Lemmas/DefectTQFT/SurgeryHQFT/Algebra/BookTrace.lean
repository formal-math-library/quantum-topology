import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The trace of a programme of an open book

The contraction of a row of the page to the moved colours of the slots is not injective, so a
programme that commutes with it need not have the trace of what it induces on the contracted
object.  It has it, up to the loops, when the part before it factors through the contraction.

## Main results

* `DefectTQFT.scalarTrace_comp_of_contraction`: the trace through a contraction.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace DefectTQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **The trace through a contraction.**  If `A` is a multiple of the contraction `K` followed by
its section `E` and `P` carries `K` to a multiple of `K ≫ B`, the trace of `A ≫ P` is that of `B`
up to the three loops. -/
theorem scalarTrace_comp_of_contraction (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {X Y : C} {A P : X ⟶ X} {K : X ⟶ Y} {E : Y ⟶ X} {B : Y ⟶ Y} {a b e : k}
    (hA : A = a • (K ≫ E)) (hP : P ≫ K = b • (K ≫ B)) (hE : E ≫ K = e • 𝟙 Y) :
    PivotalCategoryB.scalarTrace k (A ≫ P) =
      a * b * e * PivotalCategoryB.scalarTrace k B := by
  rw [hA, Linear.smul_comp, PivotalCategoryB.scalarTrace_smul k hunit, Category.assoc,
    PivotalCategoryB.scalarTrace_comp_comm k K (E ≫ P), Category.assoc, hP, Linear.comp_smul,
    reassoc_of% hE, Linear.smul_comp, Category.id_comp, smul_smul,
    PivotalCategoryB.scalarTrace_smul k hunit]
  ring

end DefectTQFT

end
