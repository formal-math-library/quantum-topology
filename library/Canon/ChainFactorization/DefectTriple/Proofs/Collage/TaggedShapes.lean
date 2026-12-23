/-
The split unions over a single union of tagged pieces form a good shape.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SliceShapes
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedSlices

/-!
# The split unions over a single union of tagged pieces

They form a small weakly contractible shape, the empty union being initial among them.
So algebras of the two kinds extend to unions of tagged pieces by colimits over these shapes.

See more: Lurie, *Higher algebra*, Proposition 3.1.3.20.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.isSmallContractibleShape_splitUnions`: the shapes.
-/

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat ChainFactorization
open InfinityCat.OperadicNerve (Objects)
open InfinityCat.Rectification (idPart IsSmallContractibleShape)
open SSet.overVertex (fullSlice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

instance small_taggedCubes : Small.{0} (TaggedCubes d n) :=
  small_of_injective (β := Σ k : ℕ, (Fin k → Bool) × (Fin k → Bool))
    (f := fun a => ⟨a.toMarked.card, a.toMarked.marked, a.split⟩)
    fun ⟨⟨k, f⟩, g⟩ ⟨⟨k', f'⟩, g'⟩ h => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
      rfl

/-- Embeddings of tagged unions are injective on points. -/
theorem injective_taggedPoints_map {a b : TaggedCubes d n} (f : a ⟶ b) :
    Function.Injective ((TaggedCubes.points d n).map f) :=
  f.1.1.injective_map

/-- A single union is a split family when it is split. -/
theorem singleProp_isSplitFamily (v : (taggedCoherent d n) _⦋0⦌) :
    singleProp (TaggedCubes.points d n) injective_taggedPoints_map IsSplitFamily v ↔
      TaggedCubes.IsSplit (taggedUnion v) :=
  ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- **The split unions over a single union are a small weakly contractible shape.** -/
theorem isSmallContractibleShape_splitUnions (y : (taggedNerve d n) _⦋0⦌)
    (hy : (taggedProj d n).app _ y = NFin.pt 1) :
    IsSmallContractibleShape.{0} (idPart (taggedProj d n) IsSplitFamily y : SSet.{1}) := by
  obtain ⟨S₀, hS₀, -, hu⟩ := exists_empty_tagged (d := d) (n := n)
  exact isSmallContractibleShape_idPart_single (i := S₀) (TaggedCubes.points d n)
    injective_taggedPoints_map IsSplitFamily hu
    (fun v hv => (singleProp_isSplitFamily v).2 <|
      (congrArg TaggedCubes.IsSplit (hv : taggedUnion v = S₀)).mpr hS₀) y hy

end FieldTheoryResults.DefectTriple

end
