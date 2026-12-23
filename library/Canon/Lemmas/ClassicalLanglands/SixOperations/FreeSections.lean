import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionMap

/-!
# Sections of a tensor product with a bimodule free from the right

Below an open on which `T` is free from the right on a family indexed by `ι`, the presheaf `T ⊗ M`
is the sum of copies of the sheaf `M` indexed by `ι`. So it is separated there, and as sections of a
sum over a quasi-compact open have finite support, it has the same sections as its associated
sheaf on quasi-compact opens.

## Main results

* `ClassicalLanglands.RelativeBimodule.IsFreeBelow.injective_tensorSection`
* `ClassicalLanglands.RelativeBimodule.IsFreeBelow.bijective_tensorSection`: the sections of the
  sheaf `T ⊗ M` over quasi-compact opens below a chart.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {Y : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule (𝟙 Y) S.obj R.obj) (M : SheafOfModules.{u} R)

/-- The sheaf of a module, as a sheaf of abelian groups on the space. -/
abbrev sectionsSheaf : TopCat.Sheaf AddCommGrpCat.{u} Y :=
  ⟨M.val.presheaf, M.isSheaf⟩

variable {W : Opens Y} {ι : Type u} {e : ι → T.carrier.obj (op W)}

variable {T} (he : T.IsFreeBelow e)

include he

/-- Coordinates are determined by the image in the sheaf. -/
theorem IsFreeBelow.injective_tensorSection {U : Opens Y} (i : U ⟶ W) :
    Function.Injective (T.tensorSection M U) :=
  he.injective_sheafify M.isSheaf i

/-- Where a combination restricts to zero, so do its coordinates. -/
theorem IsFreeBelow.resSection_eq_zero {U U' : Opens Y} (i : U ⟶ W) (j : U' ⟶ U)
    (c : ι →₀ M.val.obj (op U)) (h : T.restrict j (T.scatter e M.val i c) = 0) (a : ι) :
    resSection M.val (nhdsMap j (selfNhds U)) (c a) = 0 := by
  rw [restrict_scatter, ← map_zero (T.scatter e M.val (j ≫ i))] at h
  exact DFunLike.congr_fun ((he.bijective_scatter M.val _).1 h) a

/-- **Sections formula.** Over a quasi-compact open below a chart the sheaf `T ⊗ M` has the same
sections as the presheaf, that is finite sums of sections of `M` indexed by the chart. -/
theorem IsFreeBelow.bijective_tensorSection {U : Opens Y} (hU : IsCompact (U : Set Y))
    (i : U ⟶ W) : Function.Bijective (T.tensorSection M U) :=
  he.bijective_sheafify M.isSheaf hU i

end ClassicalLanglands.RelativeBimodule
