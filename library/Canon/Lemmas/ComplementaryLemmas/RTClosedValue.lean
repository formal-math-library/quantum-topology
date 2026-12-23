import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The numbers of connected closed cobordisms

A Reshetikhin–Turaev theory gives a connected closed cobordism the surgery invariant of its ribbon
graph. So the theories of one category with the same twist and the same square root of the
dimension agree on these cobordisms.

## Main results

* `ComplementaryLemmas.RTClosedValue.closedValue_eq`: two theories give a connected closed cobordism the
  same number.
-/

open CategoryTheory MonoidalCategory DGGPR

universe v u

namespace ComplementaryLemmas.RTClosedValue

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- Two Reshetikhin–Turaev theories of the same category, twist and square root of the dimension
give a connected closed cobordism the same number. -/
theorem closedValue_eq (Z Z' : DefectTQFT.RTTheory k θ D)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    [hX : ConnectedSpace X.toBordismB.carrier] :
    DefectTQFT.closedValue Z.map Z.unit X = DefectTQFT.closedValue Z'.map Z'.unit X := by
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := Z.isGraphTQFT.2.2 X hX
  obtain ⟨T', hT', -, hval'⟩ := Z'.isGraphTQFT.2.2 X hX
  obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (Eq.trans hT' hT.symm)
  exact congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    ((hval z hz).trans (hval' z hz).symm)

end ComplementaryLemmas.RTClosedValue
