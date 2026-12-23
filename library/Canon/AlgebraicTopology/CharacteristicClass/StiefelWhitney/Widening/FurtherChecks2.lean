import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney

universe u

open CategoryTheory Opposite TopPair Finset

namespace OrdinaryCohomologyWithCup

variable (T : OrdinaryCohomologyWithCup.{u} (ULift.{u} (ZMod 2))) (X : TopCat.{u})

/-- With coefficients `ℤ/2`, the unit of `H⁰(X)` is killed by `2`: it is pulled back from the
point, where `H⁰(∗) ≅ ℤ/2` additively.
Catalogue: ht-def-the-ring-h-b-z-2-of-formal-infinite-cohomology-series. -/
protected theorem one_add_one_eq_zero :
    T.toMultiplicativeCohomologyTheory.one X + T.toMultiplicativeCohomologyTheory.one X = 0 := by
  have hpt : ∀ y : (incl.op ⋙ T.A 0).obj (op (TopCat.of PUnit.{u + 1})), y + y = 0 := by
    intro y
    apply T.coeffEquiv.injective
    rw [map_add, map_zero]
    obtain ⟨c⟩ := T.coeffEquiv y
    exact congrArg ULift.up (CharTwo.add_self_eq_zero c)
  let f : X ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  rw [← T.toMultiplicativeCohomologyTheory.map_one f, ← map_add, hpt, map_zero]

/-- With coefficients `ℤ/2`, every class `x ∈ Hⁱ(X)` satisfies `x + x = 0`, since
`x + x = (1 + 1) · x`.
Catalogue: ht-def-the-ring-h-b-z-2-of-formal-infinite-cohomology-series. -/
protected theorem add_self_eq_zero {i : ℤ} (x : (incl.op ⋙ T.A i).obj (op X)) :
    x + x = 0 := by
  have h : (0 : ℤ) + i = i := zero_add i
  rw [← T.toMultiplicativeCohomologyTheory.one_mul X h x, ← AddMonoidHom.add_apply, ← map_add,
    OrdinaryCohomologyWithCup.one_add_one_eq_zero, map_zero, AddMonoidHom.zero_apply]

end OrdinaryCohomologyWithCup
