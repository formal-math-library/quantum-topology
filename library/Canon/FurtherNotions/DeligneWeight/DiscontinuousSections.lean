/-
The sheaves of Godement's resolution of a presheaf of rational vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Sheaves.Stalks

/-!
# Discontinuous sections

The discontinuous sections of a presheaf `F` of rational vector spaces are the families of germs of
`F`.  They form a flabby sheaf `G F`.  The sheaves `G F`, `G (G F)`, … are those of Godement's
resolution of `F`.

## Main definitions

* `ComparisonTheorems.DeligneWeight.godement F n`: the sheaves of Godement's resolution of `F`, after `F`
  itself for `n = 0`.
-/

open CategoryTheory TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.DeligneWeight

/-- The presheaves of rational vector spaces on a space. -/
abbrev RationalPresheaf (X : TopCat.{0}) : Type 1 :=
  X.Presheaf (ModuleCat.{0} ℚ)

variable {X : TopCat.{0}}

variable (X) in
/-- The constant presheaf `ℚ`.  Its stalks are those of the constant sheaf. -/
abbrev constantPresheaf : RationalPresheaf X :=
  (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The sheaf `G F` of the **discontinuous sections** of a presheaf `F`: over an open set the
families of germs of `F`, one at each of its points. -/
def discontinuous (F : RationalPresheaf X) : RationalPresheaf X where
  obj U := ModuleCat.of ℚ (∀ x : U.unop, F.stalk x.1)
  map i := ModuleCat.ofHom
    (LinearMap.pi fun x => LinearMap.proj (⟨x.1, i.unop.le x.2⟩ : Subtype _))

/-- **Godement's resolution** `G F → G (G F) → …` of a presheaf `F`: the sheaves with the numbers
`1, 2, …`, after `F` itself with the number `0`.  The maps are `godementCoboundary F`.

See more: decataldo-migliorini-decomposition p.9
Convention: the resolution is the one whose sheaves are the iterates of the functor `G` of discontinuous sections and whose maps are alternating sums. -/
abbrev godement (F : RationalPresheaf X) : ℕ → RationalPresheaf X
  | 0 => F
  | n + 1 => discontinuous (godement F n)

end ComparisonTheorems.DeligneWeight
