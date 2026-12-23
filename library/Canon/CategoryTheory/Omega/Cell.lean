import Canon.CategoryTheory.Omega.Basic
import Canon.CategoryTheory.Omega.Basic.InfinityCatModel
import Canon.AlgebraicTopology.Quasicategory.Model.SegalCategory
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

universe w v u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet.InfinityCatModel

variable (M : SSet.InfinityCatModel.{u})

/-- The `n`-fold categorical suspension `Sⁿ(A)`: `S⁰(A) = A` and `Sⁿ⁺¹(A) = S(Sⁿ(A))`.

See more: gepner-heine-street-roberts p.18 -/
def iterSusp (n : ℕ) (A : M.cat _⦋0⦌) : M.cat _⦋0⦌ :=
  Nat.rec (motive := fun _ => M.cat _⦋0⦌) A (fun _ B => M.susp B) n

/-- The `n`-disk `Dⁿ = Sⁿ(∗)`, the walking `n`-cell. -/
def disk (n : ℕ) : M.cat _⦋0⦌ := M.iterSusp n M.point

/-- The boundary `∂Dⁿ = Sⁿ(∅)` of the `n`-disk, `∅` an initial ∞-category. -/
def diskBoundary (empty : {e : M.cat _⦋0⦌ // SSet.IsHomInitial M.cat e}) (n : ℕ) :
    M.cat _⦋0⦌ :=
  M.iterSusp n empty.1

/-- `C` is gaunt: strict and univalent. -/
def IsGaunt (C : M.cat _⦋0⦌) : Prop := M.IsStrict C ∧ M.IsUnivalent C

/-- `∞Cat^gaunt ⊂ ∞Cat`, the full subcategory of gaunt ∞-categories. -/
def gaunt : M.cat.Subcomplex := SSet.Subcomplex.largestWith M.cat 0 M.IsGaunt

/-- Every equivalence of `C` is an identity: the objects form a set and `C` is univalent in
dimension `1`. This is the part of Remark 2.5.12 in the dimensions `0` and `1`; that the morphisms
form sets as well is asked in `IsNGauntPrime`. -/
def EquivalencesAreIdentities (C : M.cat _⦋0⦌) : Prop :=
  HigherCat.IsHomotopicallyDiscrete (M.obj C) ∧ (M.tower C).IsNUnivalent 1

/-- `n`-gaunt′: discrete objects for `n = 0`; for `n + 1`, equivalences are identities and every
`Mor_C(x, y)` is `n`-gaunt′.
Untruncated auxiliary: `C` is not asked to be an `n`-category; the printed gaunt′ is
`IsNGauntPrimeNCat` (`Canon.CategoryTheory.Omega.NCategory`). -/
def IsNGauntPrime (n : ℕ) (C : M.cat _⦋0⦌) : Prop :=
  Nat.rec (motive := fun _ => M.cat _⦋0⦌ → Prop)
    (fun C => HigherCat.IsHomotopicallyDiscrete (M.obj C))
    (fun _ ih C => M.EquivalencesAreIdentities C ∧ ∀ x y, ih (M.mor C x y)) n C

end SSet.InfinityCatModel

namespace CategoryTheory

open HomotopicalAlgebra

variable {𝒮 : Type u} [Category.{v} 𝒮] [HasInitial 𝒮] {disk boundary : ℕ → 𝒮}

/-- A polygraph structure on `O` (`𝒮` for `∞Cat^strict`, `incl n : ∂Dⁿ → Dⁿ`): Mathlib's
relative cell complex `∅ → O` of shape `ℕ` whose step-`n` cells are `incl n`, as
`TopCat.RelativeCWComplex` at the topological globes. Here `𝒮` (any category with an initial
object) and `incl` are arbitrary and no `ι_n` exists in general; in the intended instance
(`𝒮` for `∞Cat^strict`, `incl` the globe boundaries) the skeleta are meant to be
`F.obj 0 ≅ ∅ = ι_{-1} O` (`ι_{-1} O = ∅` by our reading; not on the cited pages) and
`F.obj (n + 1) = ι_n O` (the squares `ι_{n-1}(O) → ι_n(O)` of Definition 2.6.1, p. 21; the
match is not shown here); `attachCells n` attaches the atoms `E_n` along
`∐ ∂Dⁿ → ∐ Dⁿ` by a pushout; `O` is the colimit. -/
abbrev Polygraph (incl : ∀ n, boundary n ⟶ disk n) (O : 𝒮) :=
  RelativeCellComplex.{w} (J := ℕ) (fun n (_ : Unit) => incl n) (initial.to O)

variable {incl : ∀ n, boundary n ⟶ disk n} {O : 𝒮}

/-- The atomic `n`-morphisms `E_n`: the cells attached at step `n`. -/
abbrev Polygraph.atom (P : Polygraph.{w} incl O) (n : ℕ) : Type w :=
  (P.attachCells n (not_isMax n)).ι

/-- The atoms of all dimensions, `∐_n E_n`: the cells of the relative cell complex. -/
abbrev Polygraph.Atom (P : Polygraph.{w} incl O) : Type w := P.Cells

end CategoryTheory
