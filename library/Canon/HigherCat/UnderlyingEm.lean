import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.ArrowFunctor
import Canon.Lemmas.HigherCat.SelectIndex
import Canon.Lemmas.InfinityCat.GammaFinPointed

/-!
# The `E_m`-monoidal structures under a symmetric monoidal `(∞, k)`-category

A symmetric monoidal `(∞, k)`-category `C`, a functor out of Segal's category `Γ`, carries an
`E_m`-monoidal structure for every `m ≥ 0`.  In delooped form it is the `(m+k)`-uple simplicial
space whose first `m` indices are cut by Segal's functor: at `([a₁], …, [a_m], b)` it is the
level `b` of `C⟨a₁ ⋯ a_m⟩`.  Its unit is the map from the levels of `C⟨0⟩`.  Restricting the
structure for `m + 1` to the multi-indices with `⦋1⦌` at place `m` gives the one for `m`
(`Canon.Lemmas.HigherCat.UnderlyingEmInsert`).

## Main definitions

* `HigherCat.deloopIndex m k`: the index functor, and `HigherCat.deloopIndexUnit m k` its unit.
* `HigherCat.underlyingEm m C`: the delooped `E_m`-monoidal structure.
* `HigherCat.underlyingEm.pointed m C`: the structure together with its unit map.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

open InfinityCat

variable (m k : ℕ)

/-- The first `m` entries of a multi-index of length `m + k`. -/
def headIndex : (Fin (m + k) → SimplexCategory) ⥤ (Fin m → SimplexCategory) :=
  selectIndex fun i => some (Fin.castAdd k i)

/-- The last `k` entries of a multi-index of length `m + k`. -/
def tailIndex : (Fin (m + k) → SimplexCategory) ⥤ (Fin k → SimplexCategory) :=
  selectIndex fun j => some (Fin.natAdd m j)

/-- The multi-index of length `m + 1 + k` got from one of length `m + k` by putting `⦋1⦌` after
its first `m` entries. -/
def insertIndex : (Fin (m + k) → SimplexCategory) ⥤ (Fin (m + 1 + k) → SimplexCategory) :=
  selectIndex (Fin.addCases (Fin.lastCases none fun i => some (Fin.castAdd k i))
    fun j => some (Fin.natAdd m j))

/-- The functor sending a multi-index `(a₁, …, a_m, b)` to the pair of the pointed set of the
cells of `(a₁, …, a_m)`, with `a₁ ⋯ a_m` elements besides the base point, and `b`. -/
def deloopIndex :
    (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SegalGamma × (Fin k → SimplexCategory)ᵒᵖ :=
  Functor.prod'
    ((headIndex m k ⋙ DeltaN.lift.{0} m).op ⋙ DeltaN.cut.{0} m ⋙ FinPtd.toGamma.{0})
    (tailIndex m k).op

/-- The functor sending a multi-index to the pair of `⟨0⟩` and its last `k` entries. -/
def unitIndex :
    (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SegalGamma × (Fin k → SimplexCategory)ᵒᵖ :=
  Functor.prod' ((Functor.const (C := SegalGamma) _).obj (0 : ℕ)) (tailIndex m k).op

/-- The unique transformation from `unitIndex` to `deloopIndex` that is the identity in the
second component: in the first it is the morphism out of `⟨0⟩`. -/
def deloopIndexUnit : unitIndex m k ⟶ deloopIndex m k where
  app K := Prod.mkHom (SegalGamma.unitHom _) (𝟙 _)
  naturality K K' f := by
    refine CategoryTheory.Prod.hom_ext (SegalGamma.hom_zero_ext _ _) ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {k}

/-- The `E_m`-monoidal structure underlying a symmetric monoidal `(∞, k)`-category `C`, in
delooped form: the `(m+k)`-uple simplicial space whose level at `([a₁], …, [a_m], b)` is the level
`b` of `C⟨a₁ ⋯ a_m⟩`.  The first `m` indices compose by the monoidal product, through Segal's
functor in each, and the last `k` are those of `C`.

See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: an E_m-monoidal (∞,k)-category is given as its m-fold delooping, the m collapsed directions first; the cells of (a₁,…,a_m) are numbered lexicographically; defined for every functor out of Γ. -/
def underlyingEm (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    NUpleSimplicialSpace.{u} (m + k) :=
  deloopIndex m k ⋙ Functor.uncurry.obj C

/-- The `E_m`-monoidal structure underlying `C` together with its unit, as a diagram on the
product of the arrow with the multi-indices: the unit is the map to the level `(a, b)` from the
level `b` of `C⟨0⟩`, which is weakly contractible when `C` is symmetric monoidal.  For `m = 0`
it is the base point of the `E_0`-monoidal `C⟨1⟩`. -/
def underlyingEm.pointed (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  arrowFunctor (deloopIndexUnit m k) ⋙ Functor.uncurry.obj C

end HigherCat
