import Canon.CategoryTheory.Omega.Cell
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.Point

/-!
# Disks among the strict ω-categories

The disks `Dⁿ` and their boundaries are the strict ω-categories from which polygraphs are glued.

## Main definitions

* `ComplementaryLemmas.OmegaCat.disk`, `ComplementaryLemmas.OmegaCat.diskIncl`: the disks `Dⁿ`, with the
  inclusions of their boundaries.
* `CategoryTheory.Polygraph.atomCell`: the cell that an atomic morphism of a polygraph is.
-/

universe w u

open CategoryTheory Limits

namespace ComplementaryLemmas

namespace OmegaCat

/-- The suspension of a strict ω-functor preserves sources, targets and composites. -/
theorem suspMap_laws {A B : OmegaCat.{u}} (F : A ⟶ B) :
    (∀ j a, Sum.map id F.toFun (suspSrc A.str j a) = suspSrc B.str j (Sum.map id F.toFun a)) ∧
    (∀ j a, Sum.map id F.toFun (suspTgt A.str j a) = suspTgt B.str j (Sum.map id F.toFun a)) ∧
    ∀ j a b, suspTgt A.str j a = suspSrc A.str j b →
      Sum.map id F.toFun (suspComp A.str j a b) =
        suspComp B.str j (Sum.map id F.toFun a) (Sum.map id F.toFun b) := by
  refine ⟨fun j a => ?_, fun j a => ?_, fun j a b h => ?_⟩
  · obtain _ | j := j <;> obtain i | a := a
    exacts [rfl, rfl, rfl, congrArg SuspCell.cell (F.map_src j a)]
  · obtain _ | j := j <;> obtain i | a := a
    exacts [rfl, rfl, rfl, congrArg SuspCell.cell (F.map_tgt j a)]
  · obtain _ | j := j <;> obtain i | a := a <;> obtain i' | b := b
    exacts [rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg SuspCell.cell (F.map_comp j a b (Sum.inr.inj h))]

/-- The suspension of a strict ω-functor: the poles go to the poles. -/
def suspMap {A B : OmegaCat.{u}} (F : A ⟶ B) : susp A ⟶ susp B :=
  ⟨Sum.map id F.toFun, suspMap_laws F⟩

/-- The `n`-disk `Dⁿ`: the point, suspended `n` times. -/
def disk : ℕ → OmegaCat.{u}
  | 0 => pt
  | n + 1 => susp (disk n)

/-- The boundary `∂Dⁿ` of the `n`-disk: the empty strict ω-category, suspended `n` times. -/
def diskBoundary : ℕ → OmegaCat.{u}
  | 0 => discrete PEmpty
  | n + 1 => susp (diskBoundary n)

/-- The inclusion of the boundary of the `n`-disk. -/
def diskIncl : ∀ n, diskBoundary.{u} n ⟶ disk n
  | 0 => toPt _
  | n + 1 => suspMap (diskIncl n)

/-- The cell of the `n`-disk that is not on its boundary. -/
def diskCell : ∀ n, (disk.{u} n).carrier
  | 0 => PUnit.unit
  | n + 1 => .cell (diskCell n)

/-- The empty strict ω-category is initial. -/
instance : HasInitial OmegaCat.{u} :=
  IsInitial.hasInitial (X := discrete PEmpty) (IsInitial.ofUniqueHom
    (fun _ => ⟨PEmpty.elim, nofun, nofun, nofun⟩) fun _ _ => hom_ext nofun)

end OmegaCat

end ComplementaryLemmas

namespace CategoryTheory.Polygraph

open ComplementaryLemmas

variable {O : OmegaCat.{u}}

/-- The cell of `O` that an atomic `n`-morphism of a polygraph structure is. -/
noncomputable def atomCell (P : Polygraph.{w} OmegaCat.diskIncl O) (n : ℕ) (e : P.atom n) :
    O.carrier :=
  (HomotopicalAlgebra.RelativeCellComplex.Cells.ι
    (c := P) ⟨n, not_isMax n, e⟩).toFun (OmegaCat.diskCell n)

end CategoryTheory.Polygraph
