import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.MfldOperad.Sanity

/-!
# Edges of the operad of disks

An edge of `MfldOp n` lies in `DiskOp n` as soon as its two vertices do; in particular the edge
of an embedding between two finite disjoint unions of Euclidean spaces lies in `DiskOp n`.

## Main results

* `FactorizationHomology.MfldOp.edge_mem_diskOp`: an edge with both vertices in `DiskOp n`
  lies in `DiskOp n`.
* `FactorizationHomology.MfldOp.ofNerve_app_mk₁_mem_diskOp`: the edge of an embedding between
  two vertices of `DiskOp n` lies in `DiskOp n`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FactorizationHomology

variable {n : ℕ}

namespace MfldOp

/-- An edge of `MfldOp n` lies in `DiskOp n` as soon as its two vertices do. -/
theorem edge_mem_diskOp (e : (MfldOp.{u} n) _⦋1⦌)
    (h₁ : (MfldOp.{u} n).δ 1 e ∈ (DiskOp.{u} n).obj _)
    (h₀ : (MfldOp.{u} n).δ 0 e ∈ (DiskOp.{u} n).obj _) : e ∈ (DiskOp.{u} n).obj (op ⦋1⦌) :=
  mem_diskOp_edge e h₁ h₀

/-- The edge of an embedding between two vertices of `DiskOp n` lies in `DiskOp n`. -/
theorem ofNerve_app_mk₁_mem_diskOp {D D' : Mfld.{u} n} (g : D ⟶ D')
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌))
    (hD' : MfldOp.pt D' ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    (MfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∈ (DiskOp.{u} n).obj (op ⦋1⦌) :=
  mem_diskOp_ofNerve_app_mk₁ g hD hD'

end MfldOp

end FactorizationHomology
