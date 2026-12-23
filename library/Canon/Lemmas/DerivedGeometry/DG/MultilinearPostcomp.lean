import Canon.DerivedGeometry.DG.MultilinearMap
import Canon.Lemmas.DerivedGeometry.DGModule.Basic

/-!
# Multilinear maps followed by maps of modules

## Main definitions

* `DerivedGeometry.MultilinearMap.postcompHom`: a multilinear map followed by a map of modules.
-/

universe u v

open CategoryTheory

noncomputable section

namespace DerivedGeometry

/-- A multilinear map followed by a map of modules. -/
def MultilinearMap.postcompHom {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {φ : A ⟶ B}
    {p : ℕ} {M : Fin p → DGModule A} {S : Finset (Fin p)} {N K : DGModule B}
    (f : MultilinearMap φ M S N) (g : N ⟶ K) : MultilinearMap φ M S K where
  toFun x := g.toLinearMap (f.toFun x)
  mem' x := g.map_mem (f.mem' x)
  congr' h := congrArg g.toLinearMap (f.congr' h)
  map_add' ha x _ u v hu hv :=
    (congrArg g.toLinearMap (f.map_add' ha x u v hu hv)).trans (map_add g.toLinearMap _ _)
  map_smul' ha x _ r hr := by
    rw [f.map_smul' ha x r hr, _root_.map_zsmul, map_smul]
  d_apply' x := by
    rw [← g.map_d, f.d_apply', _root_.map_sum]
    exact Finset.sum_congr rfl fun a _ => _root_.map_zsmul _ _ _

end DerivedGeometry
