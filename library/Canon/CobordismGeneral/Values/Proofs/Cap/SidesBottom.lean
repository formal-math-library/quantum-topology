import Canon.CobordismGeneral.Values.Proofs.Cap.Supplies
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Sides

/-!
# A cube in front of a map

Putting a cube in front of a map of the last two directions commutes with composition and with
forgetting the label, and keeps the vertices of the last two directions and the labels.

## Main results

* `CobordismGeneral.Values.unlabel_comp_prefixHom`, `prefixHom_comp`: the two compatibilities.
* `CobordismGeneral.Values.lastFace_face_prefixHom`, `lastTwo_obj_fst`: what is kept.
-/

open CategoryTheory Opposite HigherCat CobordismLow
open CobordismGeneral.Generation (prefixIndex lastFace)

noncomputable section

namespace CobordismGeneral.Values

/-- Forgetting the label commutes with putting a cube in front. -/
theorem unlabel_comp_prefixHom (n : ℕ) {p : Fin 2 → SimplexCategory} {d : Local.Index 2}
    (z : Local.Index.mk 1 p ⟶ d) :
    unlabel (prefixIndex n p) ≫ prefixHom n z = prefixHom n (unlabel p ≫ z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (congrArg Prod.fst ih :) (Quiver.Hom.unop_inj (funext fun i ↦ by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun (congrArg (fun f ↦ f.2.unop) ih) i))

/-- Putting a cube in front commutes with composition. -/
theorem prefixHom_comp (n : ℕ) {p : Fin 2 → SimplexCategory} {d d' : Local.Index 2}
    (z : Local.Index.mk 1 p ⟶ d) (g : d ⟶ d') :
    prefixHom n (z ≫ g) = prefixHom n z ≫ (lastTwo n).map g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (congrArg Prod.fst ih :) (Quiver.Hom.unop_inj (funext fun i ↦ by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun (congrArg (fun f ↦ f.2.unop) ih) i))

/-- The vertices in the last two directions of a map with a cube in front. -/
theorem lastFace_face_prefixHom (n : ℕ) {p : Fin 2 → SimplexCategory} {d : Local.Index 2}
    (z : Local.Index.mk 1 p ⟶ d) :
    (lastFace n (Local.face (prefixHom n z))).1 = (Local.face z).1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- The last two directions keep the labels. -/
theorem lastTwo_obj_fst (n : ℕ) (d : Local.Index 2) : ((lastTwo n).obj d).1 = d.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

end CobordismGeneral.Values
