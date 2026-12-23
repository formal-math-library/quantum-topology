/-
The marked shift of two sites glued to a target.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftTensor
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftUnitLoop

/-!
# Marked shifts from morphisms and paths

* `DiskFunctor.ShiftSite.toMarkedShift`: two sites glued to a target, with the homotopies of the
  tensor, unit and loop laws and a bifunctor cocontinuous and linear in each variable, give a marked
  shift of the pair of attachments.
-/

open CategoryTheory
open Canon (IsCocontinuousBilinear)

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.ShiftSite

universe w v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {O N : AttachSite D} (G : ShiftSite O N) {k : Type w} [CommRing k]
  [Preadditive (F.obj O.base)] [Linear k (F.obj O.base)]
  [Preadditive (F.obj N.base)] [Linear k (F.obj N.base)]
  [Preadditive (F.obj G.target)] [Linear k (F.obj G.target)]

/-- The marked shift of two sites glued to a target. -/
def toMarkedShift (hQ : IsCocontinuousBilinear k G.bifunctor) (U : UnitPaths G) (L : LoopPaths G)
    (T : TensorPaths G) : MarkedShift (attachmentPair O N) k (F.obj G.target) where
  functor := G.bifunctor
  bilinear := hQ
  shift := G.shift
  shift_natural_left {x x'} f a m := by
    have h := G.shift_natural (a := a) (a' := a) (m := m) (m' := m) f (𝟙 a) (𝟙 m)
    rw [inAct_id] at h
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h
  shift_natural_middle x {a a'} f m := by
    have h := G.shift_natural (x := x) (x' := x) (m := m) (m' := m) (𝟙 x) f (𝟙 m)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id] at h
    exact h
  shift_natural_right x a {m m'} f := by
    have h := G.shift_natural (x := x) (x' := x) (a := a) (a' := a) (𝟙 x) (𝟙 a) f
    rw [outAct_id] at h
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h
  shift_tensor := shift_tensor T
  shift_unit := shift_unit U
  shift_loop := shift_loop L

end FactorizationHomology.Bridge.DiskFunctor.ShiftSite

end
