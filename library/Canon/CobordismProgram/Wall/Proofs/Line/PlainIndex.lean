import Canon.CobordismGeneral.DimensionZero.Proofs.Point
import Canon.CobordismProgram.Wall.Proofs.Strands.Classes
import Canon.CobordismProgram.Wall.Proofs.Strands.Regrading

/-!
# Reading bordisms of dimension zero in one direction

Forgetting the levels makes a diagram without directions one in one direction.  Tuples of points
are then the tuples at one level, so local maps stay local, and the point generates the bordisms
of dimension zero also here.

## Main definitions

* `CobordismProgram.Line.plainIndex`: forgetting the levels.

## Main results

* `CobordismProgram.Line.isLocal_plainPointHom`: the point generates.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Diagram Index IsLocal corep corepMap sigmaDesc sigmaMap segalIndex)

noncomputable section

namespace CobordismProgram.Line

open CobordismLow

/-- Forgetting the levels. -/
def plainIndex : Index 1 ⥤ Index 0 :=
  (𝟭 SegalGamma).prod ((Functor.const _).obj (op ![]))

/-- Tuples at one level, as tuples read in one direction. -/
def plainHom (r : ℕ) (k : Fin 0 → SimplexCategory) :
    corep (Local.Index.mk r fun _ : Fin 1 ↦ ⦋0⦌) ⟶ plainIndex ⋙ corep (Local.Index.mk r k) where
  app U := discrete.map (↾fun f ↦ ((f.1, ⟨fun i ↦ i.elim0⟩) :
    Local.Index.mk r k ⟶ plainIndex.obj U))
  naturality U V g := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ ?_
    intro f
    apply Strands.hom_ext_zero
    rfl

/-- These are all of them. -/
theorem isIso_plainHom (r : ℕ) (k : Fin 0 → SimplexCategory) : IsIso (plainHom r k) :=
  Local.isIso_of_bijective _ fun U _ ↦
    ⟨fun f g h ↦ by
      change ((f.1, ⟨fun i ↦ i.elim0⟩) : Local.Index.mk r k ⟶ plainIndex.obj U) =
        (g.1, ⟨fun i ↦ i.elim0⟩) at h
      exact Prod.ext (congrArg Prod.fst h :)
        (Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _)),
      fun z ↦ ⟨((z : Local.Index.mk r k ⟶ plainIndex.obj U).1,
        Quiver.Hom.op fun _ ↦ SimplexCategory.const _ _ 0),
        Strands.hom_ext_zero (A := Local.Index.mk r k) (B := plainIndex.obj U) rfl⟩⟩

/-- **Forgetting the levels keeps the labels local.** -/
theorem isLocal_sigmaDesc_labelsHom_plainIndex (r : ℕ) (k : Fin 0 → SimplexCategory) :
    IsLocal (sigmaDesc (Strands.labelsHom plainIndex r k)) := by
  have := isIso_plainHom r k
  have := isIso_plainHom 1 k
  have e : sigmaMap (fun _ : Fin r ↦ plainHom 1 k) ≫ sigmaDesc (Strands.labelsHom plainIndex r k) =
      sigmaDesc (fun β : Fin r ↦ corepMap (segalIndex r (fun _ : Fin 1 ↦ ⦋0⦌) β)) ≫
        plainHom r k := by
    refine Local.sigma_hom_ext fun β ↦ NatTrans.ext (funext fun U ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ ?_)
    intro f
    apply Strands.hom_ext_zero
    rfl
  exact Local.IsLocal.of_comp_left
    (Local.isLocal_sigmaMap _ fun _ ↦ Local.isLocal_of_isIso (plainHom 1 k))
    (e ▸ (Local.isLocal_sigmaDesc_segal r _).comp (Local.isLocal_of_isIso (plainHom r k)))

/-- The point, among the bordisms of dimension zero read in one direction. -/
def plainPointHom : corep (Local.Index.mk 1 fun _ : Fin 1 ↦ ⦋0⦌) ⟶
    plainIndex ⋙ CobordismGeneral.DimensionZero.bordDiagram :=
  plainHom 1 _ ≫ Functor.whiskerLeft plainIndex CobordismGeneral.DimensionZero.pointHom

/-- **The point generates the bordisms of dimension zero read in one direction.** -/
theorem isLocal_plainPointHom : IsLocal plainPointHom :=
  have := isIso_plainHom 1 (HigherCat.zeroIndex 0)
  (Local.isLocal_of_isIso _).comp (Strands.isLocal_whiskerLeft_of_segal
    isLocal_sigmaDesc_labelsHom_plainIndex CobordismGeneral.DimensionZero.isLocal_pointHom)

end CobordismProgram.Line
