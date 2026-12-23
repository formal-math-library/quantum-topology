/-
A surface beside the disc of a collar, as an object of pairs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachBeside
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachedAction
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarBeside

/-!
# A surface beside the disc of a collar

When the two morphisms of the surface beside a disc to its members identify the value there with
the product of the two values, the collar gives an action, the surface beside a disc stands for
pairs, and tame planes beside the disc are carried to the joined planes.

## Main definitions

* `FactorizationHomology.Bridge.collarAction`: attaching along the collar.
* `FactorizationHomology.Bridge.collarElements`: the object of pairs.
* `FactorizationHomology.Bridge.collarBeside`: tame planes beside the disc.
-/

universe vA uA v u w vM uM

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements Mfld2Op

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] (K : PlaneCoordinates F A)
  {S : Surface.{w} false} {h₀ : P (single S)} (hd : P (withDisk S))
  {M : Type uM} [Category.{vM} M] (e : M ≌ F.obj ⟨single S, h₀⟩)
  (c : Surface.plane.{w} false ⟶ S) (hc : Surface.IsProperAtEnd c)
  [(pairingFunctor K (X₀ := ⟨single S, h₀⟩) (Xd := ⟨withDisk S, hd⟩)
    (Fam.memberHom (withDisk S) 0) (Fam.memberHom (withDisk S) 1)).IsEquivalence]

/-- Attaching along the collar, as a functor of two variables. -/
def collarAction : A ⥤ M ⥤ M :=
  attachedAction K (X₀ := ⟨single S, h₀⟩) (Xd := ⟨withDisk S, hd⟩) e
    (Fam.memberHom (withDisk S) 0) (Fam.memberHom (withDisk S) 1) (attachHom c hc)

/-- The surface beside a disc stands for pairs, the collar attaching the disc. -/
def collarElements : DiscElements K e (collarAction K hd e c hc) ⟨withDisk S, hd⟩ :=
  attachedElements (K := K) (X₀ := ⟨single S, h₀⟩) (Xd := ⟨withDisk S, hd⟩) e
    (Fam.memberHom (withDisk S) 0) (Fam.memberHom (withDisk S) 1) (attachHom c hc)
    fun f g h₁ h₂ => Fam.hom_ext_memberHom f g fun j =>
      Fin.cases h₁ (fun i => Fin.cases h₂ (fun i => i.elim0) i) j

/-- Tame planes beside the disc of the collar. -/
def collarBeside :
    (collarElements K hd e c hc).Beside (smoothModel S K.mem) (TamePlanes.attach c hc) where
  beside := besideDisc S
  beside_fst y := besideDisc_fst y
  beside_snd y := besideDisc_snd y
  beside_attach y := besideDisc_attach c hc y

end FactorizationHomology.Bridge

end
