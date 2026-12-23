/-
The tame planes of a surface as a model on families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ConfigModel
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameSystem
import Canon.FactorizationHomology.CollarCells

/-!
# The tame planes as a model

Embedded planes of a surface are a morphism from a family of planes to the one-member family of
the surface, continuously and compatibly with the configurations of smaller discs. So the tame
planes are a round model of the surface among the families of planes.

## Main definitions

* `FactorizationHomology.Bridge.PlanesInto.toHom`, `planesToHom`: the morphism of embedded planes.
* `FactorizationHomology.Bridge.smoothModel`: the model.

## Main results

* `FactorizationHomology.Bridge.PlanesInto.toHom_precomp`: planes in planes give the composite.
-/

open CategoryTheory Topology InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {M : Surface.{u} false} {r s : ℕ}

/-- Embedded planes as a morphism from a family of planes. -/
def PlanesInto.toHom (g : PlanesInto M r) : planes.{u} r ⟶ Mfld2Op.single M :=
  Fam.Hom.ofCopies (fun _ => 0) g.1 (fun _ => Surface.injective_forget_false_map _)
    fun _ _ h _ => g.2 h

theorem PlanesInto.toHom_apply (g : PlanesInto M r) (i : Fin r) :
    g.toHom.1 i = Sum.inr ⟨(0 : Fin 1), g.1 i⟩ :=
  rfl

/-- Planes in embedded planes give the composite. -/
theorem PlanesInto.toHom_precomp (g : PlanesInto M r) (f : PlanesEmbedding s r) :
    (g.precomp f).toHom = f.toHom ≫ g.toHom :=
  rfl

variable (M) in
/-- Embedded planes as morphisms, continuously. -/
def planesToHom (r : ℕ) : C(PlanesInto M r, planes.{u} r ⟶ Mfld2Op.single M) :=
  ⟨PlanesInto.toHom, Fam.Hom.continuous_ofCopies (fun _ => 0)
    (fun (g : PlanesInto M r) i => g.1 i) (fun _ _ => Surface.injective_forget_false_map _)
    (fun g _ _ h _ => g.2 h) fun i => (continuous_apply i).comp continuous_subtype_val⟩

variable {P : OperadicNerve.Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) →
  Prop}

variable (M) in
/-- The tame planes of a surface as a round model of it among the families of planes. -/
def smoothModel (hP : ∀ n, P (planes n)) :
    RoundModel.{u, u + 1, u} (configModel hP) (Mfld2Op.single M) where
  system := DiscSystem.smooth M
  map r := (planesToHom M r).comp ⟨_, TamePlanes.continuous_planes⟩
  map_pre c g := g.planes.toHom_precomp (spreadConfig c)

end FactorizationHomology.Bridge

end
