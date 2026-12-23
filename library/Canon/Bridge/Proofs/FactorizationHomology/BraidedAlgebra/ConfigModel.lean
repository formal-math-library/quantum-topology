/-
The configurations of round discs as morphisms of families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Models
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Motions
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks

/-!
# Configurations read on families of planes

Every configuration of round discs is read as a morphism of families of planes, continuously and
compatibly with composition: the families of planes are a model of the planes.

## Main definitions

* `FactorizationHomology.Bridge.configHom`: the morphism of a configuration.
* `FactorizationHomology.Bridge.configModel`: the model.
-/

universe w

open CategoryTheory Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {q r s : ℕ}

theorem continuous_spreadConfig_toHom :
    Continuous fun c : Canon.DiscConfiguration s r => (spreadConfig c).toHom.{w} := by
  refine continuous_iff_continuousAt.2 fun c₀ => ?_
  let U : Set (Canon.DiscConfiguration s r) := {c | c.target = c₀.target}
  have hU : IsOpen U := (isOpen_discrete {c₀.target}).preimage continuous_target
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hU.mem_nhds rfl)
  have h : IsTame fun c : U => spreadConfig c.1 :=
    isTame_spreadConfig (fun c => c.2) (continuous_centre.comp continuous_subtype_val)
      (continuous_scale.comp continuous_subtype_val)
  exact PlanesEmbedding.continuous_toHom _ c₀.target (fun c => c.2) (continuous_planesMap h)

/-- The morphism of families of planes of a configuration. -/
def configHom : C(Canon.DiscConfiguration s r, planes.{w} s ⟶ planes.{w} r) :=
  ⟨fun c => (spreadConfig c).toHom, continuous_spreadConfig_toHom⟩

theorem configHom_comp (c : Canon.DiscConfiguration q s) (d : Canon.DiscConfiguration s r) :
    configHom.{w} c ≫ configHom d = configHom (compConfig c d) :=
  ((congrArg PlanesEmbedding.toHom (spreadConfig_compConfig c d)).trans
    (PlanesEmbedding.toHom_comp _ _)).symm

theorem configHom_relabel (τ : Equiv.Perm (Fin r)) :
    configHom.{w} (Canon.DiscConfiguration.relabel τ) = pick τ.symm :=
  spreadConfig_relabel_toHom τ

theorem configHom_relabel_one (r : ℕ) :
    configHom.{w} (Canon.DiscConfiguration.relabel (1 : Equiv.Perm (Fin r))) = 𝟙 _ :=
  (configHom_relabel 1).trans pick_id

variable {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) →
  Prop}

/-- The families of planes with the configurations. -/
def configModel (hP : ∀ n, P (planes n)) : PlaneModel P where
  obj n := ⟨planes n, hP n⟩
  hom := configHom
  hom_comp := configHom_comp
  hom_one := configHom_relabel_one

end FactorizationHomology.Bridge

end
