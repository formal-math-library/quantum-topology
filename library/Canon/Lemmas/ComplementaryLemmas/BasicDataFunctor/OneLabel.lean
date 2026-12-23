/-
The basic data of the theory with one label.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Reconstruction

/-!
# Basic data with one label

The theory with one label assigns a line to every surface and the identity to every mapping class.

## Main definitions

* `ComplementaryLemmas.BasicDataFunctor.oneLabel`: the basic data of the theory with one label.
-/

open ExtendedSurface ModularFunctor ModularFunctor.LabelSet ModularFunctor.Reconstruction
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.BasicDataFunctor

variable {L : Type} [ModularFunctor.LabelSet L]

/-- The mapping classes of a standard surface act on a line, each as the identity. -/
def lineAction {n : ℕ} {A : StandardSurface n} {T : A.Seams} {σ : Equiv.Perm (Fin n)}
    (ψ : A.Reflection T σ) : UnorientedAction (L := L) A T σ ψ where
  space _ := ModuleCat.of ℂ ℂ
  map _ := LinearEquiv.refl ℂ _
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  pairing _ _ _ := LinearMap.mul ℂ ℂ
  pairing_bijective _ _ _ := by
    refine ⟨fun x y h => ?_, fun f => ⟨f 1, LinearMap.ext_ring ?_⟩⟩
    · simpa using LinearMap.congr_fun h 1
    · simp
  pairing_map _ _ _ _ _ _ _ _ := rfl

variable {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)} {SP : (S 2).Seams} {SA : (S 1).Seams}
  {SD : (S 0).Seams} (ψP : (S 2).Reflection SP (reflectionPerm 3))
  (ψA : (S 1).Reflection SA (reflectionPerm 2)) (ψD : (S 0).Reflection SD (reflectionPerm 1))
  [Subsingleton L]

variable (L) in
/-- The basic data of the theory with one label. -/
def oneLabel : BasicData L ψP ψA ψD where
  pants := lineAction ψP
  annulus := lineAction ψA
  disk := lineAction ψD
  annulus_subsingleton _ h := absurd (Subsingleton.elim _ _) h
  annulus_finrank _ _ := Module.finrank_self ℂ
  disk_subsingleton _ h := absurd (Subsingleton.elim _ _) h
  disk_finrank _ _ := Module.finrank_self ℂ
  cap_finrank _ := Module.finrank_self ℂ
  twist _ := 1
  twist_dual _ := rfl
  twist_one := rfl
  pants_twist _ _ _ _ _ v := (one_smul ℂ v).symm
  annulus_twist _ _ _ _ _ v := (one_smul ℂ v).symm
  disk_twist _ _ _ _ _ v := (one_smul ℂ v).symm
  fMatrix _ _ _ _ := LinearEquiv.refl ℂ _
  pantsSMatrix _ := LinearEquiv.refl ℂ _
  sMatrix := LinearEquiv.refl ℂ _
  coev _ := (1 : ℂ)
  unit := (1 : ℂ)
  cap _ := (1 : ℂ)
  pairing_unit := mul_one (1 : ℂ)

end ComplementaryLemmas.BasicDataFunctor
