import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.Algebra.Lie.UniversalEnveloping
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Canon.RingTheory.HopfAlgebra.QuasiHopf
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.PresentedGroup

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

def Fin.revInterval {n : ℕ} (k m : Fin n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (fun i => ⟨if k ≤ i ∧ i ≤ m then k + m - i else i, by
    split_ifs <;> omega⟩) fun i => by simp only [Fin.ext_iff, Fin.le_def]; split_ifs <;> omega

def CactusGroup.reflect {n : ℕ} (a b : {p : Fin n × Fin n // p.1 < p.2})
    (h : a.1.1 ≤ b.1.1 ∧ b.1.2 ≤ a.1.2) : {p : Fin n × Fin n // p.1 < p.2} :=
  ⟨(⟨a.1.1 + a.1.2 - b.1.2, by have := b.2; omega⟩, ⟨a.1.1 + a.1.2 - b.1.1, by omega⟩), by
    have := b.2; simp only [Fin.lt_def] at *; omega⟩

def CactusGroup.rels (n : ℕ) : Set (FreeGroup {p : Fin n × Fin n // p.1 < p.2}) :=
  {r | ∃ a, r = .of a * .of a} ∪
    {r | ∃ a b, (a.1.2 < b.1.1 ∨ b.1.2 < a.1.1) ∧ r = .of a * .of b * (.of b * .of a)⁻¹} ∪
    {r | ∃ a b h, r = .of a * .of b * (.of (reflect a b h) * .of a)⁻¹}

abbrev CactusGroup (n : ℕ) : Type := PresentedGroup (CactusGroup.rels n)

def CactusGroup.toPerm (n : ℕ) : CactusGroup n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := fun a => Fin.revInterval a.1.1 a.1.2) <| by
    rintro r ((⟨⟨⟨k, m⟩, hkm⟩, rfl⟩ | ⟨⟨⟨k, m⟩, hkm⟩, ⟨⟨p, q⟩, hpq⟩, h, rfl⟩) |
      ⟨⟨⟨k, m⟩, hkm⟩, ⟨⟨p, q⟩, hpq⟩, h, rfl⟩) <;>
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one, Equiv.ext_iff,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Fin.revInterval, Function.Involutive.coe_toPerm,
      CactusGroup.reflect, Fin.ext_iff, Fin.le_def, Fin.lt_def] at * <;> (try dsimp only at *) <;>
    intro i <;> split_ifs <;>
    omega

def PureCactusGroup (n : ℕ) : Subgroup (CactusGroup n) := (CactusGroup.toPerm n).ker

class CoboundaryCategory (C : Type*) [Category C] [MonoidalCategory C] where
  cobraiding (X Y : C) : X ⊗ Y ⟶ Y ⊗ X
  cobraiding_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ cobraiding X' Y' = cobraiding X Y ≫ (g ⊗ₘ f)
  cobraiding_involutive (X Y : C) : cobraiding X Y ≫ cobraiding Y X = 𝟙 (X ⊗ Y)
  cactus (X Y Z : C) : (α_ X Y Z).hom ≫ cobraiding X (Y ⊗ Z) ≫ cobraiding Y Z ▷ X ≫
    (α_ Z Y X).hom = cobraiding (X ⊗ Y) Z ≫ Z ◁ cobraiding X Y

section LieQuasiBialgebra

variable (k g : Type*) [CommRing k] [LieRing g] [LieAlgebra k g]

structure QuasitriangularLieQuasiBialgebra where
  t : g ⊗[k] g
  comm_t : TensorProduct.comm k g g t = t
  t_mem : t ∈ LieModule.maxTrivSubmodule k g (g ⊗[k] g)

structure CoboundaryLieQuasiBialgebra where
  φ : g ⊗[k] g ⊗[k] g
  swap₁₂ : TensorProduct.map (TensorProduct.comm k g g) LinearMap.id φ = -φ
  swap₂₃ : (TensorProduct.assoc k g g g).symm (TensorProduct.map LinearMap.id
    (TensorProduct.comm k g g) (TensorProduct.assoc k g g g φ)) = -φ
  φ_mem : φ ∈ LieModule.maxTrivSubmodule k g (g ⊗[k] g ⊗[k] g)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
def QuasitriangularLieQuasiBialgebra.tU (T : QuasitriangularLieQuasiBialgebra k g) :
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g :=
  TensorProduct.map (UniversalEnvelopingAlgebra.ι k).toLinearMap
    (UniversalEnvelopingAlgebra.ι k).toLinearMap T.t

variable {k g} in
def QuasitriangularLieQuasiBialgebra.scale (c : k) (T : QuasitriangularLieQuasiBialgebra k g) :
    QuasitriangularLieQuasiBialgebra k g where
  t := c • T.t
  comm_t := by rw [map_smul, T.comm_t]
  t_mem := (LieModule.maxTrivSubmodule k g (g ⊗[k] g)).smul_mem c T.t_mem

end LieQuasiBialgebra

namespace QuasitriangularLieQuasiBialgebra

variable {g : Type*} (V : Type*) [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V]

def tensorLeg {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    g ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a b => PiTensorProduct.mapMultilinear ℂ (fun _ => V)
      (fun _ => V) (Function.update (Function.update (fun _ => LinearMap.id) i
        (LieModule.toEnd ℂ g V a)) j (LieModule.toEnd ℂ g V b)))
    (fun a a' b => by simp only [map_add, Function.update_comm hij, MultilinearMap.map_update_add])
    (fun c a b => by simp only [map_smul, Function.update_comm hij, MultilinearMap.map_update_smul])
    (fun a b b' => by simp only [map_add, MultilinearMap.map_update_add])
    (fun c a b => by simp only [map_smul, MultilinearMap.map_update_smul])

end QuasitriangularLieQuasiBialgebra
