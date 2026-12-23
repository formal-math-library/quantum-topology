import Canon.Algebra.Vertex.Heisenberg.Fock
import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology


open VertexOperator
open scoped LaurentSeries PowerSeries

noncomputable section

def LaurentSeries.continuousDerivation (K : Type*) [Field K] :
    LieSubalgebra K (@Derivation K (K⸨X⸩) (K⸨X⸩) _ _ _ _ _ Algebra.toModule) where
  carrier := {D | Continuous D}
  add_mem' {D₁ D₂} h₁ h₂ := by simpa only [Set.mem_ofPred_eq, Derivation.coe_add] using h₁.add h₂
  zero_mem' := by simpa only [Set.mem_ofPred_eq, Derivation.coe_zero] using continuous_zero
  smul_mem' c D h := by
    have : ⇑(c • D) = fun a => algebraMap K K⸨X⸩ c * D a :=
      funext fun a => Algebra.smul_def c (D a)
    simp only [Set.mem_ofPred_eq, this] at *
    exact continuous_const.mul h
  lie_mem' {D₁ D₂} h₁ h₂ := by
    have : ⇑⁅D₁, D₂⁆ = fun a => D₁ (D₂ a) - D₂ (D₁ a) :=
      funext fun a => Derivation.commutator_apply ..
    simp only [Set.mem_ofPred_eq, this] at *
    exact (h₁.comp h₂).sub (h₂.comp h₁)

namespace MvPowerSeries

variable (R : Type*) [CommRing R] (σ : Type*)

set_option hygiene false in
local notation "𝔪" => RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))

def derivationFiltration (k : ℕ) :
    LieSubalgebra R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) where
  carrier := {D | ∀ f ∈ 𝔪, D f ∈ 𝔪 ^ k}
  add_mem' h₁ h₂ f hf := by rw [Derivation.add_apply]; exact add_mem (h₁ f hf) (h₂ f hf)
  zero_mem' f _ := by rw [Derivation.zero_apply]; exact zero_mem _
  smul_mem' c D h f hf := by
    rw [Derivation.smul_apply]; exact Submodule.smul_of_tower_mem _ c (h f hf)
  lie_mem' {D₁ D₂} h₁ h₂ f hf := by
    rw [Derivation.commutator_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    · exact sub_mem (h₁ _ (Ideal.pow_le_self hk.ne' (h₂ f hf)))
        (h₂ _ (Ideal.pow_le_self hk.ne' (h₁ f hf)))

def formalAut [Finite σ] : Subgroup (MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R) where
  carrier := {φ | @Continuous _ _ (𝔪).adicTopology (𝔪).adicTopology φ ∧
    @Continuous _ _ (𝔪).adicTopology (𝔪).adicTopology φ.symm}
  mul_mem' {φ ψ} hφ hψ := by
    let _ := (𝔪).adicTopology; exact ⟨hφ.1.comp hψ.1, hψ.2.comp hφ.2⟩
  one_mem' := by let _ := (𝔪).adicTopology; exact ⟨continuous_id, continuous_id⟩
  inv_mem' {φ} hφ := ⟨hφ.2, hφ.1⟩

def formalAutZero [Finite σ] : Subgroup (MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R) where
  carrier := {φ | φ ∈ formalAut R σ ∧ ∀ f, constantCoeff (φ f) = 0 ↔ constantCoeff f = 0}
  mul_mem' {φ ψ} hφ hψ := ⟨(formalAut R σ).mul_mem hφ.1 hψ.1, fun f => (hφ.2 _).trans (hψ.2 f)⟩
  one_mem' := ⟨(formalAut R σ).one_mem, fun _ => Iff.rfl⟩
  inv_mem' {φ} hφ := ⟨(formalAut R σ).inv_mem hφ.1, fun f => by
    rw [← hφ.2]; exact Iff.of_eq (by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply])⟩

end MvPowerSeries

def PowerSeries.wittDerivation (R : Type*) [CommRing R] (n : ℤ) : Derivation R R⟦X⟧ R⟦X⟧ :=
  -((X : R⟦X⟧) ^ (n + 1).toNat • derivative R)

namespace VirasoroAlgebra

open UniversalEnvelopingAlgebra

def vacuumRelations (c : ℂ) : Set (UniversalEnvelopingAlgebra ℂ VirasoroAlgebra) :=
  {x | ∃ n : ℤ, -1 ≤ n ∧ x = ι ℂ (L n)} ∪ {ι ℂ C - algebraMap ℂ _ c}

abbrev VacuumModule (c : ℂ) : Type :=
  UniversalEnvelopingAlgebra ℂ VirasoroAlgebra ⧸
    Submodule.span (UniversalEnvelopingAlgebra ℂ VirasoroAlgebra) (vacuumRelations c)

def VacuumModule.vacuum (c : ℂ) : VacuumModule c := Submodule.Quotient.mk 1

end VirasoroAlgebra

structure ConformalVertexAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] extends
    VertexAlgebra ℂ V where
  grading : ℤ → Submodule ℂ V
  isInternal : DirectSum.IsInternal grading
  vacuum_mem : vacuum ∈ grading 0
  translation_mem : ∀ (n : ℤ) (v : V), v ∈ grading n → translation v ∈ grading (n + 1)
  ncoeff_mem : ∀ (d m n : ℤ) (a v : V), a ∈ grading d → v ∈ grading m →
    ((Y a)[[n]]) v ∈ grading (m + d - n - 1)
  centralCharge : ℂ
  conformalVector : V
  conformalVector_ne_zero : conformalVector ≠ 0
  conformalVector_mem : conformalVector ∈ grading 2
  lie_virasoroMode : ∀ m n : ℤ,
    ⁅stressCoeff (Y conformalVector) m, stressCoeff (Y conformalVector) n⁆ =
      ((m - n : ℤ) : ℂ) • stressCoeff (Y conformalVector) (m + n) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 * centralCharge else 0) • 1
  virasoroMode_neg_one : stressCoeff (Y conformalVector) (-1) = translation
  virasoroMode_zero_apply : ∀ (n : ℤ) (v : V), v ∈ grading n →
    stressCoeff (Y conformalVector) 0 v = (n : ℂ) • v

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure QuasiConformalVertexAlgebra (V : Type*) [AddCommGroup V] [Module ℂ V] extends
    VertexAlgebra ℂ V where
  derAction : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧ →ₗ⁅ℂ⁆ Module.End ℂ V
  exists_annihilate : ∀ v : V, ∃ N : ℕ, ∀ D : Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧,
    PowerSeries.X ^ N ∣ D PowerSeries.X → derAction D v = 0
  lie_ncoeff : ∀ (m : ℕ) (a : V) (k : ℤ),
    ⁅derAction (PowerSeries.wittDerivation ℂ ((m : ℤ) - 1)), (Y a)[[k]]⁆ =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) •
        (Y (derAction (PowerSeries.wittDerivation ℂ ((j : ℤ) - 1)) a))[[(m : ℤ) - 1 + k - (j - 1)]]
  derAction_neg_one : derAction (PowerSeries.wittDerivation ℂ (-1)) = translation
  iSup_eigenspace : ⨆ n : ℤ, (derAction (PowerSeries.wittDerivation ℂ 0)).eigenspace (n : ℂ) = ⊤
  locallyNilpotent : ∀ v : V, ∃ N : ℕ, ∀ l : List (Derivation ℂ ℂ⟦X⟧ ℂ⟦X⟧), l.length = N →
    (∀ D ∈ l, D ∈ MvPowerSeries.derivationFiltration ℂ Unit 2) →
      (l.map fun D => derAction D).prod v = 0

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def betaGammaCurrent (a aStar : VertexOperator R V) : VertexOperator R V := normalOrder aStar a

def betaGammaCurrentMode (a aStar : VertexOperator R V) (n : ℤ) : Module.End R V :=
  (betaGammaCurrent a aStar)[[n]]

end VertexOperator
