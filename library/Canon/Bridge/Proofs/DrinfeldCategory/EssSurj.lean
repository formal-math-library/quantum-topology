import Canon.Bridge.Proofs.DrinfeldCategory.Extension
import Canon.Bridge.Proofs.DrinfeldCategory.Functor
import Canon.Bridge.Proofs.QuantumGroup.Hadic.Parameter
import Canon.Lemmas.DrinfeldCategory.Standard
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise
import Canon.Bridge.Proofs.QuantumGroup.SingularGenerationOne

/-!
# Every weight representation at one comes from a formal representation

Over formal power series a weight representation at one is determined by the ranks of its weight
spaces.  Its reduction modulo `ħ` is a module of the Lie algebra of the group; if that module is
the differential of a rational representation, the weight representation is isomorphic to the
image of the formal representation of the latter.

## Main results

* `Bridge.FormalRep.IsGroupMatch.toWeightFunctor_essSurj`: the functor to weight representations
  is essentially surjective, given the integration of modules of the Lie algebra.
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup

open scoped Matrix.Norms.L2Operator

namespace Bridge.FormalRep

open Canon.SerreAlgebra (genE genF)
open Canon.WeightRepresentation (baseChangeOne)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {I : Type} [DecidableEq I]
  {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

namespace IsGroupMatch

variable (h : IsGroupMatch G T κ R B φ Ψ)
  (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))

include h

/-- In an action in which the torus acts on the weight spaces of a weight representation by their
weights, these are the weight vectors of that action. -/
theorem weightEigen_eq (W : Canon.WeightRepresentation R (1 : ℂˣ))
    {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ W.space}
    (hσ : ∀ (x : lieSubalgebra G T) μ, ∀ v ∈ W.weightSpace μ,
      σ (x : lieAlgebra G) v = φ μ x • v) (μ : Y) :
    weightEigen φ σ μ = W.weightSpace μ := by
  have hle : ∀ ν, W.weightSpace ν ≤ weightEigen φ σ ν := fun ν v hv =>
    mem_weightEigen.2 fun x => hσ x ν v hv
  refine le_antisymm ?_ (hle μ)
  intro v hv
  have hmem : v - W.weightProj μ v ∈ ⨆ (ν) (_ : ν ≠ μ), weightEigen φ σ ν := by
    obtain ⟨t, ht⟩ := W.exists_weights
    classical
    have e := W.ext_weight (f := LinearMap.id)
      (g := ∑ ν ∈ insert μ t, W.weightProj ν) fun ν w hw => by
        rw [LinearMap.sum_apply, Finset.sum_eq_single ν
          (fun ν' _ hν' => W.weightProj_ne hν'.symm hw)
          (fun hν => by
            have hb := ht ν fun hν' => hν (Finset.mem_insert_of_mem hν')
            rw [hb, Submodule.mem_bot] at hw
            rw [hw, map_zero]), W.weightProj_self hw, LinearMap.id_apply]
    have e' := LinearMap.congr_fun e v
    rw [LinearMap.id_apply, LinearMap.sum_apply, ← Finset.add_sum_erase _ _
      (Finset.mem_insert_self μ t)] at e'
    rw [show v - W.weightProj μ v = ∑ ν ∈ (insert μ t).erase μ, W.weightProj ν v from
      sub_eq_of_eq_add' e']
    exact Submodule.sum_mem _ fun ν hν => Submodule.mem_iSup_of_mem ν
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hν) (hle ν (W.weightProj_mem ν v)))
  have h0 : v - W.weightProj μ v = 0 := Submodule.disjoint_def.1 (h.iSupIndep_weightEigen μ) _
    (sub_mem hv (hle μ (W.weightProj_mem μ v))) hmem
  rw [sub_eq_zero.1 h0]
  exact W.weightProj_mem μ v

/-- **The functor to weight representations is essentially surjective**, if the modules of the
Lie algebra with weights in the lattice are differentials of rational representations. -/
theorem toWeightFunctor_essSurj
    (hint : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V), IsWeightDiagonal φ σ →
        ∃ ρ : Representation ℂ G V, IsRational G ρ ∧ IsDifferential G ρ σ) :
    (h.toWeightFunctor hw).EssSurj where
  mem_essImage V := by
    have hD := h.reductive.finiteType
    have := Bridge.HadicWeight.charZero_residueField
    have : CharZero (PowerSeries ℂ) :=
      charZero_of_injective_ringHom (PowerSeries.C_injective (R := ℂ))
    let : Algebra (PowerSeries ℂ) ℂ := (PowerSeries.constantCoeff (R := ℂ)).toAlgebra
    let W : Canon.WeightRepresentation R (1 : ℂˣ) := baseChangeOne ℂ V
    obtain ⟨σ, -, -, hσT⟩ := h.exists_extension W
    have hσ : IsWeightDiagonal φ σ := by
      show ⨆ μ, weightEigen φ σ μ = ⊤
      simp only [h.weightEigen_eq W hσT]
      exact W.iSup_weightSpace
    obtain ⟨ρ, hρ, hρd⟩ := hint W.space σ hσ
    let X : (IsFormalRep G).FullSubcategory :=
      ⟨TopologicallyFreeLieModule.ofLieHom σ,
        show FiniteDimensional ℂ W.space from inferInstance,
        fun A => (TopologicallyFreeLieModule.ofLieHom_ρ σ A).trans
          (congrArg PowerSeries.C (TopologicallyFreeLieModule.constantCoeff_ofLieHom_ρ σ A)).symm,
        ρ, hρ, by
          simp only [TopologicallyFreeLieModule.constantCoeff_ofLieHom_ρ]
          exact hρd⟩
    have hX : classicalAction X.obj = σ := LieHom.ext fun A =>
      TopologicallyFreeLieModule.constantCoeff_ofLieHom_ρ σ A
    have : FiniteDimensional ℂ X.obj.V := X.property.1
    refine ⟨X, (Canon.WeightRepresentation.IsSingularlyGenerated.nonempty_iso hD
      (Bridge.HadicWeight.isSingularlyGenerated_one _ hD)
      (Bridge.HadicWeight.isSingularlyGenerated_one V hD) fun μ => ?_)⟩
    refine (Canon.WeightRepresentation.finrank_baseChangeOne_weightSpace
      (h.classicalRep (classicalAction X.obj) (hw _ X.property)) μ).trans ?_
    refine (congrArg (fun p : Submodule ℂ W.space => Module.finrank ℂ p)
      ((congrArg (fun s => weightEigen φ s μ) hX).trans (h.weightEigen_eq W hσT μ))).trans ?_
    exact V.finrank_baseChangeWeightSpace ℂ μ

end IsGroupMatch

end Bridge.FormalRep

end
