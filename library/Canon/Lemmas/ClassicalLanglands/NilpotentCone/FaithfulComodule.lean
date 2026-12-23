/-
The nilpotent cone and the weights of a torus, read in one faithful comodule.
-/
import Canon.ClassicalLanglands.NilpotentCone
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.LieAction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Jordan
import Canon.Lemmas.Comodule.WeightDecomposition
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Faithful comodules and the nilpotent cone

A finite-dimensional comodule whose coefficients generate the functions on `G = Spec H` separates
the Lie algebra.  In characteristic zero an element of the Lie algebra acts nilpotently in all
comodules as soon as it does so in one such comodule, and the differentials of the weights of a
torus in such a comodule span the dual of the Lie algebra of the torus.

## Main results

* `HopfAlgebra.exists_comodule_adjoin_coeffSpan_eq_top`: such a comodule exists.
* `HopfAlgebra.charpoly_action_adjointRepresentation`: characteristic polynomials are invariant.
* `HopfAlgebra.mem_nilpotentCone_iff_isNilpotent_action`: one comodule suffices for the cone.
* `HopfAlgebra.span_characterDifferential_eq_top`: the weights span.
-/

noncomputable section

open Coalgebra WithConv TensorProduct

universe u v w

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- The endomorphism of a representation given by an element of the Lie algebra is its action. -/
theorem action_eq_lieAction (ξ : PointDerivation k H) (M : FDComod k H) :
    PointDerivation.differential M ξ = FDComod.lieAction M ξ :=
  rfl

/-- An affine group of finite type has a representation whose coefficients generate its
functions. -/
theorem exists_comodule_adjoin_coeffSpan_eq_top [Algebra.FiniteType k H] :
    ∃ M : FDComod k H, Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤ := by
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  refine ⟨FDComod.ofMatrix c hc, top_le_iff.1 (htop.ge.trans (Algebra.adjoin_mono ?_))⟩
  rw [FDComod.coeffSpan_eq_span_of_basis _ (Pi.basisFun k (Fin n)) c fun j => by
    simpa only [Pi.basisFun_apply] using FDComod.ofMatrix_coact_single c hc j]
  exact Submodule.subset_span

/-- Generating coefficients separate the Lie algebra. -/
theorem eq_zero_of_action_eq_zero {M : FDComod k H}
    (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤) {ξ : PointDerivation k H}
    (h : PointDerivation.differential M ξ = 0) : ξ = 0 := by
  refine PointDerivation.ext fun a => ?_
  rw [map_zero, LinearMap.zero_apply]
  have ha : a ∈ Algebra.adjoin k (FDComod.coeffSpan M : Set H) := hM ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    have hle : FDComod.coeffSpan M ≤ LinearMap.ker (PointDerivation.toForm k H ξ) := by
      refine iSup_le fun l => ?_
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, ← FDComod.apply_act, ← FDComod.lieAction_apply,
        ← action_eq_lieAction, h, LinearMap.zero_apply, map_zero]
    exact hle hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [PointDerivation.toForm_mul, hx, hy]; simp

/-- The characteristic polynomial of the action is invariant under the adjoint representation. -/
theorem charpoly_action_adjointRepresentation (g : WithConv (H →ₐ[k] k))
    (ξ : PointDerivation k H) (M : FDComod k H) :
    (PointDerivation.differential M (lieAdjointRepresentation k H g ξ)).charpoly = (PointDerivation.differential M ξ).charpoly := by
  let p : Module.End k M := M.toRightComodule.convAction (toConv g.ofConv.toLinearMap)
  let q : Module.End k M := M.toRightComodule.convAction (toConv (pointInv g.ofConv).toLinearMap)
  have hg : g * toConv (pointInv g.ofConv) = 1 := mul_inv_cancel g
  have hg' : toConv (pointInv g.ofConv) * g = 1 := inv_mul_cancel g
  have hpq : p * q = 1 := by
    rw [← map_mul, ← AlgHom.toLinearMap_convMul g (toConv (pointInv g.ofConv)), hg,
      AlgHom.toLinearMap_convOne, map_one]
  have hqp : q * p = 1 := by
    rw [← map_mul, ← AlgHom.toLinearMap_convMul (toConv (pointInv g.ofConv)) g, hg',
      AlgHom.toLinearMap_convOne, map_one]
  let e : M ≃ₗ[k] M := LinearEquiv.ofLinearMap p q hpq hqp
  have h : PointDerivation.differential M (lieAdjointRepresentation k H g ξ) = e.conj (PointDerivation.differential M ξ) := by
    rw [action_eq_lieAction, action_eq_lieAction]
    change M.toRightComodule.convAction (toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.ofConv ξ))) =
      p * M.toRightComodule.convAction (toConv (PointDerivation.toForm k H ξ)) * q
    rw [PointDerivation.toConv_toForm_adjoint, map_mul, map_mul]
  rw [h, LinearEquiv.charpoly_conj]

/-- An element of the cone has nilpotent bracket. -/
theorem isNilpotent_ad_of_mem_nilpotentCone [Algebra.FiniteType k H] {ξ : PointDerivation k H}
    (hξ : ξ ∈ nilpotentCone k H) : IsNilpotent (LieAlgebra.ad k (PointDerivation k H) ξ) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨n, hn⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := k) (hξ M)
  refine ⟨n, LinearMap.ext fun η => ?_⟩
  rw [LinearMap.zero_apply]
  refine eq_zero_of_action_eq_zero hM ?_
  have hit : ∀ n, FDComod.lieAction M ((LieAlgebra.ad k (PointDerivation k H) ξ ^ n) η) =
      (LieAlgebra.ad k (Module.End k M) (PointDerivation.differential M ξ) ^ n) (FDComod.lieAction M η) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieHom.map_lie, action_eq_lieAction]
  rw [action_eq_lieAction, hit, hn, LinearMap.zero_apply]

section CharZero

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]

/-- **One faithful representation suffices for the nilpotent cone.** -/
theorem mem_nilpotentCone_iff_isNilpotent_action {M : FDComod k H}
    (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤) (ξ : PointDerivation k H) :
    ξ ∈ nilpotentCone k H ↔ IsNilpotent (PointDerivation.differential M ξ) := by
  refine ⟨fun h => h M, fun hnil N => ?_⟩
  -- the semisimple part vanishes
  have hs : ξ.semisimplePart = 0 := by
    refine eq_zero_of_action_eq_zero hM ?_
    have htop : (FDComod.lieAction M ξ).maxGenEigenspace 0 = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun v => ?_
      obtain ⟨n, hn⟩ := hnil
      rw [action_eq_lieAction] at hn
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, by simp [hn]⟩
    rw [action_eq_lieAction]
    refine LinearMap.ext fun v => ?_
    rw [FDComod.lieAction_semisimplePart_apply M ξ (a := 0) (htop ▸ Submodule.mem_top),
      zero_smul, LinearMap.zero_apply]
  rw [action_eq_lieAction]
  set f := FDComod.lieAction N ξ
  have h0 : ∀ a ≠ (0 : k), f.maxGenEigenspace a = ⊥ := fun a ha => by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h := FDComod.lieAction_semisimplePart_apply N ξ hv
    rw [hs, map_zero, LinearMap.zero_apply] at h
    exact (smul_eq_zero.1 h.symm).resolve_left ha
  have htop : f.maxGenEigenspace 0 = ⊤ := by
    rw [← top_le_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun a => ?_
    rcases eq_or_ne a 0 with rfl | ha
    · exact le_rfl
    · rw [h0 a ha]; exact bot_le
  refine ⟨Module.finrank k N, LinearMap.ext fun v => ?_⟩
  have hv : v ∈ f.maxGenEigenspace 0 := htop ▸ Submodule.mem_top
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hv
  simpa using hv

end CharZero

section Torus

variable {X : Type w} [AddCommGroup X]

/-- The differential of a character of a diagonalisable group, a linear form on its Lie
algebra. -/
def characterDifferential (χ : X) : Module.Dual k (PointDerivation k (AddMonoidAlgebra k X)) :=
  (LinearMap.applyₗ (AddMonoidAlgebra.single χ (1 : k))) ∘ₗ
    PointDerivation.toForm k (AddMonoidAlgebra k X)

/-- The value of the differential of a character. -/
theorem characterDifferential_apply (χ : X) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    characterDifferential χ x =
      PointDerivation.toForm k (AddMonoidAlgebra k X) x (AddMonoidAlgebra.single χ 1) :=
  rfl

/-- The Lie algebra of a torus acts on a weight space by the differential of the weight. -/
theorem action_map_apply_of_mem_weightSpace (φ : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H)
    {χ : X} {v : M} (hv : v ∈ FDComod.weightSpace φ M χ)
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    PointDerivation.differential M (PointDerivation.map φ x) v = characterDifferential χ x • v := by
  change TensorProduct.rid k M
    ((PointDerivation.toForm k H (PointDerivation.map φ x)).lTensor M (M.coact v)) = _
  rw [show PointDerivation.toForm k H (PointDerivation.map φ x) =
      PointDerivation.toForm k (AddMonoidAlgebra k X) x ∘ₗ φ.toCoalgHom.toLinearMap from rfl,
    LinearMap.lTensor_comp_apply, FDComod.mem_weightSpace.1 hv, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, characterDifferential_apply]

/-- The differential of a weight is an eigenvalue. -/
theorem isRoot_charpoly_action_map (φ : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H) {χ : X}
    (hχ : FDComod.weightSpace φ M χ ≠ ⊥) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    (PointDerivation.differential M (PointDerivation.map φ x)).charpoly.IsRoot (characterDifferential χ x) := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (action_map_apply_of_mem_weightSpace φ M hv x), hv0⟩

/-- **The differentials of the weights of a closed torus in a faithful representation span the
dual of its Lie algebra.** -/
theorem span_characterDifferential_eq_top [Algebra.FiniteType k H]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} (hφ : Function.Surjective φ) {M : FDComod k H}
    (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤) :
    Submodule.span k (characterDifferential (k := k) '' {χ : X | FDComod.weightSpace φ M χ ≠ ⊥}) = ⊤ := by
  have hinj := map_injective_of_surjective hφ
  have : Module.Finite k (PointDerivation k (AddMonoidAlgebra k X)) :=
    Module.Finite.of_injective (PointDerivation.map φ).toLinearMap hinj
  set S : Submodule k (Module.Dual k (PointDerivation k (AddMonoidAlgebra k X))) :=
    Submodule.span k (characterDifferential '' {χ : X | FDComod.weightSpace φ M χ ≠ ⊥})
  have hS : S.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => hinj ?_
    rw [map_zero]
    refine eq_zero_of_action_eq_zero hM ?_
    rw [← LinearMap.ker_eq_top, ← top_le_iff, ← FDComod.iSup_weightSpace φ M]
    refine iSup_le fun χ v hv => ?_
    rw [LinearMap.mem_ker, action_map_apply_of_mem_weightSpace φ M hv]
    by_cases hχ : FDComod.weightSpace φ M χ = ⊥
    · rw [hχ, Submodule.mem_bot] at hv
      rw [hv, smul_zero]
    · rw [(Submodule.mem_dualCoannihilator x).1 hx _ (Submodule.subset_span ⟨χ, hχ, rfl⟩),
        zero_smul]
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S), hS,
    Submodule.dualAnnihilator_bot]

/-- The Lie algebra of a torus is the dual of its characters, in a basis of them. -/
def torusLieEquiv {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ X) :
    PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] (ι → k) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => characterDifferential (b i)) <| by
    have := Fintype.ofFinite ι
    refine ⟨fun x y h => ?_, fun a => ?_⟩
    · have hadd : ∀ z : PointDerivation k (AddMonoidAlgebra k X), ∀ χ ψ : X,
          characterDifferential (χ + ψ) z =
            characterDifferential χ z + characterDifferential ψ z := fun z χ ψ => by
        simp only [characterDifferential_apply]
        rw [← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, PointDerivation.toForm_mul]
        simp [add_comm]
      let f : ∀ z : PointDerivation k (AddMonoidAlgebra k X), X →+ k := fun z =>
        AddMonoidHom.mk' (fun χ => characterDifferential χ z) (hadd z)
      have hfxy : (f x).toIntLinearMap = (f y).toIntLinearMap :=
        b.ext fun i => congrFun h i
      refine PointDerivation.ext fun q => ?_
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add q q' hq hq' => rw [map_add, map_add, hq, hq']
      | single χ c =>
        rw [← mul_one c, ← smul_eq_mul, ← AddMonoidAlgebra.smul_single, map_smul, map_smul]
        exact congrArg (c • ·) (LinearMap.congr_fun hfxy χ)
    · let l : X →ₗ[ℤ] k := b.constr ℤ a
      let F : AddMonoidAlgebra k X →ₗ[k] k :=
        Finsupp.linearCombination k l ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
      have hF : ∀ χ c, F (AddMonoidAlgebra.single χ c) = c * l χ := fun χ c => by simp [F]
      refine ⟨PointDerivation.mk F fun p q => ?_, funext fun i => ?_⟩
      · induction p using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add p p' hp hp' => simp only [add_mul, map_add, hp, hp']; ring
        | single χ c =>
          induction q using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add q q' hq hq' => simp only [mul_add, map_add, hq, hq']; ring
          | single ψ d =>
            rw [AddMonoidAlgebra.single_mul_single]
            simp only [hF, AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, map_add]
            ring
      · have hl : l (b i) = a i := b.constr_basis ℤ a i
        simp only [LinearMap.pi_apply, characterDifferential_apply, PointDerivation.toForm_mk, hF,
          hl, one_mul]

/-- The Lie algebra of a torus has the dimension of the torus. -/
theorem finrank_pointDerivation_torus [Module.Free ℤ X] [Module.Finite ℤ X] :
    Module.finrank k (PointDerivation k (AddMonoidAlgebra k X)) = Module.finrank ℤ X := by
  rw [(torusLieEquiv (Module.Free.chooseBasis ℤ X)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Module.finrank_eq_card_chooseBasisIndex]

end Torus

end HopfAlgebra
