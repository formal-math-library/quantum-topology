/-
The Lie algebra of a connected reductive group, by generators and relations from its root datum.
-/
import Canon.Lemmas.ChainFactorization.CoordinateRing.RootDatum
import Canon.Lemmas.Links3.QuantumGroup.LieWeightRep
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraFinite
import Canon.Lemmas.StatementNotions.GenusOne.ChevalleyFrame

/-!
# The Lie algebra of the connected reductive group with a given root datum

`QuantumGroup.ReductiveDatum.lieAlgebra` is defined by the generators `e i`, `f i`, `h μ` and the
Chevalley-Serre relations.  It is the Lie algebra of the connected reductive group with the root
datum: its elements are the tangent vectors at the unit.

## Main definitions and results

* `ChainFactorization.ClassicalFunctions.tangentHom`: an element of the Lie algebra as a tangent
  vector.
* `ChainFactorization.ClassicalFunctions.toForm_tangentHom`: the derivative that it takes of a
  function.
* `ChainFactorization.ClassicalFunctions.bijective_tangentHom`: these are all tangent vectors, each
  once.
* `QuantumGroup.ReductiveDatum.nonempty_lieEquiv_of_isReductive`: the Lie algebra of a connected
  reductive group.
-/

noncomputable section

open HopfAlgebra FurtherNotions.QuantumGroup.ReductiveDatum QuantumGroup ReductiveDatum
  ReductiveDatum.envelopingAlgebra ShortProofs.GoodLocus StatementNotions.CommutingPairs
  StatementNotions.GenusOne WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ChainFactorization.ClassicalFunctions

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (D : ReductiveDatum I Λ)

/-- The elements of the Lie algebra as tangent vectors at the unit: `x` differentiates a matrix
coefficient `φ (ρ(·) v)` to `φ (ρ(x) v)`. -/
def tangentHom : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ PointDerivation ℂ (ClassicalFunctions D) where
  toFun := lieVector
  map_add' x y := PointDerivation.ext fun f => by
    change functional D f (ι D ℂ (x + y)) = functional D f (ι D ℂ x) + functional D f (ι D ℂ y)
    rw [← map_add]
    exact congrArg (functional D f) ((ιLinear D ℂ).map_add x y)
  map_smul' c x := PointDerivation.ext fun f => by
    change functional D f (ι D ℂ (c • x)) = c • functional D f (ι D ℂ x)
    rw [← map_smul]
    exact congrArg (functional D f) ((ιLinear D ℂ).map_smul c x)
  map_lie' {x y} := PointDerivation.ext fun f => by
    rw [PointDerivation.toForm_lie]
    change functional D f (ι D ℂ ⁅x, y⁆) = _
    rw [ι_lie, map_sub, ← mul'_map_comul, ← mul'_map_comul]
    rfl

/-- The derivative of a function at the unit. -/
theorem toForm_tangentHom (x : D.lieAlgebra ℂ) (f : ClassicalFunctions D) :
    PointDerivation.toForm ℂ _ (tangentHom D x) f = functional D f (ι D ℂ x) :=
  rfl

variable {D}

/-- The tangent vector of a coweight is that of the torus. -/
theorem tangentHom_h {φ : ClassicalFunctions D →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ : ∀ M (hM : isGroupRep D M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace D ℂ M.ρ x,
      φ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v)) (μ : Λ →+ ℤ) :
    tangentHom D (lieAlgebra.h D ℂ μ) = torusLie φ ((Int.castAddHom ℂ).comp μ) := by
  refine PointDerivation.ext fun f => ?_
  let S : Submodule ℂ (ClassicalFunctions D) := LinearMap.eqLocus
    (PointDerivation.toForm ℂ _ (tangentHom D (lieAlgebra.h D ℂ μ)))
    (PointDerivation.toForm ℂ _ (torusLie φ ((Int.castAddHom ℂ).comp μ)))
  refine span_coeffAt S (fun M hM ψ v => ?_) f
  have hv : v ∈ ⨆ x, weightSpace D ℂ M.ρ x := hM.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem x v hv =>
    change functional D (coeffAt hM ψ v) (ι D ℂ (lieAlgebra.h D ℂ μ)) = _
    rw [functional_coeffAt, mem_weightSpace.1 hv, map_smul, toForm_torusLie, hφ M hM ψ x v hv,
      characterForm_single]
    exact mul_comm _ _
  | zero => rw [map_zero]; exact S.zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact S.add_mem hu hv

variable (D)

/-- The member of the Cartan subalgebra with given values on the weights. -/
def cartanElement : (Λ →+ ℂ) →ₗ[ℂ] D.lieAlgebra ℂ where
  toFun l := ∑ j, l (Module.finBasis ℤ Λ j) •
    lieAlgebra.h D ℂ ((Module.finBasis ℤ Λ).coord j).toAddMonoidHom
  map_add' l m := by simp only [AddMonoidHom.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c l := by simp only [AddMonoidHom.smul_apply, smul_assoc, Finset.smul_sum,
    RingHom.id_apply]

/-- Its expansion in a basis of the coweights. -/
theorem cartanElement_apply (l : Λ →+ ℂ) : cartanElement D l = ∑ j, l (Module.finBasis ℤ Λ j) •
    lieAlgebra.h D ℂ ((Module.finBasis ℤ Λ).coord j).toAddMonoidHom :=
  rfl

/-- A coweight is the member of the Cartan subalgebra with its values. -/
theorem cartanElement_intCast (μ : Λ →+ ℤ) :
    cartanElement D ((Int.castAddHom ℂ).comp μ) = lieAlgebra.h D ℂ μ := by
  have hμ : μ = ∑ j, μ (Module.finBasis ℤ Λ j) •
      ((Module.finBasis ℤ Λ).coord j).toAddMonoidHom := AddMonoidHom.ext fun x => by
    conv_lhs => rw [← (Module.finBasis ℤ Λ).sum_repr x, map_sum]
    simp [mul_comm]
  conv_rhs => rw [hμ, ← lieAlgebra.hHom_apply, map_sum]
  rw [cartanElement_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lieAlgebra.hHom_apply, lieAlgebra.h_zsmul]
  rfl

/-- These are all members of the Cartan subalgebra. -/
theorem span_h_le_range_cartanElement :
    Submodule.span ℂ (Set.range (lieAlgebra.h D ℂ)) ≤ LinearMap.range (cartanElement D) :=
  Submodule.span_le.2 <| Set.range_subset_iff.2 fun μ => ⟨_, cartanElement_intCast D μ⟩

variable {D} in
/-- The tangent vector of a member of the Cartan subalgebra is that of the torus. -/
theorem tangentHom_cartanElement {φ : ClassicalFunctions D →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ : ∀ M (hM : isGroupRep D M) (ψ : Module.Dual ℂ M.V) (x : Λ), ∀ v ∈ weightSpace D ℂ M.ρ x,
      φ (coeffAt hM ψ v) = AddMonoidAlgebra.single x (ψ v)) (l : Λ →+ ℂ) :
    tangentHom D (cartanElement D l) = torusLieHom φ l := by
  have hl : l = ∑ j, l (Module.finBasis ℤ Λ j) •
      (Int.castAddHom ℂ).comp ((Module.finBasis ℤ Λ).coord j).toAddMonoidHom :=
    AddMonoidHom.ext fun x => by
      conv_lhs => rw [← (Module.finBasis ℤ Λ).sum_repr x, map_sum]
      simp [mul_comm]
  conv_rhs => rw [hl, map_sum]
  rw [cartanElement_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, tangentHom_h hφ]
  rfl

/-- **Every tangent vector at the unit comes from exactly one element of the Lie algebra.** -/
theorem bijective_tangentHom : Function.Bijective (tangentHom D) := by
  classical
  obtain ⟨φ, F, hφ, he, hf⟩ := exists_triangularFrame_lieVector D
  constructor
  · refine (injective_iff_map_eq_zero (tangentHom D)).2 fun x hx => ?_
    -- `x` acts by zero on the representations of the group, so on the Lie algebra
    obtain ⟨ρ, hρ⟩ := exists_ρ_ι_eq (LieAlgebra.ad ℂ (D.lieAlgebra ℂ))
    let M : Hopf.FDRep ℂ (D.envelopingAlgebra ℂ) := { V := D.lieAlgebra ℂ, ρ := ρ }
    have hM : isGroupRep D M := by
      refine Eq.trans (iSup_congr fun y => Submodule.ext fun v => ?_)
        (Published3.QuantumGroup.WeightRep.iSup_lieWeightSpace_ad D ℂ)
      rw [mem_weightSpace, Published3.QuantumGroup.WeightRep.mem_lieWeightSpace]
      exact forall_congr' fun μ => by rw [← hρ]
    have had : ∀ y : D.lieAlgebra ℂ, ⁅x, y⁆ = 0 := fun y => by
      rw [← LieAlgebra.ad_apply ℂ, ← hρ]
      refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_
      exact DFunLike.congr_fun (congrArg (PointDerivation.toForm ℂ _) hx) (coeffAt hM ψ y)
    -- so it is in the Cartan subalgebra, which acts faithfully
    obtain ⟨d, hd, hde, hdf⟩ := Published3.ReductiveLie.exists_gradingElement D ℂ
    have hc : x ∈ Submodule.span ℂ (Set.range (lieAlgebra.h D ℂ)) := by
      rw [← Published3.ReductiveLie.degreePart_zero (g := lieAlgebra.e D ℂ)
        (g' := lieAlgebra.f D ℂ), ← Published3.ReductiveLie.eigenspace_gradingElement hd hde hdf,
        Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, Int.cast_zero, zero_smul, ← lie_skew,
        had, neg_zero]
    obtain ⟨l, rfl⟩ := span_h_le_range_cartanElement D hc
    rw [tangentHom_cartanElement hφ] at hx
    rw [torusLieHom_injective φ F.surjective (hx.trans (map_zero _).symm), map_zero]
  · refine fun ξ => ?_
    have h : ξ ∈ (⊤ : LieSubalgebra ℂ (PointDerivation ℂ (ClassicalFunctions D))) := trivial
    rw [← F.lieSpan_eq_top] at h
    refine (LieSubalgebra.lieSpan_le.2 ?_ : _ ≤ (tangentHom D).range) h
    rintro _ ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨cartanElement D l, tangentHom_cartanElement hφ l⟩
    · obtain ⟨i, rfl⟩ := (simpleEquiv D).surjective i
      exact ⟨_, (he i).symm⟩
    · obtain ⟨i, rfl⟩ := (simpleEquiv D).surjective i
      exact ⟨_, (hf i).symm⟩

/-- The Lie algebra given by generators and relations is the Lie algebra of the group. -/
def lieEquiv : D.lieAlgebra ℂ ≃ₗ⁅ℂ⁆ AffineGroup.lieAlgebra ℂ (ClassicalFunctions D) :=
  LieEquiv.ofBijective (tangentHom D) (bijective_tangentHom D)

end ChainFactorization.ClassicalFunctions

/-- **The Lie algebra given by the generators `e i`, `f i`, `h μ` and the Chevalley-Serre relations
of a root datum `D` is the Lie algebra of the connected reductive group with the root datum `D`.**
The group is `Spec H`, with a Borel subgroup and a maximal torus whose character lattice is the
weight lattice of `D`, such that the simple roots and coroots are those of `D`. -/
theorem QuantumGroup.ReductiveDatum.nonempty_lieEquiv_of_isReductive {I : Type} [Fintype I]
    {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (D : ReductiveDatum I Λ)
    {H : Type} [CommRing H] [HopfAlgebra ℂ H] (hH : IsReductive ℂ H)
    [ConnectedSpace (PrimeSpectrum H)] (P : BorelTorus ℂ H Λ)
    (hP : P.simpleRoots = Set.range D.root) (hP' : ∀ i, P.IsCoroot (D.root i) (D.coroot i)) :
    Nonempty (D.lieAlgebra ℂ ≃ₗ⁅ℂ⁆ AffineGroup.lieAlgebra ℂ H) := by
  obtain ⟨e⟩ := (ChainFactorization.ClassicalFunctions.nonempty_bialgEquiv_iff_isReductive D H).2
    ⟨hH, inferInstance, P, hP, hP'⟩
  let j : H →ₐc[ℂ] ChainFactorization.ClassicalFunctions D := e.symm
  have hj : Function.Injective (PointDerivation.map j) := fun ξ η h =>
    PointDerivation.ext fun f => by
      rw [← e.symm_apply_apply f]
      exact DFunLike.congr_fun (congrArg (PointDerivation.toForm ℂ H) h) (e f)
  exact ⟨(ChainFactorization.ClassicalFunctions.lieEquiv D).trans <| LieEquiv.ofBijective _
    ⟨hj, surjective_pointDerivation_map (j := j) e.symm.bijective⟩⟩

end
