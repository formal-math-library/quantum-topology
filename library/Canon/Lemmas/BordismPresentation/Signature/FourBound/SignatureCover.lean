/-
The signature of a closed 4-manifold covered by two open sets without cohomology of degree two.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom
import Canon.Lemmas.Duality.DualityDirected
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport

/-!
# The signature of a manifold covered by two acyclic open sets

If a closed oriented 4-manifold is the union of two open sets on each of which every rational
cocycle of degree two is a coboundary, its cup form is zero: one class can be represented by a
cocycle supported in one set, and the other is a coboundary there.  So a double of two contractible
fillings, such as a twisted sphere, has signature zero.

## Main results

* `BordismPresentation.Signature.signature_eq_zero_of_cover`
* `BordismPresentation.Signature.signature_eq_zero_of_contractible_cover`
* `BordismPresentation.Signature.Filling.signatureHom_delta_eq_zero`
-/

open scoped Manifold ContDiff
open Set Function Topology AlgebraicTopology
open BordismB (ClosedOrientedManifold BordismGroup)

noncomputable section

namespace BordismPresentation.Signature

/-- On a contractible subset every cocycle of degree two is a coboundary. -/
theorem cocyclesOn_le_coboundariesOn_of_contractible {X : Type} [TopologicalSpace X] (U : Set X)
    [ContractibleSpace U] : cocyclesOn U 2 ≤ coboundariesOn U 2 := by
  intro φ hφ
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hz hbz => ?_
  obtain ⟨v, rfl⟩ := hz
  let j : C(U, X) := (ContinuousMap.id X).restrict U
  change singularChainBoundary X 2 (singularChainPush 2 j v) = 0 at hbz
  show Finsupp.linearCombination ℤ φ (singularChainPush 2 j v) = 0
  have hv : singularChainBoundary U 2 v = 0 := by
    rw [singularChainBoundary_singularChainPush] at hbz
    exact singularChainPush_injective 1 Subtype.val_injective (hbz.trans (map_zero _).symm)
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic U
  have h := linearCombination_singularChainPush_eq_of_homotopy
    (j.comp H.toContinuousMap) (T := U) (fun p => (H p).2) hφ hv
  have h0 : homotopySlice (j.comp H.toContinuousMap) 0 = j :=
    ContinuousMap.ext fun x => congrArg Subtype.val (H.apply_zero x)
  have h1 : homotopySlice (j.comp H.toContinuousMap) 1 = ContinuousMap.const U (x₀ : X) :=
    ContinuousMap.ext fun x => congrArg Subtype.val (H.apply_one x)
  rw [h0, h1] at h
  rw [← h, linearCombination_singularChainPush]
  have hconst : φ ∘ singularSimplexMap 2 (ContinuousMap.const U (x₀ : X)) =
      fun _ => φ (SingularSimplex.ofMap (ContinuousMap.const _ (x₀ : X))) :=
    funext fun σ => congrArg φ (SingularSimplex.ext_toMap fun t => by
      rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
      rfl)
  rw [hconst]
  exact linearCombination_const_eq_zero_of_boundary_eq_zero _ hv

variable (M : ClosedOrientedManifold 4)

/-- The cup form is zero if two open sets without cohomology of degree two cover the manifold. -/
theorem fourForm_eq_zero_of_cover {U V : Set M.carrier} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hU2 : cocyclesOn U 2 ≤ coboundariesOn U 2)
    (hV2 : cocyclesOn V 2 ≤ coboundariesOn V 2) : fourForm M = 0 := by
  refine LinearMap.ext₂ fun x y => ?_
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  have hφU : φ ∈ cocyclesOn U 2 := by
    refine cocyclesOn_anti (subset_univ U) 2 ?_
    rwa [cocyclesOn_univ]
  have hψV : ψ ∈ cocyclesOn V 2 := by
    refine cocyclesOn_anti (subset_univ V) 2 ?_
    rwa [cocyclesOn_univ]
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 (hV2 hψV)
  have hψ' : ψ - singularCoboundary ℚ M.carrier ℚ 1 β ∈ singularCocyclesB ℚ M.carrier ℚ 2 := by
    rw [singularCocyclesB, LinearMap.mem_ker] at hψ ⊢
    rw [map_sub, hψ, singularCoboundary_singularCoboundary, sub_zero]
  have hclass : cocycleClass hψ = cocycleClass hψ' := sub_eq_zero.1
    ((cocycleClass_eq_zero_iff (Submodule.sub_mem _ hψ hψ')).2
      (by rw [sub_sub_cancel]; exact ⟨β, rfl⟩))
  have hK : IsCompact Vᶜ := hV.isClosed_compl.isCompact
  have hKU : Vᶜ ⊆ U := fun x hx => ((hUV ▸ mem_univ x : x ∈ U ∪ V)).resolve_right hx
  have hψK : IsVanishingOn (ψ - singularCoboundary ℚ M.carrier ℚ 1 β) Vᶜᶜ := by
    rwa [compl_compl]
  obtain ⟨z, hz, hzK⟩ := exists_isOrientedFundamentalChain_mem (isOrientation_four M) hK hU hKU
  have hδ := LinearMap.mem_ker.1 hψ'
  rw [hclass, fourForm, Oriented.selfPairing_mk_eq (isOrientation_four M) (k := 2) rfl hφ hψ' hK
      hψK hzK,
    ← Oriented.cupPairing_eq (isOrientation_four M) hU (j := 2) (q := 2) rfl hφU hδ hK hKU hψK hz
      hzK,
    Oriented.cupPairing_eq_zero_of_mem_coboundariesOn (isOrientation_four M) hU rfl (hU2 hφU)
      ⟨⟨_, hK, hKU, hψK⟩, hδ⟩]
  rfl

/-- **The signature is zero** if two open sets without cohomology of degree two cover the
manifold. -/
theorem signature_eq_zero_of_cover {U V : Set M.carrier} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hU2 : cocyclesOn U 2 ≤ coboundariesOn U 2)
    (hV2 : cocyclesOn V 2 ≤ coboundariesOn V 2) : signature M = 0 := by
  have h := fourForm_eq_zero_of_cover M hU hV hUV hU2 hV2
  have hneg : sigNeg (fourForm M).toQuadraticMap = sigPos (fourForm M).toQuadraticMap := by
    conv_rhs => rw [h, ← neg_zero, LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg, ← h]
  rw [signature_eq_sigPos_sub_sigNeg, hneg, sub_self]

/-- The signature is zero if two contractible open sets cover the manifold. -/
theorem signature_eq_zero_of_contractible_cover (U V : Set M.carrier) [ContractibleSpace U]
    [ContractibleSpace V] (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) : signature M = 0 :=
  signature_eq_zero_of_cover M hU hV hUV (cocyclesOn_le_coboundariesOn_of_contractible U)
    (cocyclesOn_le_coboundariesOn_of_contractible V)

namespace Filling

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] (A B : Filling Y)
  [ContractibleSpace A.carrier] [ContractibleSpace B.carrier]

/-- A double of contractible fillings has signature zero. -/
theorem signature_double_eq_zero : signature (A.double B) = 0 := by
  let D := A.doubleGluing B
  have : ContractibleSpace (range D.inl : Set (A.double B).carrier) :=
    D.isOpenEmbedding_inl.isEmbedding.toHomeomorph.symm.contractibleSpace
  have : ContractibleSpace (range D.inr : Set (A.double B).carrier) :=
    D.isOpenEmbedding_inr.isEmbedding.toHomeomorph.symm.contractibleSpace
  refine signature_eq_zero_of_contractible_cover (A.double B) (range D.inl) (range D.inr)
    D.isOpenEmbedding_inl.isOpen_range D.isOpenEmbedding_inr.isOpen_range
    (eq_univ_of_forall fun p => ?_)
  obtain ⟨x | y, rfl⟩ := D.surjective_proj p
  · exact .inl ⟨x, rfl⟩
  · exact .inr ⟨y, rfl⟩

/-- The difference of contractible fillings has signature zero. -/
theorem signatureHom_delta_eq_zero : signatureHom (A.delta B) = 0 :=
  (signatureHom_mk _).trans (A.signature_double_eq_zero B)

end Filling

end BordismPresentation.Signature
