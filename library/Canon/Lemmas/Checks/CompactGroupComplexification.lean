/-
The complexification of a compact Lie group: existence, uniqueness and finiteness.
-/
import Canon.Lemmas.LowDimensionalTopology.Complexification.Functions
import Canon.Lemmas.Lie.FaithfulRepresentation

/-!
# Complexifications of compact Lie groups

Functions on a complexification are functions on the group, so two complexifications have the same
algebra of functions, and the coproduct is read off from the group law.  The closure of a faithful
unitary representation is a complexification, and its algebra is of finite type.

## Main results

* `Checks.Complexification.existsUnique_bialgEquiv`: complexifications are unique up to a unique
  isomorphism over the group.
* `Checks.Complexification.exists_isComplexification`: every compact Lie group has one.
* `Checks.Complexification.finiteType`: that of a compact Lie group is of finite type.
-/

noncomputable section

open HopfAlgebra TensorProduct
open scoped Manifold ContDiff

namespace Checks.Complexification

variable {G H K : Type*} [Group G] [CommRing H] [HopfAlgebra ℂ H] [CommRing K] [HopfAlgebra ℂ K]

/-- The value of a tensor of functions at a pair of points. -/
def pairValue (ι : G →* WithConv (H →ₐ[ℂ] ℂ)) (g g' : G) : H ⊗[ℂ] H →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (ι g).ofConv (ι g').ofConv fun _ _ => Commute.all _ _

/-- The value of a pure tensor. -/
@[simp]
theorem pairValue_tmul (ι : G →* WithConv (H →ₐ[ℂ] ℂ)) (g g' : G) (a b : H) :
    pairValue ι g g' (a ⊗ₜ b) = (ι g).ofConv a * (ι g').ofConv b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The value of the coproduct of a function at a pair is its value at the product. -/
theorem pairValue_comul (ι : G →* WithConv (H →ₐ[ℂ] ℂ)) (g g' : G) (f : H) :
    pairValue ι g g' (Coalgebra.comul f) = (ι (g * g')).ofConv f := by
  rw [map_mul, AlgHom.convMul_apply]
  rfl

/-- When the points of a group separate functions, pairs of them separate tensors of functions. -/
theorem eq_of_pairValue_eq {ι : G →* WithConv (H →ₐ[ℂ] ℂ)}
    (hι : Function.Injective fun (f : H) (g : G) => (ι g).ofConv f) {x y : H ⊗[ℂ] H}
    (hxy : ∀ g g', pairValue ι g g' x = pairValue ι g g' y) : x = y := by
  let b := Module.Free.chooseBasis ℂ H
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i =>
    hι (funext fun g => ?_))
  let T : H ⊗[ℂ] H →ₗ[ℂ] H :=
    TensorProduct.lift ((LinearMap.lsmul ℂ H).comp (ι g).ofConv.toLinearMap)
  have hT : ∀ g', (ι g').ofConv.toLinearMap ∘ₗ T = (pairValue ι g g').toLinearMap := fun g' =>
    TensorProduct.ext' fun a c => by simp [T]
  have hc : (ι g).ofConv.toLinearMap ∘ₗ Finsupp.lapply i ∘ₗ
      (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap = b.coord i ∘ₗ T :=
    TensorProduct.ext' fun a c => by simp [T, mul_comm]
  have hTxy : T x = T y := hι (funext fun g' =>
    (LinearMap.congr_fun (hT g') x).trans ((hxy g g').trans (LinearMap.congr_fun (hT g') y).symm))
  exact (LinearMap.congr_fun hc x).trans ((congrArg (b.coord i) hTxy).trans
    (LinearMap.congr_fun hc y).symm)

variable [TopologicalSpace G]

/-- **Uniqueness of the complexification.**  Between two complexifications of a group there is
exactly one isomorphism that is the identity on the group. -/
theorem existsUnique_bialgEquiv {ι : G →* WithConv (H →ₐ[ℂ] ℂ)} {κ : G →* WithConv (K →ₐ[ℂ] ℂ)}
    (hι : IsComplexification ι) (hκ : IsComplexification κ) :
    ∃! e : H ≃ₐc[ℂ] K, ∀ f g, (κ g).ofConv (e f) = (ι g).ofConv f := by
  let u : H →ₐ[ℂ] G → ℂ := AlgHom.pi fun g => (ι g).ofConv
  let v : K →ₐ[ℂ] G → ℂ := AlgHom.pi fun g => (κ g).ofConv
  have hu : Function.Injective u := hι.injective
  have hv : Function.Injective v := hκ.injective
  have hr : u.range = v.range := SetLike.coe_injective (hι.range_eq.trans hκ.range_eq.symm)
  let e : H ≃ₐ[ℂ] K := (AlgEquiv.ofInjective u hu).trans
    ((Subalgebra.equivOfEq _ _ hr).trans (AlgEquiv.ofInjective v hv).symm)
  have he : ∀ f g, (κ g).ofConv (e f) = (ι g).ofConv f := fun f g => by
    have h : AlgEquiv.ofInjective v hv (e f) =
        Subalgebra.equivOfEq _ _ hr (AlgEquiv.ofInjective u hu f) :=
      AlgEquiv.apply_symm_apply _ _
    exact congrFun (congrArg Subtype.val h) g
  refine ⟨BialgEquiv.ofAlgEquiv e (AlgHom.ext fun f => ?_) (AlgHom.ext fun f => ?_), he,
    fun e' he' => BialgEquiv.ext fun f => hv (funext fun g => (he' f g).trans (he f g).symm)⟩
  · have h1 := he f 1
    rw [map_one, map_one] at h1
    exact h1
  · refine eq_of_pairValue_eq hκ.injective fun g g' => ?_
    have h2 : (pairValue κ g g').comp (Algebra.TensorProduct.map (e : H →ₐ[ℂ] K) e) =
        pairValue ι g g' := Algebra.TensorProduct.ext' fun a b => by simp [he]
    exact (AlgHom.congr_fun h2 (Coalgebra.comul f)).trans ((pairValue_comul ι g g' f).trans
      ((he f (g * g')).symm.trans (pairValue_comul κ g g' (e f)).symm))

section Lie

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G]

include E

variable (G) in
/-- Every compact Lie group has a complexification, and its algebra is of finite type. -/
theorem exists_isComplexification :
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (_ : Algebra.FiniteType ℂ A)
      (ι : G →* WithConv (A →ₐ[ℂ] ℂ)), IsComplexification ι := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ρ, hρ, hinj, hu⟩ := LieGroup.exists_injective_unitary_representation E G
  exact ⟨LowDimensionalTopology.Complexification.ClosureRing ρ, inferInstance, inferInstance, inferInstance,
    _, LowDimensionalTopology.Complexification.isComplexification_toPoints hρ hinj hu⟩

/-- Every complexification of a compact Lie group is of finite type. -/
theorem finiteType {ι : G →* WithConv (H →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    Algebra.FiniteType ℂ H := by
  obtain ⟨A, _, _, hA, κ, hκ⟩ := exists_isComplexification G E
  obtain ⟨e, -, -⟩ := existsUnique_bialgEquiv hκ hι
  exact hA.equiv (e : A ≃ₐ[ℂ] H)

end Lie

end Checks.Complexification

end
