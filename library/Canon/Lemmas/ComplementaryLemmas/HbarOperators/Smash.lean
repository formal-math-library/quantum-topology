/-
The ħ-differential operators on an affine group.
-/
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.Algebra
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.Operators

/-!
# The `ℏ`-differential operators on an affine group exist

Let `O` be the functions on an affine group over a field `k` with finite-dimensional Lie algebra
`L`, for example any affine algebraic group.  The algebra of `ℏ`-differential operators is
`O ⊗ Uℏ`, where `Uℏ` is the graded enveloping algebra of `L`.  It acts on `(O ⊗ U)[ℏ]`.

## Main results

* `ComplementaryLemmas.HbarOperators.smash`: the algebra, with its two commuting copies of `Uℏ`.
-/

noncomputable section

universe u

open HopfAlgebra Polynomial TensorProduct UniversalEnvelopingAlgebra
  UniversalEnvelopingAlgebra.reesAlgebra

namespace ComplementaryLemmas.HbarOperators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k O L : Type u} [Field k] [CommRing O] [HopfAlgebra k O] [LieRing L] [LieAlgebra k L]

/-- Functions and elements of the enveloping algebra are independent. -/
theorem symbolMap_leftOp_injective (e : L →ₗ⁅k⁆ PointDerivation k O) :
    Function.Injective (symbolMap (funOp k O L) (leftOp e)) := by
  have h : ∀ t, symbolMap (funOp k O L) (leftOp e) t (1 ⊗ₜ 1) = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
    | tmul f u =>
      change funOp k O L f (lift k (leftOp e) u (1 ⊗ₜ 1)) = _
      rw [lift_leftOp_one_tmul, funOp_tmul, mul_one, mul_one]
  exact fun s t hst => by rw [← h s, hst, h t]

variable [Module.Finite k (PointDerivation k O)] (e : L ≃ₗ⁅k⁆ PointDerivation k O)

/-- The second copy of the Lie algebra consists of combinations of the first one. -/
theorem rightOp_mem_span (x : L) : rightOp e x ∈ Submodule.span k (Set.range fun p : O × L =>
    funOp k O L p.1 * leftOp (e : L →ₗ⁅k⁆ PointDerivation k O) p.2) := by
  obtain ⟨s, hs⟩ := exists_rightOp_eq e x
  rw [hs]
  clear hs
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add s t hs ht => rw [map_add]; exact add_mem hs ht
  | tmul f y => exact Submodule.subset_span ⟨(f, y), rfl⟩

/-- **The algebra of `ℏ`-differential operators** on an affine group with functions `O` and
finite-dimensional Lie algebra `L`. -/
def smash : HbarDiffOperators k L where
  O := O
  lie := e
  D := combinationAlgebra (leftOp_mul_funOp (e : L →ₗ⁅k⁆ PointDerivation k O))
  functions := functions _
  reduced := reduced _ (rightOp_mem_span e)
  residual := residual _
  commute := commute_reduced_residual _ _ (rightOp_comm e)
  reduced_hbar := reduced_hbar _ _
  hbar_central := residual_hbar_mul_comm _
  residual_functions := residual_gen_mul_functions _
  bijective_functions_residual := functions_mul_residual_bijective _ (symbolMap_leftOp_injective _)
  reduced_gen_mem := reduced_gen_mem_span _ _
  ad := adjointAction _ (rightOp_comm e) (rightOp_mul_funOp e)
  ad_mul := adjointAction_mul _ _ _
  ad_functions := adjointAction_functions _ _ _
  ad_reduced := adjointAction_reduced_gen _ _ _ _
  ad_residual := adjointAction_residual _ _ _
  hbar_ad := hbar_mul_adjointAction _ _ _ _
  locallyFinite := adjointAction_locallyFinite _ _ _ fun f =>
    (exists_finite_stable_antipodeConj f).imp fun _ h => ⟨h.1, h.2.1, fun x => h.2.2 (e x)⟩

/-- The action of the left-invariant vector fields on the algebra of `ℏ`-differential operators. -/
def smashResidualAd : (smash e).ResidualAd where
  toLieHom := residualAction _
  map_mul := residualAction_mul _
  map_residual := residualAction_residual_gen _
  map_reduced := residualAction_reduced _ (rightOp_mem_span e) (rightOp_comm e)
  commute_ad x y := residualAction_adjointAction _ (rightOp_comm e) (rightOp_mul_funOp e) x y
  hbar_mul := hbar_mul_residualAction _
  locallyFinite :=
    have : Module.Finite k L := Module.Finite.equiv e.symm.toLinearEquiv
    residualAction_locallyFinite _ fun f =>
      (exists_finite_stable_formTranslateLinear f).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩

/-- The left-invariant vector fields act on functions by derivations. -/
theorem smashResidualAd_functions (x : L) (f : O) :
    (smashResidualAd e).toLieHom x ((smash e).functions f) =
      (smash e).functions (Published3.invariantDerivation k O (e x) f) :=
  residualAction_functions (leftOp_mul_funOp (e : L →ₗ⁅k⁆ PointDerivation k O)) x f

/-- For a commutative group the two copies of the Lie algebra are opposite. -/
theorem smash_reduced_gen [Coalgebra.IsCocomm k O] (x : L) :
    (smash e).reduced (gen k x) = -(smash e).residual (gen k x) := by
  have h : rightOp e x = -leftOp (e : L →ₗ⁅k⁆ PointDerivation k O) x := by
    rw [← fieldOp_invariantDerivation, ← map_neg]
    exact congrArg (fieldOp e) (antipodeConj_invariantDerivation_of_isCocomm (e x))
  refine Subtype.ext ?_
  change reesOp (rightOp e) (gen k x) = -reesOp (leftOp (e : L →ₗ⁅k⁆ PointDerivation k O)) (gen k x)
  rw [reesOp_gen, reesOp_gen, h, C_neg, neg_mul]

end ComplementaryLemmas.HbarOperators
