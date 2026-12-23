/-
The invariant vector fields on an affine group scheme of any dimension.
-/
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction

/-!
# The invariant vector fields on an affine group scheme of any dimension

For an affine group scheme that need not be of finite type, the combinations of invariant vector
fields are dense among the vector fields, for the topology in which the vector fields that kill
finitely many functions are the neighbourhoods of zero.  And this topology gives back the one of the
Lie algebra, in which the tangent vectors that kill finitely many functions are the neighbourhoods
of zero.

## Main results

* `ComplementaryLemmas.GroupSchemeAction.exists_combination_eq`: density.
* `ComplementaryLemmas.GroupSchemeAction.exists_finset_mem_range`: the topology of the Lie algebra.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace ComplementaryLemmas.GroupSchemeAction

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The combinations of invariant vector fields. -/
def combination : H ⊗[k] PointDerivation k H →ₗ[H] Derivation k H H :=
  (Published3.invariantDerivation k H : PointDerivation k H →ₗ[k] Derivation k H H).liftBaseChange H

/-- A combination at the unit. -/
theorem atUnit_combination (x : H ⊗[k] PointDerivation k H) (f : H) :
    atUnit (combination k H x) f =
      TensorProduct.rid k H (((PointDerivation.toForm k H).flip f).lTensor H x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul h ξ =>
    simp [combination, atUnit_invariantDerivation, Algebra.smul_def, mul_comm]

/-- A vector field at a function, from its translates to the unit. -/
theorem apply_eq_sum_atUnit (D : Derivation k H H) {f : H} {n : ℕ} {a b : Fin n → H}
    (h : comul (R := k) f = ∑ i, a i ⊗ₜ[k] b i) : D f = ∑ i, a i * atUnit D (b i) := by
  have key : toConv (D : H →ₗ[k] H) = toConv LinearMap.id * toConv (atUnit D) := by
    change _ = _ * (toConv (antipode k (A := H)) * toConv (D : H →ₗ[k] H))
    rw [← mul_assoc, LinearMap.id_mul_antipode, one_mul]
  have e := LinearMap.congr_fun (congrArg ofConv key) f
  rw [LinearMap.convMul_apply, h] at e
  refine e.trans ?_
  simp

/-- The translates to the unit at a function, from the values of the vector field. -/
theorem atUnit_eq_sum (D : Derivation k H H) {f : H} {n : ℕ} {a b : Fin n → H}
    (h : comul (R := k) f = ∑ i, a i ⊗ₜ[k] b i) :
    atUnit D f = ∑ i, antipode k (a i) * D (b i) := by
  change (toConv (antipode k (A := H)) * toConv (D : H →ₗ[k] H)).ofConv f = _
  rw [LinearMap.convMul_apply, h]
  simp

/-- A linear map on a finite-dimensional space of functions that is a combination of tangent vectors
after each linear form is a combination of tangent vectors. -/
theorem exists_tensor_eq (B : Submodule k H) [FiniteDimensional k B] (δ : H →ₗ[k] H)
    (hδ : ∀ χ : Module.Dual k H, ∃ ξ, ∀ b ∈ B, PointDerivation.toForm k H ξ b = χ (δ b)) :
    ∃ x : H ⊗[k] PointDerivation k H, ∀ b ∈ B,
      TensorProduct.rid k H (((PointDerivation.toForm k H).flip b).lTensor H x) = δ b := by
  let R : PointDerivation k H →ₗ[k] Module.Dual k B :=
    B.subtype.dualMap ∘ₗ PointDerivation.toForm k H
  let R' : (PointDerivation k H ⧸ LinearMap.ker R) →ₗ[k] Module.Dual k B :=
    (LinearMap.ker R).liftQ R le_rfl
  have hR' : Function.Injective R' :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have : FiniteDimensional k (PointDerivation k H ⧸ LinearMap.ker R) := .of_injective R' hR'
  let v := Module.finBasis k (PointDerivation k H ⧸ LinearMap.ker R)
  choose ξ hξ using fun i ↦ (LinearMap.ker R).mkQ_surjective (v i)
  have hsurj : Function.Surjective R'.flip := by
    refine LinearMap.dualMap_injective_iff.1 ((injective_iff_map_eq_zero _).2 fun φ hφ ↦ ?_)
    obtain ⟨w, rfl⟩ := (Module.evalEquiv k _).surjective φ
    rw [(hR' (LinearMap.ext fun b ↦ (LinearMap.congr_fun hφ b).trans (by simp)) : w = 0), map_zero]
  choose β hβ using fun i ↦ hsurj (v.coord i)
  refine ⟨∑ i, δ (β i) ⊗ₜ ξ i, fun b hb ↦ ?_⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
  obtain ⟨η, hη⟩ := hδ χ
  have hw : ∀ i, v.repr ((LinearMap.ker R).mkQ η) i = χ (δ (β i)) := fun i ↦
    (LinearMap.congr_fun (hβ i) _).symm.trans (hη _ (β i).2)
  have h := congrArg (fun u ↦ R' u ⟨b, hb⟩) (v.sum_repr ((LinearMap.ker R).mkQ η))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hw, ← hξ] at h
  have h' : ∑ i, χ (δ (β i)) • PointDerivation.toForm k H (ξ i) b = χ (δ b) := h.trans (hη b hb)
  rw [map_sub, ← h', map_sum, map_sum, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- **The combinations of invariant vector fields are dense**: each vector field agrees with one of
them on given finitely many functions. -/
theorem exists_combination_eq (D : Derivation k H H) (s : Finset H) :
    ∃ x, ∀ f ∈ s, combination k H x f = D f := by
  choose n a b h using fun f : H ↦ TensorProduct.exists_sum_tmul_eq (comul (R := k) f)
  let B : Submodule k H := Submodule.span k (⋃ f ∈ s, Set.range (b f))
  have : FiniteDimensional k B :=
    FiniteDimensional.span_of_finite k (s.finite_toSet.biUnion fun f _ ↦ Set.finite_range _)
  obtain ⟨x, hx⟩ := exists_tensor_eq B (atUnit D) fun χ ↦
    ⟨.mk (χ ∘ₗ atUnit D) fun c d ↦ by
      rw [LinearMap.comp_apply, atUnit_mul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_comm (counit d)]
      rfl, fun _ _ ↦ rfl⟩
  refine ⟨x, fun f hf ↦ ?_⟩
  rw [apply_eq_sum_atUnit _ (h f), apply_eq_sum_atUnit D (h f)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [atUnit_combination, hx _ (Submodule.subset_span (Set.mem_biUnion hf ⟨i, rfl⟩))]

/-- **The topology of the Lie algebra**: a combination of invariant vector fields that kills enough
functions is one of tangent vectors that kill given finitely many functions. -/
theorem exists_finset_mem_range (T : Finset H) : ∃ s : Finset H, ∀ x,
    (∀ f ∈ s, combination k H x f = 0) → x ∈ LinearMap.range
      ((⨅ f ∈ T, LinearMap.ker ((PointDerivation.toForm k H).flip f)).subtype.lTensor H) := by
  classical
  choose n a b h using fun f : H ↦ TensorProduct.exists_sum_tmul_eq (comul (R := k) f)
  refine ⟨T.biUnion fun f ↦ Finset.univ.image (b f), fun x hx ↦ ?_⟩
  let e : PointDerivation k H →ₗ[k] (T → k) :=
    LinearMap.pi fun f ↦ (PointDerivation.toForm k H).flip f
  have hker : (⨅ f ∈ T, LinearMap.ker ((PointDerivation.toForm k H).flip f)) = LinearMap.ker e := by
    ext ξ
    simp [e, funext_iff]
  rw [hker, ← LinearMap.exact_iff.1 (Module.Flat.lTensor_exact H
    (LinearMap.exact_subtype_ker_map e)), LinearMap.mem_ker]
  refine (TensorProduct.piScalarRight k k H T).injective (funext fun f ↦ ?_)
  have hf : TensorProduct.rid k H (((PointDerivation.toForm k H).flip f).lTensor H x) = 0 := by
    rw [← atUnit_combination, atUnit_eq_sum _ (h f)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hx _ (Finset.mem_biUnion.2 ⟨f, f.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩),
      mul_zero]
  rw [map_zero, Pi.zero_apply, ← hf]
  clear hf hx
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul h ξ => simp [e]

end ComplementaryLemmas.GroupSchemeAction
