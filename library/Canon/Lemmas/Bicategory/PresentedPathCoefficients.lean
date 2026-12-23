/-
Path models of presented 2-categories whose coefficients come from one ring.
-/
import Canon.Lemmas.Bicategory.PresentedPathModel

/-!
# Path models with coefficients from one ring

Let two path models over rings `K` and `K'` have local operators whose coefficients are the images
of elements of a ring `A`, the same for both. Then so have the operators of all combinations of
diagrams. This compares a model over a field of functions with its specialisations.

* `PresentedBicategory.pathOp_mem_range`: the coefficients of the operators.
-/

namespace PresentedBicategory

/-- A coefficient of the value of a linear map on a combination of lists. -/
theorem map_apply_eq_sum {Λ K : Type*} [CommRing K] (f : (List Λ →₀ K) →ₗ[K] (List Λ →₀ K))
    (v : List Λ →₀ K) {T : Finset (List Λ)} (hT : v.support ⊆ T) (t : List Λ) :
    f v t = ∑ s ∈ T, v s * f (Finsupp.single s 1) t := by
  have h : v = ∑ s ∈ T, v s • Finsupp.single s 1 := by
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum_of_support_subset v hT _ (by simp)]
    simp
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

variable {L G Λ A K K' : Type*} [CommRing A] [CommRing K] [CommRing K'] (φ : A →+* K)
  (ψ : A →+* K')

/-- Two linear maps whose coefficients are the images of elements of one ring send combinations
whose coefficients are such images to such combinations. -/
theorem map_mem_range {f : (List Λ →₀ K) →ₗ[K] (List Λ →₀ K)}
    {f' : (List Λ →₀ K') →ₗ[K'] (List Λ →₀ K')}
    (hf : ∀ s t, (f (Finsupp.single s 1) t, f' (Finsupp.single s 1) t) ∈ (φ.prod ψ).range)
    {v : List Λ →₀ K} {v' : List Λ →₀ K'} (hv : ∀ s, (v s, v' s) ∈ (φ.prod ψ).range)
    (t : List Λ) : (f v t, f' v' t) ∈ (φ.prod ψ).range := by
  classical
  rw [map_apply_eq_sum f v (T := v.support ∪ v'.support) Finset.subset_union_left,
    map_apply_eq_sum f' v' (T := v.support ∪ v'.support) Finset.subset_union_right, prod_mk_sum]
  exact sum_mem fun s _ => mul_mem (hv s) (hf s t)

/-- **Two path models whose local operators have their coefficients from one ring.** The operators
of a span of diagrams have theirs from this ring too. -/
theorem pathOp_mem_range {loc : G → List Λ → (List Λ →₀ K)} {loc' : G → List Λ → (List Λ →₀ K')}
    (hloc : ∀ g s t, (loc g s t, loc' g s t) ∈ (φ.prod ψ).range) (c : PreCell ℤ L G)
    {v : List Λ →₀ K} {v' : List Λ →₀ K'} (hv : ∀ s, (v s, v' s) ∈ (φ.prod ψ).range)
    (t : List Λ) : (pathOp ℤ loc c v t, pathOp ℤ loc' c v' t) ∈ (φ.prod ψ).range := by
  classical
  induction c using FreeAlgebra.induction generalizing v v' t with
  | grade0 r =>
    rw [pathOp_algebraMap, pathOp_algebraMap]
    exact zsmul_mem (hv t) r
  | grade1 l =>
    rw [pathOp_ι, pathOp_ι]
    refine map_mem_range φ ψ (fun s t => ?_) hv t
    rw [labelOp_single, labelOp_single]
    split_ifs
    · refine map_mem_range φ ψ (fun s t => ?_) (hloc _ _) t
      rw [embed_single, embed_single, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact zero_mem _
  | mul c d hc hd =>
    rw [pathOp_mul, pathOp_mul]
    exact hd (hc hv) t
  | add c d hc hd =>
    rw [map_add, map_add]
    exact add_mem (hc hv t) (hd hv t)

end PresentedBicategory
