import Canon.Lemmas.Links.Lie.RMatrixContraction

/-!
# Classical r-matrices with a nondegenerate symmetric part

For a tensor `r` in `L ⊗ L` let `r₊ξ = (ξ ⊗ 1) r` and `r₋ξ = -(1 ⊗ ξ) r`.  If `r + r₂₁` is invariant
and nondegenerate, then `r` solves the classical Yang–Baxter equation as soon as the pairs
`(r₊ξ, r₋ξ)` form a Lie subalgebra of `L ⊕ L`.

## Main results

* `ComplementaryLemmas.lift_lie`: the contraction of `⁅x, s⁆` with two linear forms.
* `ComplementaryLemmas.lie_lid_rTensor`: the contraction of an invariant tensor is equivariant.
* `ComplementaryLemmas.isClassicalYangBaxter_of_lie`: the criterion above.
-/

namespace ComplementaryLemmas

open TensorProduct HopfAlgebra Published.Lie

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The contraction of `⁅x, s⁆` with two linear forms. -/
theorem lift_lie (s : L ⊗[R] L) (ξ η : Module.Dual R L) (x : L) :
    TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ξ η) ⁅x, s⁆ =
      ξ ⁅(dressingEmbedding s η).2, x⁆ - η ⁅(dressingEmbedding s ξ).1, x⁆ := by
  induction s using TensorProduct.induction_on with
  | zero => simp [dressingEmbedding_apply]
  | add s t hs ht =>
    simp only [lie_add, map_add, hs, ht, dressingEmbedding_add, LinearMap.add_apply, Prod.fst_add,
      Prod.snd_add, add_lie]
    ring
  | tmul a b =>
    simp only [dressingEmbedding_tmul, TensorProduct.LieModule.lie_tmul_right, map_add, neg_lie,
      smul_lie, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', map_neg,
      map_smul, smul_eq_mul, ← lie_skew a x, ← lie_skew b x]
    ring

/-- The contraction of an invariant tensor is equivariant. -/
theorem lie_lid_rTensor {c : L ⊗[R] L} (hc : ∀ x : L, ⁅x, c⁆ = 0) (η : Module.Dual R L) (x : L) :
    ⁅x, TensorProduct.lid R L (η.rTensor L c)⁆ =
      -TensorProduct.lid R L ((η ∘ₗ LieAlgebra.ad R L x).rTensor L c) := by
  have key : ∀ s : L ⊗[R] L, TensorProduct.lid R L (η.rTensor L ⁅x, s⁆) =
      TensorProduct.lid R L ((η ∘ₗ LieAlgebra.ad R L x).rTensor L s) +
        ⁅x, TensorProduct.lid R L (η.rTensor L s)⁆ := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [lie_add, map_add, hs, ht]; abel
    | tmul a b => simp
  have h := key c
  rw [hc, map_zero, map_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- Linear forms separate the points of the third tensor power of a Lie algebra with a nondegenerate
symmetric tensor. -/
theorem eq_zero_of_contractTwo {c : L ⊗[R] L} (hc : LieAlgebra.IsInvariantPairing R c)
    {t : L ⊗[R] (L ⊗[R] L)} (h : ∀ ξ η : Module.Dual R L, contractTwo ξ η t = 0) : t = 0 := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset c
  let e := LinearEquiv.ofBijective (LinearMap.fst R L L ∘ₗ dressingEmbedding c) hc.2.2
  let φ : L × L → Module.Dual R L := fun i => LinearMap.applyₗ i.1 ∘ₗ e.symm.toLinearMap
  have hφ : ∀ x : L, ∑ i ∈ S, φ i x • i.2 = x := fun x => by
    have h1 : TensorProduct.lid R L ((e.symm x).rTensor L c) = x := e.apply_symm_apply x
    rw [hS] at h1
    simpa [map_sum, φ] using h1
  have key : ∀ s : L ⊗[R] (L ⊗[R] L),
      ∑ i ∈ S, ∑ j ∈ S, i.2 ⊗ₜ[R] (j.2 ⊗ₜ[R] contractTwo (φ i) (φ j) s) = s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, hs']
    | tmul a s =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, hs']
      | tmul b d =>
        simp only [contractTwo_tmul]
        conv_rhs => rw [← hφ a, ← hφ b]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', smul_smul, mul_comm,
          ← TensorProduct.tmul_smul]
  rw [← key t]
  simp [h]

/-- If `r + r₂₁` is invariant and nondegenerate, and the pairs `(r₊ξ, r₋ξ)` form a Lie algebra, then
`r` solves the classical Yang–Baxter equation. -/
theorem isClassicalYangBaxter_of_lie {r : L ⊗[R] L}
    (hc : LieAlgebra.IsInvariantPairing R (r + TensorProduct.comm R _ _ r))
    (h : ∀ ξ η : Module.Dual R L, ∃ ζ : Module.Dual R L,
      ⁅(dressingEmbedding r ξ).1, (dressingEmbedding r η).1⁆ = (dressingEmbedding r ζ).1 ∧
        ⁅(dressingEmbedding r ξ).2, (dressingEmbedding r η).2⁆ = (dressingEmbedding r ζ).2) :
    LieAlgebra.IsClassicalYangBaxter R r := by
  refine eq_zero_of_contractTwo hc fun ξ η => ?_
  obtain ⟨ζ, h1, h2⟩ := h ξ η
  have hs : ∀ θ : Module.Dual R L,
      TensorProduct.lid R _ (θ.rTensor _ (r + TensorProduct.comm R _ _ r)) =
        (dressingEmbedding r θ).1 - (dressingEmbedding r θ).2 := fun θ => by
    simp only [dressingEmbedding_apply, rid_lTensor_eq_lid_rTensor_comm, map_add]
    abel
  have hi := lie_lid_rTensor hc.2.1
  have hζ : ζ = ξ ∘ₗ LieAlgebra.ad R _ (dressingEmbedding r η).2 -
      η ∘ₗ LieAlgebra.ad R _ (dressingEmbedding r ξ).1 := hc.2.2.1 <| by
    have h3 := hi ξ (dressingEmbedding r η).2
    have h4 := hi η (dressingEmbedding r ξ).1
    simp only [LinearMap.rTensor_sub, LinearMap.sub_apply, map_sub]
    rw [← neg_eq_iff_eq_neg.mpr h3, ← neg_eq_iff_eq_neg.mpr h4, hs, hs, hs, ← h1, ← h2]
    generalize (dressingEmbedding r ξ).1 = a, (dressingEmbedding r ξ).2 = b,
      (dressingEmbedding r η).1 = a', (dressingEmbedding r η).2 = b'
    simp only [lie_sub, ← lie_skew b' a, ← lie_skew b' b]
    abel
  refine (contractTwo_yangBaxter ξ η r r).trans ?_
  rw [h1, hζ, map_sub, Prod.fst_sub]
  abel

end ComplementaryLemmas
