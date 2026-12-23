import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory

/-!
# States on a disjoint union of surfaces

The states on two lists of string boundaries, one after the other, are the tensor products of those
on the two lists.  The sign for moving a product past a state is trivial if the product is even.
-/

open TensorProduct OpenClosedTopologicalFieldTheory

noncomputable section

namespace ComplementaryLemmas.OpenClosedTFT

/-- Two maps that are the same product are equal if all metrics are even. -/
theorem IsSameProduct.eq {L : Type*} {H : Option (L × L) → Type*} [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] {G : ∀ s, SuperVectorSpace ℂ (H s)}
    {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] {f g : M →ₗ[ℂ] N}
    (h : IsSameProduct G Φ f g) (hG : ¬ HasOddMetric G Φ) : f = g :=
  h.resolve_right fun h => hG h.1

/-- Each state is the sum of its even and its odd part. -/
theorem parityProj_add {V : Type*} [AddCommGroup V] [Module ℂ V] (G : SuperVectorSpace ℂ V) :
    parityProj G 0 + parityProj G 1 = LinearMap.id :=
  LinearMap.ext fun x => by
    simpa [parityProj] using Submodule.projection_add_projection_eq_self G.isCompl x

/-- An even product has no sign. -/
theorem signOperator_zero {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i)) :
    signOperator G 0 = LinearMap.id := by
  simp only [signOperator, ZMod.val_zero, pow_zero, one_smul, parityProj_add,
    PiTensorProduct.map_id]

/-- The join of two products of states. -/
theorem joinTensors_tmul {L : Type*} {H : Option (L × L) → Type*} [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (x : ∀ i, H (a i)) (y : ∀ j, H (b j)) :
    joinTensors H a b ((⨂ₜ[ℂ] i, x i) ⊗ₜ[ℂ] (⨂ₜ[ℂ] j, y j)) =
      ⨂ₜ[ℂ] i, (Sum.rec x y (finSumFinEquiv.symm i) :
        H (Sum.elim a b (finSumFinEquiv.symm i))) :=
  (congrArg (PiTensorProduct.reindex ℂ (fun i => H (Sum.elim a b i)) finSumFinEquiv)
    (PiTensorProduct.tmulEquivDep_apply (R := ℂ) (N := fun i => H (Sum.elim a b i)) x y)).trans
    (PiTensorProduct.reindex_tprod _ _)

end ComplementaryLemmas.OpenClosedTFT
