import Canon.Bridge.Proofs.SpinModular.Plumbing.Chain

/-!
# The link of a tree with weighted colours

A framed link of a tree whose components carry combinations of simple colours, the same on dual
colours, has as value the weighted sum over all colourings of the products of powers of dimensions
and twists over the vertices and of entries of the S-matrix over the edges.

## Main results

* `Canon.RibbonValue.weightedValue_of_isChainedLink`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

open Classical in
/-- **The link of a tree with weighted colours.** -/
theorem weightedValue_of_isChainedLink {n : ℕ} {G : SimpleGraph (Fin n)}
    {K : Knot.Link (𝓡 3) E3 n} (h : Plumbing.IsChainedLink G K.toSphere)
    {v : Fin n → ℝ → E3} (hv : ∀ i, IsFraming (K.toPeriodOne.curve i) (v i))
    {w : Fin n → SimpleClass C → k}
    (hw : ∀ i s s', Nonempty (s'.rep ≅ (s.repᘁ : C)) → w i s' = w i s) :
    weightedValue k ⟨K.toPeriodOne, v, hv⟩ (fun s : SimpleClass C => s.rep) w =
      ∑ f : Fin n → SimpleClass C, (∏ i, w i (f i)) *
        ((∏ i, qdim k (f i).rep ^ (1 - ((G.neighborSet i).ncard : ℤ)) * twistScalar k (f i).rep ^
            (⟨K.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i) *
          ∏ i, ∏ j, if i < j ∧ G.Adj i j then sMatrix k C (f i) (f j) else 1) := by
  obtain ⟨t, ht⟩ := exists_dualPermutation k C
  obtain ⟨ε, hε⟩ := exists_zeroFramedValue_of_isChainedLink k C h
  set F : SpatialFramedLink := ⟨K.toPeriodOne, v, hv⟩
  have h1 := HandleCalculus.valueWithLoops_reverse_weight (k := k) (emptyGraph C) rfl rfl F ε t ht w
    (fun i _ s => hw i s _ (ht s)) (disjoint_emptyGraph _) (disjoint_emptyGraph _)
  refine h1.symm.trans ((valueWithLoops_of_disjoint (disjoint_emptyGraph _) _ _).trans ?_)
  refine Finset.sum_congr rfl fun f _ => congrArg (_ * ·) ?_
  change Fin n → SimpleClass C at f
  have hs : ∀ i, HasScalarEnd_o k (f i).rep := fun i => inferInstance
  have h2 := colouredValue_eq_prod_zpow_mul_zeroFramedValue (k := k) (K := K.reorient ε)
    (F := F.reverseComponents ε) (Equiv.refl (Fin n)) (reverseComponents_toPeriodOne_curve ε)
    (fun i => (f i).rep) (hs := hs)
  refine h2.trans ?_
  have h3 := hε fun i => (f i).rep
  rw [← eq_div_iff (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (qdim_simple_ne_zero _)),
    mul_div_right_comm, ← Finset.prod_div_distrib] at h3
  refine (congrArg (fun z => (∏ i, twistScalar k (f i).rep ^
    (F.reverseComponents ε).framingNumber i) * z) h3).trans ?_
  rw [← mul_assoc]
  refine congrArg (fun z : k => z * _) ((Finset.prod_mul_distrib (s := Finset.univ)).symm.trans
    (Finset.prod_congr rfl fun i _ => ?_))
  rw [zpow_sub₀ (qdim_simple_ne_zero _), zpow_one, zpow_natCast, mul_comm]
  exact congrArg (fun a : ℤ => _ * twistScalar k (f i).rep ^ a)
    (F.framingNumber_reverseComponents ε i)

end Canon.RibbonValue

end
