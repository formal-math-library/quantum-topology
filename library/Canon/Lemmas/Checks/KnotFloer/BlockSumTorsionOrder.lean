/-
The torsion order of a knot presented by a block sum.
-/
import Canon.Lemmas.Checks.KnotFloer.CollapsedTorsion
import Canon.Lemmas.Checks.KnotFloer.ConeTorsion
import Canon.Lemmas.Grid.Torsion.BlockSumInjective
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The torsion order of a block sum

The block states of a block sum of two knot diagrams form the tensor product of the complex of the
first diagram and of the inner complex of the second.  So a power of the variable that kills the
torsion of both knots kills that of the knot presented by the sum.

## Main results

* `Checks.torsionOrder_blockSum_le`.
-/

open Fin Grid Grid.Diagram Polynomial TensorProduct

open scoped Manifold

namespace Checks

variable {o k : ℕ} {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

/-- The tensor product of the states of the parts in the states of the whole. -/
theorem lift_glueStates_injective :
    Function.Injective (TensorProduct.lift (glueStates o k)) := by
  have h : TensorProduct.lift (glueStates o k) =
      (Finsupp.lmapDomain (ZMod 2)[X] (ZMod 2)[X]
        fun p : Equiv.Perm (Fin (o + 1)) × Equiv.Perm (Fin k) => blockPerm p.1 p.2) ∘ₗ
        (finsuppTensorFinsupp' (ZMod 2)[X] _ _).toLinearMap := by
    refine TensorProduct.ext (Finsupp.lhom_ext' fun x => LinearMap.ext_ring
      (Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_))
    simp [glueStates_single]
  rw [h]
  exact (Finsupp.mapDomain_injective fun _ _ h => Prod.ext (blockPerm_inj.1 h).1
    (blockPerm_inj.1 h).2).comp (LinearEquiv.injective _)

/-- The image of the tensor product is the span of the block states. -/
theorem exists_lift_glueStates_eq (z : States (o + 1 + k)) :
    ∃ t, TensorProduct.lift (glueStates o k) t = blockProj o k z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨t, ht⟩ := ha
    obtain ⟨t', ht'⟩ := hb
    exact ⟨t + t', by rw [map_add, ht, ht', map_add]⟩
  | single x p =>
    rw [blockProj_single]
    split_ifs with hx
    · obtain ⟨a, y, rfl⟩ := exists_eq_blockPerm hx
      exact ⟨Finsupp.single a p ⊗ₜ Finsupp.single y 1, by
        rw [lift.tmul, glueStates_single, mul_one]⟩
    · exact ⟨0, map_zero _⟩

/-- The projection to the block states fixes the image of the tensor product. -/
theorem blockProj_lift_glueStates (t : States (o + 1) ⊗[(ZMod 2)[X]] States k) :
    blockProj o k (TensorProduct.lift (glueStates o k) t) =
      TensorProduct.lift (glueStates o k) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul x y => rw [lift.tmul, blockProj_glueStates]

/-- The differential of the block states is that of the tensor product. -/
theorem totalOp_lift_glueStates (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    (t : States (o + 1) ⊗[(ZMod 2)[X]] States k) :
    (blockSum G₁ h₂).totalOp 0 (TensorProduct.lift (glueStates o k) t) =
      TensorProduct.lift (glueStates o k) (((G₁.totalOp 0).rTensor (States k) +
        (innerOp (shiftIndex G₂)).lTensor (States (o + 1))) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [lift.tmul, totalOp_glueStates h₁ h₂, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, lift.tmul, lift.tmul]

/-- What kills the torsion of the second diagram kills that of its inner complex. -/
theorem smul_mem_range_innerOp {H : Diagram (0 + 1 + k)} (hH : H.IsInsertion)
    (hknot : ∀ i j, H.next.SameCycle i j) {r : (ZMod 2)[X]}
    (hr : ∀ (p : (ZMod 2)[X]) (z : States (0 + 1 + k)), p ≠ 0 →
      p • z ∈ LinearMap.range (H.totalOp 0) → r • z ∈ LinearMap.range (H.totalOp 0))
    (p : (ZMod 2)[X]) (y : States k) (hp : p ≠ 0) (hy : p • y ∈ LinearMap.range (innerOp H)) :
    r • y ∈ LinearMap.range (innerOp H) := by
  have hproj : ∀ y : States k, blockProj 0 k (innerInclusion k y) = innerInclusion k y := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single y q =>
      rw [innerInclusion, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, blockProj_single,
        if_pos (isBlockState_blockPerm 1 y)]
  obtain ⟨u, hu⟩ := hy
  obtain ⟨v, hv⟩ := hr p (innerInclusion k y) hp ⟨innerInclusion k u, by
    rw [hH.totalOp_innerInclusion, hu, map_smul]⟩
  obtain ⟨a, ha, hda⟩ := hH.exists_blockState_preimage hknot v (by rw [hv, map_smul, hproj])
  obtain ⟨w, hw⟩ := exists_innerInclusion_eq a
  refine ⟨w, innerInclusion_injective k ?_⟩
  rw [← hH.totalOp_innerInclusion, hw, ha, hda, hv, map_smul]

/-- Renumbering the lines keeps the knot. -/
theorem presentsAt_shiftIndex {c : Fin (k + 1)}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G₂.PresentsAt ![c] K) :
    (shiftIndex G₂).PresentsAt ![Fin.cast (by omega) c] K := by
  have key : ∀ {n : ℕ} (hn : k + 1 = n) (hne : ∀ i, (finCongr hn).permCongr G₂.O i ≠
      (finCongr hn).permCongr G₂.X i), (⟨(finCongr hn).permCongr G₂.O,
        (finCongr hn).permCongr G₂.X, hne⟩ : Diagram n).PresentsAt ![Fin.cast hn c] K := by
    rintro n rfl hne
    exact h
  exact key _ _

/-- **The torsion order of a block sum** is at most the larger one of the parts. -/
theorem torsionOrder_blockSum_le (h₁ : G₁.IsBlockLeft) (h₂ : G₂.IsBlockRight)
    {K J S : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {c₁ : Fin (o + 1)} (hK : G₁.PresentsAt ![c₁] K) {c₂ : Fin (k + 1)}
    (hJ : G₂.PresentsAt ![c₂] J) {c : Fin (o + 1 + k)}
    (hS : (blockSum G₁ h₂).PresentsAt ![c] S) :
    KnotFloer.torsionOrder S ≤ max (KnotFloer.torsionOrder K) (KnotFloer.torsionOrder J) := by
  have hknot : ∀ {n : ℕ} {G : Diagram n} {a : Fin n}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      G.PresentsAt ![a] L → ∀ i j, G.next.SameCycle i j := by
    intro n G a L h i j
    obtain ⟨u, hu⟩ := h.bijective.2 (G.comp i)
    obtain ⟨u', hu'⟩ := h.bijective.2 (G.comp j)
    exact G.comp_eq_comp_iff.1 (by rw [← hu, ← hu', Subsingleton.elim u u'])
  have hJ' := presentsAt_shiftIndex hJ
  have hins := h₂.isInsertion_shiftIndex
  rw [torsionOrder_eq_cokernel hK, torsionOrder_eq_cokernel hJ', torsionOrder_eq_cokernel hS]
  refine Module.powTorsionOrder_le_of_forall fun m hm => ?_
  have hm₁ := TorsionHomotopy.forall_torsion_quotient_iff.1
    ((Module.powTorsionOrder_le_natCast_iff m).1 ((le_max_left _ _).trans hm))
  have hm₂ := smul_mem_range_innerOp hins (hknot hJ') (TorsionHomotopy.forall_torsion_quotient_iff.1
    ((Module.powTorsionOrder_le_natCast_iff m).1 ((le_max_right _ _).trans hm)))
  rw [TorsionHomotopy.forall_torsion_quotient_iff]
  intro p z hp hz
  have hne : NeZero (o + 1 + k) := ⟨by omega⟩
  have hne' : NeZero (0 + 1 + k) := ⟨by omega⟩
  have hSi := isInsertion_blockSum h₁ h₂
  refine smul_mem_range_of_blockCone (π := blockProj o k) blockProj_blockProj
    (blockSum G₁ h₂).totalOp_zero_comp_self ((blockSum G₁ h₂).totalOp_homotopy _)
    hSi.blockProj_totalOp (hSi.mem_range_blockCone (hknot hS)) (fun q x hq ⟨u, hu⟩ => ?_) hp hz
  obtain ⟨s, hs⟩ := exists_lift_glueStates_eq u
  obtain ⟨t, ht⟩ := exists_lift_glueStates_eq x
  obtain ⟨w, hw⟩ := TorsionHomotopy.tensor_smul_mem_range G₁.totalOp_zero_comp_self
    (fun y => innerInclusion_injective k (by
      rw [← hins.totalOp_innerInclusion, ← hins.totalOp_innerInclusion,
        (shiftIndex G₂).totalOp_zero_comp_self, map_zero])) hm₁ hm₂ (t := t) hq
    ⟨s, lift_glueStates_injective (by
      rw [← totalOp_lift_glueStates h₁ h₂, hs, hu, map_smul, ht])⟩
  exact ⟨TensorProduct.lift (glueStates o k) w, by
    rw [blockProj_lift_glueStates, totalOp_lift_glueStates h₁ h₂, hw, map_smul, ht]⟩

end Checks
