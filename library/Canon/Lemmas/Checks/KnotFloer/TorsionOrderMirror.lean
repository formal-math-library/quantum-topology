/-
The torsion orders of the mirror image and of the reverse of a knot.
-/
import Canon.Lemmas.Checks.KnotFloer.CollapsedTorsion
import Canon.Lemmas.Grid.Torsion.BlockStates
import Canon.Lemmas.GridConcordance.Mirror.RectReflect
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# The torsion orders of the mirror image and of the reverse

The reflection of a grid diagram in a vertical line presents the mirror image, and it transposes
the differential with all variables equal.  A matrix and its transpose have cokernels with the
same torsion, so the torsion order of a knot is that of its mirror image.  The reflection in the
diagonal presents the reverse and keeps the differential up to the names of the states.

## Main results

* `Checks.totalOp_zero_reflectCols`: the transposed differential.
* `Checks.torsionOrder_sphereMirror`: the torsion order of the mirror image.
* `Checks.torsionOrder_reverse`: the torsion order of the reverse.
-/

open Grid Grid.Diagram GridConcordance Polynomial

open scoped Manifold

namespace Checks

variable {m : ℕ}

/-- **The differential of the reflected diagram is the transpose.** -/
theorem totalOp_zero_reflectCols (G : Diagram (m + 1)) (x y : Equiv.Perm (Fin (m + 1))) :
    (reflectCols G).totalOp 0 (Finsupp.single (reflectState m y) 1) (reflectState m x) =
      G.totalOp 0 (Finsupp.single x 1) y := by
  rw [totalOp_single_one_apply, totalOp_single_one_apply, Finset.sum_comm,
    ← Equiv.sum_comp (Equiv.neg (Fin (m + 1)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.neg (Fin (m + 1)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.neg_apply, reflectState_apply, neg_neg]
  have hswap : reflectState m y * Equiv.swap (-b) (-a) = reflectState m x ↔
      x * Equiv.swap a b = y := by
    have h : reflectState m y * Equiv.swap (-b) (-a) = reflectState m (y * Equiv.swap b a) := by
      ext1 i
      have h := (Equiv.neg (Fin (m + 1))).injective.map_swap (-b) (-a) i
      simp only [Equiv.neg_apply, neg_neg] at h
      rw [Equiv.Perm.mul_apply, reflectState_apply, reflectState_apply, Equiv.Perm.mul_apply, h]
    rw [h, (reflectState m).injective.eq_iff, Equiv.swap_comm b a]
    exact ⟨fun h => by rw [← h]; simp [mul_assoc], fun h => by rw [← h]; simp [mul_assoc]⟩
  by_cases hxy : x * Equiv.swap a b = y
  · subst hxy
    have hmark : ∀ (σ : Equiv.Perm (Fin (m + 1))) i,
        (InArc (-b) (-a) (Fin.rev i) ∧ InArc (reflectState m (x * Equiv.swap a b) (-b))
          (reflectState m (x * Equiv.swap a b) (-a))
          ((σ * Fin.revPerm : Equiv.Perm (Fin (m + 1))) (Fin.rev i))) ↔
        InArc a b i ∧ InArc (x a) (x b) (σ i) := fun σ i => by
      simp [inArc_neg_rev]
    simp only [hswap, and_true]
    refine if_congr (and_congr (by simp [eq_comm]) (and_congr ?_ ?_)) ?_ rfl
    · rw [← (Equiv.neg (Fin (m + 1))).forall_congr_right]
      refine forall_congr' fun i => ?_
      rw [Equiv.neg_apply, inOpenArc_neg, neg_neg]
      refine imp_congr_right fun hi => ?_
      have h1 : i ≠ a := fun h => by
        rw [h] at hi; simp only [InOpenArc, Fin.lt_def] at hi; omega
      have h2 : i ≠ b := fun h => by
        rw [h] at hi; simp only [InOpenArc, Fin.lt_def] at hi; omega
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    · rw [funext_iff, funext_iff, ← Fin.revPerm.forall_congr_right]
      exact forall_congr' fun i =>
        iff_of_eq (congrArg (· = (0 : ℤ)) (if_congr (hmark G.X i) rfl rfl))
    · congr 1
      exact (Finset.card_equiv Fin.revPerm fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmark G.O i).symm).symm
  · rw [if_neg fun h => hxy (hswap.1 h.2), if_neg fun h => hxy h.2]

/-- **The torsion order of a mirror image** is that of the knot. -/
theorem torsionOrder_sphereMirror
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    KnotFloer.torsionOrder K.sphereMirror = KnotFloer.torsionOrder K := by
  suffices key : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      KnotFloer.torsionOrder K.sphereMirror ≤ KnotFloer.torsionOrder K from
    le_antisymm (key K) ((congrArg KnotFloer.torsionOrder
      (LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq K)).ge.trans (key K.sphereMirror))
  intro K
  obtain ⟨n, G, c, hG⟩ := KnotFloer.exists_presentsAt K
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := c.isLt; omega⟩
  have hG' : (reflectCols G).PresentsAt ![Fin.rev c] K.sphereMirror := by
    convert presentsAt_reflectCols hG using 1
    exact funext fun i => by simp
  rw [torsionOrder_eq_cokernel hG, torsionOrder_eq_cokernel hG']
  refine Module.powTorsionOrder_le_of_forall fun k hk => ?_
  rw [TorsionHomotopy.forall_torsion_quotient_iff]
  exact fun p z hp hz => TorsionHomotopy.transpose_smul_mem_range (reflectState l)
    G.totalOp_zero_comp_self (reflectCols G).totalOp_zero_comp_self (totalOp_zero_reflectCols G)
    (TorsionHomotopy.forall_torsion_quotient_iff.1
      ((Module.powTorsionOrder_le_natCast_iff k).1 hk)) hp hz

/-- The differential of the diagram reflected in the diagonal. -/
theorem totalOp_zero_transpose {n : ℕ} (G : Diagram n) (x y : Equiv.Perm (Fin n)) :
    G.transpose.totalOp 0 (Finsupp.single x⁻¹ 1) y⁻¹ = G.totalOp 0 (Finsupp.single x 1) y := by
  rw [totalOp_single_one_apply, totalOp_single_one_apply, ← Equiv.sum_comp x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp x]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hmark : ∀ (σ : Equiv.Perm (Fin n)) i, (InArc (x a) (x b) (σ i) ∧
      InArc (x⁻¹ (x a)) (x⁻¹ (x b)) (σ⁻¹ (σ i))) ↔ InArc a b i ∧ InArc (x a) (x b) (σ i) :=
    fun σ i => by simp [and_comm]
  refine if_congr (and_congr (and_congr (by simp) (and_congr ?_ ?_)) ?_) ?_ rfl
  · rw [← x.forall_congr_right]
    refine forall_congr' fun i => ?_
    have h : ∀ j, x⁻¹ (x j) = j := x.symm_apply_apply
    simp only [h]
    tauto
  · rw [funext_iff, funext_iff, ← G.X.forall_congr_right]
    exact forall_congr' fun i =>
      iff_of_eq (congrArg (· = (0 : ℤ)) (if_congr (hmark G.X i) rfl rfl))
  · rw [← inv_inj, inv_inv, mul_inv_rev, inv_inv, Equiv.swap_inv, ← Equiv.mul_swap_eq_swap_mul]
  · congr 1
    exact (Finset.card_equiv G.O fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hmark G.O i).symm).symm

/-- **The torsion order of the reverse** is that of the knot. -/
theorem torsionOrder_reverse
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    KnotFloer.torsionOrder K.reverse = KnotFloer.torsionOrder K := by
  obtain ⟨n, G, c, hG⟩ := KnotFloer.exists_presentsAt K
  have hG' : G.transpose.PresentsAt ![G.O c] K.reverse := by
    have h := presentsAt_swapMarks hG.halfTurn
    rwa [swapMarks_halfTurn, show (fun k => G.O (![c] k)) = ![G.O c] from
      funext fun i => by simp] at h
  let e := Finsupp.domLCongr (M := (ZMod 2)[X]) (R := (ZMod 2)[X]) (Equiv.inv (Equiv.Perm (Fin n)))
  have he : ∀ z, e (G.totalOp 0 z) = G.transpose.totalOp 0 (e z) := fun z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x p =>
      rw [← Finsupp.smul_single_one x p]
      simp only [map_smul]
      congr 1
      ext1 y
      have h := totalOp_zero_transpose G x y⁻¹
      rw [inv_inv] at h
      rw [Finsupp.domLCongr_single]
      exact h.symm
  rw [torsionOrder_eq_cokernel hG, torsionOrder_eq_cokernel hG']
  refine (Module.powTorsionOrder_congr_linearEquiv (Submodule.Quotient.equiv _ _ e
    (Submodule.ext fun w => ⟨?_, ?_⟩))).symm
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨e z, (he z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨e.symm z, rfl⟩, (he _).trans (by rw [e.apply_symm_apply])⟩

end Checks
