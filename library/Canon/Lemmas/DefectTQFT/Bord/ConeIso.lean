/-
Isomorphisms of decorated complexes and multiplications by numbers on balls.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeSpace
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.Bord.StratifiedRange

/-!
# Maps of balls on decorated complexes

An isomorphism of complexes extends to the cones, and the multiplication of the points of a cone by
a positive number keeps the strata.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.exists_cone`: the cone of an isomorphism.
* `DefectTQFT.StratifiedComplex.isStratifiedEmbedding_smul`: multiplication by a number.
-/

open Set Topology Filter

noncomputable section

universe u

namespace DefectTQFT

/-- The inverse of an isomorphism is one. -/
theorem Coordinates.IsStratifiedEmbedding.symm {n c : ℕ} {L : Fin (n + 1) → Type u} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {D : Coordinates L c X} {E : Coordinates L c Y}
    {e : X ≃ₜ Y} (h : D.IsStratifiedEmbedding E e) : E.IsStratifiedEmbedding D e.symm :=
  isStratifiedEmbedding_of_keepsAt (fun y => by
    have := (h.keepsAt (e.symm y)).symm e.isOpenEmbedding e.symm_apply_apply (h.isPL_symm _)
    rwa [e.apply_symm_apply] at this) h.keepsAt

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L (c + 1)} {J J' : Set ℝ}

/-- An isomorphism of complexes extends to the cones. -/
theorem Iso.exists_cone (e : Iso P Q) (J : Set ℝ) : ∃ u : P.cone J ≃ₜ Q.cone J,
    (P.coneCoordinates J).IsStratifiedEmbedding (Q.coneCoordinates J) u ∧
      ∀ (x : P.Space) (t : ℝ) (ht : t ∈ J) (h0 : 0 ≤ t),
        (u ⟨t • x.1, x, t, ht, h0, rfl⟩).1 = t • (e.toHomeomorph x).1 := by
  obtain ⟨R, g, g', C, H, H'⟩ := e.exists_linearCharts
  obtain ⟨a, ha, ha'⟩ := exists_coneChart H J
  obtain ⟨b, hb, hb'⟩ := exists_coneChart H' J
  have key {P : StratifiedComplex L (c + 1)} {g : ℕ → ℕ → ℝ} {C : R.Space ≃ₜ P.Space}
      (H : IsLinearChart R P g C) (x : R.Space) (t : ℝ) :
      ∑ v ∈ R.vertexFinset, (t • x.1) v • g v = t • (C x).1 := by
    simp only [H.eval, evalAt, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
  refine ⟨a.symm.trans b, hb'.comp ha'.symm, fun x t ht h0 => ?_⟩
  have h : a ⟨t • (C.symm x).1, C.symm x, t, ht, h0, rfl⟩ = ⟨t • x.1, x, t, ht, h0, rfl⟩ :=
    Subtype.ext (by rw [ha, key H, C.apply_symm_apply])
  rw [← h, Homeomorph.trans_apply, a.symm_apply_apply, hb, key H', Homeomorph.trans_apply,
    C.apply_symm_apply]

theorem smul_mem_cone {r : ℝ} (hr : 0 ≤ r) (h : ∀ t ∈ J, r * t ∈ J') {y : ℕ → ℝ}
    (hy : y ∈ P.cone J) : r • y ∈ P.cone J' := by
  obtain ⟨x, t, ht, h0, rfl⟩ := hy
  exact ⟨x, r * t, h t ht, mul_nonneg hr h0, mul_smul _ _ _⟩

/-- Multiplication by a positive number keeps the strata of the cone. -/
theorem isStratifiedEmbedding_smul {r : ℝ} (hr : 0 < r) {f : P.cone J → P.cone J'}
    (hf : ∀ y, (f y).1 = r • y.1) :
    (P.coneCoordinates J).IsStratifiedEmbedding (P.coneCoordinates J') f := by
  let a (v : ℕ) : ℝ := if v = P.nextVertex then 1 else r
  have ha (v : ℕ) : 0 < a v := by
    dsimp only [a]
    split_ifs
    exacts [one_pos, hr]
  have hv (y : P.cone J) (v : ℕ) :
      (P.coneCoordinates J').val (f y) v = (P.coneCoordinates J).val y v * a v := by
    change Function.update (f y).1 _ _ v = Function.update y.1 _ _ v * a v
    by_cases h : v = P.nextVertex
    · subst h
      simp [a]
    · simp [h, a, hf, mul_comm r]
  refine ⟨?_, Coordinates.keepsAt_of_linear (g := fun v => Pi.single v (a v))
    (fun y => funext fun w => ?_) (fun y => congrArg P.label (Finset.filter_congr fun v _ => ?_))
    fun k s t hs ht y σ hys hyt hσ hk h0 => ?_,
    fun y => PL.isAffineSelectionAt_of_eventually_eq_affine (LinearMap.pi fun v =>
      (a v)⁻¹ • LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℕ → ℝ).toAffineMap (.of_forall fun y =>
        funext fun v => ?_)⟩
  · have h : IsEmbedding (Subtype.val ∘ f) := by
      rw [show Subtype.val ∘ f = (r • ·) ∘ Subtype.val from funext hf]
      exact (Homeomorph.smulOfNeZero r hr.ne').isEmbedding.comp .subtypeVal
    exact .of_comp (IsInducing.subtypeVal.continuous_iff.2 h.continuous) continuous_subtype_val h
  · rw [hv, Finset.sum_apply, Finset.sum_eq_single w (fun v _ h => by simp [h.symm]) fun h => by
      rw [(P.coneCoordinates J).val_eq_zero y w h, zero_smul, Pi.zero_apply]]
    simp
  · rw [hf, Pi.smul_apply, smul_ne_zero_iff_right hr.ne']
  · obtain rfl : s = t := Finset.ext fun v => by simp [← hys, ← hyt, hv, (ha v).ne']
    have hd : frameDet s ht (fun j => Pi.single (s.orderEmbOfFin hs j) (a (s.orderEmbOfFin hs j))) =
        ∏ j, a (s.orderEmbOfFin hs j) := by
      rw [frameDet, ← Matrix.det_diagonal]
      refine congrArg _ (Matrix.ext fun i j => ?_)
      simp [Matrix.diagonal_apply, Pi.single_apply, eq_comm]
    rw [hd]
    refine mul_pos (mul_self_pos.2 ?_) (Finset.prod_pos fun j _ => ha _)
    simp
  · simp [hv, mul_comm _ (a v), (ha v).ne']

end StratifiedComplex

end DefectTQFT
