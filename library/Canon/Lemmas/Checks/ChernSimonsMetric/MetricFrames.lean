/-
Orthonormal frames that point into the cusps, and the Chern–Simons invariant in terms of the
metric.
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.FrameOfGauge
import Canon.Lemmas.Checks.ChernSimonsMetric.HyperbolicMetric
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.LiftedHolonomy

/-!
# Orthonormal frames that point into the cusps

Every orientable hyperbolic 3-manifold of finite volume has orthonormal frames whose third vector
points into the cusps: a gauge gives one, because high up in a cusp it takes its values in the coset
of the upper triangular matrices that belongs to this cusp.

## Main results

* `Checks.ChernSimonsMetric.exists_forall_lower_left_eq_zero`: a gauge high up in a cusp.
* `Checks.ChernSimonsMetric.exists_orthonormal_frame`: the frames.
* `Checks.ChernSimonsMetric.isChernSimonsInvariant_iff_exists_orthonormal`: the Chern–Simons
  invariant in terms of these frames.
-/

open Set Manifold Hyperbolic Hyperbolic.CoordinateModels Hyperbolic.GaugeVolumeForm
open scoped MatrixGroups Manifold ContDiff Real Topology

noncomputable section

namespace Checks.ChernSimonsMetric

open UpperHalfSpace

/-- The lower left entry of a product of upper triangular matrices. -/
theorem mul_lower_left_eq_zero {A B : SL(2, ℂ)} (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    (A * B) 1 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]

/-- **High up in the coordinate of a translation of the group a gauge is upper triangular in this
coordinate**: it takes its values in one coset on the connected set of the high points, and the
translation fixes one coset only. -/
theorem exists_forall_lower_left_eq_zero {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) {B : SL(2, ℂ)}
    {w : ℂ} {m : S.Γ} (hw : w ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (B • p) = B • UpperHalfSpace.shift w p) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ q : UpperHalfSpace, T < q.t → (B⁻¹ * g (B • q)) 1 0 = 0 := by
  obtain ⟨-, heq, K, hK, hcol⟩ := hg
  obtain ⟨T, hT, hnot⟩ := S.exists_forall_lt_t_apply_notMem hw hm hK
  refine ⟨T, hT, fun q hq => ?_⟩
  -- the values at two high points are in one coset
  have h1 : ((g (B • q))⁻¹ * g (B • UpperHalfSpace.shift w q)) 1 0 = 0 := by
    refine (isPreconnected_image_smul_setOf_lt_t B (zero_le_one.trans hT)).induction₂
      (fun x y => ((g x)⁻¹ * g y) 1 0 = 0) ?_ (fun x y z _ _ _ hxy hyz => ?_)
      (fun x y _ _ h => ?_) ⟨q, hq, rfl⟩ ⟨UpperHalfSpace.shift w q, hq, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨C, hC, hC0⟩ := hcol (B • p) fun γ hγ => hnot p hp γ hγ
      filter_upwards [nhdsWithin_le_nhds ((isOpen_horoball C).mem_nhds hC)] with y hy
      rw [show (g (B • p))⁻¹ * g y = (C⁻¹ * g (B • p))⁻¹ * (C⁻¹ * g y) by group]
      exact mul_lower_left_eq_zero (inv_lower_left_eq_zero _ (hC0 _ hC)) (hC0 _ hy)
    · rw [show (g x)⁻¹ * g z = (g x)⁻¹ * g y * ((g y)⁻¹ * g z) by group]
      exact mul_lower_left_eq_zero hxy hyz
    · rw [show (g y)⁻¹ * g x = ((g x)⁻¹ * g y)⁻¹ by group]
      exact inv_lower_left_eq_zero _ h
  have h2 : moebius (g (B • UpperHalfSpace.shift w q)) =
      moebius (B * translationMatrix w * B⁻¹ * g (B • q)) := by
    rw [← hm, heq _ m.2, eq_conj_translation hm, map_mul, map_mul, map_mul, map_inv,
      moebius_translationMatrix]
  set M := B⁻¹ * g (B • q) with hM
  have h3 : (M⁻¹ * translationMatrix w * M) 1 0 = 0 := by
    rw [show M⁻¹ * translationMatrix w * M =
      (g (B • q))⁻¹ * (B * translationMatrix w * B⁻¹ * g (B • q)) by rw [hM]; group]
    rcases eq_or_eq_neg_of_moebius_eq h2 with e | e <;> rw [e] at h1
    · exact h1
    · simpa [Matrix.mul_neg] using h1
  have h4 : w * (M 1 0 * M 1 0) = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,
      show ((translationMatrix w : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, w; 0, 1] from rfl]
      at h3
    simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h3
    linear_combination -h3
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hw)

/-- An upper triangular matrix carries the upward vertical direction to the upward vertical
direction. -/
theorem fderiv_moebius_basePoint_of_triangular {U : SL(2, ℂ)} (hU : U 1 0 = 0) :
    fderiv ℝ (coordinateMap (moebius U)) (coords basePoint) (0, 1) =
      (0, (moebius U basePoint).t) := by
  have h1 := (apply_zero_of_moebius_basePoint (A := U) rfl).1
  refine Prod.ext ((fderiv_moebius_basePoint_fst _ _).trans ?_)
    ((fderiv_moebius_basePoint_snd _ _).trans ?_)
  · simp [imageHoriz, hU]
  · simp only [hU, map_zero, zero_add] at h1
    simp only [imageVert, hU, map_zero, zero_sub]
    simp
    linear_combination (moebius U basePoint).t * h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {h : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {S : CompleteStructure M}

/-- **Orthonormal frames whose third vector points into the cusps exist** on every orientable
hyperbolic 3-manifold of finite volume. -/
theorem exists_orthonormal_frame (hΓ : S.IsOriented) (hvol : S.volume ≠ ⊤)
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint)) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ ∧
      (∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
      ∀ B, S.IsCuspHoroball B → ∃ T : ℝ, ∀ z,
        IsMIntegralCurveOn (fun s => S.proj (moebius B (verticalLine z s))) (e 2) (Ioi T) := by
  obtain ⟨g, hg⟩ := exists_isGauge hΓ hvol
  obtain ⟨e, he, horth, heg⟩ := exists_frame_of_equivariant hΦ hg.1 hg.2.1
  refine ⟨e, he, horth, fun B hB => ?_⟩
  obtain ⟨-, γ, γ', w, w', hw, -, hli, hmem⟩ := hB
  obtain ⟨T, hT1, hT⟩ := exists_forall_lower_left_eq_zero hg
    (m := ⟨γ, ((hmem γ).2 (Subgroup.subset_closure (mem_insert _ _))).1⟩)
    (by simpa using hli.ne_zero 0) hw
  refine ⟨Real.log T, fun z => (isMIntegralCurveOn_verticalLine_iff hΦ).2 fun s hs => ?_⟩
  set q := verticalLine z s with hq
  have h1 := hT q ((Real.log_lt_iff_lt_exp (one_pos.trans_le hT1)).1 hs)
  set U : SL(2, ℂ) := B⁻¹ * overMatrix g (moebius B q) with hUd
  have hU : U 1 0 = 0 := by
    rw [hUd, overMatrix, ← mul_assoc]
    exact mul_lower_left_eq_zero h1 rfl
  have hUq : moebius U basePoint = q := by
    rw [hUd, map_mul, IsometryEquiv.mul_apply, moebius_overMatrix_basePoint, map_inv,
      IsometryEquiv.inv_apply_self]
  have h2 : overMatrix g (moebius B q) = B * U := (mul_inv_cancel_left B _).symm
  rw [heg, gaugeVector, h2, map_mul, fderiv_coordinateMap_mul, ContinuousLinearMap.comp_apply, hUq]
  refine congrArg _ (Eq.trans ?_ (fderiv_moebius_basePoint_of_triangular hU).symm)
  rw [hUq]
  rfl

/-- **The Chern–Simons invariant of a hyperbolic 3-manifold of finite volume in terms of its
metric**: the values are `-1/8 ∫ tr (A ∧ dA + (2/3) A ∧ A ∧ A)` modulo `π²`, where `A` is the
Levi-Civita connection in an orthonormal frame whose third vector points into the cusps. -/
theorem isChernSimonsInvariant_iff_exists_orthonormal [T2Space M] [SigmaCompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hS : S.IsPositive o) (hvol : S.volume ≠ ⊤)
    (hΦ : IsDevelopingCover isModel_upperHalfSpaceCoord h (S.proj ∘ upperHalfSpacePoint)) {c : ℝ} :
    IsChernSimonsInvariant o c ↔
      ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        (∀ x i j, h.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
        (∀ B, S.IsCuspHoroball B → ∃ T : ℝ, ∀ z,
          IsMIntegralCurveOn (fun s => S.proj (moebius B (verticalLine z s))) (e 2) (Ioi T)) ∧
        ∃ n : ℤ, c = n * π ^ 2 -
          1 / 8 * integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry he)) := by
  refine ⟨fun hc => ?_, fun ⟨e, he, horth, hcusp, hn⟩ =>
    (isChernSimonsInvariant_iff_of_isPositive hS hvol hΦ horth he hcusp).2 hn⟩
  obtain ⟨e, he, horth, hcusp⟩ := exists_orthonormal_frame hS.isOriented hvol hΦ
  exact ⟨e, he, horth, hcusp,
    (isChernSimonsInvariant_iff_of_isPositive hS hvol hΦ horth he hcusp).1 hc⟩

end Checks.ChernSimonsMetric

end
