/-
Positive coordinates at a node, and the sign of the node in them.
-/
import Canon.Lemmas.BareCurves.Neck.Turns
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.BareCurves.Node.FlatChart

/-!
# Positive coordinates at a node

The coordinates at a node may be chosen positive.  Then the third coordinate of the velocity, with
which two points of the boundary pass each other, has the sign of the node.

## Main results

* `BareCurves.Band.exists_isPositiveAt`: positive coordinates.
* `BareCurves.Band.mul_velocity_pos`: the sign of the node.
-/

open Filter Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M}

/-- Vectors with the coordinates of the standard basis are a basis. -/
private theorem exists_basis {a : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    {D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ} (hD : ∀ k, D (a k) = Pi.single k 1) :
    ∃ A : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑A = a ∧ ∀ v k, A.repr v k = D v k := by
  have h1 : LinearIndependent ℝ a := Fintype.linearIndependent_iff.2 fun g hg k => by
    simpa [hD, Finset.sum_apply, Pi.single_apply] using congrFun (congrArg D hg) k
  have h2 := coe_basisOfLinearIndependentOfCardEqFinrank h1 (by simp)
  refine ⟨_, h2, fun v k => ?_⟩
  have h3 := congrFun (congrArg D ((basisOfLinearIndependentOfCardEqFinrank h1
    (by simp)).sum_repr v)) k
  simpa [h2, hD, Finset.sum_apply, Pi.single_apply] using h3

/-- The sign of a frame is the sign of its determinant in positive coordinates. -/
theorem HasFrameSign.mul_det_pos {m : M} {a v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (ha : HasFrameSign o m (a 0) (a 1) (a 2) 1) {c : ℤˣ} (hv : HasFrameSign o m (v 0) (v 1) (v 2) c)
    {D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ} (hD : ∀ k, D (a k) = Pi.single k 1) :
    0 < (c : ℝ) * (Matrix.of fun j k => D (v j) k).det := by
  obtain ⟨b, hb, hb1⟩ := ha
  obtain ⟨b', hb', hb1'⟩ := hv
  have h3 (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ![v 0, v 1, v 2] = v := by
    ext j : 1
    fin_cases j <;> rfl
  rw [h3] at hb1 hb1'
  obtain ⟨A, hA, hAD⟩ := exists_basis hD
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have h4 (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : (A.reindex e.symm).det (v ∘ e) = A.det v := by
    rw [Basis.det_reindex]
    exact congrArg A.det (funext fun k => congrArg v (e.apply_symm_apply k))
  have h5 : ⇑(A.reindex e.symm) = a ∘ e := by
    ext1 k
    simp [hA]
  have h6 : b'.orientation = (A.reindex e.symm).orientation := by
    rw [hb', ← hb, Basis.orientation_eq_iff_det_pos, h5]
    simpa using hb1
  rw [Basis.orientation_eq_iff_det_pos, h5] at h6
  have h7 : (Matrix.of fun j k => D (v j) k).det = A.det v := by
    rw [← Matrix.det_transpose, Basis.det_apply]
    congr 1
    ext k j
    exact (hAD _ _).symm
  have h8 := congrArg (fun f => f (v ∘ e))
    (AlternatingMap.eq_smul_basis_det (A.reindex e.symm) b'.det)
  simp only [AlternatingMap.smul_apply, h4, h5, smul_eq_mul] at h8
  rw [h7, ← mul_pos_iff_of_pos_left h6, mul_left_comm, ← h8]
  exact hb1'

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Flat coordinates become positive by a change of the sign of the last one. -/
theorem IsFlatChart.exists_isPositiveAt {J' : ℝ → EndoField E X} {φ : ℝ → X → Fin 3 → ℂ}
    {U : Set (ℝ × X)} (h : IsFlatChart J' i φ U) {t : ℝ} {m : M} (hm : (t, i m) ∈ U)
    (hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m)
    (hi' : Function.Injective (threefoldDeriv (E := E) i m)) :
    ∃ L : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ),
      (∀ z, (∀ j, (L z j).im = 0) ↔ ∀ j, (z j).im = 0) ∧ (∀ z, z 2 = 0 → L z = z) ∧
        IsPositiveAt (E := E) o i (fun x => L (φ t x)) (i m) := by
  obtain ⟨D, hD, hDi, -⟩ := h.exists_hasMFDerivAt hm
  have him (v j) : (D (threefoldDeriv i m v) j).im = 0 := h.im_apply_mfderiv hm hD hi v j
  let D' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ :=
    LinearMap.pi fun j => (Complex.reCLM.comp ((ContinuousLinearMap.proj j).comp
      (D.comp (threefoldDeriv i m)))).toLinearMap
  have hD' (v j) : (D' v j : ℂ) = D (threefoldDeriv i m v) j := Complex.ext rfl (him v j).symm
  have h1 : Function.Injective D' := (injective_iff_map_eq_zero D').2 fun v hv =>
    (injective_iff_map_eq_zero _).1 hi' v ((injective_iff_map_eq_zero D).1 hDi _ (funext fun j => by
      rw [← hD', hv]
      rfl))
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h1
  choose a ha using fun k : Fin 3 => h2 (Pi.single k 1)
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hF : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨e.symm 0⟩
  let b := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).adjustToOrientation (o.toFun m)
  have hb : b.orientation = o.toFun m := Basis.orientation_adjustToOrientation _ _
  have h3 : b.det (a ∘ e) ≠ 0 := by
    obtain ⟨A, hA, -⟩ := exists_basis ha
    have h4 := (b.isUnit_det (A.reindex e.symm)).ne_zero
    rwa [show ⇑(A.reindex e.symm) = a ∘ e from funext fun k => by simp [hA]] at h4
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℝ, 0 < c * b.det (a ∘ e) ∧ c * c = 1 := by
    rcases h3.lt_or_gt with h4 | h4
    · exact ⟨-1, by linarith, by norm_num⟩
    · exact ⟨1, by linarith, by norm_num⟩
  have he (k : Fin 3) (j : Fin 3) : ((Pi.single k 1 : Fin 3 → ℂ) j).im = 0 := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  obtain ⟨L, hL, hLe⟩ := exists_continuousLinearEquiv (b := fun k => Pi.single k 1)
    (b' := ![Pi.single 0 1, Pi.single 1 1, c • Pi.single 2 1]) he (by
      intro k j
      fin_cases k
      · exact he 0 j
      · exact he 1 j
      · simp [he 2 j]) (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      simpa [Pi.single_apply] using congrFun hg k) (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have h4 := congrFun hg k
      have hc0 : c ≠ 0 := fun h => by simp [h] at hc1
      fin_cases k <;> simpa [Fin.sum_univ_three, hc0] using h4)
  have h4 (z : Fin 3 → ℂ) : L z = ![z 0, z 1, c * z 2] := by
    have h5 : z = z 0 • Pi.single 0 1 + z 1 • Pi.single 1 1 + z 2 • Pi.single 2 1 := by
      ext j
      fin_cases j <;> simp
    have h6 := hLe 0
    have h7 := hLe 1
    have h8 := hLe 2
    nth_rw 1 [h5]
    simp only [map_add, map_smul, h6, h7, h8]
    ext j
    fin_cases j <;> simp [mul_comm]
  refine ⟨L, hL, fun z hz => ?_, m, ![a 0, a 1, c • a 2], rfl, fun k => ?_, b, hb, ?_⟩
  · rw [h4]
    ext j
    fin_cases j <;> simp [hz]
  · have h5 := (((L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)).restrictScalars ℝ).hasMFDerivAt.comp
      (i m) hD).mfderiv
    refine (DFunLike.congr_fun h5 _).trans ?_
    change L (D (threefoldDeriv i m _)) = _
    rw [h4, ← hD', ← hD', ← hD']
    fin_cases k
    · ext j
      fin_cases j <;> simp [ha]
    · ext j
      fin_cases j <;> simp [ha]
    · ext j
      fin_cases j <;> simp [ha, ← Complex.ofReal_mul, hc1]
  · have h5 : ![![a 0, a 1, c • a 2] 0, ![a 0, a 1, c • a 2] 1, ![a 0, a 1, c • a 2] 2] ∘ e =
        Function.update (a ∘ e) (e.symm 2) (c • (a ∘ e) (e.symm 2)) := by
      ext1 k
      obtain ⟨k, rfl⟩ := e.symm.surjective k
      rcases eq_or_ne k 2 with rfl | hk
      · simp
      · rw [Function.update_of_ne (e.symm.injective.ne hk)]
        fin_cases k
        exacts [by simp, by simp, (hk rfl).elim]
    change 0 < ((1 : ℤˣ) : ℝ) * b.det (_ ∘ e)
    rw [h5, AlternatingMap.map_update_smul, Function.update_eq_self]
    simpa using hc

/-- A holomorphic map that is linear on a half disc at the boundary follows its direction. -/
theorem IsEdgeDisc.exists_pos_smul_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {ρ : ℝ} (hρ : 0 < ρ) {α : ℂ → S} (hα : IsEdgeDisc ρ α)
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] {f : S → G}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] G} (hD : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, G) f (α 0) D)
    (hJ : D (EuclideanSpace.single 0 1) = Complex.I • D (EuclideanSpace.single 1 1)) {x : G}
    (hx : x ≠ 0) (hf : ∀ a ∈ halfDisc ρ, f (α a) = a • x) :
    ∃ c : ℝ, 0 < c ∧ D (EuclideanSpace.single 1 1) = c • x := by
  have h0 : (0 : ℂ) ∈ halfDisc ρ := ⟨le_rfl, norm_zero.trans_lt hρ⟩
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasMFDerivWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) α (halfDisc ρ) 0 A :=
    ⟨_, ((hα.contMDiffOn 0 h0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt⟩
  have hc : halfDisc ρ = {a : ℂ | 0 ≤ a.im} ∩ ball 0 ρ := by
    ext a
    simp [halfDisc]
  have hc' : Convex ℝ (halfDisc ρ) := hc ▸ (convex_halfSpace_im_ge 0).inter (convex_ball 0 ρ)
  have h1 (z : ℂ) : D (A z) = z • x := by
    have h2 : HasFDerivWithinAt (fun a : ℂ => a • x) (D.comp A) (halfDisc ρ) 0 :=
      (hD.comp_hasMFDerivWithinAt 0 hA).hasFDerivWithinAt.congr (fun a ha => (hf a ha).symm)
        (hf 0 h0).symm
    have h3 : UniqueDiffWithinAt ℝ (halfDisc ρ) 0 := by
      refine uniqueDiffWithinAt_convex hc' ⟨(ρ / 2 : ℝ) * Complex.I, mem_interior_iff_mem_nhds.2 ?_⟩
        (subset_closure h0)
      rw [hc]
      refine inter_mem (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (show (0 : ℝ) < ((ρ / 2 : ℝ) * Complex.I : ℂ).im by simpa using hρ))
        fun a (ha : 0 < a.im) => ha.le) (isOpen_ball.mem_nhds ?_)
      simp [abs_of_pos hρ, hρ]
    exact DFunLike.congr_fun (h3.eq h2 ((hasFDerivWithinAt_id 0 _).smul_const x)) z
  have h2 {z : ℂ} (hz : z ∈ halfDisc ρ) : 0 ≤ A z 0 := by
    have h3 := hA.2
    simp only [mfld_simps] at h3
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    have h4 := P.hasFDerivAt.comp_hasFDerivWithinAt 0 h3
    refine IsLocalMinOn.hasFDerivWithinAt_nonneg ?_ h4 (mem_posTangentConeAt_of_segment_subset
      (hc'.segment_subset h0 (by simpa using hz)))
    refine eventually_nhdsWithin_of_forall fun a ha => ?_
    have h5 : (extChartAt (𝓡∂ 2) (α 0) (α 0)) 0 = 0 := by
      have h6 := (hα.mem_boundary_iff 0 h0).2 rfl
      rw [ModelWithCorners.boundary, mem_ofPred, ModelWithCorners.isBoundaryPoint_iff,
        frontier_range_modelWithCornersEuclideanHalfSpace] at h6
      exact h6.symm
    exact h5.le.trans (chartAt (EuclideanHalfSpace 2) (α 0) (α a)).2
  have h3 (v : EuclideanSpace ℝ (Fin 2)) : D v =
      (v 0 * Complex.I + v 1) • D (EuclideanSpace.single 1 1) := by
    have h4 : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j <;> simp
    nth_rw 1 [h4]
    rw [map_add, map_smul, map_smul, hJ, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h4 (r : ℝ) (z : ℂ) : A (r * z) 0 = r * A z 0 := by
    rw [← Complex.real_smul, map_smul]
    rfl
  have h5 := h2 (z := (ρ / 2 : ℝ) * 1) (by simp [halfDisc, abs_of_pos hρ, hρ])
  have h6 := h2 (z := (-(ρ / 2) : ℝ) * 1) (by simp [halfDisc, abs_of_pos hρ, hρ])
  have h7 := h2 (z := (ρ / 2 : ℝ) * Complex.I)
    ⟨by simpa using (half_pos hρ).le, by simp [abs_of_pos hρ, hρ]⟩
  rw [h4] at h5 h6 h7
  have h8 : A 1 0 = 0 := by nlinarith
  have h9 := (h3 (A 1)).symm.trans (h1 1)
  have h10 := (h3 (A Complex.I)).symm.trans (h1 Complex.I)
  rw [h8, Complex.ofReal_zero, zero_mul, zero_add, one_smul] at h9
  have h11 : A 1 1 ≠ 0 := fun h => hx (by rw [← h9, h, Complex.ofReal_zero, zero_smul])
  rw [← h9, smul_smul] at h10
  have h12 : D (EuclideanSpace.single 1 1) ≠ 0 := fun h => hx (by rw [← h9, h, smul_zero])
  have h13 := congrArg Complex.im (smul_left_injective ℂ h12 h10)
  have h14 : A Complex.I 0 = A 1 1 := by simpa using h13
  have h15 : 0 ≤ A Complex.I 0 := nonneg_of_mul_nonneg_right h7 (by linarith)
  refine ⟨(A 1 1)⁻¹, inv_pos.2 ((h14 ▸ h15).lt_of_ne' h11), ?_⟩
  rw [← h9, Complex.coe_smul, inv_smul_smul₀ h11]

variable {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}

/-- The coordinates at the node of a band may be chosen positive. -/
theorem Band.exists_isPositiveAt (B : Band J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun) :
    ∃ B' : Band J' i t₀ u, B'.time = B.time ∧ B'.curve = B.curve ∧
      IsPositiveAt (E := E) o i (B'.chart 0) (u.toFun (B'.left 0)) := by
  obtain ⟨h1, h2⟩ := B.path_left 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0
    ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩ (by simp)
  rw [B.path_zero] at h1 h2
  obtain ⟨m, hm⟩ := (B.isFlatChart.mem_range_iff _ h1).2 fun j => by
    rw [h2]
    fin_cases j <;> simp
  replace hm : i m = u.toFun (B.left 0) := hm
  rw [← hm] at h1
  obtain ⟨L, hL, hL', hp⟩ := B.isFlatChart.exists_isPositiveAt (o := o) h1
    (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) m) (hu.injective_threefoldDeriv m)
  have h3 := B.isFlatChart.affine hL (c := 0) fun j => rfl
  refine ⟨{ B with
    chart r x := L (B.chart r x)
    isFlatChart := by simpa using h3
    path_left r hr a ha h := ⟨(B.path_left r hr a ha h).1, ?_⟩
    path_right r hr a ha h := ⟨(B.path_right r hr a ha h).1, ?_⟩ }, rfl, rfl, ?_⟩
  · rw [(B.path_left r hr a ha h).2]
    exact hL' _ rfl
  · rw [(B.path_right r hr a ha h).2]
    exact hL' _ rfl
  · rwa [← hm]

omit [IsManifold (𝓡 3) ∞ M] in
/-- In the coordinates at the node the two parts of the boundary have the directions of the first
two axes. -/
theorem Band.exists_pos_smul_eq (B : Band J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun) :
    (∃ c : ℝ, 0 < c ∧ chartVector (E := E) (B.chart 0) (u.toFun (B.left 0))
      (curveDeriv u.toFun (B.left 0) (EuclideanSpace.single 1 1)) = c • ![1, 0, 0]) ∧
    ∃ c : ℝ, 0 < c ∧ chartVector (E := E) (B.chart 0) (u.toFun (B.right 0))
      (curveDeriv u.toFun (B.right 0) (EuclideanSpace.single 1 1)) = c • ![0, 1, 0] := by
  have h0 : (0 : ℝ) ∈ ball 0 (B.radius ^ 2) := mem_ball_self (pow_pos B.radius_pos 2)
  have key {α : ℂ → u.carrier} (hα : IsEdgeDisc B.radius α) {x : Fin 3 → ℂ} (hx : x ≠ 0)
      (h : ∀ a ∈ halfDisc B.radius, (0, u.toFun (α a)) ∈ B.region ∧
        B.chart 0 (u.toFun (α a)) = a • x) :
      ∃ c : ℝ, 0 < c ∧ chartVector (E := E) (B.chart 0) (u.toFun (α 0))
        (curveDeriv u.toFun (α 0) (EuclideanSpace.single 1 1)) = c • x := by
    obtain ⟨D, hD, -, hDJ⟩ := B.isFlatChart.exists_hasMFDerivAt
      (h 0 ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩).1
    have h1 : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp [turn]
    have h2 := hu.isHolomorphic (α 0) (EuclideanSpace.single 1 1)
    rw [h1] at h2
    rw [B.time_zero] at hDJ
    obtain ⟨c, hc, hc'⟩ := hα.exists_pos_smul_eq B.radius_pos (hD.comp (α 0)
      (hu.contMDiff.mdifferentiable (by simp) (α 0)).hasMFDerivAt)
      ((congrArg D h2).trans (hDJ _)) hx fun a ha => (h a ha).2
    refine ⟨c, hc, ?_⟩
    rw [← hc', chartVector, hD.mfderiv]
    rfl
  refine ⟨key B.isEdgeDisc_left (by simp) fun a ha => ?_,
    key B.isEdgeDisc_right (by simp) fun a ha => ?_⟩
  · have h1 := B.path_left 0 h0 a ha (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
    rw [B.path_zero] at h1
    exact ⟨h1.1, by simp [h1.2]⟩
  · have h1 := B.path_right 0 h0 a ha (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
    rw [B.path_zero] at h1
    exact ⟨h1.1, by simp [h1.2]⟩

/-- **The sign of the node of a band** is the sign of the third coordinate of the velocity with
which the two parts of the boundary pass each other. -/
theorem Band.mul_velocity_pos (B : Band J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.left 0))) {w : ℝ → u.carrier → X}
    (hn : IsHyperbolic E t₀ u w) {c : ℤˣ} (hw : HasBandSign E i o t₀ u w c) :
    0 < (c : ℝ) * (chartVector (E := E) (B.chart 0) (u.toFun (B.left 0)) (velocity E
      (fun t => w t (B.left 0)) t₀ - velocity E (fun t => w t (B.right 0)) t₀) 2).re := by
  obtain ⟨m, a, hm, ha, ho⟩ := hp
  obtain ⟨-, p₀, -, q₀, -, -, hpq, -⟩ := hn
  obtain ⟨p, -, q, -, hne, m', x, y, z, hp, hq, hx, hy, hz, hc⟩ := hw
  have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
  have h1 := B.path_left 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0 h0 (by simp)
  have h2 := B.path_right 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0 h0 (by simp)
  rw [B.path_zero] at h1 h2
  have h3 : u.toFun (B.left 0) = u.toFun (B.right 0) := B.isFlatChart.injOn 0 h1.1 h2.1
    (h1.2.trans (Eq.trans (by simp) h2.2.symm))
  have h4 : B.left 0 ≠ B.right 0 := fun h =>
    disjoint_left.1 B.disjoint ⟨0, h0, rfl⟩ ⟨0, h0, h.symm⟩
  have h5 : s(p, q) = s(B.left 0, B.right 0) :=
    (((hpq p q).1 (hp.symm.trans hq)).resolve_left hne).trans
      (((hpq _ _).1 h3).resolve_left h4).symm
  obtain ⟨⟨l, hl, hl'⟩, r, hr, hr'⟩ := B.exists_pos_smul_eq hu
  rw [← h3] at hr'
  obtain rfl : m' = m := hu.isSmoothEmbedding.isEmbedding.injective (by
    rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hp.trans hm.symm, hq.trans hm.symm])
  let C : E →L[ℝ] (Fin 3 → ℂ) := chartVector (B.chart 0) (u.toFun (B.left 0))
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun j => (Complex.reCLM.comp
    ((ContinuousLinearMap.proj j).comp (C.comp (threefoldDeriv i m')))).toLinearMap
  have hD (v k) : D v k = (C (threefoldDeriv i m' v) k).re := rfl
  have h6 := HasFrameSign.mul_det_pos (v := ![x, y, z]) (c := c) (D := D) ho hc fun k => by
    ext j
    rw [hD]
    refine (congrArg (fun v : Fin 3 → ℂ => (v j).re) (ha k)).trans ?_
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have h7 : (chartVector (E := E) (B.chart 0) (u.toFun (B.left 0))
      (velocity E (fun t => w t p) t₀ - velocity E (fun t => w t q) t₀) 2).re = D z 2 :=
    congrArg (fun v => (C v 2).re) hz.symm
  have hx' (k) : D x k = (C (curveDeriv u.toFun p (EuclideanSpace.single 1 1)) k).re :=
    congrArg (fun v => (C v k).re) hx
  have hy' (k) : D y k = (C (curveDeriv u.toFun q (EuclideanSpace.single 1 1)) k).re :=
    congrArg (fun v => (C v k).re) hy
  rw [Matrix.det_fin_three] at h6
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hx', hy'] at h6
  replace hl' : C (curveDeriv u.toFun (B.left 0) (EuclideanSpace.single 1 1)) =
    l • ![1, 0, 0] := hl'
  replace hr' : C (curveDeriv u.toFun (B.right 0) (EuclideanSpace.single 1 1)) =
    r • ![0, 1, 0] := hr'
  rcases Sym2.eq_iff.1 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h7, ← mul_pos_iff_of_pos_left (mul_pos hl hr)]
    refine h6.trans_eq ?_
    simp only [hl', hr']
    simp
    ring
  · rw [← neg_sub, map_neg, Pi.neg_apply, Complex.neg_re, h7,
      ← mul_pos_iff_of_pos_left (mul_pos hl hr)]
    refine h6.trans_eq ?_
    simp only [hl', hr']
    simp
    ring

/-- The coordinates at the node of a hole may be chosen positive. -/
theorem Hole.exists_isPositiveAt (B : Hole J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun) :
    ∃ B' : Hole J' i t₀ u, B'.time = B.time ∧ B'.curve = B.curve ∧
      IsPositiveAt (E := E) o i (B'.chart 0) (u.toFun (B'.disc 0)) := by
  obtain ⟨h1, h2⟩ := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0
    (mem_ball_self B.radius_pos) (by simp)
  rw [B.path_zero] at h1 h2
  obtain ⟨m, hm⟩ := (B.isFlatChart.mem_range_iff _ h1).2 fun j => by
    rw [h2]
    fin_cases j <;> simp
  replace hm : i m = u.toFun (B.disc 0) := hm
  rw [← hm] at h1
  obtain ⟨L, hL, hL', hp⟩ := B.isFlatChart.exists_isPositiveAt (o := o) h1
    (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) m) (hu.injective_threefoldDeriv m)
  have h3 := B.isFlatChart.affine hL (c := 0) fun j => rfl
  refine ⟨{ B with
    chart r x := L (B.chart r x)
    isFlatChart := by simpa using h3
    path_disc r hr a ha h := ⟨(B.path_disc r hr a ha h).1, ?_⟩ }, rfl, rfl, ?_⟩
  · rw [(B.path_disc r hr a ha h).2]
    exact hL' _ rfl
  · rwa [← hm]

omit [IsManifold (𝓡 3) ∞ M] in
/-- In the coordinates at the node of a hole the tangent vectors of the curve are multiples of
`(1, -i, 0)`. -/
theorem Hole.exists_smul_eq (B : Hole J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun) :
    ∃ c : ℂ, c ≠ 0 ∧ chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0))
      (curveDeriv u.toFun (B.disc 0) (EuclideanSpace.single 1 1)) = c • ![1, -Complex.I, 0] := by
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  have h1 (a : ℂ) (ha : a ∈ ball 0 B.radius) : (0, u.toFun (B.disc a)) ∈ B.region ∧
      B.chart 0 (u.toFun (B.disc a)) = a • ![1, -Complex.I, 0] := by
    have h2 := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) a ha
      (by simpa using mul_nonneg B.radius_pos.le (norm_nonneg a))
    rw [B.path_zero] at h2
    exact ⟨h2.1, by simp [h2.2, mul_comm]⟩
  obtain ⟨D, hD, -, hDJ⟩ := B.isFlatChart.exists_hasMFDerivAt (h1 0 h0).1
  have h2 : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
    ext k
    fin_cases k <;> simp [turn]
  have h3 := hu.isHolomorphic (B.disc 0) (EuclideanSpace.single 1 1)
  rw [h2] at h3
  rw [B.time_zero] at hDJ
  have h4 := (congrArg D h3).trans (hDJ _)
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) B.disc 0 A :=
    ⟨_, ((B.contMDiffOn_disc.contMDiffAt (isOpen_ball.mem_nhds h0)).mdifferentiableAt
      (by simp)).hasMFDerivAt⟩
  let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := curveDeriv u.toFun (B.disc 0)
  have hF : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (B.disc 0) F :=
    (hu.contMDiff.mdifferentiable (by simp) (B.disc 0)).hasMFDerivAt
  have h5 : HasFDerivAt (fun a => B.chart 0 (u.toFun (B.disc a))) ((D.comp F).comp A) 0 :=
    ((hD.comp (B.disc 0) hF).comp 0 hA).hasFDerivAt
  have h6 : HasFDerivAt (fun a => B.chart 0 (u.toFun (B.disc a))) _ 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).smul_const ![1, -Complex.I, 0]).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds h0) fun a ha => (h1 a ha).2)
  have h7 : D (F (A 1)) = (1 : ℂ) • ![1, -Complex.I, 0] := DFunLike.congr_fun (h5.unique h6) 1
  have h8 : A 1 = A 1 0 • EuclideanSpace.single 0 1 + A 1 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  have h9 : D (F (A 1)) = (A 1 0 * Complex.I + A 1 1) • D (F (EuclideanSpace.single 1 1)) := by
    nth_rw 1 [h8]
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, h4, add_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul]
  rw [one_smul, h9] at h7
  have h10 : (A 1 0 * Complex.I + A 1 1 : ℂ) ≠ 0 := fun h => by
    rw [h, zero_smul] at h7
    simpa using congrFun h7 0
  refine ⟨_, inv_ne_zero h10, ?_⟩
  rw [← h7, inv_smul_smul₀ h10, chartVector, hD.mfderiv]

/-- **The sign of the node of a hole** is opposite to the sign of the imaginary part of the third
coordinate of the velocity with which the point passes the threefold. -/
theorem Hole.mul_velocity_neg (B : Hole J' i t₀ u) (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.disc 0))) {w : ℝ → u.carrier → X}
    (hn : IsElliptic E t₀ u w) {c : ℤˣ} (hw : HasHoleSign (J' t₀) i o t₀ u w c) :
    ((closedSign (B.disc 0) * c : ℤˣ) : ℝ) * (chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0))
      (velocity E (fun t => w t (B.disc 0)) t₀) 2).im < 0 := by
  obtain ⟨m, a, hm, ha, ho⟩ := hp
  obtain ⟨-, p₀, -, hpq, -⟩ := hn
  obtain ⟨p, hpi, m', x, y, x', z, hp, hxy, hz, hc⟩ := hw
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := mem_ball_self B.radius_pos
  obtain rfl : p = B.disc 0 := ((hpq _ hpi).1 ⟨_, hp⟩).trans
    ((hpq _ (B.disc_mem_interior 0 h0)).1 ⟨_, hm⟩).symm
  obtain rfl : m' = m := hu.isSmoothEmbedding.isEmbedding.injective (hp.trans hm.symm)
  obtain ⟨l, hl, hl'⟩ := B.exists_smul_eq hu
  have h1 := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0 h0 (by simp)
  rw [B.path_zero, ← hp] at h1
  obtain ⟨C, hC, -, hCJ⟩ := B.isFlatChart.exists_hasMFDerivAt h1.1
  have hC' : chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0)) = C := by
    rw [← hp]
    exact hC.mfderiv
  rw [B.time_zero] at hCJ
  have him (v j) : (C (threefoldDeriv i m' v) j).im = 0 := B.isFlatChart.im_apply_mfderiv h1.1 hC
    (hu.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) m') v j
  let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun j => (Complex.reCLM.comp
    ((ContinuousLinearMap.proj j).comp (C.comp (threefoldDeriv i m')))).toLinearMap
  have hD (v k) : D v k = (C (threefoldDeriv i m' v) k).re := rfl
  rw [hC'] at ha hl' ⊢
  have h6 := HasFrameSign.mul_det_pos (v := ![x, y, z]) (D := D) ho hc fun k => by
    ext j
    rw [hD, ha, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have h7 (v w : EuclideanSpace ℝ (Fin 3)) (k) :
      let b := threefoldDeriv i m' v + structureAt (J' t₀) (i m') (threefoldDeriv i m' w)
      (C b k).re = D v k ∧ (C b k).im = D w k := by
    intro b
    have h8 : C b = C (threefoldDeriv i m' v) + Complex.I • C (threefoldDeriv i m' w) :=
      (map_add C _ _).trans (congrArg _ (hCJ _))
    simp [h8, hD, him]
  have h8 (k) := (h7 x y k).1
  have h9 (k) := (h7 x y k).2
  have h10 : (C (velocity E (fun t => w t (B.disc 0)) t₀) 2).im = D z 2 :=
    (congrArg (fun v => (C v 2).im) hz).trans (h7 x' z 2).2
  have h11 : threefoldDeriv i m' x + structureAt (J' t₀) (i m') (threefoldDeriv i m' y) =
    curveDeriv u.toFun (B.disc 0) (EuclideanSpace.single 1 1) := hxy.symm
  simp only [h11, hl'] at h8 h9
  rw [h10]
  rw [Matrix.det_fin_three] at h6
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, ← h8, ← h9] at h6
  refine neg_of_mul_neg_right (a := Complex.normSq l) ?_ (Complex.normSq_nonneg l)
  refine neg_pos.1 (h6.trans_eq ?_)
  simp [Complex.normSq_apply]
  ring

end BareCurves

end
