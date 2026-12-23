/-
The oriented boundary of the surface of a bordered diagram outside a disc.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.DiscComplement
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundaryGerms
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Orientation.Pullback

/-!
# The boundary circle

## Main results

* `BorderedFloer.IsDiscComplement.isOutwardPointing`: at the boundary the vectors that point to the
  puncture are outward.
* `BorderedFloer.IsDiscComplement.exists_rim`: the oriented boundary runs clockwise round the
  puncture.
-/

open Function Metric Module Set Topology
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace BorderedFloer

/-- A basis is positive for the orientation brought back from the complex plane exactly when its
image spans a positive area. -/
theorem orientation_eq_congr_symm_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h2 : 2 = finrank ℝ V) (A : V ≃ₗ[ℝ] ℂ) (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    b.orientation = (_root_.Orientation.congr A).symm
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation ↔
      0 < (conj (A (b (Fin.cast h2 0))) * A (b (Fin.cast h2 1))).im := by
  have h1 : _root_.Orientation.congr A b.orientation =
      ((b.map A).reindex (finCongr A.finrank_eq)).orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_map]
    rfl
  rw [Equiv.eq_symm_apply, h1, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex,
    show ((b.map A).reindex (finCongr A.finrank_eq)) ∘ finCongr Complex.finrank_real_complex.symm =
      ![A (b (Fin.cast h2 0)), A (b (Fin.cast h2 1))] from ?_]
  · rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp
    ring_nf
  · funext i
    rw [comp_apply, Basis.reindex_apply, Basis.map_apply]
    fin_cases i <;> rfl

/-- The real derivative of a holomorphic function is the complex one. -/
theorem hasMFDerivAt_real {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {f : X → ℂ} {x : X}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x ((mfderiv 𝓘(ℂ) 𝓘(ℂ) f x : ℂ →L[ℂ] ℂ).restrictScalars ℝ) :=
  ⟨hf.hasMFDerivAt.1, HasFDerivWithinAt.restrictScalars ℝ hf.hasMFDerivAt.2⟩

namespace IsDiscComplement

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {r : ℝ} {Φ : S → H.Surface}

/-- A boundary point lies in the chart, at radius `r`. -/
theorem boundary_spec (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1) {x : S}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) : Φ x ∈ H.endChart.source ∧ ‖H.endChart (Φ x)‖ = r := by
  have h1 := (mem_image_endChart_symm_iff (sphere_subset_closedBall.trans
    (closedBall_subset_ball hr.2))).1 ((h.isBoundaryPoint_iff x).1 hx)
  exact ⟨h1.1, mem_sphere_zero_iff_norm.1 h1.2⟩

/-- The coordinate at the puncture is smooth on what is left, where it is defined. -/
theorem contMDiffAt_coordinate (h : IsDiscComplement H r Φ) {x : S}
    (hx : Φ x ∈ H.endChart.source) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (H.endChart ∘ Φ) x :=
  ((Gluing.contMDiffOn_endChart H).1.contMDiffAt (H.endChart.open_source.mem_nhds hx)).comp x
    (h.contMDiff x)

/-- **Outward vectors.** At the boundary the vectors that point to the puncture are outward. -/
theorem isOutwardPointing (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1) {x : S}
    (hx : (𝓡∂ 2).IsBoundaryPoint x) {v : TangentSpace (𝓡∂ 2) x} {w : ℂ}
    (hw : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (H.endChart ∘ Φ) x v = w)
    (hv : (conj (H.endChart (Φ x)) * w).re < 0) : Manifold.IsOutwardPointing (𝓡∂ 2) x v := by
  classical
  obtain ⟨hs, hn⟩ := h.boundary_spec hr hx
  have hc := (h.contMDiffAt_coordinate hs).mdifferentiableAt (by simp)
  let f : S → ℝ := fun y => if Φ y ∈ H.endChart.source then ‖H.endChart (Φ y)‖ ^ 2 else 1
  have hf : f =ᶠ[𝓝 x] (fun z : ℂ => ‖z‖ ^ 2) ∘ H.endChart ∘ Φ := by
    filter_upwards [h.isEmbedding.continuous.continuousAt.preimage_mem_nhds
      (H.endChart.open_source.mem_nhds hs)] with y hy
    exact if_pos hy
  have hN : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z : ℂ => ‖z‖ ^ 2) (H.endChart (Φ x)) :=
    (contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
  have hmin : ∀ y, f x ≤ f y := fun y => by
    rw [show f x = _ from if_pos hs, hn]
    by_cases hy : Φ y ∈ H.endChart.source
    · rw [show f y = _ from if_pos hy, sq_le_sq₀ hr.1.le (norm_nonneg _)]
      have h1 : Φ y ∉ H.endChart.symm '' ball 0 r := h.range_eq.le (mem_range_self y)
      rw [mem_image_endChart_symm_iff (ball_subset_ball hr.2.le), mem_ball_zero_iff, not_and,
        not_lt] at h1
      exact h1 hy
    · rw [show f y = _ from if_neg hy]
      nlinarith [hr.1, hr.2]
  refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hx, lt_of_not_ge fun h0 => ?_⟩
  have h1 := Manifold.mfderiv_apply_nonneg_of_boundary_min (m := 1)
    ((hN.comp x hc).congr_of_eventuallyEq hf) hx hmin h0
  rw [hf.mfderiv_eq, mfderiv_comp x hN hc, mfderiv_eq_fderiv, fderiv_norm_sq_apply] at h1
  have h2 : 0 ≤ (2 • innerSL ℝ (H.endChart (Φ x))) w := hw ▸ h1
  simp [Complex.inner] at h2 hv
  linarith

/-- The differential of the coordinate at the puncture is bijective. -/
theorem exists_linearEquiv_coordinate (h : IsDiscComplement H r Φ) {x : S}
    (hx : Φ x ∈ H.endChart.source) : ∃ B : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] ℂ,
      ∀ v, B v = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (H.endChart ∘ Φ) x v := by
  obtain ⟨h1, h2⟩ := Gluing.contMDiffOn_endChart H
  have h3 := OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
    ⟨h1.mdifferentiableOn (by simp), h2.mdifferentiableOn (by simp)⟩ hx
  refine ⟨LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (H.endChart ∘ Φ) x).toLinearMap ?_,
    fun _ => rfl⟩
  have h4 := mfderiv_comp x ((h1.contMDiffAt (H.endChart.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)) (h.contMDiff.mdifferentiable (by simp) x)
  rw [h4]
  exact h3.comp (h.bijective_mfderiv x)

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The orientation of what is left, brought back from that of the diagram. -/
def orientation (h : IsDiscComplement H r Φ) (o : Manifold.Orientation 𝓘(ℝ, ℂ) H.Surface) :
    Manifold.Orientation (𝓡∂ 2) S :=
  o.comap Φ (h.contMDiff.of_le (by simp)) h.bijective_mfderiv

/-- Bases are positive exactly when they span a positive area in the diagram. -/
theorem orientation_eq_iff_mfderiv (h : IsDiscComplement H r Φ)
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) H.Surface} (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {x : S} (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x))
    {w₀ w₁ : ℂ}
    (h0 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x (c (Fin.cast finrank_euclideanSpace_fin.symm 0)) = w₀)
    (h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x (c (Fin.cast finrank_euclideanSpace_fin.symm 1)) = w₁) :
    c.orientation = (h.orientation o).toFun x ↔ 0 < (conj w₀ * w₁).im := by
  have h2 := orientation_eq_congr_symm_iff finrank_euclideanSpace_fin.symm (LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x).toLinearMap (h.bijective_mfderiv x)) c
  rw [← ho (Φ x)] at h2
  subst h0 h1
  exact h2

/-- Bases are positive exactly when they span a positive area in the chart. -/
theorem orientation_eq_iff (h : IsDiscComplement H r Φ)
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) H.Surface} (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {x : S} (hx : Φ x ∈ H.endChart.source)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x)) {w₀ w₁ : ℂ}
    (h0 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (H.endChart ∘ Φ) x
      (c (Fin.cast finrank_euclideanSpace_fin.symm 0)) = w₀)
    (h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (H.endChart ∘ Φ) x
      (c (Fin.cast finrank_euclideanSpace_fin.symm 1)) = w₁) :
    c.orientation = (h.orientation o).toFun x ↔ 0 < (conj w₀ * w₁).im := by
  let A : TangentSpace (𝓡∂ 2) x → ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x
  have he := H.endChart_spec.2.2.2.1.mdifferentiableAt (H.endChart.open_source.mem_nhds hx)
  let L : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) H.endChart (Φ x)
  have hL : ∀ v, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (H.endChart ∘ Φ) x v = L 1 * A v := fun v => by
    have h1 := (hasMFDerivAt_real he).comp x
      (h.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
    rw [h1.mfderiv]
    show L (A v) = L 1 * A v
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hL0 : L 1 ≠ 0 := fun h2 => by
    obtain ⟨h3, h4⟩ := Gluing.contMDiffOn_endChart H
    have h5 := (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨h3.mdifferentiableOn (by simp), h4.mdifferentiableOn (by simp)⟩ hx).1
    rw [(hasMFDerivAt_real he).mfderiv] at h5
    have h6 : Injective L := h5
    exact one_ne_zero (h6 (h2.trans (map_zero L).symm))
  refine (h.orientation_eq_iff_mfderiv ho c (w₀ := A _) (w₁ := A _) rfl rfl).trans ?_
  rw [← h0, ← h1, hL, hL, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.im_ofReal_mul]
  exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.2 hL0)).symm

/-- **The boundary circle.** It runs clockwise round the puncture. -/
theorem exists_rim (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1)
    {o : Manifold.Orientation 𝓘(ℝ, ℂ) H.Surface} (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    ∃ rim : Circle → S, ContMDiff (𝓡 1) (𝓡∂ 2) ∞ rim ∧
      _root_.Surface.circleOrientation.IsBoundary rim (h.orientation o) ∧
      ∀ u : Circle, Φ (rim u) = H.endChart.symm (r * conj (u : ℂ)) := by
  have hn : ∀ u : Circle, ‖(r : ℂ) * conj (u : ℂ)‖ = r := fun u => by
    simp [abs_of_pos hr.1, Circle.norm_coe]
  have ht : ∀ u : Circle, (r : ℂ) * conj (u : ℂ) ∈ H.endChart.target := fun u =>
    Gluing.mem_endChart_target H ((hn u).trans_lt hr.2)
  have hmem : ∀ u : Circle, H.endChart.symm (r * conj (u : ℂ)) ∈ range Φ := fun u => by
    rw [h.range_eq, mem_compl_iff, mem_image_endChart_symm_iff (ball_subset_ball hr.2.le),
      H.endChart.right_inv (ht u), mem_ball_zero_iff, hn]
    exact fun h => lt_irrefl _ h.2
  choose rim hrim using hmem
  let L : ℂ →L[ℝ] ℂ := r • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hL : ∀ z : ℂ, L z = r * conj z := fun z => by simp [L]
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => (u : ℂ) := Manifold.contMDiff_circle_coe
  have hsm : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ rim := fun u => by
    refine h.lift ?_
    rw [show Φ ∘ rim = H.endChart.symm ∘ L ∘ fun u : Circle => (u : ℂ) from
      funext fun u => (hrim u).trans (by rw [comp_apply, comp_apply, hL])]
    exact ((Gluing.contMDiffOn_endChart H).2.contMDiffAt (H.endChart.open_target.mem_nhds
      (by rw [comp_apply, hL]; exact ht u))).comp u (L.contDiff.contMDiff.comp hcoe u)
  have hbd : ∀ u, Φ (rim u) ∈ H.endChart.source ∧ H.endChart (Φ (rim u)) = r * conj (u : ℂ) :=
    fun u => by
      rw [hrim]
      exact ⟨H.endChart.map_target (ht u), H.endChart.right_inv (ht u)⟩
  have hbd' : ∀ u, (𝓡∂ 2).IsBoundaryPoint (rim u) := fun u => (h.isBoundaryPoint_iff _).2 (by
    rw [hrim]
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (hn u)))
  have : T2Space S := h.isEmbedding.t2Space
  have hinj : Injective rim := fun u v huv => by
    have h1 := (hbd u).2
    rw [huv, (hbd v).2] at h1
    exact Subtype.ext ((starRingEnd ℂ).injective
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h1)).symm
  refine ⟨rim, hsm, ?_, hrim⟩
  refine .of_forall_exists_basis (hsm.of_le (by simp))
    (hsm.continuous.isClosedEmbedding hinj).isEmbedding ?_ (by simp) (fun u b hb => ?_)
    fun h0 => absurd h0 (by simp)
  · ext x
    refine ⟨fun ⟨u, hu⟩ => hu ▸ hbd' u, fun hx => ?_⟩
    obtain ⟨hs, hnx⟩ := h.boundary_spec hr hx
    have hr0 := Complex.ofReal_ne_zero.2 hr.1.ne'
    refine ⟨⟨conj (H.endChart (Φ x)) / r, mem_sphere_zero_iff_norm.2 ?_⟩,
      h.isEmbedding.injective ?_⟩
    · rw [norm_div, Complex.norm_conj, hnx, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        div_self hr.1.ne']
    · refine (hrim _).trans ?_
      show H.endChart.symm (r * conj (conj (H.endChart (Φ x)) / r)) = _
      rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal, mul_div_cancel₀ _ hr0,
        H.endChart.left_inv hs]
  · obtain ⟨hs, hz⟩ := hbd u
    -- the basis is a positive multiple of the counterclockwise vector
    have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := Fin.cast h1.symm 0
    have hi : ∀ i, i = i₀ := fun i => Fin.ext (by have := i.2; simp [i₀]; omega)
    let _ : Unique (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := ⟨⟨i₀⟩, hi⟩
    obtain ⟨β, hβ, hbβ⟩ : ∃ β : ℝ, 0 < β ∧ b i₀ = β • _root_.Surface.circleTangent u := by
      let e := (_root_.Surface.circleFrame u).reindex (finCongr h1.symm)
      have h2 : 0 < e.det b := (Basis.orientation_eq_iff_det_pos e b).1 hb.symm
      rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply] at h2
      refine ⟨_, h2, ?_⟩
      have h3 := e.sum_repr (b i₀)
      rw [Fintype.sum_unique] at h3
      refine h3.symm.trans (congrArg _ ?_)
      rw [Basis.reindex_apply, _root_.Surface.circleFrame_apply]
    obtain ⟨B, hB⟩ := h.exists_linearEquiv_coordinate hs
    have hw₁ : B (mfderiv (𝓡 1) (𝓡∂ 2) rim u (b i₀)) = β * (r * conj (Complex.I * u)) := by
      have h2 : H.endChart ∘ Φ ∘ rim = L ∘ fun u : Circle => (u : ℂ) :=
        funext fun u => (hbd u).2.trans (hL _).symm
      have h3 := mfderiv_comp u ((h.contMDiffAt_coordinate hs).mdifferentiableAt (by simp))
        (hsm.mdifferentiable (by simp) u)
      have h4 := mfderiv_comp u (L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (x := (u : ℂ)))
        (hcoe.mdifferentiable (by simp) u)
      rw [comp_assoc, h2, h4] at h3
      have h5 : L (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle => (u : ℂ)) u (b i₀)) =
          B (mfderiv (𝓡 1) (𝓡∂ 2) rim u (b i₀)) := by
        rw [hB, mfderiv_eq_fderiv, L.fderiv] at *
        exact DFunLike.congr_fun h3 (b i₀)
      rw [← h5, hbβ, map_smul, _root_.Surface.mfderiv_coe_circleTangent]
      exact (map_smul L β _).trans (by rw [hL, Complex.real_smul])
    -- the basis of the plane
    set w₀ : ℂ := -(r * conj (u : ℂ)) with hw₀
    set w₁ : ℂ := β * (r * conj (Complex.I * u)) with hw₁'
    have hpos : 0 < (conj w₀ * w₁).im := by
      have h2 : conj w₀ * w₁ = ((β * r ^ 2 : ℝ) : ℂ) * Complex.I := by
        have h3 : (u : ℂ) * conj (u : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
          simp
        rw [hw₀, hw₁']
        simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.conj_I]
        push_cast
        linear_combination (β * r ^ 2 * Complex.I : ℂ) * h3
      rw [h2, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      exact mul_pos hβ (pow_pos hr.1 2)
    have hli : LinearIndependent ℝ ![w₀, w₁] := LinearIndependent.pair_iff.2 fun s t hst => by
      have h2 : s * (conj w₀ * w₀) + t * (conj w₀ * w₁) = 0 := by
        have := congrArg (fun z => conj w₀ * z) hst
        simp only [Complex.real_smul, mul_zero] at this
        linear_combination this
      have h3 := congrArg Complex.im h2
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.add_im,
        Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.zero_im] at h3
      have ht0 : t = 0 := (mul_eq_zero.1 h3).resolve_right hpos.ne'
      rw [ht0, zero_smul, add_zero] at hst
      refine ⟨(smul_eq_zero.1 hst).resolve_right fun h4 => ?_, ht0⟩
      rw [h4] at hpos
      simp at hpos
    let C := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) (rim u)) :=
      (C.map B.symm).reindex (finCongr finrank_euclideanSpace_fin.symm)
    have hc : ∀ i : Fin 2, B (c (Fin.cast finrank_euclideanSpace_fin.symm i)) = ![w₀, w₁] i :=
      fun i => by
        rw [Basis.reindex_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
        exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)) i
    have hc0 := hc 0
    have hc1 := hc 1
    refine ⟨c, (h.orientation_eq_iff ho hs c ((hB _).symm.trans hc0)
      ((hB _).symm.trans hc1)).2 hpos, h.isOutwardPointing hr (hbd' u) ((hB _).symm.trans hc0) ?_,
      fun i => B.injective ?_⟩
    · rw [hz]
      show (conj (r * conj (u : ℂ)) * -(r * conj (u : ℂ))).re < 0
      rw [mul_neg, ← Complex.normSq_eq_conj_mul_self, Complex.neg_re, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hn]
      exact neg_neg_of_pos (pow_pos hr.1 2)
    · rw [hi i, hw₁]
      exact hc1

end IsDiscComplement

end BorderedFloer
