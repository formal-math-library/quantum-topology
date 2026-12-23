/-
The complex orientation of a Heegaard surface is that of the boundary of the lower handlebody.
-/
import Canon.Lemmas.Checks.Heegaard.CrossingFrame
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceCrossing

/-!
# A Heegaard surface as the oriented boundary of a handlebody

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2, write an oriented three-manifold as `U₀ ∪ U₁`, where the Heegaard surface `Σ` has the
orientation of the boundary of `U₀`, and put on `Σ` a complex structure with this orientation.  The
library reads the orientation of `Σ` from the signs of the crossings of curves; here it is shown to
be the one of the boundary in the usual convention, outward normal first.

## Main results

* `Checks.Heegaard.isSurfaceComplexStructure_iff`: a complex structure on a Heegaard surface is a
  smooth embedding of a Riemann surface onto it that respects the orientations, the surface being
  oriented as a boundary.
-/

open Set Filter Topology Module Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

namespace Checks.Heegaard

/-- Cramer's rule in the plane. -/
theorem im_conj_mul_smul (v v' w : ℂ) : ((starRingEnd ℂ) v * v').im • w =
    ((starRingEnd ℂ) w * v').im • v + ((starRingEnd ℂ) v * w).im • v' := by
  apply Complex.ext <;> simp <;> ring

/-- The relation between the areas spanned by four vectors of the plane. -/
theorem im_conj_mul_mul_sub (v v' w w' : ℂ) :
    ((starRingEnd ℂ) v * v').im * ((starRingEnd ℂ) w * w').im =
      ((starRingEnd ℂ) w * v').im * ((starRingEnd ℂ) v * w').im -
        ((starRingEnd ℂ) w' * v').im * ((starRingEnd ℂ) v * w).im := by
  simp
  ring

/-- Two bases of a three-dimensional space have the same orientation exactly when the second is
positive for the first. -/
theorem orientation_reindex_eq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : 3 = finrank ℝ E) (B B' : Basis (Fin 3) ℝ E) :
    (B.reindex (finCongr hE)).orientation = (B'.reindex (finCongr hE)).orientation ↔
      0 < B.det B' := by
  rw [Basis.orientation_reindex, Basis.orientation_reindex, EquivLike.apply_eq_iff_eq,
    Basis.orientation_eq_iff_det_pos]

/-- A permutation of a basis keeps the orientation exactly when it is even. -/
theorem orientation_reindex_perm_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hE : 3 = finrank ℝ E) (B : Basis (Fin 3) ℝ E) (σ : Equiv.Perm (Fin 3)) :
    (B.reindex (finCongr hE)).orientation = ((B.reindex σ).reindex (finCongr hE)).orientation ↔
      σ.sign = 1 := by
  rw [orientation_reindex_eq_iff, Basis.coe_reindex, AlternatingMap.map_perm, Basis.det_self]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

section Velocity

variable {E M S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A differentiable map of a Riemann surface carries the velocity of a closed curve to that of its
image. -/
theorem hasDerivAt_comp_of_velocity_ne_zero {ι : S → M} {c : Circle → S} {s : Circle}
    (hι : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι (c s)) (hc : ContinuousAt c s)
    (hv : velocity c s ≠ 0) :
    HasDerivAt (fun θ : ℝ => chartAt E (ι (c s)) (ι (c (s * Circle.exp θ))))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ι (c s) (velocity c s)) 0 := by
  have h1 := hι.hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h1
  have h2 : HasDerivAt (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) (velocity c s) 0 :=
    (differentiableAt_of_deriv_ne_zero hv).hasDerivAt
  have h3 := (hasFDerivWithinAt_univ.1 h1).comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  refine h3.congr_of_eventuallyEq ?_
  have h4 : ContinuousAt (fun θ : ℝ => c (s * Circle.exp θ)) 0 := by
    refine ContinuousAt.comp' (by simpa using hc) ?_
    exact (continuous_const.mul Circle.exp.continuous).continuousAt
  filter_upwards [h4.eventually_mem ((chartAt ℂ (c s)).open_source.mem_nhds
    (by simp))] with θ hθ
  simp [(chartAt ℂ (c s)).left_inv hθ]

end Velocity

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
  {H₁ H₂ : Set M} {ι : S → M}

/-- A positive frame of the Riemann surface, after a vector which points out of the lower
handlebody, is a positive frame of the manifold. -/
theorem orientation_eq_of_isSurfaceComplexStructure
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {x : S} {v v' : ℂ}
    (hv : 0 < ((starRingEnd ℂ) v * v').im) {c : ℝ → M} (hc : ContinuousAt c 0) (hc0 : c 0 = ι x)
    (hc₂ : ∀ᶠ t in 𝓝[>] 0, c t ∈ H₂) (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ι x)))
    (hBc : HasDerivAt (fun t : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι x) (c t)) (B 2) 0)
    (hB0 : B 0 = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x v) (hB1 : B 1 = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x v') :
    (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
      o.toFun (ι x) := by
  obtain ⟨ψ, hψ, hψi, hψo, hψx, -, hψ1, hψ2⟩ :=
    FloerAnalysis.exists_ball_at_surface h x univ_mem
  obtain ⟨κ, hκ, hκd, hκ0⟩ := FloerAnalysis.MOV.exists_planeLift h hψ hψ1 hψ2
  obtain ⟨c₁, c₂, hv₁, hv₂, hcr⟩ :=
    FloerAnalysis.MOV.exists_isHeegaardCrossing_of_ball h hψ hψi hψo hψ1 hψ2 hκ hκd
  have hpos := h.frame c₁ c₂ 1 1 1 (hv₁ ▸ hκ0 1 one_ne_zero) (hv₂ ▸ hκ0 _ Complex.I_ne_zero) hcr
  rw [hv₁, hv₂, Units.val_one, Int.cast_one, one_mul] at hpos
  obtain ⟨hemb, A, hA, hAd, hor⟩ := exists_hasFDerivAt_of_preserves hψ.contMDiff hψi hψo
  -- the plane of the ball, on the surface
  have hκx : κ 0 = x := h.isEmbedding.injective (by
    simpa [hψx] using congrFun hκ 0)
  have hAD : ∀ w : ℂ, A (FloerAnalysis.MOV.plane w) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (κ 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 w) := fun w => by
    have e1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (0 : ℂ)
      (h.contMDiff.mdifferentiable (by simp) (κ 0)) hκd w
    have e2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℂ)) (g := ψ)
      (f := (FloerAnalysis.MOV.plane : ℂ → EuclideanSpace ℝ (Fin 3))) (0 : ℂ)
      (hψ.contMDiff.mdifferentiable (by simp) _)
      FloerAnalysis.MOV.plane.differentiableAt.mdifferentiableAt w
    rw [hκ] at e1
    rw [hA, ← e1, e2, mfderiv_eq_fderiv, FloerAnalysis.MOV.plane.fderiv, map_zero]
    rfl
  subst hκx
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (κ 0)
  set δ := ((starRingEnd ℂ) v * v').im
  -- the two axes of the plane in the frame
  have hAB : ∀ w : ℂ, A (FloerAnalysis.MOV.plane w) =
      (((starRingEnd ℂ) (L w) * v').im / δ) • B 0 + (((starRingEnd ℂ) v * L w).im / δ) • B 1 :=
    fun w => by
      have e : L w = (((starRingEnd ℂ) (L w) * v').im / δ) • v +
          (((starRingEnd ℂ) v * L w).im / δ) • v' := by
        rw [← smul_right_inj hv.ne', im_conj_mul_smul v v' (L w), smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hv.ne', mul_div_cancel₀ _ hv.ne']
      rw [hB0, hB1]
      refine (hAD w).trans ((congrArg D e).trans ?_)
      rw [map_add, map_smul, map_smul]
      rfl
  have ho : (o.toFun (ψ 0) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) _) =
      o.toFun (ι (κ 0)) := by rw [hψx]
  have e0 : FloerAnalysis.MOV.plane 1 = EuclideanSpace.single 0 1 := by
    simp [FloerAnalysis.MOV.plane]
  have e1 : FloerAnalysis.MOV.plane Complex.I = EuclideanSpace.single 1 1 := by
    simp [FloerAnalysis.MOV.plane]
  rw [← hψx] at hc0 hBc
  refine Eq.trans (((hor _ B).trans (det_apply_basisFun_pos_iff A B (e0 ▸ hAB 1)
    (e1 ▸ hAB Complex.I) (symm_velocity_two_nonneg hemb hψ2 hAd hc hc0 hc₂ hBc))).2 ?_) ho
  refine (div_pos hpos hv).trans_eq ?_
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← im_conj_mul_mul_sub,
    mul_div_mul_left _ _ hv.ne']
  rfl

/-- **A complex structure orients the Heegaard surface as a boundary.** A smooth embedding of a
Riemann surface onto the Heegaard surface of a splitting `(H₁, H₂)` is a complex structure on it
exactly when its orientation is that of the boundary of `H₁`, outward normal first: the velocity of
a path which leaves `H₁` for `H₂`, followed by a positive frame `v, v'` of the Riemann surface, is a
positive frame of the manifold. -/
theorem isSurfaceComplexStructure_iff :
    IsSurfaceComplexStructure o g H₁ H₂ ι ↔ IsHeegaardSplitting g H₁ H₂ ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι ∧ range ι = H₁ ∩ H₂ ∧
      ∀ (x : S) (v v' : ℂ) (c : ℝ → M) (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (ι x))),
        0 < ((starRingEnd ℂ) v * v').im → ContinuousAt c 0 → c 0 = ι x →
        (∀ᶠ t in 𝓝[>] 0, c t ∈ H₂) →
        HasDerivAt (fun t : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (ι x) (c t)) (B 0) 0 →
        B 1 = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x v → B 2 = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x v' →
        (B.reindex (finCongr (@finrank_euclideanSpace_fin ℝ _ 3).symm)).orientation =
          o.toFun (ι x) := by
  refine ⟨fun h => ⟨h.isHeegaardSplitting, ⟨Manifold.isImmersion_of_injective_mfderiv (by simp)
      h.contMDiff h.injective_mfderiv, h.isEmbedding⟩, h.range_eq,
      fun x v v' c B hv hc hc0 hc₂ hBc h1 h2 => ?_⟩,
    fun ⟨hs, hι, hr, hp⟩ => ⟨hs, hι.isEmbedding, hι.contMDiff,
      hι.isImmersion.injective_mfderiv (by simp), hr, fun c c' s t ε hv hv' hx => ?_⟩⟩
  · have h3 := orientation_eq_of_isSurfaceComplexStructure h hv hc hc0 hc₂
      (B.reindex (finRotate 3).symm) (by simpa using hBc) (by simpa using h1) (by simpa using h2)
    exact ((orientation_reindex_perm_iff _ B _).2 (by simp)).trans h3
  · obtain ⟨-, ha, hb, -, -, ψ, -, -, -, h0, h0', -⟩ := id hx
    have hcs : c s = c' t := hι.isEmbedding.injective (h0.symm.trans h0')
    have hinj := hι.isImmersion.injective_mfderiv (by simp)
    have hu := hasDerivAt_comp_of_velocity_ne_zero (hι.contMDiff.mdifferentiable (by simp) (c s))
      (hι.isEmbedding.continuous_iff.2 ha.continuous).continuousAt hv
    have hu' := hasDerivAt_comp_of_velocity_ne_zero (hι.contMDiff.mdifferentiable (by simp) (c' t))
      (hι.isEmbedding.continuous_iff.2 hb.continuous).continuousAt hv'
    rw [← hcs] at hu'
    obtain ⟨d, F, hd, hd0, hd₂, hF0, hF1, hF2⟩ := exists_frame hx hu
      (fun h => hv (hinj _ (h.trans (map_zero _).symm))) hu'
      (fun h => hv' (hinj _ (h.trans (map_zero _).symm)))
    have key := orientation_frame_eq_iff hx hd hd0 hd₂
      (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm F (hF0 ▸ hu) (hF1 ▸ hu') hF2
    rcases lt_trichotomy 0 ((starRingEnd ℂ) (velocity c s) * velocity c' t).im with h | h | h
    · have h1 := hp (c s) _ _ d (F.reindex (finRotate 3)) h hd hd0 hd₂
        (hF2.congr_deriv (F.reindex_apply (finRotate 3) 0).symm)
        ((F.reindex_apply (finRotate 3) 1).trans hF0) ((F.reindex_apply (finRotate 3) 2).trans hF1)
      rw [key.1 (Eq.trans ((orientation_reindex_perm_iff _ F _).2 (by simp)) h1)]
      simpa using h
    · let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (c s)
      have h1 := congrArg (fun z => F.repr (D z) 0)
        (im_conj_mul_smul (velocity c s) (velocity c' t) (-Complex.I * velocity c' t))
      simp only [← h, zero_smul, map_zero, map_add, map_smul, ← show F 0 = D _ from hF0,
        ← show F 1 = D _ from hF1] at h1
      have h2 := mul_self_add_mul_self_eq_zero.1
        (show (velocity c' t).im * (velocity c' t).im + (velocity c' t).re * (velocity c' t).re = 0
          by simpa using h1.symm)
      exact absurd (Complex.ext h2.2 h2.1) hv'
    · have h1 := hp (c s) (velocity c' t) (velocity c s) d (F.reindex (Equiv.swap 0 2))
        (by simpa [add_comm, mul_comm, neg_add_lt_iff_lt_add] using h) hd hd0 hd₂
        (hF2.congr_deriv (F.reindex_apply (Equiv.swap 0 2) 0).symm)
        ((F.reindex_apply (Equiv.swap 0 2) 1).trans hF1)
        ((F.reindex_apply (Equiv.swap 0 2) 2).trans hF0)
      rcases Int.units_eq_one_or ε with rfl | rfl
      · have h2 := (orientation_reindex_perm_iff _ F _).1 ((key.2 rfl).trans h1.symm)
        simp at h2
      · simpa using h

end Checks.Heegaard
