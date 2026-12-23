/-
The solid tori of the tube near a knot have the orientation of the threefold.
-/
import Canon.Lemmas.BareCurves.Brane.Embedding
import Canon.Lemmas.BareCurves.Brane.TubeTori
import Canon.Lemmas.BareCurves.PhaseProduct
import Canon.Lemmas.Manifold.Orientation.Curves

/-!
# The orientation of the solid tori

The two solid tori of the tube near a knot are open parts of the zero section and of the shifted
conormal, with the same orientation.

## Main result

* `BareCurves.preserves_of_tubeMap`: the orientations agree.
-/

open Homfly (shadow)
open KnotContact Manifold OpenPartialHomeomorph Set SkeinCount Topology

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The determinant of three vectors. -/
private theorem det_apply_three (v : Fin 3 → R3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det v = v 0 0 * v 1 1 * v 2 2 -
      v 0 0 * v 2 1 * v 1 2 - v 1 0 * v 0 1 * v 2 2 + v 1 0 * v 2 1 * v 0 2 +
        v 2 0 * v 0 1 * v 1 2 - v 2 0 * v 1 1 * v 0 2 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]

private theorem shadow_ring (x t y : ℝ) : shadow (!₂[x * Real.cos t, x * Real.sin t, y] : R3) =
    x * Complex.exp (t * Complex.I) := Complex.ext
  (by simp [shadow, Complex.exp_ofReal_mul_I_re]) (by simp [shadow, Complex.exp_ofReal_mul_I_im])

/-- The thickened rings are connected. -/
private theorem isPreconnected_ring {a b : ℝ} (ha : 0 ≤ a)
    (h : Ioo a b ⊆ Ioo (1 / 4) (1 / 2) ∪ Ioo 1 2) :
    IsPreconnected {m : thickening tubeRegion | ‖shadow (m : R3)‖ ∈ Ioo a b} := by
  have h1 : Subtype.val '' {m : thickening tubeRegion | ‖shadow (m : R3)‖ ∈ Ioo a b} =
      (fun x : ℝ × ℝ × ℝ => (!₂[x.1 * Real.cos x.2.1, x.1 * Real.sin x.2.1, x.2.2] : R3)) ''
        (Ioo a b ×ˢ univ) := by
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨(‖shadow (m : R3)‖, (shadow (m : R3)).arg, m.1 2), ⟨hm, trivial⟩, ?_⟩
      simp only [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      ext k
      fin_cases k <;> rfl
    · rintro ⟨⟨x, t, y⟩, hx, rfl⟩
      have h2 : ‖shadow (!₂[x * Real.cos t, x * Real.sin t, y] : R3)‖ ∈ Ioo a b := by
        rw [shadow_ring, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_of_nonneg (ha.trans hx.1.1.le)]
        exact hx.1
      exact ⟨⟨_, isOpen_tubeRegion.interior_eq.symm.subset (h h2)⟩, h2, rfl⟩
  refine IsInducing.subtypeVal.isPreconnected_image.1 (h1.symm ▸
    ((convex_Ioo a b).isPreconnected.prod isPreconnected_univ).image _ ?_)
  exact Continuous.continuousOn (by fun_prop)

/-- Orientation on a ring, in cylindrical coordinates. -/
private theorem preservesAt_of_ring {ψ : thickening tubeRegion → thickening phaseRegion}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) 1 ψ) (hψb : ∀ m, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) ψ m))
    {a b r : ℝ} (ha : 0 ≤ a) (h : Ioo a b ⊆ Ioo (1 / 4) (1 / 2) ∪ Ioo 1 2) (hr : r ∈ Ioo a b)
    {D : ℝ → ℝ → ℝ → R3} {w : Fin 3 → R3}
    (hD : ∀ x ∈ Ioo a b, ∀ (t : ℝ) (p : thickening tubeRegion),
      shadow p.1 = x * Complex.exp (t * Complex.I) → (ψ p : R3) = D x t (p.1 2))
    (h0 : HasDerivAt (fun x => D x 0 0) (w 0) r) (h1 : HasDerivAt (fun t => D r t 0) (w 1) 0)
    (h2 : HasDerivAt (fun y => D r 0 y) (w 2) 0)
    (hw : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w) {m : thickening tubeRegion}
    (hm : ‖shadow (m : R3)‖ ∈ Ioo a b) :
    (thickeningOrientation tubeRegion).PreservesAt (thickeningOrientation phaseRegion) ψ m := by
  have h3 {x y z : ℝ → ℝ} {a b c : ℝ} (hx : HasDerivAt x a 0) (hy : HasDerivAt y b 0)
      (hz : HasDerivAt z c 0) : HasDerivAt (fun t => (!₂[x t, y t, z t] : R3)) !₂[a, b, c] 0 :=
    Knot.hasDerivAt_euclidean_iff.2 (Fin.forall_fin_succ.2 ⟨hx, Fin.forall_fin_two.2 ⟨hy, hz⟩⟩)
  have h4 (c : ℝ) := hasDerivAt_const (0 : ℝ) c
  have h5 : ‖shadow (!₂[r, 0, 0] : R3)‖ ∈ Ioo a b := by
    have h6 := shadow_ring r 0 0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero] at h6
    rwa [h6, Complex.norm_of_nonneg (ha.trans hr.1.le)]
  refine .of_isPreconnected (isPreconnected_ring ha h) (fun x _ => hψ x) (fun x _ => hψb x)
    (x₀ := ⟨!₂[r, 0, 0], isOpen_tubeRegion.interior_eq.symm.subset (h h5)⟩) h5 ?_ hm
  refine Orientation.preservesAt_of_curves hψ
    (c := ![fun t => !₂[r + t, 0, 0], fun t => !₂[r * Real.cos t, r * Real.sin t, 0],
      fun t => !₂[r, 0, t]]) (d := ![fun t => D (r + t) 0 0, fun t => D r t 0, fun t => D r 0 t])
    (v := ![!₂[1, 0, 0], !₂[0, r, 0], !₂[0, 0, 1]]) ?_ ?_ ?_ ?_ ?_ hw
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> simp
  · refine Fin.forall_fin_succ.2 ⟨h3 ((hasDerivAt_id 0).const_add r) (h4 0) (h4 0),
      Fin.forall_fin_two.2 ⟨h3 ?_ ?_ (h4 0), h3 (h4 r) (h4 0) (hasDerivAt_id 0)⟩⟩
    · simpa using (Real.hasDerivAt_cos 0).const_mul r
    · simpa using (Real.hasDerivAt_sin 0).const_mul r
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩
    exact HasDerivAt.comp_const_add r 0 (by simpa using h0)
  · refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · filter_upwards [((continuous_const_add r).tendsto' 0 r (add_zero r)).eventually
        (Ioo_mem_nhds hr.1 hr.2)] with t ht p hp
      refine (hD _ ht 0 p ?_).trans (by rw [hp]; rfl)
      rw [hp, ← shadow_ring _ _ 0]
      simp
    · exact .of_forall fun t p hp => (hD r hr t p (hp ▸ shadow_ring _ _ _)).trans (by rw [hp]; rfl)
    · refine .of_forall fun t p hp => (hD r hr 0 p ?_).trans (by rw [hp]; rfl)
      rw [hp, ← shadow_ring _ _ t]
      simp
  · rw [det_apply_three]
    simpa using ha.trans_lt hr.1

/-- **The orientations of the solid tori and of the threefold agree.** -/
theorem preserves_of_tubeMap {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}
    (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β) (hs : 0 < s) (hδ : 0 < δ)
    {ψ : thickening tubeRegion → thickening phaseRegion}
    (hψ : ∀ m, tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ (tubeBrane m) = phaseBrane K b g N N' (ψ m))
    (hψs : ContMDiff (𝓡 3) (𝓡 3) 1 ψ) (hψi : ∀ m, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ m)) :
    (thickeningOrientation tubeRegion).Preserves (thickeningOrientation phaseRegion) ψ := by
  intro m
  have hi := injective_phaseBrane h
  have hψb (m : thickening tubeRegion) : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) ψ m) := by
    let D : R3 →L[ℝ] R3 := mfderiv (𝓡 3) (𝓡 3) ψ m
    exact ⟨hψi m, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 (hψi m)⟩
  have hη : HasDerivAt (fun y : ℝ => univUnitBall y) 1 0 := by
    rw [← funext div_sqrt_eq]
    refine ((hasDerivAt_id (0 : ℝ)).div ((((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).sqrt
      (by simp)) (by simp)).congr_deriv ?_
    simp
  have hη0 : univUnitBall (0 : ℝ) = 0 := by simp
  rcases interior_subset m.2 with h1 | h1
  · have hA {γ : ℝ → Space} {v : Space} {t : ℝ} (hγ : HasDerivAt γ v t) (h0 : γ t = K 0 (φ 0)) :
        HasDerivAt (fun t => discInverse (γ t)) (fderiv ℝ discInverse (K 0 (φ 0)) v) t := by
      have h2 := HasFDerivAt.comp_hasDerivAt (l := discInverse) t
        (contDiff_discInverse.differentiable (by simp) (γ t)).hasFDerivAt hγ
      rwa [h0] at h2
    refine preservesAt_of_ring hψs hψb (r := 3 / 8) (by norm_num) subset_union_left (by norm_num)
      (D := fun x t y => discInverse (K 0 (φ (-t)) + (δ * univUnitBall y) • N (φ (-t)) +
        (δ * (8 * x - 3)) • N' (φ (-t))))
      (w := fun i => fderiv ℝ discInverse (K 0 (φ 0)) (![(δ * 8) • N' (φ 0),
        -(deriv φ 0 • deriv (K 0) (φ 0)), δ • N (φ 0)] i))
      (fun x hx t p hp => eq_discInverse_of_tubeMap h hφ hi hψ hp hx)
      (hA ?_ ?_) (hA ?_ ?_) (hA ?_ ?_) ?_ h1
    · simpa [hη0] using ((((hasDerivAt_id (3 / 8 : ℝ)).const_mul 8).sub_const 3).const_mul
        δ).smul_const (N' (φ 0))
    · norm_num [hη0]
    · have h2 := (hφ.contDiff.differentiable (by simp) (-0)).hasDerivAt
      have h3 := (K.contDiff 0).differentiable (by simp) (φ (-0))
      exact ((h3.hasDerivAt.scomp _ h2).scomp 0 (hasDerivAt_neg 0)).congr_deriv
        (by simp) |>.congr_of_eventuallyEq (.of_forall fun t => by norm_num [hη0])
    · norm_num [hη0]
    · simpa using (((hη.const_mul δ).smul_const (N (φ 0))).const_add (K 0 (φ 0))).add_const
        ((δ * (8 * (3 / 8) - 3)) • N' (φ 0))
    · norm_num [hη0]
    · have h2 := Orientation.euclidean_preservesAt_iff_det_pos.1
        (isEmbeddingFamily_discInverse.preservesAt 0 (K 0 (φ 0)) (by simp [Homfly.thickening]))
      let A : R3 →ₗ[ℝ] R3 := (fderiv ℝ discInverse (K 0 (φ 0))).toLinearMap
      refine lt_of_lt_of_eq (mul_pos (Orientation.basisFun_det_apply_single A ▸ h2) ?_)
        (Module.Basis.det_comp _ A _).symm
      refine (mul_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8)
        (pow_pos hδ 2)) (hφ.deriv_pos 0))) (h.det_neg (φ 0))).trans_eq ?_
      rw [det_apply_three, det_apply_three]
      simp
      ring
  · have hκ : 0 < δ / (s * g (φ 0)) := div_pos hδ (mul_pos hs (h.shift_pos _).2)
    have h2 {x y z : ℝ → ℝ} {a b c t : ℝ} (hx : HasDerivAt x a t) (hy : HasDerivAt y b t)
        (hz : HasDerivAt z c t) (h0 : x t = φ 0 ∧ z t = 0) :
        HasDerivAt (fun t => (torusPoint (x t, ⟨y t, z t⟩) : R3))
          !₂[c / 4 * Real.cos (φ 0) - 3 / 2 * (Real.sin (φ 0) * a),
            c / 4 * Real.sin (φ 0) + 3 / 2 * (Real.cos (φ 0) * a), b] t := by
      have h3 := ((Real.hasDerivAt_sigmoid (z t)).comp t hz).const_add 1
      have h4 := h3.mul ((Real.hasDerivAt_cos (x t)).comp t hx)
      have h5 := h3.mul ((Real.hasDerivAt_sin (x t)).comp t hx)
      rw [h0.1, h0.2] at h4 h5
      refine Knot.hasDerivAt_euclidean_iff.2 (Fin.forall_fin_succ.2 ⟨h4.congr_deriv ?_,
        Fin.forall_fin_two.2 ⟨h5.congr_deriv ?_, hy⟩⟩)
      · simp [h0, Real.sigmoid_zero]
        ring
      · simp [h0, Real.sigmoid_zero]
        ring
    have h3 : (2 : ℝ) * (3 / 2) - 3 = 0 := by norm_num
    refine preservesAt_of_ring hψs hψb (r := 3 / 2) (by norm_num) subset_union_right (by norm_num)
      (D := fun x t y => torusPoint (φ t, ⟨δ * univUnitBall y / (s * g (φ t)),
        δ * (2 * x - 3) / (s * g (φ t))⟩))
      (w := ![!₂[δ * 2 / (s * g (φ 0)) / 4 * Real.cos (φ 0),
          δ * 2 / (s * g (φ 0)) / 4 * Real.sin (φ 0), 0],
        !₂[-(3 / 2 * (Real.sin (φ 0) * deriv φ 0)), 3 / 2 * (Real.cos (φ 0) * deriv φ 0), 0],
        !₂[0, 0, δ / (s * g (φ 0))]])
      (fun x hx t p hp => eq_torusPoint_of_tubeMap h hφ hs hi hψ hp hx) ?_ ?_ ?_ ?_ h1
    · exact ((h2 (hasDerivAt_const _ (φ 0)) (hasDerivAt_const _ 0)
        (((((hasDerivAt_id' (3 / 2 : ℝ)).const_mul 2).sub_const 3).const_mul δ).div_const
          (s * g (φ 0))) (by simp [h3])).congr_deriv (by simp)).congr_of_eventuallyEq
            (.of_forall fun x => by simp [hη0])
    · exact ((h2 (x := φ) (hφ.contDiff.differentiable (by simp) 0).hasDerivAt
        (hasDerivAt_const _ 0) (hasDerivAt_const _ 0) ⟨rfl, rfl⟩).congr_deriv
          (by simp)).congr_of_eventuallyEq (.of_forall fun x => by simp [h3, hη0])
    · exact ((h2 (hasDerivAt_const _ (φ 0)) ((hη.const_mul δ).div_const (s * g (φ 0)))
        (hasDerivAt_const _ 0) ⟨rfl, rfl⟩).congr_deriv (by simp)).congr_of_eventuallyEq
          (.of_forall fun x => by simp [h3])
    · refine (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (pow_pos hκ 2))
        (hφ.deriv_pos 0)).trans_eq ?_
      rw [det_apply_three]
      simp
      linear_combination (-3 / 4 * (δ / (s * g (φ 0))) ^ 2 * deriv φ 0) *
        Real.sin_sq_add_cos_sq (φ 0)

end BareCurves
