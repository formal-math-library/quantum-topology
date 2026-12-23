/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.CircleImmersion
import Canon.Lemmas.BorderedFloer.PuncturedTorus.TorusChange
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.Orientation.PlanarChartLocalSign
import Canon.Lemmas.Topology.LocalDegreeBoundedPerturbation

/-!
# Changes of parametrisation as homeomorphisms of the torus

`BorderedFloer.IsTorusChange` asks a homeomorphism of the plane to fix the origin and to move the
translations of the lattice to one another by an integer matrix of determinant one.  These are the
lifts of the homeomorphisms of the torus `ℝ² / ℤ²` that preserve orientation and fix `0`: far from
the origin a lift is close to the linear map of its matrix, so its local degree is the sign of the
determinant.

## Main results

* `BorderedFloer.PuncturedTorus.isTorusChange_iff_homeomorphPreserves`
* `BorderedFloer.PuncturedTorus.exists_isTorusChange_homeomorphPreserves`
-/

open Set Function Manifold Filter Topology
open scoped Manifold

noncomputable section

namespace BorderedFloer.PuncturedTorus

open LocalDegree in
/-- The local degree of an injective continuous map at bounded distance from a linear isomorphism is
the sign of the determinant. -/
theorem isOrientationPreservingAt_iff_det_pos_of_norm_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {g : E → E} (hc : Continuous g) (hi : Injective g) {L : E →L[ℝ] E} (hL : L.det ≠ 0) {C : ℝ}
    (hC : ∀ y, ‖g y - L y‖ ≤ C) (x : E) : IsOrientationPreservingAt g x ↔ 0 < L.det := by
  have key {g : E → E} (hc : Continuous g) (hi : Injective g) {L : E →L[ℝ] E} (hL : 0 < L.det)
      {C : ℝ} (hC : ∀ y, ‖g y - L y‖ ≤ C) : IsOrientationPreservingAt g x := by
    refine isOrientationPreservingAt_iff_zero.2 (isOrientationPreservingAt_zero_of_norm_sub_le
      (L := L) (C := C + ‖L x - g x‖) ((hc.comp (continuous_const.add continuous_id)).sub
        continuous_const) (fun y z h => add_right_injective x (hi (sub_left_injective h))) hL
          fun y => ?_)
    refine le_trans (le_of_eq_of_le (congrArg norm ?_) (norm_add_le (g (x + y) - L (x + y)) _))
      (add_le_add_left (hC _) _)
    rw [map_add]
    abel
  refine ⟨fun h => (hL.lt_or_gt.resolve_left fun hneg => ?_), fun h => key hc hi h hC⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det (R.toLinearEquiv : E →ₗ[ℝ] E) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  refine not_isOrientationPreservingAt_comp isOpen_univ hc.continuousOn hi.injOn (mem_univ x) R hR h
    (key (L := (R : E →L[ℝ] E).comp L) (R.continuous.comp hc) (R.injective.comp hi) ?_ fun y =>
      (congrArg norm (map_sub R (g y) (L y)).symm).trans_le ((R.norm_map _).trans_le (hC y)))
  refine (mul_pos_of_neg_of_neg (hR.trans_lt (by norm_num)) hneg).trans_eq
    (LinearMap.det_comp (R.toLinearEquiv : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] E)).symm

variable {h : FlatTorus 2 ≃ₜ FlatTorus 2} {G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- In planar charts a homeomorphism of the torus is a lift to the plane, up to a translation. -/
theorem isOrientationPreservingAt_planarChart_iff (hG : Continuous G)
    (hh : ∀ z, h (FlatTorus.proj z) = FlatTorus.proj (G z)) (x : FlatTorus 2) :
    IsOrientationPreservingAt (planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm)
      (planarChart (𝓡 2) x x) ↔ IsOrientationPreservingAt G (extChartAt (𝓡 2) x x) := by
  set w := extChartAt (𝓡 2) x x
  have hGw : FlatTorus.proj (G w) = h x :=
    (hh w).symm.trans (congrArg h (FlatTorus.proj_extChartAt x (mem_extChartAt_source x)))
  set c := extChartAt (𝓡 2) (h x) (FlatTorus.proj (G w)) - G w
  let P := planeToComplex.toContinuousLinearEquiv
  have hev : P ∘ (fun z => G z + c) ∘ P.symm =ᶠ[𝓝 (P w)]
      planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm := by
    filter_upwards [(hG.comp P.symm.continuous).continuousAt.eventually
      (FlatTorus.eventually_extChartAt_proj (h x) (w₀ := G (P.symm (P w))) (by
        rw [P.symm_apply_apply, hGw]
        exact mem_extChartAt_source _))] with z hz
    rw [P.symm_apply_apply] at hz
    refine congrArg P (hz.symm.trans (congrArg (extChartAt (𝓡 2) (h x)) ?_))
    exact (hh _).symm.trans (congrArg h (FlatTorus.extChartAt_symm_apply x _).symm)
  have hc : IsOrientationPreservingAt (fun z => G z + c) w ↔ IsOrientationPreservingAt G w := by
    simp only [isOrientationPreservingAt_iff_zero (x := w), add_sub_add_right_eq_sub]
  exact ⟨fun H => hc.1 ((isOrientationPreservingAt_conj_iff P).1 (H.congr hev.symm)),
    fun H => ((isOrientationPreservingAt_conj_iff P).2 (hc.2 H)).congr hev⟩

/-- A homeomorphism of the torus preserves the standard orientation exactly when a lift to the
plane has local degree one at the preferred lift of every point. -/
theorem homeomorphPreserves_iff_lift (hG : Continuous G)
    (hh : ∀ z, h (FlatTorus.proj z) = FlatTorus.proj (G z)) :
    (FlatTorus.orientation 2).HomeomorphPreserves (FlatTorus.orientation 2) h ↔
      ∀ x : FlatTorus 2, IsOrientationPreservingAt G (extChartAt (𝓡 2) x x) := by
  have h1 (x) : (FlatTorus.orientation 2).sign ((Orientation.euclidean 2).toFun 0) x = 1 :=
    if_pos rfl
  have h2 (x) := isOrientationPreservingAt_planarChart_iff hG hh x
  constructor
  · intro H x
    have := Orientation.localSign_planarChart_eq H ((Orientation.euclidean 2).toFun 0) x
    rw [h1, h1, Complex.localSign] at this
    by_contra hx
    rw [if_neg ((h2 x).not.2 hx)] at this
    norm_num at this
  · intro H
    refine Orientation.homeomorphPreserves_of_localSign_eq ((Orientation.euclidean 2).toFun 0)
      fun x => ?_
    rw [h1, h1, Complex.localSign, if_pos ((h2 x).2 (H x)), mul_one]

variable {H : ℝ × ℝ ≃ₜ ℝ × ℝ}

/-- A lift of a homeomorphism of the torus moves the lattice translations to one another by an
invertible integer matrix. -/
theorem exists_matrix_of_lift (hh : ∀ x, h (toTorus x) = toTorus (H x)) :
    ∃ a b c d : ℤ, IsUnit (a * d - b * c) ∧
      ∀ x i j, H (x + latticePoint (i, j)) = H x + latticePoint (a * i + b * j, c * i + d * j) := by
  have key {h : FlatTorus 2 ≃ₜ FlatTorus 2} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
      (hh : ∀ x, h (toTorus x) = toTorus (H x)) :
      ∃ φ : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ, ∀ x p, H (x + latticePoint p) = H x + latticePoint (φ p) := by
    have hφ (p : ℤ × ℤ) : ∃ q, ∀ x, H (x + latticePoint p) = H x + latticePoint q :=
      exists_latticePoint_of_toTorus_eq H.continuous (H.continuous.comp (by fun_prop)) fun x => by
        rw [← hh, ← hh]
        exact congrArg h (toTorus_eq_iff.2 ⟨p, rfl⟩)
    choose φ hφ using hφ
    refine ⟨(AddMonoidHom.mk' φ fun p q => latticePoint_injective (add_left_cancel
      (a := H 0) ?_)).toIntLinearMap, fun x p => hφ p x⟩
    rw [← hφ, latticePoint_add, latticePoint_add, ← add_assoc, ← add_assoc, hφ, hφ]
  obtain ⟨φ, hφ⟩ := key hh
  obtain ⟨ψ, hψ⟩ := key (h := h.symm) (H := H.symm) fun x => by
    rw [Homeomorph.symm_apply_eq, hh, Homeomorph.apply_symm_apply]
  have h1 : φ ∘ₗ ψ = LinearMap.id := LinearMap.ext fun p => latticePoint_injective
    (add_left_cancel (a := H (H.symm 0)) ((hφ _ _).symm.trans ((congrArg H (hψ 0 p).symm).trans
      (by simp))))
  have hdet : IsUnit (LinearMap.det φ) := IsUnit.of_mul_eq_one (LinearMap.det ψ) (by
    rw [← LinearMap.det_comp, h1, LinearMap.det_id])
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℤ), Matrix.det_fin_two] at hdet
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  refine ⟨_, _, _, _, hdet, fun x i j => (hφ x _).trans (congrArg (H x + latticePoint ·) ?_)⟩
  rw [show ((i, j) : ℤ × ℤ) = i • (1, 0) + j • (0, 1) by simp, map_add, map_smul, map_smul]
  ext <;> simp [mul_comm]

/-- A lift has local degree one exactly when its integer matrix has determinant one. -/
theorem isOrientationPreservingAt_lift_iff {a b c d : ℤ} (hdet : IsUnit (a * d - b * c))
    (hH : ∀ x i j, H (x + latticePoint (i, j)) =
      H x + latticePoint (a * i + b * j, c * i + d * j)) (x : EuclideanSpace ℝ (Fin 2)) :
    IsOrientationPreservingAt (planeEquiv ∘ H ∘ planeEquiv.symm) x ↔ a * d - b * c = 1 := by
  let M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) !![(a : ℝ), b; c, d]
  have hM (x : ℝ × ℝ) : M x = (a * x.1 + b * x.2, c * x.1 + d * x.2) := by
    simp [M, Matrix.toLin_finTwoProd_apply]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planeEquiv : ℝ × ℝ →L[ℝ] _).comp (M.toContinuousLinearMap.comp (planeEquiv.symm : _ →L[ℝ] _))
  have hLd : L.det = ((a * d - b * c : ℤ) : ℝ) := by
    refine (LinearMap.det_conj M planeEquiv.toLinearEquiv).trans ?_
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]
    push_cast
    ring
  have hper (x : ℝ × ℝ) : ∃ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, H x - M x = H y - M y := by
    refine ⟨(Int.fract x.1, Int.fract x.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have hx : x = (Int.fract x.1, Int.fract x.2) + latticePoint (⌊x.1⌋, ⌊x.2⌋) :=
      Prod.ext (Int.fract_add_floor _).symm (Int.fract_add_floor _).symm
    conv_lhs => rw [hx, hH, map_add]
    rw [add_sub_add_comm, add_eq_left, sub_eq_zero, hM]
    simp [latticePoint]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun y : ℝ × ℝ => planeEquiv (H y - M y)) (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (planeEquiv.continuous.comp (H.continuous.sub M.toContinuousLinearMap.continuous)).continuousOn
  have h0 : L.det ≠ 0 := by
    rw [hLd, Int.cast_ne_zero]
    exact hdet.ne_zero
  rw [isOrientationPreservingAt_iff_det_pos_of_norm_sub_le (planeEquiv.continuous.comp
    (H.continuous.comp planeEquiv.symm.continuous)) (planeEquiv.injective.comp
      (H.injective.comp planeEquiv.symm.injective)) h0 (C := C) fun y => ?_, hLd, Int.cast_pos]
  · rcases Int.isUnit_iff.1 hdet with h | h <;> rw [h] <;> norm_num
  · obtain ⟨z, hz, hyz⟩ := hper (planeEquiv.symm y)
    refine (congrArg norm ((map_sub planeEquiv _ _).symm.trans (congrArg planeEquiv hyz))).trans_le
      (hC z hz)

/-- **Changes of parametrisation.**  A homeomorphism of the plane is a change of parametrisation
exactly when it fixes the origin and covers an orientation-preserving homeomorphism of the torus. -/
theorem isTorusChange_iff_homeomorphPreserves :
    IsTorusChange H ↔ H 0 = 0 ∧ ∃ h : FlatTorus 2 ≃ₜ FlatTorus 2,
      (FlatTorus.orientation 2).HomeomorphPreserves (FlatTorus.orientation 2) h ∧
        ∀ x, h (FlatTorus.proj !₂[x.1, x.2]) = FlatTorus.proj !₂[(H x).1, (H x).2] := by
  have hlift {h : FlatTorus 2 ≃ₜ FlatTorus 2} (hh : ∀ x, h (toTorus x) = toTorus (H x)) :
      (FlatTorus.orientation 2).HomeomorphPreserves (FlatTorus.orientation 2) h ↔
        ∀ x : FlatTorus 2, IsOrientationPreservingAt (planeEquiv ∘ H ∘ planeEquiv.symm)
          (extChartAt (𝓡 2) x x) :=
    homeomorphPreserves_iff_lift (planeEquiv.continuous.comp
      (H.continuous.comp planeEquiv.symm.continuous)) fun z => by
        refine (congrArg (fun z => h (FlatTorus.proj z)) (planeEquiv.apply_symm_apply z).symm).trans
          (hh _)
  constructor
  · intro hH
    have hs : Surjective toTorus := fun q =>
      let ⟨z, hz⟩ := FlatTorus.proj_surjective q
      ⟨planeEquiv.symm z, (congrArg FlatTorus.proj (planeEquiv.apply_symm_apply z)).trans hz⟩
    have hq := isCoveringMap_toTorus.isQuotientMap hs
    have key {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) :
        ∃ f : C(FlatTorus 2, FlatTorus 2), ∀ x, f (toTorus x) = toTorus (H x) := by
      let g : C(ℝ × ℝ, FlatTorus 2) := ⟨fun x => toTorus (H x), hq.continuous.comp H.continuous⟩
      have hf : FactorsThrough g toTorus := fun x y hxy => by
        obtain ⟨-, a, b, c, d, -, h⟩ := hH
        obtain ⟨p, rfl⟩ := toTorus_eq_iff.1 hxy
        exact toTorus_eq_iff.2 ⟨_, h x p.1 p.2⟩
      exact ⟨hq.lift (f := ⟨_, hq.continuous⟩) g hf,
        DFunLike.congr_fun (hq.lift_comp (f := ⟨_, hq.continuous⟩) g hf)⟩
    obtain ⟨f, hf⟩ := key hH
    obtain ⟨g, hg⟩ := key (isTorusChange_symm hH)
    let h : FlatTorus 2 ≃ₜ FlatTorus 2 :=
      { toFun := f
        invFun := g
        left_inv := hs.forall.2 fun x => by rw [hf, hg, H.symm_apply_apply]
        right_inv := hs.forall.2 fun x => by rw [hg, hf, H.apply_symm_apply] }
    obtain ⟨h0, a, b, c, d, hdet, hH⟩ := hH
    exact ⟨h0, h, (hlift (h := h) hf).2 fun x =>
      (isOrientationPreservingAt_lift_iff (hdet ▸ isUnit_one) hH _).2 hdet, hf⟩
  · rintro ⟨h0, h, ho, hh⟩
    obtain ⟨a, b, c, d, hdet, hH⟩ := exists_matrix_of_lift hh
    exact ⟨h0, a, b, c, d, (isOrientationPreservingAt_lift_iff hdet hH _).1 ((hlift hh).1 ho 0), hH⟩

/-- Every orientation-preserving homeomorphism of the torus that fixes the puncture is covered by a
change of parametrisation. -/
theorem exists_isTorusChange_homeomorphPreserves
    (ho : (FlatTorus.orientation 2).HomeomorphPreserves (FlatTorus.orientation 2) h)
    (h0 : h 0 = 0) : ∃ H, IsTorusChange H ∧
      ∀ x, h (FlatTorus.proj !₂[x.1, x.2]) = FlatTorus.proj !₂[(H x).1, (H x).2] := by
  obtain ⟨H, hH, hH0⟩ :=
    (isCoveringMap_toTorus.homeomorph_comp h).exists_homeomorph_of_simplyConnected
      isCoveringMap_toTorus 0 0 ((congrArg h toTorus_zero).trans (h0.trans toTorus_zero.symm))
  exact ⟨H, isTorusChange_iff_homeomorphPreserves.2 ⟨hH0, h, ho, fun x => (congrFun hH x).symm⟩,
    fun x => (congrFun hH x).symm⟩

end BorderedFloer.PuncturedTorus
