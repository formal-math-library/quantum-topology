import Canon.Geometry.Manifold.Corners.CriticalPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

open Set Manifold
open scoped ContDiff

noncomputable section

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace ConeCriticalExamples

/-- The differential of a linear function on the quadrant: if `f(x) = L x` for a continuous
linear functional `L` on `ℝ^m`, then in the identity chart `df_p = L` at every point `p` of
`ℝ^m_+`, boundary points included. -/
theorem mfderiv_eq_of_linear {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (f : EuclideanQuadrant m → ℝ) (hf : ∀ x, f x = L x.1) (p : EuclideanQuadrant m) :
    mfderiv (𝓠 m) 𝓘(ℝ, ℝ) f p = L := by
  obtain rfl : f = fun x => L x.1 := funext hf
  apply HasMFDerivAt.mfderiv
  refine ⟨(L.continuous.comp continuous_subtype_val).continuousAt, ?_⟩
  refine HasFDerivWithinAt.congr' (HasFDerivAt.hasFDerivWithinAt L.hasFDerivAt)
    (fun y hy => ?_) (mem_range_self p)
  show L ((𝓠 m) ((𝓠 m).symm y)) = L y
  rw [(𝓠 m).right_inv hy]

/-- The differential of a function read off a smooth function on `ℝ^m`: if `f(x) = G x` where `G`
has derivative `G' y` at every `y` of `ℝ^m`, then in the identity chart `df_p = G' p` at every
point `p` of `ℝ^m_+`, boundary points included. -/
theorem mfderiv_eq_of_hasFDerivAt {m : ℕ} (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hG : ∀ y, HasFDerivAt G (G' y) y) (f : EuclideanQuadrant m → ℝ) (hf : ∀ x, f x = G x.1)
    (p : EuclideanQuadrant m) :
    mfderiv (𝓠 m) 𝓘(ℝ, ℝ) f p = G' p.1 := by
  obtain rfl : f = fun x => G x.1 := funext hf
  apply HasMFDerivAt.mfderiv
  refine ⟨((hG p.1).continuousAt.comp continuous_subtype_val.continuousAt), ?_⟩
  refine HasFDerivWithinAt.congr' (HasFDerivAt.hasFDerivWithinAt (hG p.1))
    (fun y hy => ?_) (mem_range_self p)
  show G ((𝓠 m) ((𝓠 m).symm y)) = G y
  rw [(𝓠 m).right_inv hy]

/-- The Hessian of a function read off a smooth function on `ℝ^m`: if `f(x) = G x` where `G` has
derivative `G' y` at every `y`, and `G'` has derivative `G''` at `p`, then the Hessian of `f` at
`p`, read in the identity chart, is `G''`, at interior and boundary points alike. -/
theorem hessian_eq_of_hasFDerivAt {m : ℕ} (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hG : ∀ y, HasFDerivAt G (G' y) y) (f : EuclideanQuadrant m → ℝ) (hf : ∀ x, f x = G x.1)
    (p : EuclideanQuadrant m)
    (G'' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (hG' : HasFDerivAt G' G'' p.1) :
    hessian (𝓠 m) f p = G'' := by
  obtain rfl : f = fun x => G x.1 := funext hf
  have hw : EqOn (writtenInExtChartAt (𝓠 m) 𝓘(ℝ) p (fun x : EuclideanQuadrant m => G x.1)) G
      (range (𝓠 m)) := fun y hy => by
    show G ((𝓠 m) ((𝓠 m).symm y)) = G y
    rw [(𝓠 m).right_inv hy]
  have hd : EqOn (fderivWithin ℝ (writtenInExtChartAt (𝓠 m) 𝓘(ℝ) p
      (fun x : EuclideanQuadrant m => G x.1)) (range (𝓠 m))) G' (range (𝓠 m)) :=
    fun y hy => ((hG y).hasFDerivWithinAt.congr' hw hy).fderivWithin ((𝓠 m).uniqueDiffOn y hy)
  have hp : extChartAt (𝓠 m) p p ∈ range (𝓠 m) :=
    extChartAt_target_subset_range p (mem_extChartAt_target p)
  rw [hessian]
  exact (fderivWithin_congr' hd hp).trans
    (hG'.hasFDerivWithinAt.fderivWithin ((𝓠 m).uniqueDiffOn _ hp))

/-- At the corner `0` of `ℝ^m_+` every inward tangent vector has all its coordinates `≥ 0`: a
path that starts at the corner and stays in the quadrant has one-sided velocity in the quadrant. -/
theorem coord_nonneg_of_mem_inwardTangentCone {m : ℕ} (i : Fin m) :
    ∀ v ∈ inwardTangentCone (𝓠 m) (0 : EuclideanQuadrant m),
      0 ≤ EuclideanSpace.proj (𝕜 := ℝ) i v := by
  rintro v ⟨ε, hε, γ, hγ0, hγ, rfl⟩
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓠 m) γ (Icc 0 ε) 0 :=
    hγ.mdifferentiableOn (by simp) 0 ⟨le_rfl, hε.le⟩
  have h : HasFDerivWithinAt (fun t => (𝓠 m) (γ t))
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓠 m) γ (Icc 0 ε) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))
      (Icc 0 ε) 0 :=
    HasFDerivWithinAt.mono hd.hasMFDerivWithinAt.2 (fun t ht => ⟨ht, mem_range_self t⟩)
  have h2 := HasFDerivWithinAt.hasDerivWithinAt
    (HasFDerivAt.comp_hasFDerivWithinAt (0 : ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt h)
  have hmin : IsLocalMinOn ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun t => (𝓠 m) (γ t))
      (Icc 0 ε) 0 := by
    refine IsMinOn.localize (isMinOn_iff.2 fun t _ => ?_)
    show EuclideanSpace.proj (𝕜 := ℝ) i ((𝓠 m) (γ 0)) ≤
      EuclideanSpace.proj (𝕜 := ℝ) i ((𝓠 m) (γ t))
    rw [hγ0]
    exact (γ t).2 i
  have hy : ε ∈ posTangentConeAt (Icc 0 ε) (0 : ℝ) :=
    mem_posTangentConeAt_of_segment_subset (by simp only [zero_add, segment_eq_Icc hε.le,
      subset_refl])
  have key : 0 ≤ ε * EuclideanSpace.proj (𝕜 := ℝ) i
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓠 m) γ (Icc 0 ε) 0 (1 : ℝ)) :=
    IsLocalMinOn.hasFDerivWithinAt_nonneg hmin (HasDerivWithinAt.hasFDerivWithinAt h2) hy
  nlinarith

/-- Every basis vector `e_i` is an inward tangent vector at the corner `0` of `ℝ^m_+`: it is the
velocity at `0` of the path `t ↦ t e_i`, `t ∈ [0, 1]`, which stays in the quadrant. -/
theorem single_mem_inwardTangentCone {m : ℕ} (i : Fin m) :
    (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin m)) ∈
      inwardTangentCone (𝓠 m) (0 : EuclideanQuadrant m) := by
  set e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, t • e ∈ range (𝓠 m) := fun t ht =>
    ⟨⟨t • e, fun j => by
      by_cases hj : j = i <;> simp [e, hj, ht.1]⟩, rfl⟩
  refine ⟨1, one_pos, fun t => (𝓠 m).symm (t • e), ?_, ?_, ?_⟩
  · simp only [zero_smul]
    rw [show (0 : EuclideanSpace ℝ (Fin m)) = (𝓠 m) 0 from rfl, ModelWithCorners.left_inv]
  · have hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓠 m) ∞ ((𝓠 m).symm ∘ fun t : ℝ => t • e) (Icc 0 1) :=
      ContMDiffOn.comp (t := range (𝓠 m)) (𝓠 m).contMDiffOn_symm
        (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => t • e)).contMDiffOn
        (fun t ht => hrange t ht)
    exact hs
  · have h1 : HasFDerivWithinAt (fun t : ℝ => (𝓠 m) ((𝓠 m).symm (t • e)))
        (ContinuousLinearMap.toSpanSingleton ℝ e) (Icc 0 1) 0 :=
      HasFDerivWithinAt.congr'
        (HasFDerivAt.hasFDerivWithinAt (ContinuousLinearMap.toSpanSingleton ℝ e).hasFDerivAt)
        (fun t ht => (𝓠 m).right_inv (hrange t ht)) ⟨le_rfl, zero_le_one⟩
    have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓠 m) (fun t : ℝ => (𝓠 m).symm (t • e)) (Icc 0 1) 0
        (ContinuousLinearMap.toSpanSingleton ℝ e) :=
      ⟨((𝓠 m).continuous_symm.comp (continuous_id.smul continuous_const)).continuousWithinAt,
        HasFDerivWithinAt.mono h1 fun _ ht => ht.1⟩
    rw [HasMFDerivWithinAt.mfderivWithin hD ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2
      (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩))]
    exact one_smul ℝ e

/-- On the half-line `ℝ₊ = [0, ∞)`, the corner `0` is a `(-)`-critical point of `f(x) = -x`:
`df_0 = (v ↦ -v)` sends the inward cone `C_0 = [0, ∞)` into `(-∞, 0]`. Here `df_0 ≠ 0`; `f`
attains its maximum over `ℝ₊` at the boundary point `0`.
Catalogue: qt-def-critical-point-of-a-smooth-function. -/
theorem isMinusCriticalPoint_neg_coord_halfLine :
    IsMinusCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => -(x.1 0)) 0 := by
  intro v hv
  rw [mfderiv_eq_of_linear (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    (fun x : EuclideanQuadrant 1 => -(x.1 0)) (fun x => rfl)]
  show -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v) ≤ 0
  exact neg_nonpos.2 (coord_nonneg_of_mem_inwardTangentCone 0 v hv)

/-- Near miss: the corner `0` of `ℝ₊` is not a `(+)`-critical point of `f(x) = -x`, since
`df_0` sends the inward vector `e₁` to `-1 < 0`.
Catalogue: qt-def-critical-point-of-a-smooth-function. -/
theorem not_isPlusCriticalPoint_neg_coord_halfLine :
    ¬IsPlusCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => -(x.1 0)) 0 := fun h => by
  have h1 := h _ (single_mem_inwardTangentCone 0)
  rw [mfderiv_eq_of_linear (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    (fun x : EuclideanQuadrant 1 => -(x.1 0)) (fun x => rfl)] at h1
  have h2 : (0 : ℝ) ≤
      -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 (1 : ℝ))) := h1
  simp at h2
  linarith

/-- The corner `0` of `ℝ₊` is a critical point of `f(x) = -x` in the sense of the inward cone
(`df_0(C_0) = (-∞, 0]` is not all of `ℝ`), although `df_0 ≠ 0`.
Catalogue: qt-def-critical-point-of-a-smooth-function. -/
theorem isConeCriticalPoint_neg_coord_halfLine :
    IsConeCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => -(x.1 0)) 0 := fun h => by
  obtain ⟨v, hv, hv'⟩ := h 1
  have := isMinusCriticalPoint_neg_coord_halfLine v hv
  rw [hv'] at this
  norm_num at this

/-- The corner `0` of the half-line is a critical point of the coordinate `f(x) = x`, though
`df_0 ≠ 0`.
Catalogue: qt-def-morse-function-2. -/
theorem isConeCriticalPoint_coord_halfLine :
    IsConeCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => x.1 0) 0 ∧
      mfderiv (𝓠 1) 𝓘(ℝ, ℝ) (fun x : EuclideanQuadrant 1 => x.1 0) 0 ≠ 0 := by
  have hmf := mfderiv_eq_of_linear (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    (fun x : EuclideanQuadrant 1 => x.1 0) (fun x => rfl) 0
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v, hv, hv'⟩ := h (-1)
    rw [hmf] at hv'
    have h2 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v = -1 := hv'
    have h3 : 0 ≤ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v :=
      coord_nonneg_of_mem_inwardTangentCone 0 v hv
    linarith
  · have h1 := DFunLike.congr_fun (hmf.symm.trans h) (EuclideanSpace.single 0 1)
    have h2 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 (1 : ℝ)) = 0 :=
      h1
    simp at h2

/-- The square of an affine function `y ↦ L y - a` on `ℝ^m` has derivative
`2 (L y - a) L` at every point `y` (written as the sum of the two product-rule terms). -/
theorem hasFDerivAt_sq_affine {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y => (L y - a) * (L y - a)) ((L y - a) • L + (L y - a) • L) y :=
  (L.hasFDerivAt.sub_const a).mul (L.hasFDerivAt.sub_const a)

/-- The derivative `y ↦ 2 (L y - a) L` of the square of an affine function has itself the
constant derivative `2 L ⊗ L`, the second derivative `(v, w) ↦ 2 L v L w`. -/
theorem hasFDerivAt_deriv_sq_affine {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y => (L y - a) • L + (L y - a) • L) (L.smulRight L + L.smulRight L) y :=
  ((L.hasFDerivAt.sub_const a).smul_const L).add ((L.hasFDerivAt.sub_const a).smul_const L)

/-- The critical points of `f(x) = (x - 1)²` on `ℝ₊`: the corner `0` is `(-)`-critical, hence
critical, although `df_0 ≠ 0` (`f` decreases inwards); the point `1` is critical, with Hessian
`H(e₁, e₁) = 2` there.
Catalogue: qt-def-morse-function-2. -/
theorem criticalPoints_sq_sub_one_halfLine :
    IsMinusCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) 0 ∧
      IsConeCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) 0 ∧
      mfderiv (𝓠 1) 𝓘(ℝ, ℝ) (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) 0 ≠ 0 ∧
      ∃ p : EuclideanQuadrant 1, p.1 0 = 1 ∧
        IsConeCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) p ∧
        hessian (𝓠 1) (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) p
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 2 := by
  have hf : ∀ x : EuclideanQuadrant 1, (x.1 0 - 1) ^ 2 =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x.1 - 1) *
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) x.1 - 1) := fun x => sq _
  have hmf := fun p => mfderiv_eq_of_hasFDerivAt _ _
    (hasFDerivAt_sq_affine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 1)
    (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) hf p
  have hL1 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) = 1 := by simp
  have hminus : IsMinusCriticalPoint (𝓠 1) (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) 0 := by
    intro v hv
    rw [hmf 0]
    have h3 : 0 ≤ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v :=
      coord_nonneg_of_mem_inwardTangentCone 0 v hv
    show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) 0 - 1) *
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) 0 - 1) *
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v ≤ 0
    rw [map_zero]
    linarith
  refine ⟨hminus, fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨v, hv, hv'⟩ := h 1
    have := hminus v hv
    rw [hv'] at this
    norm_num at this
  · have h1 := DFunLike.congr_fun ((hmf 0).symm.trans h) (EuclideanSpace.single 0 1)
    have h2 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) 0 - 1) *
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) 0 - 1) *
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) = 0 := h1
    rw [map_zero, hL1] at h2
    norm_num at h2
  · refine ⟨⟨EuclideanSpace.single 0 1, fun i => by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp⟩, by simp, fun h => ?_, ?_⟩
    · obtain ⟨v, -, hv'⟩ := h 1
      rw [hmf] at hv'
      have h2 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) - 1) *
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v +
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) - 1) *
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) v = 1 := hv'
      rw [hL1] at h2
      norm_num at h2
    · rw [hessian_eq_of_hasFDerivAt _ _
        (hasFDerivAt_sq_affine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 1)
        (fun x : EuclideanQuadrant 1 => (x.1 0 - 1) ^ 2) hf _ _
        (hasFDerivAt_deriv_sq_affine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) 1 _)]
      show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) *
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) +
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) *
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (EuclideanSpace.single 0 1) = 2
      rw [hL1]
      norm_num

end ConeCriticalExamples
