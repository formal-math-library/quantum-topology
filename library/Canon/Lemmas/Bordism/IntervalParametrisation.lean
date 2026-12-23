import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Lemmas.Bordism.UnitSquareOrientation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Orientation preserving parametrisations of an interval of the black boundary

Two diffeomorphisms from `[0, 1]` onto one interval of the black boundary of a coloured
open-closed cobordism that both preserve the orientation, for the orientation that the surface
induces on its boundary, have the same end points: the change of parameter between them is a
continuous injective map of `[0, 1]` onto itself whose derivative is positive at a time where
the two velocities are compared with the orientation of the surface, so it is increasing.

* `OpenClosedCobordism.mfderivWithin_ne_zero_of_inverse`: a smooth map on `[0, 1]` with a
  smooth inverse on its image has nowhere vanishing velocity.
* `OpenClosedCobordism.endpoints_eq_of_parametrisations`: the end points are the same.
-/

open Set Topology Manifold Module
open scoped ContDiff

noncomputable section

namespace OpenClosedCobordism

universe u v

variable {S : Type v}

/-- A nonzero vector `v` of the plane is the second vector of a basis whose first vector has a
negative coordinate of index `i`. -/
theorem exists_basis_of_ne_zero (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) (i : Fin 2) :
    ∃ e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), e 0 i < 0 ∧ e 1 = v := by
  obtain ⟨n, hn, hdet⟩ : ∃ n : EuclideanSpace ℝ (Fin 2), n i < 0 ∧ n 0 * v 1 - v 0 * n 1 ≠ 0 := by
    have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext j
      fin_cases j
      · exact h.1
      · exact h.2
    fin_cases i
    · by_cases h1 : v 1 = 0
      · refine ⟨WithLp.toLp 2 ![-1, 1], by simp, ?_⟩
        have h0 : v 0 ≠ 0 := hv'.resolve_right (not_not.2 h1)
        simpa [h1] using h0
      · exact ⟨WithLp.toLp 2 ![-1, 0], by simp, by simpa using h1⟩
    · by_cases h0 : v 0 = 0
      · refine ⟨WithLp.toLp 2 ![1, -1], by simp, ?_⟩
        have h1 : v 1 ≠ 0 := hv'.resolve_left (not_not.2 h0)
        simpa [h0] using h1
      · exact ⟨WithLp.toLp 2 ![0, -1], by simp, by simpa using h0⟩
  have hu : IsUnit (ColouredUnitSquare.stdBasis.det ![n, v]) := by
    rw [ColouredUnitSquare.det_stdBasis]
    exact isUnit_iff_ne_zero.2 (by simpa using hdet)
  obtain ⟨hli, hsp⟩ := ColouredUnitSquare.stdBasis.is_basis_iff_det.2 hu
  refine ⟨Basis.mk hli hsp.ge, ?_, ?_⟩
  · rw [Basis.mk_apply]
    exact hn
  · rw [Basis.mk_apply]
    rfl

/-- A nonzero vector `v` of the plane is the second vector of a basis whose first vector has a
negative coordinate and whose determinant has the sign opposite to a given sign `s`. -/
theorem exists_basis_det_neg (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ∃ e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), (e 0 0 < 0 ∨ e 0 1 < 0) ∧ e 1 = v ∧
      s * (e 0 0 * e 1 1 - e 1 0 * e 0 1) < 0 := by
  obtain ⟨n, hn, hdet⟩ : ∃ n : EuclideanSpace ℝ (Fin 2), (n 0 < 0 ∨ n 1 < 0) ∧
      n 0 * v 1 - v 0 * n 1 = -s := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (by
        ext j
        fin_cases j
        · exact h0
        · exact h1)
      refine ⟨WithLp.toLp 2 ![-s / v 1, -1], Or.inr (by simp), ?_⟩
      simp [h0]
      field_simp
    · refine ⟨WithLp.toLp 2 ![-1, (s - v 1) / v 0], Or.inl (by simp), ?_⟩
      simp
      field_simp
      ring
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs2
  have hu : IsUnit (ColouredUnitSquare.stdBasis.det ![n, v]) := by
    rw [ColouredUnitSquare.det_stdBasis]
    exact isUnit_iff_ne_zero.2 (by simpa [hdet] using hs0)
  obtain ⟨hli, hsp⟩ := ColouredUnitSquare.stdBasis.is_basis_iff_det.2 hu
  refine ⟨Basis.mk hli hsp.ge, ?_, ?_, ?_⟩
  · rw [Basis.mk_apply]
    exact hn
  · rw [Basis.mk_apply]
    rfl
  · rw [Basis.mk_apply, Basis.mk_apply]
    show s * (n 0 * v 1 - v 0 * n 1) < 0
    rw [hdet]
    linarith

/-- At a point of the black boundary one of the two coordinates of the chart vanishes. -/
theorem exists_extChartAt_eq_zero (C : OpenClosedCobordism.{u} S) {x : C.carrier}
    (hx : x ∈ C.faces.face 0) :
    ∃ i, extChartAt (modelWithCornersEuclideanQuadrant 2) x x i = 0 := by
  have hb : x ∈ (modelWithCornersEuclideanQuadrant 2).boundary C.carrier := by
    rw [← C.faces.iUnion_face]
    exact mem_iUnion.2 ⟨0, hx⟩
  have hr : extChartAt (modelWithCornersEuclideanQuadrant 2) x x ∈
      {y : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 ≤ y i} := by
    have h := extChartAt_target_subset_range (I := modelWithCornersEuclideanQuadrant 2) x
      ((extChartAt (modelWithCornersEuclideanQuadrant 2) x).map_source
        (mem_extChartAt_source (I := modelWithCornersEuclideanQuadrant 2) x))
    change _ ∈ range (Subtype.val : EuclideanQuadrant 2 → _) at h
    rwa [range_euclideanQuadrant] at h
  by_contra hne
  push Not at hne
  have hint : (modelWithCornersEuclideanQuadrant 2).IsInteriorPoint x := by
    rw [ModelWithCorners.IsInteriorPoint]
    change _ ∈ interior (range (Subtype.val : EuclideanQuadrant 2 → _))
    rw [range_euclideanQuadrant, interior_euclideanQuadrant]
    exact fun i => lt_of_le_of_ne (hr i) (Ne.symm (hne i))
  exact ((modelWithCornersEuclideanQuadrant 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hint hb

/-- If, at a point of the black boundary, an outward vector followed by `v` is always a
positive basis, and an outward vector followed by `c • v` is always a positive basis, then
`c` is positive. -/
theorem pos_of_orientation_eq {C : OpenClosedCobordism.{u} S} {x x' : C.carrier} (hxx : x = x')
    (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (H : ∀ e : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) x),
      EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x x) (e 0) →
        e 1 = v → e.orientation = C.orientation.toFun x)
    (H' : ∀ e : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) x'),
      EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x' x')
          (e 0) →
        e 1 = c • v → e.orientation = C.orientation.toFun x')
    (hv : v ≠ 0) (hc : c ≠ 0)
    (hbd : ∃ i, extChartAt (modelWithCornersEuclideanQuadrant 2) x x i = 0) : 0 < c := by
  subst hxx
  obtain ⟨i, hi⟩ := hbd
  obtain ⟨e, hei, he1⟩ :
      ∃ e : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) x),
        EuclideanQuadrant.IsOutward (extChartAt (modelWithCornersEuclideanQuadrant 2) x x)
          (e 0) ∧ e 1 = v := by
    obtain ⟨e, hei, he1⟩ := exists_basis_of_ne_zero v hv i
    exact ⟨e, ⟨i, hi, hei⟩, he1⟩
  let w : Fin 2 → ℝˣ := ![1, Units.mk0 c hc]
  have h0 : (e.unitsSMul w) 0 = e 0 := by
    rw [Basis.unitsSMul_apply]
    exact one_smul ℝˣ (e 0)
  have h1 : (e.unitsSMul w) 1 = c • v := by
    rw [Basis.unitsSMul_apply, he1]
    rfl
  have h2 := H' (e.unitsSMul w) (by rw [h0]; exact hei) h1
  rw [Basis.orientation_unitsSMul, H e hei he1, units_smul_eq_self_iff] at h2
  simpa [w, Fin.prod_univ_two] using h2

section Parametrisation

variable {C : OpenClosedCobordism.{u} S} {I : Set C.carrier} {φ : ℝ → C.carrier}
  {ψ : C.carrier → ℝ}

/-- A smooth map on `[0, 1]` with a smooth inverse on its image has nowhere vanishing
velocity. -/
theorem mfderivWithin_ne_zero_of_inverse
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞ φ (Icc 0 1))
    (hφI : φ '' Icc 0 1 = I)
    (hψ : ContMDiffOn (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ ψ I)
    (hψφ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (φ t) = t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
  have hmaps : Icc (0 : ℝ) 1 ⊆ φ ⁻¹' I := fun r hr => hφI ▸ mem_image_of_mem φ hr
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ψ ∘ φ) (Icc 0 1) t =
      (mfderivWithin (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ψ I (φ t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) t) :=
    mfderivWithin_comp t ((hψ (φ t) (hmaps ht)).mdifferentiableWithinAt (by simp))
      ((hφ t ht).mdifferentiableWithinAt (by simp)) hmaps hU
  have h2 : fderivWithin ℝ (ψ ∘ φ) (Icc 0 1) t = ContinuousLinearMap.id ℝ ℝ :=
    (fderivWithin_congr (f₁ := ψ ∘ φ) (f := id) (fun r hr => hψφ r hr) (hψφ t ht)).trans
      (fderivWithin_id (uniqueDiffOn_Icc zero_lt_one t ht))
  have h3 : ContinuousLinearMap.id ℝ ℝ =
      (mfderivWithin (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ψ I (φ t)).comp
        (mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) t) :=
    h2.symm.trans (mfderivWithin_eq_fderivWithin.symm.trans h1)
  intro h0
  have h4 : (1 : ℝ) = mfderivWithin (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ψ I (φ t)
      (mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) t (1 : ℝ)) :=
    congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h3
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (h4.trans
    ((congrArg (mfderivWithin (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ψ I (φ t)) h0).trans
      (map_zero _)))

/-- Two orientation preserving diffeomorphisms from `[0, 1]` onto one interval of the black
boundary have the same end points: the change of parameter between them is a continuous
injective map of `[0, 1]` onto itself, which cannot be decreasing, as its derivative is
positive where the two velocities are compared with the orientation of the surface. -/
theorem endpoints_eq_of_parametrisations (hI : I ⊆ C.faces.face 0) {φ' : ℝ → C.carrier}
    {ψ' : C.carrier → ℝ}
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞ φ (Icc 0 1))
    (hφI : φ '' Icc 0 1 = I)
    (hψ : ContMDiffOn (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ ψ I)
    (hψφ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (φ t) = t)
    (ho : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ e : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) (φ t)),
        EuclideanQuadrant.IsOutward
            (extChartAt (modelWithCornersEuclideanQuadrant 2) (φ t) (φ t)) (e 0) →
          e 1 = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) t
            (1 : ℝ) →
          e.orientation = C.orientation.toFun (φ t))
    (hφ' : ContMDiffOn 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) ∞ φ' (Icc 0 1))
    (hφ'I : φ' '' Icc 0 1 = I)
    (hψ' : ContMDiffOn (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ) ∞ ψ' I)
    (hψ'φ' : ∀ t ∈ Icc (0 : ℝ) 1, ψ' (φ' t) = t)
    (ho' : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ e : Basis (Fin 2) ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2) (φ' t)),
        EuclideanQuadrant.IsOutward
            (extChartAt (modelWithCornersEuclideanQuadrant 2) (φ' t) (φ' t)) (e 0) →
          e 1 = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ' (Icc 0 1) t
            (1 : ℝ) →
          e.orientation = C.orientation.toFun (φ' t)) :
    φ' 0 = φ 0 ∧ φ' 1 = φ 1 := by
  set h : ℝ → ℝ := ψ ∘ φ' with hh
  have hmaps' : Icc (0 : ℝ) 1 ⊆ φ' ⁻¹' I := fun r hr => hφ'I ▸ mem_image_of_mem φ' hr
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Icc (0 : ℝ) 1 ∧ φ (h t) = φ' t := by
    intro t ht
    have hmem : φ' t ∈ φ '' Icc 0 1 := hφI.symm ▸ hmaps' ht
    obtain ⟨s, hs, hst⟩ := hmem
    have hts : h t = s := by
      show ψ (φ' t) = s
      rw [← hst, hψφ s hs]
    rw [hts]
    exact ⟨hs, hst⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ h (Icc 0 1) := hψ.comp hφ' hmaps'
  have hinj : InjOn h (Icc 0 1) := by
    intro t₁ h₁ t₂ h₂ e
    have e' : φ' t₁ = φ' t₂ := by rw [← (hA t₁ h₁).2, ← (hA t₂ h₂).2, e]
    rw [← hψ'φ' t₁ h₁, ← hψ'φ' t₂ h₂, e']
  have hsurj : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, h t = s := by
    intro s hs
    have hmem : φ s ∈ φ' '' Icc 0 1 := hφ'I.symm ▸ (hφI ▸ mem_image_of_mem φ hs)
    obtain ⟨t, ht, hts⟩ := hmem
    exact ⟨t, ht, by
      show ψ (φ' t) = s
      rw [hts, hψφ s hs]⟩
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases hsmooth.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hinj with hmono | hanti
  · have e0 : h 0 = 0 := by
      obtain ⟨t₀, ht₀, e⟩ := hsurj 0 h0mem
      exact le_antisymm ((hmono.monotoneOn h0mem ht₀ ht₀.1).trans e.le) (hA 0 h0mem).1.1
    have e1 : h 1 = 1 := by
      obtain ⟨t₁, ht₁, e⟩ := hsurj 1 h1mem
      exact le_antisymm (hA 1 h1mem).1.2 (e.ge.trans (hmono.monotoneOn ht₁ h1mem ht₁.2))
    exact ⟨by rw [← (hA 0 h0mem).2, e0], by rw [← (hA 1 h1mem).2, e1]⟩
  · exfalso
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have htI := Ioo_subset_Icc_self ht
    have hs : h (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (hA 1 h1mem).1.1 (hanti htI h1mem ht.2),
        lt_of_lt_of_le (hanti h0mem htI ht.1) (hA 0 h0mem).1.2⟩
    have hsI := Ioo_subset_Icc_self hs
    have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) (1 / 2 : ℝ) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one _ htI)
    set c : ℝ := derivWithin h (Icc 0 1) (1 / 2) with hc_def
    set v : EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ)
      (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) (h (1 / 2)) (1 : ℝ) with hv_def
    have hw : mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ' (Icc 0 1)
        (1 / 2) (1 : ℝ) = c • v := by
      have e1 : mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ' (Icc 0 1)
          (1 / 2) = mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) (φ ∘ h)
            (Icc 0 1) (1 / 2) :=
        mfderivWithin_congr (fun r hr => ((hA r hr).2).symm) ((hA _ htI).2).symm
      have e2 : mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) (φ ∘ h)
          (Icc 0 1) (1 / 2) =
          (mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1)
            (h (1 / 2))).comp (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h (Icc 0 1) (1 / 2)) :=
        mfderivWithin_comp _ ((hφ _ hsI).mdifferentiableWithinAt (by simp))
          ((hsmooth _ htI).mdifferentiableWithinAt (by simp)) (fun r hr => (hA r hr).1) hU
      have e3 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h (Icc 0 1) (1 / 2) (1 : ℝ) = c • (1 : ℝ) := by
        rw [mfderivWithin_eq_fderivWithin, smul_eq_mul, mul_one]
        rfl
      have e4 : mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ' (Icc 0 1)
          (1 / 2) (1 : ℝ) =
          mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1) (h (1 / 2))
            (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h (Icc 0 1) (1 / 2) (1 : ℝ)) :=
        congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (e1.trans e2)
      exact e4.trans ((congrArg (mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ
        (Icc 0 1) (h (1 / 2))) e3).trans
          ((mfderivWithin 𝓘(ℝ, ℝ) (modelWithCornersEuclideanQuadrant 2) φ (Icc 0 1)
            (h (1 / 2))).map_smul c (1 : ℝ)))
    have hcle : c ≤ 0 := hanti.antitoneOn.derivWithin_nonpos
    have hw0 := mfderivWithin_ne_zero_of_inverse hφ' hφ'I hψ' hψ'φ' htI
    have hv0 : v ≠ 0 := mfderivWithin_ne_zero_of_inverse hφ hφI hψ hψφ hsI
    have hc0 : c ≠ 0 := by
      rintro e
      rw [hw, e, zero_smul] at hw0
      exact hw0 rfl
    have hpos : 0 < c := pos_of_orientation_eq (hA _ htI).2 v c
      (fun e hout he => ho _ hs e hout he) (fun e hout he => ho' _ ht e hout (he.trans hw.symm))
      hv0 hc0 (exists_extChartAt_eq_zero C (hI (hφI ▸ mem_image_of_mem φ hsI)))
    exact absurd hpos (not_lt.2 hcle)

end Parametrisation

end OpenClosedCobordism
