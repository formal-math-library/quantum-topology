/-
The coordinates of tubes around a knot, with scaled fibres.
-/
import Canon.Lemmas.BareCurves.Path.TubePoint
import Canon.Lemmas.BareCurves.ScaledTube
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# Tubes around a knot

Thin tubes around a knot have coordinates in which the cotangent bundle of three-space is that of
the standard tube.  The structure at the end of the path is multiplication by `i` in the coordinates
with scaled fibres.

## Main results

* `BareCurves.exists_isTubeRadius`: thin tubes.
* `BareCurves.IsTubeRadius.exists_chart`: the coordinates with scaled fibres.
* `BareCurves.isTubeStructure_of_eq`: the structure at the end of the path.
-/

open KnotContact Manifold Set
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {K : SpaceKnot} {N N' : ℝ → Space} {s δ : ℝ}

/-- There are tubes, and smaller radii serve as well. -/
theorem exists_isTubeRadius (hN : IsSpaceFrame K N N') :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, IsTubeRadius K N N' δ := by
  obtain ⟨δ₀, hδ₀, h1, h2, h3, h4, h5, h6, -⟩ := exists_tubePoint hN one_pos
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  have h : tubeDomain δ ⊆ {z | z 0 ≠ 0 ∧ |(z 1).re| < δ₀ ∧ |(z 2).re| < δ₀} := fun z hz =>
    ⟨hz.1, hz.2.1.trans hδ.2, hz.2.2.trans hδ.2⟩
  exact ⟨hδ.1, h1.mono h, h2.mono h, fun O hO => h3 O (hO.trans h), fun z hz v w => by
    simpa using h4 z (h hz) v w, fun z hz => h5 z (h hz), fun b hb z hz => h6 b hb z (h hz)⟩

theorem isOpen_tubeDomain (δ : ℝ) : IsOpen (tubeDomain δ) := by
  simp only [tubeDomain, ofPred_and]
  exact (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
    ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))

section Radius

variable (hδ : IsTubeRadius K N N' δ)
include hδ

/-- The coordinates with scaled fibres are smooth. -/
theorem IsTubeRadius.hasFDerivAt_scaledTube (s : ℝ) {z : Fin 3 → ℂ} (hz : z ∈ tubeDomain δ) :
    ContDiffAt ℝ ∞ (scaledTube K N N' s) z ∧ ∀ v, fderiv ℝ (scaledTube K N N' s) z v =
      ((fderiv ℝ (tubePoint K N N' 1) z v).1, s⁻¹ • (fderiv ℝ (tubePoint K N N' 1) z v).2) := by
  have h1 := hδ.contDiffOn.contDiffAt ((isOpen_tubeDomain δ).mem_nhds hz)
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  exact ⟨h1.fst.prodMk (h1.snd.const_smul _), fun v =>
    DFunLike.congr_fun (h2.fst.prodMk (h2.snd.const_smul s⁻¹)).fderiv v⟩

/-- The coordinates with scaled fibres, as a chart. -/
theorem IsTubeRadius.exists_chart (hs : 0 < s) : ∃ e : OpenPartialHomeomorph (Fin 3 → ℂ) Phase,
    e.source = tubeDomain δ ∧ e.target = scaledTube K N N' s '' tubeDomain δ ∧
      ⇑e = scaledTube K N N' s ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have h1 (p q : Phase) (h : (p.1, s⁻¹ • p.2) = (q.1, s⁻¹ • q.2)) : p = q := by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (smul_right_injective _ (inv_ne_zero hs.ne') h.2)
  have h2 : InjOn (scaledTube K N N' s) (tubeDomain δ) := fun z hz z' hz' h =>
    hδ.injOn hz hz' (h1 _ _ h)
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_of_injOn (I := 𝓘(ℝ, Fin 3 → ℂ)) (J := 𝓘(ℝ, Phase))
    (n := ∞) (isOpen_tubeDomain δ) h2 fun z hz => by
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ ?_
      · filter_upwards [(isOpen_tubeDomain δ).mem_nhds hz] with z' hz'
        exact (hδ.hasFDerivAt_scaledTube s hz').1.contMDiffAt
      · rw [mfderiv_eq_fderiv]
        have h3 : Function.Injective (fderiv ℝ (scaledTube K N N' s) z) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          by_contra hv0
          have h4 := tubeForm_pos (pow_pos (norm_pos_iff.2 hz.1) 2) one_pos hv0
          have h5 : fderiv ℝ (tubePoint K N N' 1) z v = 0 :=
            h1 _ _ (((hδ.hasFDerivAt_scaledTube s hz).2 v).symm.trans (hv.trans (by simp; rfl)))
          rw [one_mul, ← hδ.phaseForm_eq z hz, h5, phaseForm_apply, liouvillePairing] at h4
          simp at h4
        exact ⟨h3, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (fderiv ℝ (scaledTube K N N' s) z).toLinearMap) (by
            simp [Module.finrank_pi_fintype, Complex.finrank_real_complex])).1 h3⟩
  exact ⟨e, he.1, he.2.1, he.2.2.1, he.2.2.2.1.contDiffOn, he.2.2.2.2.contDiffOn⟩

end Radius

/-- The structure at the end of the path is that of a tube. -/
theorem isTubeStructure_of_eq {P : Phase → Phase →L[ℝ] Phase} {U V : Set Phase} (hs : 0 < s)
    (hδ : IsTubeRadius K N N' δ) (hU : U = tubePoint K N N' 1 '' tubeDomain δ)
    (hP : ∀ z ∈ tubeDomain δ, ∀ v, P (tubePoint K N N' 1 z)
      (fderiv ℝ (tubePoint K N N' 1) z v) = fderiv ℝ (tubePoint K N N' 1) z (Complex.I • v))
    {J : EndoField Phase Phase} (hJ : ∀ q ∈ V, (q.1, s • q.2) ∈ U ∧ ∀ v : Phase, (J q v : Phase) =
      ((P (q.1, s • q.2) (v.1, s • v.2)).1, s⁻¹ • (P (q.1, s • q.2) (v.1, s • v.2)).2)) :
    IsTubeStructure K N N' s δ J V := by
  intro q hq
  obtain ⟨h1, h2⟩ := hJ q hq
  rw [hU] at h1
  obtain ⟨z, hz, h3⟩ := h1
  have h4 (v : Fin 3 → ℂ) := (hδ.hasFDerivAt_scaledTube s hz).2 v
  refine ⟨z, hz, ?_, fun v => (h2 _).trans ?_⟩
  · simp [scaledTube, h3, hs.ne']
  · rw [h4, h4, ← hP z hz v, ← h3]
    simp [hs.ne']
    rfl

end BareCurves
