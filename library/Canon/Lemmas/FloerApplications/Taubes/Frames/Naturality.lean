/-
The linearised equation of a holomorphic curve in arbitrary coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Canon.Lemmas.EmbeddedContact.Local.Coordinates

/-!
# The linearised equation in coordinates

The linearised Cauchy–Riemann equation of a holomorphic curve is defined in a chart of the
manifold.  Where the curve is holomorphic it has the same form in all coordinates.

## Main results

* `FarFloer.Taubes.linearisedEquation_eq`: the linearised equation in coordinates.
-/

universe u

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

section Flat

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The linearised equation under a map that carries the structure `K` to the structure `N`: the
terms with second derivatives cancel where the curve with the differential `a`, `b` is
holomorphic. -/
private theorem fderiv_fderiv_add {Θ : V → W} {K : V → V →L[ℝ] V} {N : W → W →L[ℝ] W} {p : V}
    (hΘ : ContDiffAt ℝ ∞ Θ p) (hK : DifferentiableAt ℝ K p) (hN : DifferentiableAt ℝ N (Θ p))
    (h : ∀ᶠ q in 𝓝 p, ∀ w, N (Θ q) (fderiv ℝ Θ q w) = fderiv ℝ Θ q (K q w)) {a b : V}
    (hab : a + K p b = 0) (x : V) :
    fderiv ℝ (fderiv ℝ Θ) p a x + N (Θ p) (fderiv ℝ (fderiv ℝ Θ) p b x) +
      fderiv ℝ N (Θ p) (fderiv ℝ Θ p x) (fderiv ℝ Θ p b) = fderiv ℝ Θ p (fderiv ℝ K p x b) := by
  have hs : IsSymmSndFDerivAt ℝ Θ p := hΘ.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have hd : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) p) p :=
    ((hΘ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hN.hasFDerivAt.comp p (hΘ.differentiableAt (by simp)).hasFDerivAt).clm_apply
    (hd.clm_apply (hasFDerivAt_const b p))
  have h2 := hd.clm_apply (hK.hasFDerivAt.clm_apply (hasFDerivAt_const b p))
  have h3 := congrArg (fun L => L x)
    (h1.unique (h2.congr_of_eventuallyEq (h.mono fun q hq => hq b)))
  have h4 : a = -K p b := eq_neg_of_add_eq_zero_left hab
  simp at h3
  rw [hs.eq b x, hs.eq a x, h4, map_neg, add_assoc, h3]
  abel

end Flat

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {z : v.Domain}

section Coordinates

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : V → ℝ} {Ψ : V → M}
  {K : V → V →L[ℝ] V} {w ξ : v.Domain → V}

/-- The differential in a chart. -/
theorem eventually_fderiv_extChartAt_eq {p : V} (ha : ContDiffAt ℝ ∞ a p)
    (hΨ : ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ Ψ p) :
    ContDiffAt ℝ ∞ (fun q => (a q, extChartAt (𝓡 3) (Ψ p) (Ψ q))) p ∧
      ∀ᶠ q in 𝓝 p, Ψ q ∈ (extChartAt (𝓡 3) (Ψ p)).source ∧ ∀ x : V,
        fderiv ℝ (fun q => (a q, extChartAt (𝓡 3) (Ψ p) (Ψ q))) q x =
          (fderiv ℝ a q x, tangentCoordChange (𝓡 3) (Ψ q) (Ψ p) (Ψ q) (modelDeriv Ψ q x)) := by
  refine ⟨ha.prodMk ((contMDiffAt_extChartAt.comp p hΨ).contDiffAt), ?_⟩
  filter_upwards [(ha.of_le (m := 1) (by simp)).eventually (by simp),
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hΨ.of_le (m := 1) (by simp)),
    hΨ.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 3) (Ψ p))] with q h1 h2 h3
  refine ⟨h3, fun x => ?_⟩
  rw [extChartAt_source] at h3
  have h4 := hasMFDerivAt_extChartAt (I := 𝓡 3) h3
  rw [mfderiv_chartAt_eq_tangentCoordChange h3] at h4
  have h5 := (h1.differentiableAt (by simp)).hasFDerivAt.prodMk (hasMFDerivAt_iff_hasFDerivAt.1
    (h4.comp q (h2.mdifferentiableAt (by simp)).hasMFDerivAt))
  exact congrArg (fun L => L x) h5.fderiv

/-- **The linearised equation in coordinates.**  The map `(a, Ψ)` of a normed space to the
symplectisation carries the structure `K` to that of the symplectisation, the curve to `w`, and the
section to `ξ`. -/
theorem linearisedEquation_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {η : v.Domain → ℝ × Space} (ha : ContDiffAt ℝ ∞ a (w z))
    (hΨ : ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ Ψ (w z)) (hK : DifferentiableAt ℝ K (w z))
    (hc : ∀ᶠ q in 𝓝 (w z), ∀ x, complexStructure α J (Ψ q) (fderiv ℝ a q x, modelDeriv Ψ q x) =
      (fderiv ℝ a q (K q x), modelDeriv Ψ q (K q x)))
    (hv : ∀ᶠ y in 𝓝 z, v.map y = (a (w y), Ψ (w y)))
    (hη : ∀ᶠ y in 𝓝 z, η y = (fderiv ℝ a (w y) (ξ y), modelDeriv Ψ (w y) (ξ y)))
    {dw dξ : ℂ →L[ℝ] V} (hw : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w z dw)
    (hξ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ξ z dξ) (hol : ∀ h, dw h + K (w z) (dw (I * h)) = 0)
    (h : ℂ) :
    linearisedEquation α J v η z h =
      (fderiv ℝ a (w z) (dξ h + K (w z) (dξ (I * h)) + fderiv ℝ K (w z) (ξ z) (dw (I * h))),
        modelDeriv Ψ (w z)
          (dξ h + K (w z) (dξ (I * h)) + fderiv ℝ K (w z) (ξ z) (dw (I * h)))) := by
  obtain ⟨hΘ, hD⟩ := eventually_fderiv_extChartAt_eq ha hΨ
  set Θ : V → ℝ × Space := fun q => (a q, extChartAt (𝓡 3) (Ψ (w z)) (Ψ q)) with hΘdef
  have hx : Ψ (w z) ∈ (extChartAt (𝓡 3) (Ψ (w z))).source := mem_extChartAt_source _
  have hvz : (v.map z).2 = Ψ (w z) := congrArg Prod.snd hv.self_of_nhds
  have hN : DifferentiableAt ℝ (structureInChart α J (Ψ (w z))) (Θ (w z)).2 :=
    ((contDiffOn_structureInChart hα hJ _).contDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 3) _)).differentiableAt (by simp)
  have hΘz (x : V) : fderiv ℝ Θ (w z) x = (fderiv ℝ a (w z) x, modelDeriv Ψ (w z) x) :=
    (hD.self_of_nhds.2 x).trans (Prod.ext rfl (tangentCoordChange_self hx))
  have hN' := hN.hasFDerivAt.comp (Θ (w z)) hasFDerivAt_snd
  have hΘN : ∀ᶠ q in 𝓝 (w z), ∀ x, structureInChart α J (Ψ (w z)) (Θ q).2 (fderiv ℝ Θ q x) =
      fderiv ℝ Θ q (K q x) := by
    filter_upwards [hD, hc] with q h1 h2 x
    rw [h1.2, h1.2]
    exact (structureInChart_extChartAt h1.1 (fderiv ℝ a q x, modelDeriv Ψ q x)).trans
      (congrArg (Prod.map id (tangentCoordChange (𝓡 3) (Ψ q) (Ψ (w z)) (Ψ q))) (h2 x))
  have key := fderiv_fderiv_add hΘ hK hN'.differentiableAt hΘN (hol h) (ξ z)
  rw [hN'.fderiv] at key
  -- the derivative of the section
  have hd : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (w z)) (w z) :=
    ((hΘ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs := (HasFDerivAt.clm_apply (c := fun p : V × V => fderiv ℝ Θ p.1)
      (hd.comp (w z, ξ z) (hasFDerivAt_fst (p := (w z, ξ z))))
      (hasFDerivAt_snd (p := (w z, ξ z)))).hasMFDerivAt.comp z (f := fun y => (w y, ξ y))
    ⟨hw.1.prodMk hξ.1, hw.2.prodMk hξ.2⟩
  have hηs : ∀ᶠ y in 𝓝 z, ((η y).1, tangentCoordChange (𝓡 3) (v.map y).2 (v.map z).2 (v.map y).2
      (η y).2) = fderiv ℝ Θ (w y) (ξ y) := by
    filter_upwards [hη, hv, hw.1.eventually hD] with y h1 h2 h3
    rw [h1, h2, hvz, h3.2]
  have hs1 := (hasFDerivAt_fst.hasMFDerivAt.comp z hs).congr_of_eventuallyEq
    (hηs.mono fun y hy => congrArg Prod.fst hy)
  have hs2 := (hasFDerivAt_snd.hasMFDerivAt.comp z hs).congr_of_eventuallyEq
    (hηs.mono fun y hy => congrArg Prod.snd hy)
  have hal (k : ℂ) : alongDeriv v η z k =
      fderiv ℝ (fderiv ℝ Θ) (w z) (dw k) (ξ z) + fderiv ℝ Θ (w z) (dξ k) := by
    have h1 := add_comm (fderiv ℝ Θ (w z) (dξ k)) (fderiv ℝ (fderiv ℝ Θ) (w z) (dw k) (ξ z))
    exact Prod.ext ((congrArg (fun L : ℂ →L[ℝ] ℝ => L k) hs1.mfderiv).trans (congrArg Prod.fst h1))
      ((congrArg (fun L : ℂ →L[ℝ] Space => L k) hs2.mfderiv).trans (congrArg Prod.snd h1))
  -- the curve
  have hv1 := ((ha.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp z
    hw).congr_of_eventuallyEq (hv.mono fun y hy => congrArg Prod.fst hy)
  have hv2 := ((hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hw).congr_of_eventuallyEq
    (hv.mono fun y hy => congrArg Prod.snd hy)
  have hcv (k : ℂ) : curveDeriv v z k = fderiv ℝ Θ (w z) (dw k) :=
    (Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L k) hv1.mfderiv)
      (congrArg (fun L : ℂ →L[ℝ] Space => L k) hv2.mfderiv)).trans (hΘz (dw k)).symm
  have hηz : (η z).2 = (fderiv ℝ Θ (w z) (ξ z)).2 := by rw [hη.self_of_nhds, hΘz]
  have hxz : (Θ (w z)).2 = extChartAt (𝓡 3) (Ψ (w z)) (Ψ (w z)) := rfl
  have hcs (e : ℝ × Space) : structureInChart α J (Ψ (w z)) (Θ (w z)).2 e =
      complexStructure α J (Ψ (w z)) e := by
    have h1 (e : ℝ × Space) : Prod.map id
        (tangentCoordChange (𝓡 3) (Ψ (w z)) (Ψ (w z)) (Ψ (w z))) e = e :=
      Prod.ext rfl (tangentCoordChange_self hx)
    have h2 := structureInChart_extChartAt (α := α) (J := J) hx e
    rwa [h1, h1] at h2
  rw [← hΘz]
  unfold linearisedEquation
  simp only [add_apply, ContinuousLinearMap.comp_apply, mulI, smul_apply, hcv, hvz, hηz, hal,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [map_add, ← hcs, ← hcs, hΘN.self_of_nhds, map_add, map_add, ← key]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hxz]
  abel

end Coordinates

end FarFloer.Taubes
