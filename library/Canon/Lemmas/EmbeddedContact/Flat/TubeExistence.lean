/-
Coordinates near closed Reeb orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeExistence
import Canon.Lemmas.EmbeddedContact.Flat.AreaCoordinates
import Canon.Lemmas.EmbeddedContact.Flat.LinearChange
import Canon.Lemmas.EmbeddedContact.Flat.NormalForm
import Canon.Lemmas.EmbeddedContact.Flat.ReebVector
import Canon.Lemmas.EmbeddedContact.Flat.TubeCriterion
import Canon.Lemmas.EmbeddedContact.Index.GenericSection
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure

/-!
# Coordinates near closed Reeb orbits

Near a closed Reeb orbit there are coordinates `(t, z)` in which the contact form is
`(1 - H) dt + (x dy - y dx) / 2`.  In any coordinates for which the area form `dα` is positive on
the planes `t = const` these planes get coordinates that preserve the area, and a primitive of the
difference of two one-forms gives the times for which the points move along the Reeb flow.

## Main results

* `EmbeddedContact.Flat.exists_isContactTube`: the coordinates.
* `EmbeddedContact.Flat.exists_isContactTube_complex`: the coordinates for a complex structure on
  the contact planes.
-/

open Complex Filter Topology Set Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

open Ends (modelDeriv contactCovector_apply)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Points that are moved along the Reeb flow by a time which vanishes to first order. -/
private theorem modelDeriv_flow_of_eq_zero {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → M} (hG : ContMDiff 𝓘(ℝ, V) (𝓡 3) ∞ G)
    {g : V → ℝ} {p v : V} (hg : DifferentiableAt ℝ g p) (h0 : g p = 0) (h1 : fderiv ℝ g p v = 0) :
    modelDeriv (fun q => φ (g q) (G q)) p v = modelDeriv G p v := by
  have hF : ContMDiff 𝓘(ℝ, ℝ × V) (𝓡 3) ∞ fun z : ℝ × V => φ z.1 (G z.2) :=
    hφ.1.comp (ContMDiff.prodMk (ContDiff.contMDiff contDiff_fst)
      (hG.comp (ContDiff.contMDiff contDiff_snd)))
  have hd := (hF (0, p)).mdifferentiableAt (by simp)
  have h2 := modelDeriv_comp (h := fun q => (g q, q)) (p := p) (by rwa [h0])
    (hg.hasFDerivAt.prodMk (hasFDerivAt_id p)) v
  have h3 := modelDeriv_comp hd (hasFDerivAt_prodMk_right 0 p) v
  simp only [hφ.2.1] at h3
  rw [h2, h3]
  simp [h0, h1]

/-- **Coordinates near a closed orbit** in which the planes are transverse to the orbit.  On the
orbit they differ from given coordinates by linear maps of the planes. -/
theorem exists_isContactTube_of_pos [T2Space M] (hα : IsContactForm o α) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) {D : ℝ × ℂ → M}
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ D) (hp : ∀ t z, D (t + T, z) = D (t, z))
    (h0 : ∀ t, D (t, 0) = γ t)
    (hker : ∀ t v, contactCovector α (D (t, 0)) (modelDeriv D (t, 0) (0, v)) = 0)
    (hpos : ∀ t, 0 < Manifold.extDeriv (𝓡 3) α (D (t, 0))
      ![modelDeriv D (t, 0) (0, 1), modelDeriv D (t, 0) (0, I)]) :
    ∃ ρ Ψ H, IsContactTube α T ρ Ψ H ∧ (∀ t, Ψ (t, 0) = γ t) ∧ ∃ V : ℝ → ℂ →L[ℝ] ℂ,
      ContDiff ℝ ∞ V ∧ Function.Periodic V T ∧
        ∀ t v, modelDeriv Ψ (t, 0) (0, v) = modelDeriv D (t, 0) (0, V t v) := by
  let a (v : ℂ) (p : ℝ × ℂ) : ℝ := contactCovector α (D p) (modelDeriv D p (0, v))
  let l (p : ℝ × ℂ) : ℂ := a 1 p • 1 + a I p • I
  have ha (v : ℂ) : ContDiff ℝ ∞ (a v) := contDiff_contactCovector hα.1 hD _
  have hl : ContDiff ℝ ∞ l := ((ha 1).smul contDiff_const).add ((ha I).smul contDiff_const)
  have hla (p : ℝ × ℂ) (v : ℂ) : ⟪l p, v⟫ = a v p := by
    have h1 : ((0 : ℝ), v) = v.re • (0, 1) + v.im • (0, I) := Prod.ext (by simp) (by simp)
    show ⟪l p, v⟫ = contactCovector α (D p) (modelDeriv D p (0, v))
    rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    simp [l, a, Complex.inner, mul_comm]
  have hd (p u : ℝ × ℂ) (v : ℂ) : ⟪fderiv ℝ l p u, v⟫ = fderiv ℝ (a v) p u := by
    rw [← funext fun p => hla p v,
      fderiv_inner_apply ℝ (hl.differentiable (by simp) p) (differentiableAt_const v)]
    simp
  obtain ⟨ρ, χ, g, hρ, hχ, hg, hper, hzero, -, hχg⟩ := exists_area_coordinates hγ.1 hl
    (fun t z => by simp only [l, a, modelDeriv_add hD hp, hp]) (fun t => by
      rw [hd, hd, ← extDeriv_modelDeriv hα.1 hD]
      exact hpos t)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p : ℝ × ℂ => D (p.1, χ p) :=
    hD.comp (ContDiff.contMDiff (contDiff_fst.prodMk hχ))
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => φ (-g p) (D (p.1, χ p)) :=
    hφ.1.comp (ContMDiff.prodMk (ContDiff.contMDiff hg.neg) hG)
  have h1 (t : ℝ) : φ (-g (t, 0)) (D (t, χ (t, 0))) = γ t := by
    rw [(hzero t).1, (hzero t).2, neg_zero, hφ.2.1, h0]
  obtain ⟨ρ', h2⟩ := exists_isContactTube_of_plane hα hγ hΨ (fun t z => by
    rw [(hper t z).1, (hper t z).2, hp]) h1 hρ fun p v hp' => by
      have h2 := modelDeriv_comp (h := fun p : ℝ × ℂ => (p.1, χ p))
        ((hD (p.1, χ p)).mdifferentiableAt (by simp))
        (hasFDerivAt_fst.prodMk (hχ.differentiable (by simp) p).hasFDerivAt) (0, v)
      have h3 : ⟪l (p.1, χ p), fderiv ℝ χ p (0, v)⟫ = _ := hχg p.1 p.2 v hp'
      rw [hla] at h3
      rw [contactCovector_flow hα hφ hG hg.neg, h2, fderiv_fun_neg]
      refine (congrArg _ h3).trans ?_
      rw [neg_apply]
      ring
  refine ⟨ρ', _, _, h2, h1, fun t => (fderiv ℝ χ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ),
    ((hχ.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const,
    fun t => ?_, fun t v => ?_⟩
  · have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := χ) (x := (t, 0)) (T, 0)
    have h4 : (fun p => χ (p + (T, 0))) = χ := funext fun p => by
      rw [show p + (T, 0) = (p.1 + T, p.2) from Prod.ext rfl (add_zero _), (hper _ _).1]
    rw [h4, Prod.mk_add_mk, add_zero] at h3
    simp only [h3]
  · have h3 := modelDeriv_comp (h := fun p : ℝ × ℂ => (p.1, χ p)) (p := (t, 0))
      ((hD (t, χ (t, 0))).mdifferentiableAt (by simp))
      (hasFDerivAt_fst.prodMk (hχ.differentiable (by simp) (t, 0)).hasFDerivAt) (0, v)
    have h4 : ⟪l (t, χ (t, 0)), fderiv ℝ χ (t, 0) (0, v)⟫ = _ :=
      hχg t 0 v (by simpa using hρ)
    have h5 (w : ℂ) : ⟪l (t, 0), w⟫ = 0 := (hla _ _).trans (hker t w)
    rw [(hzero t).1, h5, mul_zero, inner_zero_left, zero_div, zero_add] at h4
    rw [modelDeriv_flow_of_eq_zero hφ hG (hg.differentiable (by simp) _).fun_neg
      (by simp [(hzero t).2]) (by rw [fderiv_fun_neg, neg_apply, ← h4, neg_zero]), h3, (hzero t).1]
    rfl

/-- Smooth families of linear maps of positive determinant have inverses up to factors, of
determinant one. -/
private theorem exists_det_eq_one {V : ℝ → ℂ →L[ℝ] ℂ} (hV : ContDiff ℝ ∞ V) {T : ℝ}
    (hp : Function.Periodic V T) (hd : ∀ t, 0 < (V t).det) :
    ∃ U : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧ (∀ t, (U t).det = 1) ∧
      ∀ t, ∃ c : ℝ, ∀ v, V t (U t v) = c • v := by
  have hi (t : ℝ) : (V t).IsInvertible :=
    ⟨_, (V t).coe_toContinuousLinearEquivOfDetNeZero (hd t).ne'⟩
  have hdet : ContDiff ℝ ∞ fun t => (V t).det := by
    simp only [det_eq_inner]
    exact (contDiff_const.mul (hV.clm_apply contDiff_const)).inner ℝ (hV.clm_apply contDiff_const)
  have h1 (t : ℝ) (v : ℂ) : V t ((√(V t).det • (V t).inverse) v) = √(V t).det • v := by
    rw [smul_apply, map_smul, (hi t).self_apply_inverse]
  refine ⟨fun t => √(V t).det • (V t).inverse, (hdet.sqrt fun t => (hd t).ne').smul
    (contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := ContinuousLinearMap.inverse) t
      (hi t).contDiffAt_map_inverse hV.contDiffAt), fun t => by simp only [hp t], fun t => ?_,
    fun t => ⟨_, h1 t⟩⟩
  have h2 := inner_I_mul_map (V t) ((√(V t).det • (V t).inverse) 1)
    ((√(V t).det • (V t).inverse) I)
  rw [h1, h1, ← det_eq_inner, mul_smul_comm, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, Real.mul_self_sqrt (hd t).le] at h2
  simpa [(hd t).ne'] using h2.symm

/-- The values of an alternating form on a plane. -/
private theorem alternating_apply (η : Reeb.E3 [⋀^Fin 2]→L[ℝ] ℝ) (L : ℂ →L[ℝ] Reeb.E3) (v w : ℂ) :
    η ![L v, L w] = ⟪I * v, w⟫ * η ![L 1, L I] := by
  have h (z : ℂ) : L z = z.re • L 1 + z.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have h1 (u : Reeb.E3) : Reeb.bilinearForm η u u = 0 := by
    linarith [Reeb.bilinearForm_swap η u u]
  rw [← Reeb.bilinearForm_apply, ← Reeb.bilinearForm_apply, h v, h w]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1,
    Reeb.bilinearForm_swap η (L 1) (L I)]
  simp [Complex.inner]
  ring

/-- **Coordinates near a closed orbit** for a complex structure on the contact planes.  On the orbit
this is the multiplication with `i` in other linear coordinates. -/
theorem exists_isContactTube_complex [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hJ : IsCompatibleStructure α J) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) :
    ∃ ρ Ψ H, IsContactTube α T ρ Ψ H ∧ (∀ t, Ψ (t, 0) = γ t) ∧ ∃ U : ℝ → ℂ →L[ℝ] ℂ,
      ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧ (∀ t, (U t).det = 1) ∧ ∀ t v,
        J (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (0, U t v)) = modelDeriv Ψ (t, 0) (0, U t (I * v)) := by
  obtain ⟨ψ, hψ, hψα, hψ0⟩ := exists_section_ne_zero hα (countable_singleton (range γ))
    (singleton_subset_iff.2 ⟨γ, T, hγ, rfl⟩)
  have hγR : IsMIntegralCurve (I := 𝓡 3) γ (reebVector α) := by
    have h1 : reebVector α = Reeb.field hα :=
      funext fun x => Reeb.eq_field hα (isReebVector_reebVector hα x)
    exact h1 ▸ Reeb.isMIntegralCurve_field hα hγ.2.1
  obtain ⟨D, K, hD, -⟩ := Ends.exists_isTube (isStableStructure_of_isContactForm hα hJ) hγ.1 hγR
    hγ.2.2.1 hψ hψα fun t => hψ0 _ rfl _ (mem_range_self t)
  have hT : T ≠ 0 := hγ.1.ne'
  have h1 (t : ℝ) (v : ℂ) : modelDeriv (fun p : ℝ × ℂ => D (T⁻¹ * p.1, p.2)) (t, 0) (0, v) =
      modelDeriv D (T⁻¹ * t, 0) (0, v) :=
    (modelDeriv_comp (h := fun p : ℝ × ℂ => (T⁻¹ * p.1, p.2)) (p := (t, 0))
      ((hD.contMDiff _).mdifferentiableAt (by simp))
      ((hasFDerivAt_fst.const_mul T⁻¹).prodMk hasFDerivAt_snd) (0, v)).trans (by simp)
  have h2 (t : ℝ) (v : ℂ) := Ends.IsTube.modelDeriv_eq (J := J) (α := α) hD (T⁻¹ * t) v
  have hpos (t : ℝ) : 0 < Manifold.extDeriv (𝓡 3) α (D (T⁻¹ * t, 0))
      ![modelDeriv D (T⁻¹ * t, 0) (0, 1), modelDeriv D (T⁻¹ * t, 0) (0, I)] := by
    have h3 := (h2 t 1).2.2
    rw [mul_one] at h3
    rw [h3]
    refine (hJ.2.2.2 _ _ ((contactCovector_apply _ _).symm.trans (h2 t 1).2.1)).2 fun h3 => ?_
    have h4 := (hD.bijective_modelDeriv (T⁻¹ * t)).1 (h3.trans (map_zero _).symm)
    simp at h4
  obtain ⟨ρ, Ψ, H, hΨ, hΨ0, V, hV, hVp, hVD⟩ := exists_isContactTube_of_pos hα hφ hγ
    (D := fun p => D (T⁻¹ * p.1, p.2)) (hD.contMDiff.comp (ContDiff.contMDiff (by fun_prop)))
    (fun t z => by rw [mul_add, inv_mul_cancel₀ hT, hD.map_add_one])
    (fun t => by rw [hD.map_zero, mul_inv_cancel_left₀ hT]) (fun t v => by
      rw [h1]
      exact (h2 t v).2.1) fun t => by
        rw [h1, h1]
        exact hpos t
  have hx (t : ℝ) : Ψ (t, 0) = D (T⁻¹ * t, 0) := by
    rw [hΨ0, hD.map_zero, mul_inv_cancel_left₀ hT]
  have hd (t : ℝ) : 0 < (V t).det := by
    let η (x : M) : Reeb.E3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
    let L : ℂ →L[ℝ] Reeb.E3 := (modelDeriv D (T⁻¹ * t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
    have h3 (v : ℂ) : modelDeriv Ψ (t, 0) (0, v) = L (V t v) := (hVD t v).trans (h1 t _)
    have h4 : η (Ψ (t, 0)) ![modelDeriv Ψ (t, 0) (0, 1), modelDeriv Ψ (t, 0) (0, I)] = 1 :=
      (hΨ.extDeriv_apply (p := (t, 0)) (by simpa using hΨ.radius_pos)
        (hα.1.differentiableWithinAt _) (0, 1) (0, I)).trans (by simp)
    rw [h3, h3, alternating_apply, ← det_eq_inner, hx] at h4
    exact pos_of_mul_pos_left (h4 ▸ one_pos) (hpos t).le
  obtain ⟨U, hU, hUp, hUd, hc⟩ := exists_det_eq_one hV hVp hd
  refine ⟨ρ, Ψ, H, hΨ, hΨ0, U, hU, hUp, hUd, fun t v => ?_⟩
  obtain ⟨c, hc⟩ := hc t
  rw [hVD, hVD, hc, hc, h1, h1, hx, ← mul_smul_comm]
  exact (h2 t _).2.2.symm

/-- **Closed Reeb orbits have neighbourhoods with coordinates** in which the contact form is
`(1 - H) dt + (x dy - y dx) / 2`. -/
theorem exists_isContactTube [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) :
    ∃ ρ Ψ H, IsContactTube α T ρ Ψ H ∧ ∀ t, Ψ (t, 0) = γ t := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨ρ, Ψ, H, h, h0, -⟩ := exists_isContactTube_complex hα hJ hφ hγ
  exact ⟨ρ, Ψ, H, h, h0⟩

end EmbeddedContact.Flat
