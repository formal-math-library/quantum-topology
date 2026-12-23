/-
Balls of a three-manifold in which the Heegaard surface is a coordinate plane.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.HandlebodyInterior
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Manifold.Orientation.Euclidean

/-!
# Balls centred on a Heegaard surface

Around a point of a Heegaard surface that is smoothly embedded there are positively oriented
balls, as small as one likes, in which the surface is the horizontal plane, the first handlebody
the lower half space and the second the upper one.

## Main results

* `FloerAnalysis.exists_ball_at_surface`: such a ball.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- Every point of the Heegaard surface is a limit of points of the first piece off the second. -/
theorem mem_closure_diff_of_mem_inter {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} (h : Manifold3.IsHeegaardSplitting g H₁ H₂) {x : M} (hx : x ∈ H₁ ∩ H₂) :
    x ∈ closure (H₁ \ H₂) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  have h1 : ((e ⟨x, hx.1⟩ : ℂ × ℝ)) ∈ closure (interior (Manifold3.handlebody g)) := by
    rw [Manifold3.closure_interior_handlebody]
    exact (e ⟨x, hx.1⟩).2
  rw [_root_.mem_closure_iff]
  intro O hO hxO
  obtain ⟨V, hV, hVO⟩ := isOpen_induced_iff.1
    (hO.preimage (continuous_subtype_val.comp e.symm.continuous))
  have hmem : e ⟨x, hx.1⟩ ∈ (Subtype.val ∘ e.symm) ⁻¹' O := by simpa using hxO
  rw [← hVO] at hmem
  obtain ⟨y, hyV, hyi⟩ := _root_.mem_closure_iff.1 h1 V hV hmem
  let y' : Manifold3.handlebody g := ⟨y, interior_subset hyi⟩
  have hy' : y' ∈ (Subtype.val ∘ e.symm) ⁻¹' O := by
    rw [← hVO]
    exact hyV
  refine ⟨(e.symm y' : M), hy', (e.symm y').2, fun h2 => ?_⟩
  have := (he (e.symm y')).1 h2
  rw [e.apply_symm_apply] at this
  exact this.2 hyi

/-- The projection of space onto the horizontal plane, read as the complex line. -/
def horizontal : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

theorem horizontal_apply (v : EuclideanSpace ℝ (Fin 3)) : horizontal v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [horizontal]

/-- The reflection of space in the plane through the two last coordinate axes. -/
def mirrorFirst : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (EuclideanSpace.proj (0 : Fin 3)).smulRight ((2 : ℝ) • EuclideanSpace.single 0 1))
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (EuclideanSpace.proj (0 : Fin 3)).smulRight ((2 : ℝ) • EuclideanSpace.single 0 1))
    (fun v => by ext i; fin_cases i <;> (simp; try ring))
    (fun v => by ext i; fin_cases i <;> (simp; try ring))

theorem mirrorFirst_two (v : EuclideanSpace ℝ (Fin 3)) : mirrorFirst v 2 = v 2 := by
  simp [mirrorFirst]

/-- The reflection reverses the standard orientation. -/
theorem preserves_mirrorFirst :
    (Manifold.Orientation.euclidean 3).Preserves (-(Manifold.Orientation.euclidean 3))
      mirrorFirst := by
  have hdet : LinearMap.det (mirrorFirst.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 3))) < 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, mirrorFirst]
  have h := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv mirrorFirst
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 hdet,
    ← Manifold.Orientation.neg_ofModel] at h
  exact h

/-- The vertical negation of space. -/
def mirrorLast : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (EuclideanSpace.proj (2 : Fin 3)).smulRight ((2 : ℝ) • EuclideanSpace.single 2 1))
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
      (EuclideanSpace.proj (2 : Fin 3)).smulRight ((2 : ℝ) • EuclideanSpace.single 2 1))
    (fun v => by ext i; fin_cases i <;> (simp; try ring))
    (fun v => by ext i; fin_cases i <;> (simp; try ring))

theorem mirrorLast_two (v : EuclideanSpace ℝ (Fin 3)) : mirrorLast v 2 = -v 2 := by
  simp [mirrorLast]; ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S]

omit [T2Space M] in
/-- Around a point of a smoothly embedded surface there is a small ball in which the surface is
the horizontal plane. -/
theorem exists_ball_inter_range {ι : S → M} (hemb : Topology.IsEmbedding ι)
    (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (p : S) {N : Set M}
    (hN : N ∈ 𝓝 (ι p)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧ ψ 0 = ι p
      ∧
      range ψ ⊆ N ∧ ∀ v, ψ v ∈ range ι ↔ v 2 = 0 := by
  -- a chart of the manifold onto the whole space
  obtain ⟨φ, hpφ, hφ0, hφN, hφt, hφs, hφsymm, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := 𝓡 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
          (BoundarylessManifold.isInteriorPoint (x := ι p)) hN
  have hφbij' : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) φ.symm y) ∧
      Injective (mfderiv (𝓡 3) (𝓡 3) φ (φ.symm y)) := fun y => by
    have hy : y ∈ φ.target := hφt ▸ mem_univ y
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ (φ.symm y) :=
      (hφs.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hy))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm y := hφsymm.mdifferentiable (by simp) y
    have hcomp : (mfderiv (𝓡 3) (𝓡 3) φ (φ.symm y)).comp (mfderiv (𝓡 3) (𝓡 3) φ.symm y) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← mfderiv_comp y h1 h2]
      have : φ ∘ φ.symm = id := funext fun u => φ.right_inv (hφt ▸ mem_univ u)
      rw [this, mfderiv_id]
      rfl
    have hi : Injective (mfderiv (𝓡 3) (𝓡 3) φ.symm y) := LeftInverse.injective
      (g := mfderiv (𝓡 3) (𝓡 3) φ (φ.symm y)) fun v => DFunLike.congr_fun hcomp v
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv (𝓡 3) (𝓡 3) φ.symm
        y
    have hb : Bijective L :=
      ⟨hi, (LinearMap.injective_iff_surjective (f := (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 3))))).1 hi⟩
    refine ⟨hb, fun v w hvw => ?_⟩
    obtain ⟨v', rfl⟩ := hb.2 v
    obtain ⟨w', rfl⟩ := hb.2 w
    exact congrArg L ((DFunLike.congr_fun hcomp v').symm.trans
      (hvw.trans (DFunLike.congr_fun hcomp w')))
  have hφbij : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) φ.symm y) := fun y => (hφbij' y).1
  -- the surface in that chart
  set χ := chartAt ℂ p with hχ
  set c : ℂ := χ p with hc
  set f : ℂ → EuclideanSpace ℝ (Fin 3) := fun ζ => φ (ι (χ.symm ζ)) with hf
  have hpc : χ.symm c = p := χ.left_inv (mem_chart_source ℂ p)
  have hct : c ∈ χ.target := χ.map_source (mem_chart_source ℂ p)
  have hχs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ.symm c :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt (χ.open_target.mem_nhds hct)
  have hφat : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (ι (χ.symm c)) :=
    hφs.contMDiffAt (φ.open_source.mem_nhds (by rwa [hpc]))
  have hfs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f c := hφat.comp c ((hsm _).comp c hχs)
  have hfd : DifferentiableAt ℝ f c := (contMDiffAt_iff_contDiffAt.1 hfs).differentiableAt (by simp)
  -- its differential is injective
  have hAinj : Injective (fderiv ℝ f c) := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (φ ∘ ι) (χ.symm c) :=
      (hφat.mdifferentiableAt (by simp)).comp _ (hsm.mdifferentiable (by simp) _)
    have h2 : fderiv ℝ f c = (mfderiv (𝓡 3) (𝓡 3) φ (ι (χ.symm c))).comp
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (χ.symm c)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ.symm c)) := by
      rw [← mfderiv_eq_fderiv, show f = (φ ∘ ι) ∘ χ.symm from rfl,
        mfderiv_comp c h1 (hχs.mdifferentiableAt (by simp)),
        mfderiv_comp _ (hφat.mdifferentiableAt (by simp)) (hsm.mdifferentiable (by simp) _)]
      rfl
    have hφi : Injective (mfderiv (𝓡 3) (𝓡 3) φ (ι (χ.symm c))) := by
      have := (hφbij' (φ (ι (χ.symm c)))).2
      rwa [φ.left_inv (by rwa [hpc])] at this
    have hχi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ.symm c) :=
      ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p).symm.mfderiv_injective hct)
    rw [h2]
    exact hφi.comp ((hinj _).comp hχi)
  -- a normal vector
  obtain ⟨n, hn⟩ : ∃ n : EuclideanSpace ℝ (Fin 3), n ∉ LinearMap.range
      (fderiv ℝ f c : ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) := by
    by_contra! hall
    have h1 := LinearMap.finrank_range_le (fderiv ℝ f c : ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    rw [LinearMap.range_eq_top.2 (fun v => hall v), finrank_top] at h1
    simp [Complex.finrank_real_complex] at h1
  -- the straightening
  set Γ : EuclideanSpace ℝ (Fin 3) → M := fun v => φ.symm (f (c + horizontal v) + v 2 • n) with hΓ
  have hΓ0 : Γ 0 = ι p := by
    have hfc : f c = 0 := by simp [hf, hpc, hφ0]
    have h := φ.left_inv hpφ
    rw [hφ0] at h
    simp [hΓ, hfc, h]
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => f (c + horizontal v) + v 2
      • n with hG
  have hGd : HasFDerivAt G ((fderiv ℝ f c).comp horizontal +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight n) 0 := by
    have h1 : HasFDerivAt (fun v : (EuclideanSpace ℝ (Fin 3)) => c + horizontal v) horizontal 0 :=
      horizontal.hasFDerivAt.const_add c
    have h0 : c + horizontal (0 : EuclideanSpace ℝ (Fin 3)) = c := by simp
    have h2 : HasFDerivAt (fun v : (EuclideanSpace ℝ (Fin 3)) => f (c + horizontal v))
        ((fderiv ℝ f c).comp horizontal) 0 :=
      HasFDerivAt.comp (g := f) (f := fun v : (EuclideanSpace ℝ (Fin 3)) => c + horizontal v) 0
        (by rw [h0]; exact hfd.hasFDerivAt) h1
    exact h2.add
      ((EuclideanSpace.proj (2 : Fin 3)).smulRight n : EuclideanSpace ℝ (Fin 3) →L[ℝ]
          (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
  have hGinj : Injective (fderiv ℝ G 0) := by
    rw [hGd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    replace hv : fderiv ℝ f c (horizontal v) + v 2 • n = 0 := hv
    have h2 : v 2 = 0 := by
      by_contra h0
      refine hn ⟨-(v 2)⁻¹ • horizontal v, ?_⟩
      have hv' : fderiv ℝ f c (horizontal v) = -(v 2 • n) := eq_neg_of_add_eq_zero_left hv
      show fderiv ℝ f c (-(v 2)⁻¹ • horizontal v) = n
      rw [map_smul, hv', smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [h2, zero_smul, add_zero] at hv
    have h4 : horizontal v = 0 := hAinj (by rw [hv, map_zero])
    rw [horizontal_apply] at h4
    ext i
    fin_cases i
    · simpa using congrArg Complex.re h4
    · simpa using congrArg Complex.im h4
    · simpa using h2
  have hGs : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ContMDiffAt (𝓡 3) (𝓡 3) ∞ Γ v := by
    have hev : ∀ᶠ ζ in 𝓝 c, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f ζ := by
      have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (ι ⁻¹' φ.source)) :=
        χ.isOpen_inter_preimage_symm (φ.open_source.preimage hemb.continuous)
      filter_upwards [hO.mem_nhds ⟨hct, by simpa [hpc] using hpφ⟩] with ζ hζ
      exact (hφs.contMDiffAt (φ.open_source.mem_nhds hζ.2)).comp ζ ((hsm _).comp ζ
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt (χ.open_target.mem_nhds hζ.1)))
    have hcont : Tendsto (fun v : (EuclideanSpace ℝ (Fin 3)) => c + horizontal v) (𝓝 0) (𝓝 c) := by
      have : Continuous fun v : (EuclideanSpace ℝ (Fin 3)) => c + horizontal v := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hcont.eventually hev] with v hv
    refine hφsymm.contMDiffAt.comp v ?_
    refine (ContMDiffAt.comp (g := f) (f := fun v : (EuclideanSpace ℝ (Fin 3)) => c + horizontal v)
        v hv ?_).add ?_
    · exact (contDiff_const.add horizontal.contDiff).contMDiff.contMDiffAt
    · exact ((EuclideanSpace.proj (2 : Fin 3)).smulRight n :
        (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3))).contDiff.contMDiff.contMDiffAt
  have hΓbij : Bijective (mfderiv (𝓡 3) (𝓡 3) Γ 0) := by
    rw [show Γ = φ.symm ∘ G from rfl, mfderiv_comp 0 (hφsymm.mdifferentiable (by simp) _)
      hGd.differentiableAt.mdifferentiableAt]
    refine (hφbij (G 0)).comp ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hGinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G 0 : EuclideanSpace ℝ (Fin 3)
        →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))))).1 hGinj⟩
  obtain ⟨Φ, h0Φ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (x := (0 : EuclideanSpace ℝ (Fin 3)))) hGs hΓbij
  -- points of the surface near the centre come from the plane
  have hplane : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → c + horizontal v ∈ χ.target →
      ι (χ.symm (c + horizontal v)) ∈ φ.source → Γ v = ι (χ.symm (c + horizontal v)) := by
    intro v hv _ hmem
    simp [hΓ, hv, hf, φ.left_inv hmem]
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Φ.open_source.mem_nhds h0Φ)
  have hD : {ζ : ℂ | c + ζ ∈ χ.target ∧ ι (χ.symm (c + ζ)) ∈ φ.source ∧ ‖ζ‖ < δ₁} ∈ 𝓝 0 := by
    have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' (ι ⁻¹' φ.source)) :=
      χ.isOpen_inter_preimage_symm (φ.open_source.preimage hemb.continuous)
    have hcont : Tendsto (fun ζ : ℂ => c + ζ) (𝓝 0) (𝓝 c) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : ℂ) (f := fun ζ : ℂ => c + ζ)
    filter_upwards [hcont.eventually (hO.mem_nhds ⟨hct, by simpa [hpc] using hpφ⟩),
      ball_mem_nhds (0 : ℂ) hδ₁] with ζ h1 h2
    exact ⟨h1.1, h1.2, by simpa using h2⟩
  set U : Set S := {q | q ∈ χ.source ∧ χ q - c ∈
    {ζ : ℂ | c + ζ ∈ χ.target ∧ ι (χ.symm (c + ζ)) ∈ φ.source ∧ ‖ζ‖ < δ₁}} with hU
  have hUn : U ∈ 𝓝 p := by
    have hcont : ContinuousAt (fun q => χ q - c) p :=
      (χ.continuousAt (mem_chart_source ℂ p)).sub continuousAt_const
    exact inter_mem (chart_source_mem_nhds ℂ p)
      (hcont.eventually (p := fun ζ : ℂ => c + ζ ∈ χ.target ∧ ι (χ.symm (c + ζ)) ∈ φ.source ∧
        ‖ζ‖ < δ₁) (by simp only [hc, sub_self] at hD ⊢; exact hD))
  rw [hemb.toIsInducing.nhds_eq_comap, mem_comap] at hUn
  obtain ⟨O, hO, hOU⟩ := hUn
  have hΓc : ContinuousAt Γ 0 := hGs.self_of_nhds.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds
      (0 : EuclideanSpace ℝ (Fin 3)) hδ₁)
    (inter_mem (hΓc.preimage_mem_nhds (by rwa [hΓ0]))
      (Filter.inter_mem (Φ.open_source.mem_nhds h0Φ)
        ((horizontal.continuous.tendsto' 0 0 (map_zero _)).eventually hD))))
  -- a point of the small ball on the surface lies in the plane
  have hiff : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ, Γ v ∈ range ι ↔ v 2 = 0 := by
    intro v hv
    obtain ⟨-, hvO, hvΦ, hvD⟩ := hball hv
    constructor
    · rintro ⟨q, hq⟩
      have hqO : q ∈ ι ⁻¹' O := by
        show ι q ∈ O
        rw [hq]
        exact hvO
      obtain ⟨hqs, hqt, hqφ, hqn⟩ := hOU hqO
      set u : EuclideanSpace ℝ (Fin 3) := !₂[(χ q - c).re, (χ q - c).im, 0] with hu
      have hhor : horizontal u = χ q - c := by
        rw [horizontal_apply]; apply Complex.ext <;> simp [hu]
      have hu2 : u 2 = 0 := by simp [hu]
      have hun : u ∈ Φ.source := by
        refine hball₁ (mem_ball_zero_iff.2 ?_)
        have : ‖u‖ = ‖χ q - c‖ := by
          rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
          simp [hu, Fin.sum_univ_three, sq_abs]
        rw [this]; exact hqn
      have hΓu : Γ u = ι q := by
        rw [hplane u hu2 (by rw [hhor]; exact hqt) (by rw [hhor]; exact hqφ), hhor]
        congr 1
        rw [add_sub_cancel, χ.left_inv hqs]
      have := Φ.injOn hvΦ hun (by rw [← hΦ hvΦ, ← hΦ hun, hΓu, hq])
      rw [this, hu2]
    · intro h2
      exact ⟨χ.symm (c + horizontal v), (hplane v h2 hvD.1 hvD.2.1).symm⟩
  -- compress the space into the small ball
  have ha : δ ≠ 0 := hδ.ne'
  let β : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    Manifold.ellipsoidChart (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) 0 ha
  have hβ : ∀ v, β v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) δ := fun v => by
    have h1 : ‖(OpenPartialHomeomorph.univUnitBall v : EuclideanSpace ℝ (Fin 3))‖ < 1 :=
      mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v))
    rw [mem_ball_zero_iff, show β v = δ • OpenPartialHomeomorph.univUnitBall v by
      simp [β, Manifold.ellipsoidChart_apply], norm_smul, Real.norm_of_nonneg hδ.le]
    nlinarith
  have hβ2 : ∀ v, β v 2 = δ * (√(1 + ‖v‖ ^ 2))⁻¹ * v 2 := fun v => by
    simp [β, Manifold.ellipsoidChart_apply, OpenPartialHomeomorph.univUnitBall_apply, mul_assoc]
  refine ⟨fun v => Γ (β v), fun v => ?_, fun v w hvw => ?_, ?_, ?_, fun v => ?_⟩
  · have hb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ β v :=
      ⟨{ toPartialEquiv := β.toPartialEquiv
         open_source := β.open_source
         open_target := β.open_target
         contMDiffOn_toFun := (Manifold.contDiff_ellipsoidChart _ 0 ha).contMDiff.contMDiffOn
         contMDiffOn_invFun :=
          (Manifold.contDiffOn_ellipsoidChart_symm _ 0 ha).contMDiffOn },
        by simp [β], fun _ _ => rfl⟩
    have hG' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Γ (β v) :=
      ⟨Φ, (hball (hβ v)).2.2.1, hΦ⟩
    exact IsLocalDiffeomorphAt.comp (hf := hb) (hg := hG')
  · have h1 := (hball (hβ v)).2.2.1
    have h2 := (hball (hβ w)).2.2.1
    exact β.injOn (by simp [β]) (by simp [β]) (Φ.injOn h1 h2 (by rw [← hΦ h1, ← hΦ h2]; exact hvw))
  · simp [β, Manifold.ellipsoidChart_zero, hΓ0]
  · rintro _ ⟨v, rfl⟩
    exact hφN (φ.map_target (hφt ▸ mem_univ _))
  · rw [hiff _ (hβ v), hβ2]
    have : 0 < δ * (√(1 + ‖v‖ ^ 2))⁻¹ := by positivity
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left this.ne', fun h => by rw [h, mul_zero]⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A ball in which the Heegaard surface is the horizontal plane separates the two pieces into
the two half spaces. -/
theorem sides_of_ball_inter_range {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ) (hiff : ∀ v, ψ v ∈ H₁ ∩ H₂ ↔ v 2 = 0) :
    (∀ v, (ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (ψ v ∈ H₂ ↔ 0 ≤ v 2)) ∨
      ∀ v, (ψ v ∈ H₁ ↔ 0 ≤ v 2) ∧ (ψ v ∈ H₂ ↔ v 2 ≤ 0) := by
  have hcont : Continuous ψ := hψ.contMDiff.continuous
  have hU : ∀ A B : Set M, IsClosed B → A ∪ B = univ → IsOpen {v | ψ v ∈ A \ B} := by
    intro A B hB hAB
    have : {v | ψ v ∈ A \ B} = ψ ⁻¹' Bᶜ := by
      ext v
      exact ⟨fun h => h.2, fun h => ⟨((hAB.symm ▸ mem_univ (ψ v)) : ψ v ∈ A ∪ B).resolve_right h,
        h⟩⟩
    rw [this]
    exact hB.isOpen_compl.preimage hcont
  have ho₁ := hU H₁ H₂ h.isClosed_snd h.union_eq_univ
  have ho₂ := hU H₂ H₁ h.isClosed_fst (by rw [union_comm]; exact h.union_eq_univ)
  have hdich : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected s → (∀ v ∈ s, v 2 ≠ 0) →
      s ⊆ {v | ψ v ∈ H₁ \ H₂} ∨ s ⊆ {v | ψ v ∈ H₂ \ H₁} := by
    intro s hs hne
    refine hs.subset_or_subset ho₁ ho₂ (Set.disjoint_left.2 fun v h1 h2 => h1.2 h2.1)
      fun v hv => ?_
    have hnot : ψ v ∉ H₁ ∩ H₂ := fun h' => hne v hv ((hiff v).1 h')
    rcases (h.union_eq_univ.symm ▸ mem_univ (ψ v) : ψ v ∈ H₁ ∪ H₂) with h1 | h2
    · exact Or.inl ⟨h1, fun h2 => hnot ⟨h1, h2⟩⟩
    · exact Or.inr ⟨h2, fun h1 => hnot ⟨h1, h2⟩⟩
  have hlin : IsLinearMap ℝ fun v : (EuclideanSpace ℝ (Fin 3)) => v 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear
  have hup := hdich {v | 0 < v 2} (convex_halfSpace_gt hlin 0).isPreconnected
    fun v hv => ne_of_gt hv
  have hdown := hdich {v | v 2 < 0} (convex_halfSpace_lt hlin 0).isPreconnected
    fun v hv => ne_of_lt hv
  have h0 : ψ 0 ∈ H₁ ∩ H₂ := (hiff 0).2 (by simp)
  have hnear : range ψ ∈ 𝓝 (ψ 0) := hψ.isOpenMap.isOpen_range.mem_nhds (mem_range_self 0)
  obtain ⟨_, ⟨a, rfl⟩, haA⟩ := mem_closure_iff_nhds.1 (mem_closure_diff_of_mem_inter h h0) _ hnear
  obtain ⟨_, ⟨b, rfl⟩, hbB⟩ := mem_closure_iff_nhds.1
    (mem_closure_diff_of_mem_inter h.symm ⟨h0.2, h0.1⟩) _ hnear
  have hane : a 2 ≠ 0 := fun h' => haA.2 ((hiff a).2 h').2
  have hbne : b 2 ≠ 0 := fun h' => hbB.2 ((hiff b).2 h').1
  have final : ∀ A B : Set M, (∀ v, ψ v ∈ A ∩ B ↔ v 2 = 0) →
      {v : EuclideanSpace ℝ (Fin 3) | v 2 < 0} ⊆ {v | ψ v ∈ A \ B} → {v : EuclideanSpace ℝ (Fin 3) |
          0 < v 2} ⊆ {v | ψ v ∈ B \ A} →
      ∀ v, (ψ v ∈ A ↔ v 2 ≤ 0) ∧ (ψ v ∈ B ↔ 0 ≤ v 2) := by
    intro A B hAB hA hB v
    rcases lt_trichotomy (v 2) 0 with hv | hv | hv
    · exact ⟨iff_of_true (hA hv).1 hv.le, iff_of_false (hA hv).2 (not_le.2 hv)⟩
    · exact ⟨iff_of_true ((hAB v).2 hv).1 hv.le, iff_of_true ((hAB v).2 hv).2 hv.ge⟩
    · exact ⟨iff_of_false (hB hv).2 (not_le.2 hv), iff_of_true (hB hv).1 hv.le⟩
  rcases hdown with hd | hd <;> rcases hup with hu | hu
  · exfalso
    rcases lt_or_gt_of_ne hbne with hb | hb
    · exact hbB.2 (hd hb).1
    · exact hbB.2 (hu hb).1
  · exact Or.inl (final H₁ H₂ hiff hd hu)
  · refine Or.inr fun v => ?_
    have := final H₂ H₁ (fun v => by rw [inter_comm]; exact hiff v) hd hu v
    exact ⟨this.2, this.1⟩
  · exfalso
    rcases lt_or_gt_of_ne hane with ha | ha
    · exact haA.2 (hd ha).1
    · exact haA.2 (hu ha).1

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A local diffeomorphism of space composed with a linear automorphism is one. -/
theorem isLocalDiffeomorph_comp_equiv {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3))) : IsLocalDiffeomorph (𝓡 3) (𝓡 3)
      ∞ (ψ ∘ A) := fun v =>
  IsLocalDiffeomorphAt.comp (hf := A.toDiffeomorph.isLocalDiffeomorph v) (hg := hψ (A v))

/-- Around a point of the Heegaard surface of a complex structure there is a small positively
oriented ball in which the surface is the horizontal plane and the pieces are the half spaces. -/
theorem exists_ball_at_surface [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
    {H₁ H₂ : Set M} {ι : S → M}
    (h : HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι) (p : S) {N : Set M}
    (hN : N ∈ 𝓝 (ι p)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧ ψ 0 = ι p ∧ range ψ ⊆ N ∧
      (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2 := by
  obtain ⟨ψ₀, hψ₀, hinj₀, h₀, hN₀, hiff₀⟩ :=
    exists_ball_inter_range h.isEmbedding h.contMDiff h.injective_mfderiv p hN
  rw [h.range_eq] at hiff₀
  obtain ⟨ψ₁, hψ₁, hinj₁, h₁, hN₁, hside⟩ : ∃ ψ₁ : EuclideanSpace ℝ (Fin 3) → M,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ₁ ∧ Injective ψ₁ ∧ ψ₁ 0 = ι p ∧ range ψ₁ ⊆ N ∧
        ∀ v, (ψ₁ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (ψ₁ v ∈ H₂ ↔ 0 ≤ v 2) := by
    rcases sides_of_ball_inter_range h.isHeegaardSplitting hψ₀ hiff₀ with hs | hs
    · exact ⟨ψ₀, hψ₀, hinj₀, h₀, hN₀, hs⟩
    · refine ⟨ψ₀ ∘ mirrorLast, isLocalDiffeomorph_comp_equiv hψ₀ _,
        hinj₀.comp mirrorLast.injective, by simp [h₀], (range_comp_subset_range _ _).trans hN₀,
        fun v => ?_⟩
      have := hs (mirrorLast v)
      rw [mirrorLast_two] at this
      simpa using this
  have hbij : ∀ v, Bijective (mfderiv (𝓡 3) (𝓡 3) ψ₁ v) := fun v =>
    ((hψ₁ v).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hC1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 ψ₁ univ := (hψ₁.contMDiff.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
    with hp | hp
  · refine ⟨ψ₁, hψ₁, hinj₁, fun v => ?_, h₁, hN₁, fun v => (hside v).1, fun v => (hside v).2⟩
    exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ hC1 (fun y _ => hbij y) (mem_univ 0) hp (mem_univ v)
  · have hneg : (Manifold.Orientation.euclidean 3).Preserves (-o) ψ₁ := fun v =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ hC1 (fun y _ => hbij y) (mem_univ 0) hp (mem_univ v)
    have hneg' : (-(Manifold.Orientation.euclidean 3)).Preserves o ψ₁ := by
      rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
      exact hneg
    refine ⟨ψ₁ ∘ mirrorFirst, isLocalDiffeomorph_comp_equiv hψ₁ _,
      hinj₁.comp mirrorFirst.injective, ?_, by simp [h₁], (range_comp_subset_range _ _).trans hN₁,
      fun v => ?_, fun v => ?_⟩
    · exact hneg'.comp preserves_mirrorFirst (hψ₁.contMDiff.mdifferentiable (by simp))
        (mirrorFirst.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp))
    · have := (hside (mirrorFirst v)).1
      rwa [mirrorFirst_two] at this
    · have := (hside (mirrorFirst v)).2
      rwa [mirrorFirst_two] at this

end FloerAnalysis

end
