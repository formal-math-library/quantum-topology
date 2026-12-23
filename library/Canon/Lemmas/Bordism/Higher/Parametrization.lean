import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Local parametrizations give local equations

A set `M` in a finite-dimensional real normed space is often given near a point by a local
parametrization: a smooth map `h` on an open set `U` of `ℝ^d` with injective derivative that is a
homeomorphism of `U` onto an open subset of `M`.  This file shows that `M` then has a local
equation at the point, in the sense of `Canon.Bordism.Higher.Submanifold`, and that the tangent
space of `Canon.Bordism.Higher.TangentSpace` at `h u` is the range of the derivative of `h` at
`u`.

For a left inverse `r` of the derivative of `h` at `u`, the map `r ∘ h` is a diffeomorphism near
`u`, with local inverse `σ`, and `q = h ∘ σ ∘ r` is a smooth retraction of a neighbourhood of
`h u` onto the image of `h`.  The equation is `y ↦ π (y - q y)`, for a linear map `π` onto `ℝ^c`
whose kernel is the range of the derivative, made global by a bump function.
-/

open scoped ContDiff Topology

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A local parametrization of a set gives a local equation.  Let `h` be smooth on an open set
`U` of `ℝ^d`, with injective derivative at the point `u` of `U`, and let `h` map `U`
homeomorphically onto an open subset of `M`: the image of `U` is the part of `M` in an open set
`W`, and the inverse `g` is continuous on the image.  Then `M` has at `h u` a local equation with
`c` components, `c + d` being the dimension of the space, and the kernel of the derivative of this
equation at `h u` is the range of the derivative of `h` at `u`. -/
theorem exists_isLocalEquation_of_parametrization {d : ℕ} {M : Set E} {U : Set (Fin d → ℝ)}
    {h : (Fin d → ℝ) → E} {u : Fin d → ℝ} (hU : IsOpen U) (hu : u ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) (hinj : Function.Injective (fderiv ℝ h u))
    {W : Set E} (hW : IsOpen W) (hMW : h '' U = M ∩ W)
    {g : E → Fin d → ℝ} (hg : ContinuousOn g (h '' U)) (hgh : ∀ a ∈ U, g (h a) = a) :
    ∃ (c : ℕ) (F : E → Fin c → ℝ), c + d = Module.finrank ℝ E ∧ IsLocalEquation M (h u) F ∧
      LinearMap.ker (fderiv ℝ F (h u) : E →ₗ[ℝ] Fin c → ℝ) =
        LinearMap.range (fderiv ℝ h u : (Fin d → ℝ) →ₗ[ℝ] E) := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hhat : ∀ a ∈ U, ContDiffAt ℝ ∞ h a := fun a ha => hh.contDiffAt (hU.mem_nhds ha)
  have hDh : HasFDerivAt h (fderiv ℝ h u) u := ((hhat u hu).differentiableAt (by simp)).hasFDerivAt
  -- a left inverse `r` of the derivative of `h` at `u`
  obtain ⟨r₀, hr₀⟩ := (fderiv ℝ h u : (Fin d → ℝ) →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let r : E →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap r₀
  have hr : ∀ a, r (fderiv ℝ h u a) = a := fun a => congrArg (fun f => f a) hr₀
  -- the quotient by the range `T` of the derivative, identified with `ℝ^c`
  let T : Submodule ℝ E := LinearMap.range (fderiv ℝ h u : (Fin d → ℝ) →ₗ[ℝ] E)
  have hT : Module.finrank ℝ T = d := by
    have := LinearMap.finrank_range_of_inj (f := (fderiv ℝ h u : (Fin d → ℝ) →ₗ[ℝ] E)) hinj
    simpa using this
  have hcd : Module.finrank ℝ (E ⧸ T) + d = Module.finrank ℝ E := by
    have := Submodule.finrank_quotient_add_finrank T
    omega
  let eq : (E ⧸ T) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (E ⧸ T)) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  let π : E →L[ℝ] (Fin (Module.finrank ℝ (E ⧸ T)) → ℝ) :=
    LinearMap.toContinuousLinearMap (eq.toLinearMap.comp T.mkQ)
  have hπ : ∀ e, π e = 0 ↔ e ∈ T := by
    intro e
    simp [π]
  have hπsurj : Function.Surjective π := by
    intro z
    obtain ⟨e, he⟩ := T.mkQ_surjective (eq.symm z)
    exact ⟨e, by simp [π, he]⟩
  -- the map `r ∘ h` is a diffeomorphism near `u`
  let ρ : (Fin d → ℝ) → (Fin d → ℝ) := fun a => r (h a)
  have hρat : ∀ a ∈ U, ContDiffAt ℝ ∞ ρ a := fun a ha => r.contDiff.contDiffAt.comp a (hhat a ha)
  have hρ' : HasFDerivAt ρ ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
      (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) u := by
    have h1 := r.hasFDerivAt.comp u hDh
    have h2 : r.comp (fderiv ℝ h u) = ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
        (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
      ext a : 1
      simpa using hr a
    rw [h2] at h1
    exact h1
  let P : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    (hρat u hu).toOpenPartialHomeomorph ρ hρ' hn
  have hPcoe : ∀ a, P a = ρ a := fun a => rfl
  have hus : u ∈ P.source := (hρat u hu).mem_toOpenPartialHomeomorph_source hρ' hn
  have hut : ρ u ∈ P.target := (hρat u hu).image_mem_toOpenPartialHomeomorph_target hρ' hn
  have hPu : P.symm (ρ u) = u := P.left_inv hus
  -- the points of `U` where the derivative of `r ∘ h` is invertible form an open set
  let N : Set (Fin d → ℝ) := U ∩ fderiv ℝ ρ ⁻¹' Set.range
    ((↑) : ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
  have hρon : ContDiffOn ℝ ∞ ρ U := fun a ha => (hρat a ha).contDiffWithinAt
  have hN : IsOpen N :=
    (hρon.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have huN : u ∈ N := ⟨hu, ContinuousLinearEquiv.refl ℝ _, hρ'.fderiv.symm⟩
  let V₀ : Set (Fin d → ℝ) := P.target ∩ P.symm ⁻¹' N
  have hV₀ : IsOpen V₀ := P.isOpen_inter_preimage_symm hN
  have hρuV₀ : ρ u ∈ V₀ := ⟨hut, by rw [Set.mem_preimage, hPu]; exact huN⟩
  have hσ : ∀ z ∈ V₀, ContDiffAt ℝ ∞ P.symm z := by
    rintro z ⟨hzt, hzU, f₀, hf₀⟩
    refine P.contDiffAt_symm hzt (f₀' := f₀) ?_ (hρat _ hzU)
    have := ((hρat _ hzU).differentiableAt (by simp)).hasFDerivAt
    rw [← hf₀] at this
    exact this
  -- the smooth retraction `q` onto the image of `h`, defined near `h u`
  let O : Set E := r ⁻¹' V₀
  have hO : IsOpen O := hV₀.preimage r.continuous
  have hxO : h u ∈ O := hρuV₀
  let q : E → E := fun y => h (P.symm (r y))
  have hq : ∀ y ∈ O, ContDiffAt ℝ ∞ q y := by
    intro y hy
    have h1 : ContDiffAt ℝ ∞ (fun y => P.symm (r y)) y :=
      (hσ (r y) hy).comp y r.contDiff.contDiffAt
    exact (hhat _ hy.2.1).comp y h1
  let G : E → Fin (Module.finrank ℝ (E ⧸ T)) → ℝ := fun y => π (y - q y)
  have hG : ∀ y ∈ O, ContDiffAt ℝ ∞ G y := fun y hy =>
    π.contDiff.contDiffAt.comp y (contDiffAt_id.sub (hq y hy))
  -- the derivative of `G` at `h u` is `π`
  have hGd : HasFDerivAt G π (h u) := by
    have h1 : HasFDerivAt P.symm (((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
        (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)).symm : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
        (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (r (h u)) := by
      refine P.hasFDerivAt_symm hut ?_
      rw [hPu]
      exact hρ'
    have h2 : HasFDerivAt (fun y => P.symm (r y)) _ (h u) := h1.comp (h u) r.hasFDerivAt
    have h3 : HasFDerivAt h (fderiv ℝ h u) (P.symm (r (h u))) := by
      rw [show P.symm (r (h u)) = u from hPu]
      exact hDh
    have h4 : HasFDerivAt q _ (h u) := h3.comp (h u) h2
    have h5 : HasFDerivAt G _ (h u) := π.hasFDerivAt.comp (h u) ((hasFDerivAt_id (h u)).sub h4)
    have h6 : π.comp (ContinuousLinearMap.id ℝ E - (fderiv ℝ h u).comp
        ((((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)).symm :
          (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).comp r)) = π := by
      refine ContinuousLinearMap.ext fun e => ?_
      have hmem : π (fderiv ℝ h u (r e)) = 0 := (hπ _).2 ⟨r e, rfl⟩
      simp [hmem]
    rw [h6] at h5
    exact h5
  -- a global smooth function equal to `G` near `h u`
  obtain ⟨F, hFsm, V₂, hV₂, hxV₂, hV₂O, hFG⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hO hxO hG
  have hFd : fderiv ℝ F (h u) = π := by
    have hev : F =ᶠ[𝓝 (h u)] G := by
      filter_upwards [hV₂.mem_nhds hxV₂] with y hy using hFG y hy
    exact (hGd.congr_of_eventuallyEq hev).fderiv
  -- near `h u` the points of `M` are the values of `h` near `u`
  obtain ⟨V₁, hV₁, hV₁eq⟩ := continuousOn_iff'.1 hg P.source P.open_source
  have hxU : h u ∈ h '' U := ⟨u, hu, rfl⟩
  have hxV₁ : h u ∈ V₁ := by
    have : h u ∈ g ⁻¹' P.source ∩ h '' U := ⟨by rw [Set.mem_preimage, hgh u hu]; exact hus, hxU⟩
    rw [hV₁eq] at this
    exact this.1
  have hxW : h u ∈ W := by
    have := hxU
    rw [hMW] at this
    exact this.2
  refine ⟨_, F, hcd, ⟨hFsm, by rw [hFd]; exact hπsurj, W ∩ V₁ ∩ V₂, (hW.inter hV₁).inter hV₂,
    ⟨⟨hxW, hxV₁⟩, hxV₂⟩, ?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨hyM, ⟨hyW, hyV₁⟩, hyV₂⟩
      refine ⟨?_, ⟨hyW, hyV₁⟩, hyV₂⟩
      have hyU : y ∈ h '' U := by rw [hMW]; exact ⟨hyM, hyW⟩
      have hys : y ∈ g ⁻¹' P.source ∩ h '' U := by rw [hV₁eq]; exact ⟨hyV₁, hyU⟩
      obtain ⟨a, ha, rfl⟩ := hyU
      have has : a ∈ P.source := by
        have := hys.1
        rwa [Set.mem_preimage, hgh a ha] at this
      have hqa : q (h a) = h a := by
        change h (P.symm (P a)) = h a
        rw [P.left_inv has]
      change F (h a) = 0
      rw [hFG _ hyV₂]
      change π (h a - q (h a)) = 0
      rw [hqa, sub_self, map_zero]
    · rintro ⟨hFy, ⟨hyW, hyV₁⟩, hyV₂⟩
      refine ⟨?_, ⟨hyW, hyV₁⟩, hyV₂⟩
      have hyO : y ∈ O := hV₂O hyV₂
      have hGy : π (y - q y) = 0 := by
        have : F y = 0 := hFy
        rwa [hFG _ hyV₂] at this
      obtain ⟨a, ha⟩ := (hπ _).1 hGy
      have hry : r (q y) = r y := by
        change P (P.symm (r y)) = r y
        exact P.right_inv hyO.1
      have ha0 : a = 0 := by
        have h1 : r (fderiv ℝ h u a) = r (y - q y) := congrArg r ha
        rw [hr, map_sub, hry, sub_self] at h1
        exact h1
      have hyq : y = q y := by
        have h1 : (fderiv ℝ h u) a = y - q y := ha
        rw [ha0, map_zero] at h1
        exact sub_eq_zero.1 h1.symm
      have : y ∈ h '' U := ⟨P.symm (r y), hyO.2.1, hyq.symm⟩
      rw [hMW] at this
      exact this.1
  · ext e
    rw [hFd]
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hπ e


/-- The tangent space of a set at a point of a local parametrization is the range of the
derivative of the parametrization: if `h` is smooth on the open set `U` of `ℝ^d`, its derivative
at the point `u` of `U` is injective, and `h` maps `U` homeomorphically onto the part of `M` in an
open set `W`, the inverse `g` being continuous on the image, then the tangent space of `M` at
`h u` is the range of the derivative of `h` at `u`. -/
theorem tangentSpace_eq_range_fderiv_of_parametrization {d : ℕ} {M : Set E}
    {U : Set (Fin d → ℝ)} {h : (Fin d → ℝ) → E} {u : Fin d → ℝ} (hU : IsOpen U) (hu : u ∈ U)
    (hh : ContDiffOn ℝ ∞ h U) (hinj : Function.Injective (fderiv ℝ h u))
    {W : Set E} (hW : IsOpen W) (hMW : h '' U = M ∩ W)
    {g : E → Fin d → ℝ} (hg : ContinuousOn g (h '' U)) (hgh : ∀ a ∈ U, g (h a) = a) :
    tangentSpace M (h u) = LinearMap.range (fderiv ℝ h u : (Fin d → ℝ) →ₗ[ℝ] E) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, -, hF, hker⟩ :=
    exists_isLocalEquation_of_parametrization hU hu hh hinj hW hMW hg hgh
  have hx : h u ∈ M := by
    have : h u ∈ h '' U := ⟨u, hu, rfl⟩
    rw [hMW] at this
    exact this.1
  rw [tangentSpace_eq_ker hF hx, hker]

end HigherBord
