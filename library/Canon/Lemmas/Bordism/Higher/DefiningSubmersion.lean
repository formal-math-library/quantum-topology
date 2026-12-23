import Canon.Bordism.Higher.DefiningSubmersion
import Canon.Lemmas.Bordism.Higher.Tangent
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local defining submersions

A local defining submersion `F` of a set `M` at a point `x` is smooth near `x`, has `M` as its
zero set near `x`, and its derivative at `x` has a continuous linear right inverse `s`.  The
derivative of `F` at `x` kills the velocities of the curves in `M` through `x`.  In a complete
space the converse holds: the map `e ↦ e + s (F e - F'(x) (e - x))` is a diffeomorphism near `x`
that carries `M` into the affine subspace through `x` parallel to the kernel of `F'(x)`, and the
preimages of the lines in it are smooth paths in `M`.

The local equations of `Canon.Bordism.Higher.Submanifold` are local defining submersions, and in
a finite-dimensional space every local defining submersion has the kernel of a local equation:
it is composed with a linear isomorphism of its target with `ℝ^c` and cut off by a bump
function.
-/

open scoped ContDiff Topology

namespace HigherBord

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Set E} {x : E} {F : E → G}

/-- A local defining submersion at `x` is differentiable at `x`. -/
theorem IsLocalDefiningSubmersion.differentiableAt (hF : IsLocalDefiningSubmersion M x F) :
    DifferentiableAt ℝ F x := by
  obtain ⟨U, hU, hxU, hsm, -, -⟩ := hF
  exact ((hsm x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)

/-- A local defining submersion of `M` at a point of `M` vanishes at that point. -/
theorem IsLocalDefiningSubmersion.apply_eq_zero (hF : IsLocalDefiningSubmersion M x F)
    (hx : x ∈ M) : F x = 0 := by
  obtain ⟨U, -, hxU, -, hMU, -⟩ := hF
  have : x ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hx, hxU⟩
  exact this.1

/-- A local defining submersion of `M` at `x` vanishes eventually along any family of points of
`M` that tends to `x`. -/
theorem IsLocalDefiningSubmersion.eventually_eq_zero (hF : IsLocalDefiningSubmersion M x F)
    {α : Type*} {l : Filter α} {γ : α → E} (hγ : Filter.Tendsto γ l (𝓝 x))
    (hM : ∀ᶠ t in l, γ t ∈ M) : ∀ᶠ t in l, F (γ t) = 0 := by
  obtain ⟨U, hU, hxU, -, hMU, -⟩ := hF
  filter_upwards [hγ (hU.mem_nhds hxU), hM] with t htU htM
  have : γ t ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨htM, htU⟩
  exact this.1

/-- The derivative of a local defining submersion of `M` at `x` kills the velocity at time `0` of
every curve that passes through `x` at time `0` and stays in `M` for small times. -/
theorem IsLocalDefiningSubmersion.fderiv_velocity_eq_zero
    (hF : IsLocalDefiningSubmersion M x F) {v : E} {γ : ℝ → E} (hγ : HasDerivAt γ v 0)
    (h0 : γ 0 = x) (hM : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ M) : fderiv ℝ F x v = 0 := by
  have hcont : Filter.Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hγ.continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F (γ t) = 0 := hF.eventually_eq_zero hcont hM
  have hd : HasFDerivAt F (fderiv ℝ F x) (γ 0) := by
    rw [h0]
    exact hF.differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F x v) 0 := hd.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (F ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : G)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-- The derivative at `x` of a local defining submersion of a neighbourhood of `x` is zero. -/
theorem IsLocalDefiningSubmersion.fderiv_eq_zero_of_mem_nhds
    (hF : IsLocalDefiningSubmersion M x F) (hM : M ∈ 𝓝 x) : fderiv ℝ F x = 0 := by
  have hev : F =ᶠ[𝓝 x] fun _ => 0 := hF.eventually_eq_zero Filter.tendsto_id hM
  rw [hev.fderiv_eq]
  simp

/-- A set with a local defining submersion at a point of its closure contains that point. -/
theorem IsLocalDefiningSubmersion.mem_of_mem_closure (hF : IsLocalDefiningSubmersion M x F)
    (hx : x ∈ closure M) : x ∈ M := by
  by_contra hxM
  obtain ⟨U, hU, hxU, hsm, hMU, -⟩ := hF
  have hFx : F x ≠ 0 := fun h0 => hxM ((Set.ext_iff.1 hMU x).2 ⟨h0, hxU⟩).1
  have hopen : IsOpen (U ∩ F ⁻¹' {0}ᶜ) :=
    hsm.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  obtain ⟨y, ⟨hyU, hy0⟩, hyM⟩ := mem_closure_iff.1 hx _ hopen ⟨hxU, hFx⟩
  exact hy0 ((Set.ext_iff.1 hMU y).1 ⟨hyM, hyU⟩).1

/-- For an open set `U` containing `x`, the sets `M ∩ U` and `M` have the same local defining
submersions at `x`. -/
theorem isLocalDefiningSubmersion_inter_iff {U : Set E} (hU : IsOpen U) (hx : x ∈ U)
    (F : E → G) :
    IsLocalDefiningSubmersion (M ∩ U) x F ↔ IsLocalDefiningSubmersion M x F := by
  constructor
  · rintro ⟨V, hV, hxV, hsm, h, hs⟩
    refine ⟨U ∩ V, hU.inter hV, ⟨hx, hxV⟩, hsm.mono Set.inter_subset_right, ?_, hs⟩
    ext y
    have hy := Set.ext_iff.1 h y
    simp only [Set.mem_inter_iff] at hy ⊢
    tauto
  · rintro ⟨V, hV, hxV, hsm, h, hs⟩
    refine ⟨U ∩ V, hU.inter hV, ⟨hx, hxV⟩, hsm.mono Set.inter_subset_right, ?_, hs⟩
    ext y
    have hy := Set.ext_iff.1 h y
    simp only [Set.mem_inter_iff] at hy ⊢
    tauto

/-- A local defining submersion composed with a linear isomorphism of its target is a local
defining submersion. -/
theorem IsLocalDefiningSubmersion.equiv_comp {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (hF : IsLocalDefiningSubmersion M x F) (e : G ≃L[ℝ] G') :
    IsLocalDefiningSubmersion M x (e ∘ F) := by
  obtain ⟨U, hU, hxU, hsm, hMU, s, hs⟩ := hF
  refine ⟨U, hU, hxU, e.contDiff.comp_contDiffOn hsm, ?_, s.comp (e.symm : G' →L[ℝ] G), ?_⟩
  · rw [hMU]
    ext y
    simp
  · rw [e.comp_fderiv]
    ext y
    have := congrArg (fun g => g (e.symm y)) hs
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] at this
    simp [this]

/-- The kernel of the derivative of a local defining submersion does not change under a linear
isomorphism of the target. -/
theorem ker_fderiv_equiv_comp {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (e : G ≃L[ℝ] G') (F : E → G) (x : E) :
    LinearMap.ker (fderiv ℝ (e ∘ F) x : E →ₗ[ℝ] G') =
      LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) := by
  rw [e.comp_fderiv]
  ext v
  simp

/-- A local equation with values in `ℝ^c` is a local defining submersion: an onto linear map to
`ℝ^c` has a continuous linear right inverse. -/
theorem IsLocalEquation.isLocalDefiningSubmersion {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation M x F) : IsLocalDefiningSubmersion M x F := by
  obtain ⟨hsm, hsurj, U, hU, hxU, hMU⟩ := hF
  exact ⟨U, hU, hxU, hsm.contDiffOn, hMU,
    (fderiv ℝ F x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)⟩

end Basic

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Set E} {x : E} {F : E → G}

/-- Every vector killed by the derivative at `x` of a local defining submersion of `M` at the
point `x` of `M` is the velocity at time `0` of a path that is smooth on an open interval around
`0`, stays in `M` on this interval and passes through `x` at time `0`. -/
theorem IsLocalDefiningSubmersion.exists_smooth_curve [CompleteSpace E]
    (hF : IsLocalDefiningSubmersion M x F) (hx : x ∈ M) {v : E} (hv : fderiv ℝ F x v = 0) :
    ∃ ε > 0, ∃ γ : ℝ → E, ContDiffOn ℝ ∞ γ (Set.Ioo (-ε) ε) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧ γ 0 = x ∧ HasDerivAt γ v 0 := by
  have hx0 : F x = 0 := hF.apply_eq_zero hx
  have hFd : DifferentiableAt ℝ F x := hF.differentiableAt
  obtain ⟨U, hU, hxU, hsm, hMU, s, hs⟩ := hF
  have hs' : ∀ y, fderiv ℝ F x (s y) = y := fun y => congrArg (fun g => g y) hs
  -- a smooth map that straightens `M` near `x`
  let Φ : E → E := fun e => e + s (F e - fderiv ℝ F x (e - x))
  have hΦsm : ContDiffOn ℝ ∞ Φ U :=
    contDiffOn_id.add (s.contDiff.comp_contDiffOn
      (hsm.sub ((fderiv ℝ F x).contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))))
  have hΦat : ∀ y ∈ U, ContDiffAt ℝ ∞ Φ y := fun y hy =>
    (hΦsm y hy).contDiffAt (hU.mem_nhds hy)
  have hΦx : Φ x = x := by simp [Φ, hx0]
  have hLΦ : ∀ e, fderiv ℝ F x (Φ e - x) = F e := by
    intro e
    have h1 : Φ e - x = (e - x) + s (F e - fderiv ℝ F x (e - x)) := by
      simp only [Φ]
      abel
    rw [h1, map_add, hs']
    abel
  have hΦd : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E +
        s.comp (fderiv ℝ F x - (fderiv ℝ F x).comp (ContinuousLinearMap.id ℝ E))) x :=
      (hasFDerivAt_id x).add (s.hasFDerivAt.comp x
        (hFd.hasFDerivAt.sub
          ((fderiv ℝ F x).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))))
    rw [h1.fderiv]
    ext e
    simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hΦ' : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
    have := ((hΦat x hxU).differentiableAt (by simp)).hasFDerivAt
    rw [hΦd] at this
    exact this
  -- the local inverse of `Φ` at `x`
  let P : OpenPartialHomeomorph E E := (hΦat x hxU).toOpenPartialHomeomorph Φ hΦ' hn
  have hPcoe : ∀ e, P e = Φ e := fun e => rfl
  have hxs : x ∈ P.source := (hΦat x hxU).mem_toOpenPartialHomeomorph_source hΦ' hn
  have hxt : x ∈ P.target := by
    have := (hΦat x hxU).image_mem_toOpenPartialHomeomorph_target hΦ' hn
    rwa [hΦx] at this
  have hPx : P.symm x = x := by
    have := P.left_inv hxs
    rwa [hPcoe, hΦx] at this
  -- the points of `U` where the derivative of `Φ` is invertible
  let N : Set E := U ∩ fderiv ℝ Φ ⁻¹' Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have hN : IsOpen N :=
    (hΦsm.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have hxN : x ∈ N := ⟨hxU, ContinuousLinearEquiv.refl ℝ E, by rw [hΦd]; rfl⟩
  let V : Set E := P.target ∩ P.symm ⁻¹' N
  have hV : IsOpen V := P.isOpen_inter_preimage_symm hN
  have hxV : x ∈ V := ⟨hxt, by rw [Set.mem_preimage, hPx]; exact hxN⟩
  have hsmooth : ∀ a ∈ V, ContDiffAt ℝ ∞ P.symm a := by
    rintro a ⟨hat, haU, f₀, hf₀⟩
    refine P.contDiffAt_symm hat (f₀' := f₀) ?_ (hΦat _ haU)
    have := ((hΦat _ haU).differentiableAt (by simp)).hasFDerivAt
    rw [← hf₀] at this
    exact this
  have hline : Continuous fun t : ℝ => x + t • v := by fun_prop
  have hpre : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' V) := hV.preimage hline
  have h0pre : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' V := by
    simpa using hxV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre 0 h0pre
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  refine ⟨ε, hε, fun t => P.symm (x + t • v), ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => x + t • v) t := by fun_prop
    exact ((hsmooth _ (hball ht)).comp t h1).contDiffWithinAt
  · intro t ht
    obtain ⟨hat, haU, -⟩ := hball ht
    have hΦa : Φ (P.symm (x + t • v)) = x + t • v := P.right_inv hat
    have hFa : F (P.symm (x + t • v)) = 0 := by
      rw [← hLΦ, hΦa, add_sub_cancel_left, map_smul, hv, smul_zero]
    have : P.symm (x + t • v) ∈ F ⁻¹' {0} ∩ U := ⟨hFa, haU⟩
    rw [← hMU] at this
    exact this.1
  · simp [hPx]
  · have h1 : HasFDerivAt P.symm
        (((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)
        (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      refine P.hasFDerivAt_symm hxt ?_
      rw [hPx]
      exact hΦ'
    have h2 : HasDerivAt (P.symm ∘ fun s : ℝ => x + s • v) v 0 := by
      simpa using h1.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x v)
    exact h2

/-- In a complete space, the derivative at the point of a local defining submersion of a
one-point set is injective: a vector that it kills is the velocity of a curve in the set, which
is constant. -/
theorem IsLocalDefiningSubmersion.injective_fderiv_of_singleton [CompleteSpace E]
    (hF : IsLocalDefiningSubmersion {x} x F) : Function.Injective (fderiv ℝ F x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨ε, hε, γ, -, hγM, -, hγ⟩ := hF.exists_smooth_curve rfl hv
  have hconst : γ =ᶠ[𝓝 0] fun _ => x :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) hε) fun t ht => hγM t ht
  exact hγ.unique ((hasDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hconst)

end Curves

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function that is smooth at every point of an open set containing a closed ball becomes a
smooth function on the whole space, equal to the given one near the centre of the ball, when it
is multiplied by a bump function of that ball. -/
theorem exists_contDiff_eventuallyEq_of_contDiffAt {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {G : E → G'} {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    (hG : ∀ y ∈ O, ContDiffAt ℝ ∞ G y) :
    ∃ F : E → G', ContDiff ℝ ∞ F ∧ ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ∀ y ∈ V, F y = G y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO x hx
  let f : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun y => f y • G y, contDiff_iff_contDiffAt.2 fun y => ?_, Metric.ball x (ε / 4),
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    fun y hy => hball (Metric.ball_subset_ball (by linarith) hy), fun y hy => ?_⟩
  · by_cases hy : y ∈ O
    · exact f.contDiffAt.smul (hG y hy)
    · have hd : ε / 2 < dist y x := by
        by_contra hcon
        exact hy (hball (Metric.mem_ball.2 (by linarith [not_lt.1 hcon])))
      have hev : (fun z => f z • G z) =ᶠ[𝓝 y] fun _ => (0 : G') := by
        have hop : IsOpen {z : E | ε / 2 < dist z x} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hop.mem_nhds hd] with z hz
        rw [f.zero_of_le_dist (le_of_lt hz), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have h1 : f y = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [h1, one_smul]

/-- In a finite-dimensional space, the derivative at `x` of a local defining submersion of `M` at
`x` has the kernel of the derivative of a local equation of `M` at `x` with values in `ℝ^c`: the
submersion is composed with a linear isomorphism of its target with `ℝ^c` and made smooth on the
whole space by a bump function. -/
theorem IsLocalDefiningSubmersion.exists_isLocalEquation {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M : Set E} {x : E} {F : E → G} (hF : IsLocalDefiningSubmersion M x F) :
    ∃ (c : ℕ) (F' : E → Fin c → ℝ), IsLocalEquation M x F' ∧
      LinearMap.ker (fderiv ℝ F' x : E →ₗ[ℝ] Fin c → ℝ) =
        LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] G) := by
  obtain ⟨U, hU, hxU, hsm, hMU, s, hs⟩ := hF
  have hs' : ∀ y, fderiv ℝ F x (s y) = y := fun y => congrArg (fun g => g y) hs
  have hinj : Function.Injective (s : G →ₗ[ℝ] E) := fun a b hab => by
    have h := congrArg (fderiv ℝ F x) hab
    simpa only [ContinuousLinearMap.coe_coe, hs'] using h
  have : FiniteDimensional ℝ G := FiniteDimensional.of_injective (s : G →ₗ[ℝ] E) hinj
  let e : G ≃L[ℝ] (Fin (Module.finrank ℝ G) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨F', hF'sm, V, hV, hxV, hVU, hF'V⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hU hxU
    (fun y hy => ((e.contDiff.comp_contDiffOn hsm) y hy).contDiffAt (hU.mem_nhds hy))
  have hev : F' =ᶠ[𝓝 x] e ∘ F := Filter.eventually_of_mem (hV.mem_nhds hxV) hF'V
  have hder : fderiv ℝ F' x = (e : G →L[ℝ] Fin (Module.finrank ℝ G) → ℝ).comp (fderiv ℝ F x) := by
    rw [hev.fderiv_eq, e.comp_fderiv]
  refine ⟨Module.finrank ℝ G, F', ⟨hF'sm, fun y => ⟨s (e.symm y), ?_⟩, V, hV, hxV, ?_⟩, ?_⟩
  · rw [hder]
    simp [hs']
  · ext y
    constructor
    · rintro ⟨hyM, hyV⟩
      have hy : y ∈ F ⁻¹' {0} ∩ U := hMU ▸ ⟨hyM, hVU hyV⟩
      have hy0 : F y = 0 := hy.1
      exact ⟨by simp [hF'V y hyV, hy0], hyV⟩
    · rintro ⟨hy0, hyV⟩
      have h1 : e (F y) = 0 := (hF'V y hyV).symm.trans hy0
      have h0 : F y = 0 := by simpa using h1
      have hy : y ∈ M ∩ U := hMU ▸ ⟨h0, hVU hyV⟩
      exact ⟨hy.1, hyV⟩
  · rw [hder]
    ext v
    simp

end FiniteDimensional

end HigherBord
