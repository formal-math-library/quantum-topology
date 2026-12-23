/-
The transports of a unitary connection on a line bundle over the connections.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.ChernSimons.PhaseTransport
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The transports of a unitary connection

A frame of unit vectors identifies a Hermitian line bundle over the connections of a surface bundle
with the trivial line, and a unitary connection with `d + 2πi θ`. So its transports exist and are
unique and unitary, compose, do not depend on the parametrisation and depend smoothly on the path.

## Main results

* `ChernSimons.IsUnitaryConnection.exists_equiv`: the trivialisation by a frame.
* `ChernSimons.IsUnitaryConnection.exists_transport`, `ChernSimons.IsUnitaryConnection.comp_eq`,
  `ChernSimons.IsUnitaryConnection.reparam_eq`, `ChernSimons.IsUnitaryConnection.smooth_parallel`,
  `ChernSimons.IsUnitaryConnection.smooth_transport`: the properties of the transports.
* `ChernSimons.isUnitaryConnection_phase`: the phases of a smooth one-form.
-/

open Bundle Set ChernSimons.SurfaceBundle
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {L : P.Connection → Type} [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A unit vector identifies a line with `ℂ`. -/
theorem SurfaceBundle.IsSmoothHermitianLineBundle.exists_equiv
    (hL : P.IsSmoothHermitianLineBundle L unit smooth) {A : P.Connection} {e : L A}
    (he : e ∈ unit A) : ∃ ε : L A ≃ₗ[ℂ] ℂ, ε e = 1 ∧ unit A = ε ⁻¹' Metric.sphere 0 1 := by
  obtain ⟨h1, u, hu, hA⟩ := hL.1 A
  rw [hA] at he ⊢
  obtain ⟨c, rfl⟩ := he
  have he0 : (c : ℂ) • u ≠ 0 := smul_ne_zero (Circle.coe_ne_zero c) hu
  let ε := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (L A) ((c : ℂ) • u))
    ⟨smul_left_injective ℂ he0, (finrank_eq_one_iff_of_nonzero' _ he0).1 h1⟩).symm
  have hε : ∀ z : ℂ, ε (z • (c : ℂ) • u) = z := ε.apply_symm_apply
  refine ⟨ε, by simpa using hε 1, Set.ext fun v => ⟨?_, fun hv => ?_⟩⟩
  · rintro ⟨b, rfl⟩
    have hb := hε (b / c : Circle)
    rw [smul_smul, ← Circle.coe_mul, div_mul_cancel] at hb
    exact mem_sphere_zero_iff_norm.2 (hb ▸ Circle.norm_coe _)
  · let z : Circle := ⟨ε v, hv⟩
    exact ⟨z * c, (mul_smul (z : ℂ) (c : ℂ) u).trans (ε.symm_apply_apply v)⟩

section Transport

variable {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop}
  (h : IsUnitaryConnection P L unit smooth R)

include h

namespace IsUnitaryConnection

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- **A unitary connection in a frame.** The lines are identified with `ℂ` so that the unit vectors
are the circle, the smooth sections those of the trivial line and the transports the phases of a
smooth one-form. -/
theorem exists_equiv :
    ∃ (ε : ∀ A, L A ≃ₗ[ℂ] ℂ) (θ : P.Connection → P.Variation →ₗ[ℝ] ℝ), P.IsSmoothOneForm θ ∧
      (∀ A, unit A = ε A ⁻¹' Metric.sphere 0 1) ∧
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → P.Connection), P.IsSmoothFamily γ → ∀ σ, smooth V γ σ ↔
          IsCurvewiseSmooth V γ fun v => ε (γ v) (σ v)) ∧
      ∀ γ, P.IsSmoothFamily γ → ∀ a b T, R γ a b T ↔
        IsPhaseTransport θ γ a b ((ε (γ a)).arrowCongr (ε (γ b)) T) := by
  obtain ⟨hL, e, θ, he, hs, hR⟩ := h
  choose ε hε hu using fun A => hL.exists_equiv (he A)
  refine ⟨ε, θ, fun V _ _ _ γ d hγ hd => (hs V γ d hγ hd).2, hu, fun V _ _ _ γ hγ σ => ?_,
    fun γ hγ a b T => ?_⟩
  · obtain ⟨d, hd, -⟩ := exists_hasVariation hγ
    obtain ⟨e₀, he₀, hs₀⟩ := (hL.2 V γ hγ).1
    have h0 : ∀ v, ε (γ v) (e₀ v) ≠ 0 := fun v =>
      ne_zero_of_mem_unit_sphere ⟨_, (hu (γ v)).subset (he₀ v)⟩
    have key : ∀ σ : ∀ v, L (γ v), smooth V γ σ ↔
        IsCurvewiseSmooth V γ fun v => ε (γ v) (σ v) / ε (γ v) (e₀ v) := fun σ => by
      have e : σ = fun v => (ε (γ v) (σ v) / ε (γ v) (e₀ v)) • e₀ v := funext fun v =>
        (ε (γ v)).injective (by simp [h0])
      exact (iff_of_eq (congrArg _ e)).trans (hs₀ fun v => ε (γ v) (σ v) / ε (γ v) (e₀ v))
    have h1 := (key _).1 (hs V γ (fun v u => d v u) hγ hd).1
    simp only [hε] at h1
    rw [key]
    refine forall_congr' fun c => forall_congr' fun hc => ⟨fun h => ?_, fun h => ?_⟩
    · simpa [h0] using h.mul ((h1 c hc).inv fun t => one_div_ne_zero (h0 (c t)))
    · simpa [div_eq_mul_inv] using h.mul (h1 c hc)
  · rw [hR γ hγ, isPhaseTransport_iff]
    refine exists_congr fun d => and_congr_right fun _ => ?_
    rw [← (ε (γ b)).injective.eq_iff]
    simp [hε, ← (ε (γ a)).symm_apply_eq.2 (hε (γ a)).symm]

variable {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)

include hγ

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Along a smooth path there is exactly one transport for every interval; it is bijective and keeps
unit vectors. -/
theorem exists_transport (a b : ℝ) :
    ∃ T, R γ a b T ∧ (∀ T', R γ a b T' → T' = T) ∧ Function.Bijective T ∧
      MapsTo T (unit (γ a)) (unit (γ b)) := by
  obtain ⟨ε, θ, -, hu, -, hR⟩ := h.exists_equiv
  obtain ⟨S, hS, huniq, hbij, hmap⟩ := exists_isPhaseTransport (θ := θ) hγ a b
  refine ⟨((ε (γ a)).arrowCongr (ε (γ b))).symm S,
    (hR γ hγ a b _).2 (by rwa [LinearEquiv.apply_symm_apply]), fun T' hT' => ?_,
    (ε (γ b)).symm.bijective.comp (hbij.comp (ε (γ a)).bijective), fun v hv => ?_⟩
  · rw [← huniq _ ((hR γ hγ a b T').1 hT'), LinearEquiv.symm_apply_apply]
  · rw [hu] at hv ⊢
    simpa using hmap hv

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transports compose. -/
theorem comp_eq {a b c : ℝ} {T : L (γ a) →ₗ[ℂ] L (γ b)} {T' : L (γ b) →ₗ[ℂ] L (γ c)}
    {T'' : L (γ a) →ₗ[ℂ] L (γ c)} (hT : R γ a b T) (hT' : R γ b c T') (hT'' : R γ a c T'') :
    T'' = T'.comp T := by
  obtain ⟨ε, θ, hθ, -, -, hR⟩ := h.exists_equiv
  refine ((ε (γ a)).arrowCongr (ε (γ c))).injective ?_
  rw [LinearEquiv.arrowCongr_comp _ (ε (γ b))]
  exact IsPhaseTransport.comp_eq hθ hγ ((hR γ hγ a b T).1 hT) ((hR γ hγ b c T').1 hT')
    ((hR γ hγ a c T'').1 hT'')

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transports do not depend on the parametrisation. -/
theorem reparam_eq {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {a b : ℝ}
    {T T' : L (γ (r a)) →ₗ[ℂ] L (γ (r b))} (hT : R (fun t => γ (r t)) a b T)
    (hT' : R γ (r a) (r b) T') : T = T' := by
  obtain ⟨ε, θ, hθ, -, -, hR⟩ := h.exists_equiv
  exact ((ε (γ (r a))).arrowCongr (ε (γ (r b)))).injective (IsPhaseTransport.reparam_eq hθ hγ hr
    ((hR _ (hγ.comp hr) a b T).1 hT) ((hR γ hγ _ _ T').1 hT'))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Parallel sections are smooth. -/
theorem smooth_parallel {σ : ∀ t, L (γ t)} (hσ : ∀ t T, R γ 0 t T → T (σ 0) = σ t) :
    smooth ℝ γ σ := by
  obtain ⟨ε, θ, hθ, -, hs, hR⟩ := h.exists_equiv
  refine (hs ℝ γ hγ σ).2 fun c hc => (contDiff_phaseTransport hθ hγ
    (σ := fun t => ε (γ t) (σ t)) fun t S hS => ?_).comp hc
  rw [← hσ t (((ε (γ 0)).arrowCongr (ε (γ t))).symm S)
    ((hR γ hγ 0 t _).2 (by rwa [LinearEquiv.apply_symm_apply]))]
  simp

omit hγ

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Transport along a smooth family of paths takes smooth sections to smooth sections. -/
theorem smooth_transport {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Γ : V × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ)
    {σ : ∀ v, L (Γ (v, 0))} {τ : ∀ v, L (Γ (v, 1))}
    (hτ : ∀ v T, R (fun t => Γ (v, t)) 0 1 T → T (σ v) = τ v)
    (hσ : smooth V (fun v => Γ (v, 0)) σ) : smooth V (fun v => Γ (v, 1)) τ := by
  obtain ⟨ε, θ, hθ, -, hs, hR⟩ := h.exists_equiv
  have h0 : ∀ s : ℝ, P.IsSmoothFamily fun v : V => Γ (v, s) := fun s =>
    hΓ.comp (contDiff_id.prodMk contDiff_const)
  refine (hs V _ (h0 1) τ).2 fun c hc => contDiff_phaseTransport_family hθ hΓ
    (σ := fun v => ε (Γ (v, 0)) (σ v)) (τ := fun v => ε (Γ (v, 1)) (τ v)) (fun v S hS => ?_) hc
    ((hs V _ (h0 0) σ).1 hσ c hc)
  rw [← hτ v (((ε (Γ (v, 0))).arrowCongr (ε (Γ (v, 1)))).symm S)
    ((hR (fun t => Γ (v, t)) (hΓ.comp (contDiff_const.prodMk contDiff_id)) 0 1 _).2
      (by rwa [LinearEquiv.apply_symm_apply]))]
  simp

end IsUnitaryConnection

end Transport

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The phases of a smooth one-form are a unitary connection on the trivial line. -/
theorem isUnitaryConnection_phase {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ}
    (hθ : P.IsSmoothOneForm θ) :
    IsUnitaryConnection P (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport θ) :=
  ⟨isSmoothHermitianLineBundle_trivialLine P, fun _ => (1 : ℂ), θ, fun _ => by simp,
    fun V _ _ _ γ d hγ hd => ⟨fun c _ => contDiff_const, hθ V γ d hγ hd⟩,
    fun _ _ _ _ _ => isPhaseTransport_iff⟩

end ChernSimons

end
