/-
The Chern–Simons lines as a smooth Hermitian line bundle and the smoothness of its transports.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.ChernSimons.Prequantum.RadialSection
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.ChernSimons.Variations

/-!
# The smooth line bundle over connections

Smooth sections along a smooth family are the smooth multiples of one of unit norm, and the
transports along a smooth family of paths take smooth sections to smooth sections.

## Main results

* `ChernSimons.isSmoothHermitianLineBundle_lineOf`
* `ChernSimons.isSmoothSection_of_transport`
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : V → P.Connection}

/-- A smooth section pulls back along smooth maps of parameters. -/
theorem IsSmoothSection.comp_param {σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field
    (γ v)).connection}
    (hσ : IsSmoothSection D P γ σ) {r : W → V} (hr : ContDiff ℝ ∞ r) :
    IsSmoothSection D P (fun w => γ (r w)) fun w => σ (r w) :=
  ⟨hσ.1.comp hr, fun c hc => hσ.2 (fun t => r (c t)) (hr.comp hc)⟩

/-- A section is a smooth multiple of a smooth section of unit norm along every curve exactly
when it is smooth. -/
theorem isSmoothSection_smul_iff {ρ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field
    (γ v)).connection}
    (hρ : ∀ v, IsUnitVector D (ρ v)) (hρs : IsSmoothSection D P γ ρ) (f : V → ℂ) :
    IsSmoothSection D P γ (fun v => f v • ρ v) ↔
      ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t) := by
  refine ⟨fun h c hc => ?_, hρs.smul⟩
  obtain ⟨K, k, hK, hk, hkK⟩ :=
    SurfaceBundle.exists_classifyingFamily (D := D) (hρs.1.comp hc)
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ (c 0)))
  let F : ∀ t, PrincipalBundle.connectionMaps D.connection (γ (c t)).1 := fun t =>
    ⟨_, SurfaceBundle.IsFamilyMap.slice hK t⟩
  have h1 := h.2 c hc K k hk hK hkK F (fun _ _ => rfl) y
  have h2 := hρs.2 c hc K k hk hK hkK F (fun _ _ => rfl) y
  have hne : ∀ t, (ρ (c t)).1 (F t) y /
      D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain ≠ 0 := fun t =>
    norm_ne_zero_iff.1 (by
      rw [norm_div, UniversalData.productPhase, D.norm_cochainPhase, hρ (c t) (F t) y, div_one]
      exact one_ne_zero)
  have hq : ContDiff ℝ ∞ fun t =>
      (f (c t) • ρ (c t)).1 (F t) y /
          D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain /
        ((ρ (c t)).1 (F t) y / D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain) := by
    simp only [div_eq_mul_inv] at h1 h2 hne ⊢
    exact h1.mul (h2.inv hne)
  convert hq using 1
  funext t
  exact ((div_eq_iff (hne t)).2 (mul_div_assoc _ _ _)).symm

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Every choice of vectors is a multiple of one of unit norm. -/
theorem exists_coefficient {ρ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field
    (γ v)).connection}
    (hρ : ∀ v, IsUnitVector D (ρ v)) (σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field
        (γ v)).connection) :
    ∃ f : V → ℂ, σ = fun v => f v • ρ v := by
  have h : ∀ v, ∃ c : ℂ, σ v = c • ρ v := fun v => by
    obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D (P.field (γ v))
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ v))
    obtain ⟨a, ha⟩ := hspan (σ v)
    obtain ⟨b, hb⟩ := hspan (ρ v)
    have hb0 : b ≠ 0 := fun h0 => by
      have := hρ v F y
      rw [hb, h0, zero_smul] at this
      simp at this
    exact ⟨a / b, by rw [ha, hb, smul_smul, div_mul_cancel₀ a hb0]⟩
  choose f hf using h
  exact ⟨f, funext hf⟩

variable (D P) in
/-- **The Chern–Simons lines form a smooth Hermitian line bundle**, given smooth unit sections
along smooth families. -/
theorem isSmoothHermitianLineBundle_lineOf
    (hframe : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ →
        ∃ σ, (∀ v, IsUnitVector D (σ v)) ∧ IsSmoothSection D P γ σ) :
    P.IsSmoothHermitianLineBundle (fun A => D.line (P.field A).surface.orientation
        (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation
          (P.field A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) := by
  refine ⟨fun A => ?_, fun V _ _ _ γ hγ => ⟨?_, fun W _ _ _ r hr σ hσ => hσ.comp_param hr⟩⟩
  · obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D (P.field A)
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
    have hu0 : u ≠ 0 := fun h0 => by
      have := hu F y
      rw [h0] at this
      simp at this
    refine ⟨finrank_eq_one u hu0 fun s => (hspan s).imp fun c hc => hc.symm, u, hu0,
      Set.ext fun v => ⟨fun hv => ?_, ?_⟩⟩
    · obtain ⟨c, rfl⟩ := hspan v
      have h1 : ‖c * u.1 F y‖ = 1 := hv F y
      rw [norm_mul, hu F y, mul_one] at h1
      exact ⟨⟨c, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    · rintro ⟨c, rfl⟩ F' y'
      show ‖(c : ℂ) * u.1 F' y'‖ = 1
      rw [norm_mul, hu F' y', mul_one, Circle.norm_coe]
  · obtain ⟨σ, hσ, hσs⟩ := hframe V γ hγ
    exact ⟨σ, hσ, isSmoothSection_smul_iff hσ hσs⟩

/-- **Transport depends smoothly on the path**: along a smooth family of paths it takes smooth
sections to smooth sections, given the two-form whose integrals it has as holonomy. -/
theorem isSmoothSection_of_transport [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ) (halt : ∀ a, w a a = 0)
    (hsmooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (a b : V → P.Variation), P.IsSmoothVariationFamily a → P.IsSmoothVariationFamily b →
        ContDiff ℝ ∞ fun v => w (a v) (b v))
    (hclosed : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection) (d : V → V → P.Variation),
      P.IsSmoothFamily γ → (∀ v u, P.HasVariation γ v u (d v u)) →
      ∀ v x y z : V, fderiv ℝ (fun v' => w (d v' y) (d v' z)) v x +
        fderiv ℝ (fun v' => w (d v' z) (d v' x)) v y +
        fderiv ℝ (fun v' => w (d v' x) (d v' y)) v z = 0)
    (hcurv : ∀ Γ : ℝ × ℝ → P.Connection, P.IsSmoothFamily Γ → ∃ a b : ℝ × ℝ → P.Variation,
      (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
      ∀ Tb Tr Tl Tt, IsTransport D P (fun s => Γ (s, 0)) 0 1 Tb →
        IsTransport D P (fun t => Γ (1, t)) 0 1 Tr →
        IsTransport D P (fun t => Γ (0, t)) 0 1 Tl →
        IsTransport D P (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
          Tr (Tb σ) = Complex.exp (-2 * Real.pi * Complex.I *
            ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) : ℝ) : ℂ)) •
              Tt (Tl σ))
    (Γ : V × ℝ → P.Connection) (hΓ : P.IsSmoothFamily Γ)
    (σ : ∀ v, D.line (P.field (Γ (v, 0))).surface.orientation (P.field (Γ (v, 0))).connection) (τ :
        ∀ v, D.line (P.field (Γ (v, 1))).surface.orientation (P.field (Γ (v, 1))).connection)
    (hτ : ∀ v T, IsTransport D P (fun t => Γ (v, t)) 0 1 T → T (σ v) = τ v)
    (hσ : IsSmoothSection D P (fun v => Γ (v, 0)) σ) :
    IsSmoothSection D P (fun v => Γ (v, 1)) τ := by
  obtain ⟨d, hd, hdsmooth⟩ := SurfaceBundle.exists_hasVariation hΓ
  obtain ⟨ρ, θ, hρ, hρs, hθ, hlaw, -⟩ := exists_radialSection w halt
    (fun γ hγ => And.intro (connection_clauses (D := D) (P := P) γ hγ).1
      (And.intro (connection_clauses (D := D) (P := P) γ hγ).2.1
        (connection_clauses (D := D) (P := P) γ hγ).2.2.1))
    hcurv Γ hΓ (fun v u => d v u) hd (fun x y => hsmooth _ _ _ (hdsmooth x) (hdsmooth y))
    (hclosed _ Γ (fun v u => d v u) hΓ hd)
  have h0 : ContDiff ℝ ∞ fun v : V => (v, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have h1 : ContDiff ℝ ∞ fun v : V => (v, (1 : ℝ)) := contDiff_id.prodMk contDiff_const
  obtain ⟨f, rfl⟩ := exists_coefficient (γ := fun v => Γ (v, 0)) (fun v => hρ (v, 0)) σ
  have hf := (isSmoothSection_smul_iff (γ := fun v => Γ (v, 0)) (fun v => hρ (v, 0))
    (hρs.comp_param h0) f).1 hσ
  let g : V → ℝ := fun v => ∫ t in (0 : ℝ)..1, θ (v, t) ((0 : V), (1 : ℝ))
  have hg : ContDiff ℝ ∞ g :=
    contDiff_intervalIntegral_of_contDiff (hθ.clm_apply contDiff_const)
  have e : τ = fun v => (f v * Complex.exp (-Complex.I * (g v : ℂ))) • ρ (v, 1) := by
    funext v
    have hc : ContDiff ℝ ∞ fun t : ℝ => (v, t) := contDiff_const.prodMk contDiff_id
    obtain ⟨T, hT, -⟩ := exists_isTransport (D := D) (hΓ.comp hc) 0 1
    rw [← hτ v T hT, map_smul, hlaw _ hc 0 1 T hT, smul_smul]
    congr 5
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show deriv (fun t : ℝ => (v, t)) t = ((0 : V), (1 : ℝ)) from
      ((hasDerivAt_const t v).prodMk (hasDerivAt_id t)).deriv]
  rw [e]
  refine (hρs.comp_param h1).smul fun c hc => (hf c hc).mul ?_
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg.comp hc))).cexp

end ChernSimons
