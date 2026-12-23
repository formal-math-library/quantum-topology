/-
Tests of the connection, the gauge action, the curvature and the quotient of the line bundle.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.ChernSimons.Classical.Prequantum.Sanity
import Canon.Geometry.Manifold.HermitianLineConnection.Sanity
import Canon.Lemmas.ChernSimons.CircleAction.TorusCurvature
import Canon.Lemmas.ChernSimons.FrameTransport
import Canon.Lemmas.ChernSimons.PrequantumConnection
import Canon.Lemmas.ChernSimons.SphereTransport
import Canon.Lemmas.ChernSimons.TorusAtiyahBottPhase
import Canon.Lemmas.ChernSimons.UnitsLoopForm
import Canon.Lemmas.FurtherTheory.ChernSimons.FlatVariation
import Canon.Lemmas.FurtherTheory.ChernSimons.LineHolonomy
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Moduli
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Quotient
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Level
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.UnitsCharacter
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests of the connection, gauge action, curvature and quotient

* The product of coordinates on the Lie algebra of the circle is nondegenerate, zero is not. On
  the nonabelian group `ℍˣ` the trace form `Re (x y)` is, and the form `Re x Re y` is not.
* A unitary connection transports constant paths by the identity and smooth sections to smooth
  sections, and its parallel sections are the solutions of `∇σ = 0` for a smooth covariant
  derivative. It is by isometries on the Chern–Simons lines, and its transports determine the
  curvature, whose integral over a square with constant boundary is an integer.
* The phases of a smooth one-form `θ` on the connections are a unitary connection on the trivial
  line with curvature form `-dθ`. For the circle bundle on the torus one of them has the form
  `-2 ∫ ⟨a ∧ b⟩` of the source and no other; its transports depend on more than the ends.
* For universal data of the circle, which exist, the cylinder transports on the Chern–Simons lines
  of the connections of the torus are a unitary connection with curvature form `-2 ∫ ⟨a ∧ b⟩`,
  this form is nonzero, and they have no other.
* On the real units over the torus the identity lifts preserve the connection of an invariant
  one-form and not that of a one-form at a point. A character of the gauge group gives a lift
  exactly when it is continuous, and there are others.
* On the sphere with the trivial group the cylinder transports are a unitary connection of curvature
  zero that the gauge lifts preserve; a phase growing with the interval, zero maps, a lift by `-1`
  and arbitrary maps fail.
* For every compact group, level and bundle the cylinder transports are a connection with curvature
  form `-2 ∫ ⟨a ∧ b⟩` that the gauge lifts preserve, and the classes have a quotient.
* The classes are the orbits; the smooth maps out of a quotient are those that are smooth on
  smooth families; its differential on flat variations, its two-form and its line bundle are
  unique, stabilisers act trivially, and its form pulls back to `-2 ∫ ⟨a ∧ b⟩`, which gives the
  holonomy of the line bundle around squares.
* For the circle on the torus, at `k` times the square of the first Chern class, the quotient is the
  two-torus of periods with the two-form `-2k dp₀ ∧ dp₁`. Unless `k` is zero no other multiple of it
  will do. The holonomy around a rectangle with sides `r` and `s` is `exp (-4πi k r s)`.
* At level zero the values identify the lines with the trivial flat line. On the sphere with the
  trivial group the point with the line `ℂ` is the quotient and twice the value gives none.
-/

namespace ChernSimons.PrequantumBundleSanity

noncomputable section

open Bundle MulOpposite Set SurfaceBundle
open scoped Manifold ContDiff

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

section Bundle

variable {L : P.Connection → Type} [∀ A, AddCommGroup (L A)] [∀ A, Module ℂ (L A)]
  {unit : ∀ A, Set (L A)}
  {smooth : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection), (∀ v, L (γ v)) → Prop}
  {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ), (L (γ a) →ₗ[ℂ] L (γ b)) → Prop}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A unitary connection transports a constant path by the identity. -/
theorem transport_const (h : IsUnitaryConnection P L unit smooth R) (A : P.Connection) {a b : ℝ}
    {T : L A →ₗ[ℂ] L A} (hT : R (fun _ => A) a b T) : T = LinearMap.id := by
  have hA : P.IsSmoothFamily fun _ : ℝ => A := A.2.contMDiff.comp contMDiff_snd
  obtain ⟨T₀, hT₀, -, hbij, -⟩ := h.exists_transport hA 0 0
  rw [h.reparam_eq hA (r := fun _ => 0) contDiff_const hT hT₀]
  exact LinearMap.ext fun σ =>
    hbij.injective (LinearMap.congr_fun (h.comp_eq hA hT₀ hT₀ hT₀) σ).symm

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Transport along a smooth family of paths takes smooth sections to smooth sections. -/
theorem smooth_transport (h : IsUnitaryConnection P L unit smooth R) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Γ : V × ℝ → P.Connection}
    (hΓ : P.IsSmoothFamily Γ) {σ : ∀ v, L (Γ (v, 0))} {τ : ∀ v, L (Γ (v, 1))}
    (hτ : ∀ v T, R (fun t => Γ (v, t)) 0 1 T → T (σ v) = τ v)
    (hσ : smooth V (fun v => Γ (v, 0)) σ) : smooth V (fun v => Γ (v, 1)) τ :=
  h.smooth_transport hΓ hτ hσ

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transports are those of a covariant derivative `∇` with `∇e = 2πi θ ⊗ e` for a unit section
`e`: a section `f e` along a path is parallel exactly when `f' + 2πi θ(γ') f = 0`. -/
theorem exists_parallel_iff (h : IsUnitaryConnection P L unit smooth R) :
    ∃ (e : ∀ A, L A) (θ : P.Connection → P.Variation →ₗ[ℝ] ℝ), (∀ A, e A ∈ unit A) ∧
      ∀ (γ : ℝ → P.Connection) (d : ℝ → P.Variation), P.IsSmoothFamily γ →
        (∀ t, P.HasVariation γ t 1 (d t)) → ∀ f : ℝ → ℂ,
          (∀ t T, R γ 0 t T → T (f 0 • e (γ 0)) = f t • e (γ t)) ↔
            ∀ t, HasDerivAt f (-(2 * Real.pi * Complex.I * θ (γ t) (d t) * f t)) t := by
  have hT := fun (γ : ℝ → P.Connection) (hγ : P.IsSmoothFamily γ) => h.exists_transport hγ 0
  obtain ⟨hL, e, θ, he, hs, hR⟩ := h
  choose ε hε _ using fun A => hL.exists_equiv (he A)
  refine ⟨e, θ, he, fun γ d hγ hd f => ?_⟩
  have hθ := contDiff_integrand (fun V _ _ _ γ d hγ hd => (hs V γ d hγ hd).2) hγ hd
  set c : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I *
    ((∫ s in (0 : ℝ)..t, θ (γ s) (d s) : ℝ) : ℂ)) with hc
  have hc' : ∀ t, HasDerivAt c (-(2 * Real.pi * Complex.I * θ (γ t) (d t) * c t)) t := fun t => by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hθ.continuous.intervalIntegrable 0 t)
      hθ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hθ.continuous.continuousAt)
    refine ((h1.ofReal_comp.const_mul (-2 * Real.pi * Complex.I)).cexp).congr_deriv ?_
    simp only [hc]
    ring
  have hT' : (∀ t T, R γ 0 t T → T (f 0 • e (γ 0)) = f t • e (γ t)) ↔ ∀ t, f t = f 0 * c t := by
    refine forall_congr' fun t => ⟨fun h => ?_, fun h T hRT => ?_⟩
    · obtain ⟨T, hRT, -⟩ := hT γ hγ t
      obtain ⟨d', hd', e1⟩ := (hR γ hγ 0 t T).1 hRT
      obtain rfl : d' = d := funext fun t => (hd' t).unique (hd t)
      have e2 := congrArg (ε (γ t)) ((h T hRT).symm.trans (map_smul T _ _))
      simpa only [e1, map_smul, hε, smul_eq_mul, mul_one] using e2
    · obtain ⟨d', hd', e1⟩ := (hR γ hγ 0 t T).1 hRT
      obtain rfl : d' = d := funext fun t => (hd' t).unique (hd t)
      rw [map_smul, e1, smul_smul, h]
  have hc0 : c 0 = 1 := by simp [hc]
  rw [hT']
  refine ⟨fun h t => ?_, fun h t => ?_⟩
  · have h1 := (hc' t).const_mul (f 0)
    rw [← funext h] at h1
    exact h1.congr_deriv (by rw [h t]; ring)
  · have hne : ∀ t, c t ≠ 0 := fun t => Complex.exp_ne_zero _
    have h1 : ∀ t, HasDerivAt (fun t => f t / c t) 0 t := fun t =>
      ((h t).div (hc' t) (hne t)).congr_deriv (by ring)
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    rwa [hc0, div_one, div_eq_iff (hne t)] at h2

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A lift lifts the identity to the identity. -/
theorem lift_id {Q : ∀ (_ : P.Gauge) (A' A : P.Connection), (L A →ₗ[ℂ] L A') → Prop}
    (h : IsInvariantLift P L unit smooth R Q) {φ : P.Gauge}
    (hφ : ∀ q, φ.toDiffeomorph q = q) {A : P.Connection} (hA : P.IsPullback φ A A)
    {Ψ : L A →ₗ[ℂ] L A} (hΨ : Q φ A A Ψ) : Ψ = LinearMap.id := by
  obtain ⟨Ψ₀, hΨ₀, huniq, hbij, -⟩ := h.2.2.1 φ A A hA
  obtain rfl := huniq Ψ hΨ
  exact LinearMap.ext fun σ => hbij.injective (LinearMap.congr_fun
    ((h.2.2.2.1 φ φ φ A A A (fun q => by rw [hφ, hφ]) hA hA).2 Ψ Ψ Ψ hΨ hΨ hΨ) σ).symm

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The connection that a lift preserves exists: between any two points of a smooth path there is
exactly one transport, and it keeps unit vectors. -/
theorem lift_existsUnique_transport
    {Q : ∀ (_ : P.Gauge) (A' A : P.Connection), (L A →ₗ[ℂ] L A') → Prop}
    (h : IsInvariantLift P L unit smooth R Q) {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    (a b : ℝ) : ∃ T, R γ a b T ∧ (∀ T', R γ a b T' → T' = T) ∧ MapsTo T (unit (γ a)) (unit (γ b)) :=
  let ⟨T, hT, huniq, _, hunit⟩ := h.1.exists_transport hγ a b
  ⟨T, hT, huniq, hunit⟩

variable {Ω Ω' : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The integral of a curvature form over a square with constant boundary is an integer. -/
theorem integral_mem_int_of_hasCurvatureForm (h : HasCurvatureForm P L unit smooth R Ω)
    {Γ : ℝ × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ) {A : P.Connection}
    (h0 : ∀ s, Γ (s, 0) = A) (h1 : ∀ s, Γ (s, 1) = A) (h2 : ∀ t, Γ (0, t) = A)
    (h3 : ∀ t, Γ (1, t) = A) :
    ∃ a b : ℝ × ℝ → P.Variation,
      (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
      ∃ k : ℤ, (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Ω (Γ (s, t)) (a (s, t)) (b (s, t))) = k := by
  obtain ⟨a, b, hab, hsq⟩ := h.2.2 Γ hΓ
  have key : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → (∀ t, γ t = A) →
      ∃ T, R γ 0 1 T ∧ ∀ σ, HEq (T σ) σ := fun γ hγ e => by
    obtain rfl : γ = fun _ => A := funext e
    obtain ⟨T, hT, -⟩ := h.1.exists_transport hγ 0 1
    exact ⟨T, hT, fun σ => heq_of_eq (by rw [transport_const h.1 A hT, LinearMap.id_apply])⟩
  obtain ⟨Tb, hb, eb⟩ := key _ (hΓ.comp (contDiff_id.prodMk contDiff_const)) h0
  obtain ⟨Tr, hr, er⟩ := key _ (hΓ.comp (contDiff_const.prodMk contDiff_id)) h3
  obtain ⟨Tl, hl, el⟩ := key _ (hΓ.comp (contDiff_const.prodMk contDiff_id)) h2
  obtain ⟨Tt, ht, et⟩ := key _ (hΓ.comp (contDiff_id.prodMk contDiff_const)) h1
  refine ⟨a, b, hab, ?_⟩
  obtain ⟨u, hu, -⟩ := (h.1.1.1 (Γ (0, 0))).2
  have e := hsq Tb Tr Tl Tt hb hr hl ht u
  have e1 : HEq (Tr (Tb u)) u := (er _).trans (eb u)
  have e2 : HEq (Tt (Tl u)) u := (et _).trans (el u)
  have hb' : Tr (Tb u) = Tt (Tl u) := eq_of_heq (e1.trans e2.symm)
  have hne : Tt (Tl u) ≠ 0 := fun h0 => by
    obtain ⟨Tl', -, hul, hlb, -⟩ :=
      h.1.exists_transport (hΓ.comp (contDiff_const.prodMk contDiff_id)) 0 1
    obtain ⟨Tt', -, hut, htb, -⟩ :=
      h.1.exists_transport (hΓ.comp (contDiff_id.prodMk contDiff_const)) 0 1
    rw [hut Tt ht, hul Tl hl] at h0
    exact hu (hlb.injective ((htb.injective (h0.trans (map_zero Tt').symm)).trans
      (map_zero Tl').symm))
  rw [hb'] at e
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
    (smul_left_injective ℂ hne (e.symm.trans (one_smul ℂ _).symm))
  refine ⟨k, ?_⟩
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact_mod_cast mul_left_cancel₀ hπ (hk.trans (mul_comm _ _))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- **The transports determine the curvature form.** -/
theorem hasCurvatureForm_unique (h : HasCurvatureForm P L unit smooth R Ω)
    (h' : HasCurvatureForm P L unit smooth R Ω') : Ω = Ω' := by
  refine funext fun A => LinearMap.ext₂ fun a b => ?_
  obtain ⟨hΓ, hd⟩ := affineSquare_spec A a b
  obtain ⟨L', hL', -⟩ := SurfaceBundle.exists_hasVariation hΓ
  have hLa : ∀ z, L' z (1, 0) = a := fun z => (hL' z _).unique (hd z).1
  have hLb : ∀ z, L' z (0, 1) = b := fun z => (hL' z _).unique (hd z).2
  have hsm : ∀ Θ, P.IsClosedTwoForm Θ →
      ContDiff ℝ ∞ fun z => Θ (affineSquare A a b z) a b := fun Θ hΘ => by
    simpa only [hLa, hLb] using (hΘ.2 _ _ (fun z u => L' z u) hΓ hL').1 (1, 0) (0, 1)
  have hA : affineSquare A a b 0 = A := Subtype.ext (by simp [affineSquare])
  refine (congrArg (fun B => Ω B a b) hA).symm.trans (Eq.trans ?_ (congrArg (fun B => Ω' B a b) hA))
  refine FurtherTheory.ChernSimons.eq_of_exp_squareMean_eq (hsm Ω h.2.1) (hsm Ω' h'.2.1) fun ε => ?_
  -- the square of side `ε`
  obtain ⟨hΔ, hdΔ⟩ := affineSquare_spec A (ε • a) (ε • b)
  obtain ⟨a₁, b₁, hab₁, hsq₁⟩ := h.2.2 _ hΔ
  obtain ⟨a₂, b₂, hab₂, hsq₂⟩ := h'.2.2 _ hΔ
  obtain rfl : a₁ = fun _ => ε • a := funext fun z => (hab₁ z).1.unique (hdΔ z).1
  obtain rfl : b₁ = fun _ => ε • b := funext fun z => (hab₁ z).2.unique (hdΔ z).2
  obtain rfl : a₂ = fun _ => ε • a := funext fun z => (hab₂ z).1.unique (hdΔ z).1
  obtain rfl : b₂ = fun _ => ε • b := funext fun z => (hab₂ z).2.unique (hdΔ z).2
  have hΔeq : ∀ s t, affineSquare A (ε • a) (ε • b) (s, t) =
      affineSquare A a b (ε * s, ε * t) := fun s t =>
    Subtype.ext (by simp [affineSquare, smul_smul, mul_comm])
  have hscale : ∀ Θ : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ,
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        Θ (affineSquare A (ε • a) (ε • b) (s, t)) (ε • a) (ε • b)) =
      ε ^ 2 * FurtherTheory.ChernSimons.squareMean (fun z => Θ (affineSquare A a b z) a b) ε :=
    fun Θ => by
      simp only [hΔeq, map_smul, LinearMap.smul_apply, smul_eq_mul,
        FurtherTheory.ChernSimons.squareMean, sq, mul_assoc, intervalIntegral.integral_const_mul]
  obtain ⟨Tb, hb, -⟩ :=
    h.1.exists_transport (hΔ.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))) 0 1
  obtain ⟨Tr, hr, -⟩ :=
    h.1.exists_transport (hΔ.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)) 0 1
  obtain ⟨Tl, hl, -, hlb, -⟩ :=
    h.1.exists_transport (hΔ.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)) 0 1
  obtain ⟨Tt, ht, -, htb, -⟩ :=
    h.1.exists_transport (hΔ.comp (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ))))) 0 1
  obtain ⟨u, hu, -⟩ := (h.1.1.1 (affineSquare A (ε • a) (ε • b) (0, 0))).2
  have hne : Tt (Tl u) ≠ 0 := fun h0 =>
    hu (hlb.injective ((htb.injective (h0.trans (map_zero Tt).symm)).trans (map_zero Tl).symm))
  have e := smul_left_injective ℂ hne
    ((hsq₁ Tb Tr Tl Tt hb hr hl ht u).symm.trans (hsq₂ Tb Tr Tl Tt hb hr hl ht u))
  rwa [hscale Ω, hscale Ω'] at e

end Bundle

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The phases of a smooth one-form are a unitary connection on the trivial line. -/
theorem isUnitaryConnection_phase {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ}
    (hθ : P.IsSmoothOneForm θ) :
    IsUnitaryConnection P (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport θ) :=
  ChernSimons.isUnitaryConnection_phase hθ

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The curvature form of the phases of `θ` is `-dθ`. -/
theorem hasCurvatureForm_phase {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ}
    (hθ : P.IsSmoothOneForm θ) {Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hΩ : IsNegDerivative θ Ω) :
    HasCurvatureForm P (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport θ) Ω :=
  ⟨isUnitaryConnection_phase hθ, hΩ.isClosedTwoForm hθ, fun _ hΓ => hΩ.square hθ hΓ⟩

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}

/-- On the Chern–Simons lines the transports of a unitary connection are isometries. -/
theorem transport_isIsometry
    {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ),
      (D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
          (γ b)).surface.orientation (P.field (γ b)).connection) → Prop}
    (h : IsUnitaryConnection P (fun A => D.line (P.field A).surface.orientation (P.field
        A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) R)
    {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
        (γ b)).surface.orientation (P.field (γ b)).connection} (hT : R γ a b T) :
    IsIsometry D T := by
  obtain ⟨T₀, -, huniq, hbij, hunit⟩ := h.exists_transport hγ a b
  rw [huniq T hT]
  exact ⟨Or.inl rfl, hbij, fun s hs => hunit hs⟩

/-- On the Chern–Simons lines the lifts of an invariant lift are isometries. -/
theorem lift_isIsometry
    {R : ∀ (γ : ℝ → P.Connection) (a b : ℝ),
      (D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
          (γ b)).surface.orientation (P.field (γ b)).connection) → Prop}
    {Q : ∀ (_ : P.Gauge) (A' A : P.Connection),
      (D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
          A').surface.orientation (P.field A').connection) → Prop}
    (h : IsInvariantLift P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) R Q)
    {φ : P.Gauge} {A' A : P.Connection} (hA : P.IsPullback φ A' A)
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A').surface.orientation (P.field A').connection} (hΨ : Q φ A' A Ψ) :
    IsIsometry D Ψ := by
  obtain ⟨Ψ₀, -, huniq, hbij, hunit⟩ := h.2.2.1 φ A' A hA
  rw [huniq Ψ hΨ]
  exact ⟨Or.inl rfl, hbij, fun s hs => hunit hs⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Nondegeneracy is Mathlib's for the bilinear form of the invariant form. -/
theorem isNondegenerateForm_iff_nondegenerate (pol : LieGroup.invariantForms I G 2)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hB : ∀ x y, B x y = pol.1 ![x, y]) :
    IsNondegenerateForm pol ↔ B.Nondegenerate := by
  have hs : ∀ x y, B x y = B y x := fun x y => by
    rw [hB, hB, ← pol.2.1 (Equiv.swap 0 1) ![x, y]]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨fun h => ⟨fun x hx => h x fun y => (hB x y).symm.trans (hx y),
    fun y hy => h y fun x => ((hB y x).symm.trans (hs y x)).trans (hy x)⟩,
    fun h x hx => h.1 x fun y => (hB x y).trans (hx y)⟩

/-- The smooth maps out of a quotient are the maps that are smooth on smooth families, so the
smooth structure of a quotient is the only one. -/
theorem contMDiff_iff_of_isPrequantumQuotient {n : ℕ} [TopologicalSpace (StarModuli D P)]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
    [IsManifold (𝓡 n) ∞ (StarModuli D P)]
    {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    {B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P)}
    {Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
        B.Line (StarModuli.mk D P A)}
    {ωbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsPrequantumQuotient D P dπ B Φ ωbar) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type} [TopologicalSpace N] [ChartedSpace F N] (f : StarModuli D P → N) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ f ↔
      ∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → flatStar D P),
        P.IsSmoothFamily (fun v => (γ v).1) →
        ContMDiff (𝓡 k) 𝓘(ℝ, F) ∞ fun v => f (StarModuli.mk D P (γ v)) := by
  refine ⟨fun hf k γ hγ => hf.comp (h.1.1 _ γ hγ), fun hf m => ?_⟩
  obtain ⟨U, s, hUo, hmU, hmk, hs⟩ := h.1.2.1 m
  set c := chartAt (EuclideanSpace ℝ (Fin n)) m with hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (c.isOpen_image_of_subset_source (c.open_source.inter hUo) inter_subset_left) (c m)
    ⟨m, ⟨mem_chart_source _ m, hmU⟩, rfl⟩
  -- a smooth family whose classes fill a neighbourhood of `m`
  set u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (c m) r with hu
  have hin : ∀ v, u v ∈ c.target ∧ c.symm (u v) ∈ U := fun v => by
    have hv : u v ∈ Metric.ball (c m) r := by
      simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using
        u.map_source (show v ∈ u.source by simp [hu])
    obtain ⟨x, hx, hxe⟩ := hball hv
    exact ⟨hxe ▸ c.map_source hx.1, by rw [← hxe, c.left_inv hx.1]; exact hx.2⟩
  have hus : ContMDiff (𝓡 n) (𝓡 n) ∞ fun v => c.symm (u v) :=
    (contMDiffOn_chart_symm (x := m)).comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff fun v => (hin v).1
  have hγ : P.IsSmoothFamily fun v => (s (c.symm (u v))).1 :=
    hs.comp_contMDiff (f := fun z : EuclideanSpace ℝ (Fin n) ×
      TangentBundle P.IQ P.bundle.E => (c.symm (u z.1), z.2))
      ((hus.comp contMDiff_fst).prodMk contMDiff_snd) fun z => ⟨(hin z.1).2, mem_univ _⟩
  have hO : IsOpen (c.source ∩ c ⁻¹' Metric.ball (c m) r) :=
    c.isOpen_inter_preimage Metric.isOpen_ball
  refine (((hf n _ hγ).comp_contMDiffOn
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      ((contMDiffOn_chart (x := m)).mono inter_subset_left) fun x hx => hx.2)).congr
    fun x hx => ?_).contMDiffAt (hO.mem_nhds ⟨mem_chart_source _ m, Metric.mem_ball_self hr⟩)
  simp only [Function.comp_apply]
  rw [hmk _ (hin _).2, u.right_inv (by simpa [hu, OpenPartialHomeomorph.univBall_target _ hr]
    using hx.2), c.left_inv hx.1]

/-- The classes are the orbits: two connections of `𝒜♭_*` have one class exactly when a gauge
transformation takes one to the other. -/
theorem starModuli_mk_eq_iff (A A' : flatStar D P) :
    StarModuli.mk D P A = StarModuli.mk D P A' ↔ ∃ φ, P.IsPullback φ A'.1 A.1 :=
  Equivalence.quot_mk_eq_iff (r := fun A A' : flatStar D P => ∃ φ, P.IsPullback φ A'.1 A.1)
    ⟨fun A => ⟨_, SurfaceBundle.IsPullback.refl A.1⟩, fun ⟨_, h⟩ => ⟨_, h.symm⟩,
      fun ⟨φ, h⟩ ⟨ψ, h'⟩ =>
        ⟨SurfaceBundle.gaugeTrans ψ φ, h.trans (φ := φ) (ψ := ψ) (fun _ => rfl) h'⟩⟩ A A'

section Quotient

variable {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]
  {dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
  {B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P)}
  {Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ]
      B.Line (StarModuli.mk D P A)}
  {ωbar ωbar' : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ}

/-- The two-form of a quotient pulls back to `-2 ∫ ⟨a ∧ b⟩` and is the curvature. -/
theorem quotient_pullback_eq (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P D.form w) :
    B.HasCurvature ωbar ∧ ∀ (A : flatStar D P) (a b : P.Variation),
      a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
      b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
        ωbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b := by
  obtain ⟨-, -, -, -, -, ⟨-, -, ⟨w', hw', hpull⟩, -⟩, hB⟩ := h
  obtain rfl := PrequantumSanity.isAtiyahBottForm_unique hw hw'
  exact ⟨hB, hpull⟩

/-- The two-form of a quotient kills exact variations. -/
theorem quotient_exact_eq_zero (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P D.form w)
    (A : flatStar D P) {a b : P.Variation}
    (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1)
    (hb : b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1)
    (hexact : P.IsExactVariation A.1 a) : w a b = 0 := by
  rw [← (quotient_pullback_eq h hw).2 A a b ha hb, ((h.1.2.2.2 A).2 a ha).2 hexact]
  exact (ωbar _).map_coord_zero 0 rfl

/-- The two-form of a quotient is unique. -/
theorem quotient_form_unique (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    {Φ' : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
        ≃ₗ[ℂ] B.Line (StarModuli.mk D P A)}
    (h' : IsPrequantumQuotient D P dπ B Φ' ωbar') : ωbar = ωbar' := by
  obtain ⟨hbase, -, -, -, -, ⟨-, -, ⟨w, hw, hpull⟩, -⟩, -⟩ := h
  refine funext fun m => Quot.ind (β := fun m => ωbar m = ωbar' m) (fun A => ?_) m
  show ωbar (StarModuli.mk D P A) = ωbar' (StarModuli.mk D P A)
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨a, ha, hav⟩ := (hbase.2.2.2 A).1 (v 0)
  obtain ⟨b, hb, hbv⟩ := (hbase.2.2.2 A).1 (v 1)
  have e : v = ![dπ A a, dπ A b] := by
    funext i
    fin_cases i <;> simp [hav, hbv]
  rw [e]
  exact (hpull A a b ha hb).trans ((quotient_pullback_eq h' hw).2 A a b ha hb).symm

/-- Through every connection of a quotient there is a smooth family whose classes have surjective
derivative: the projection is a submersion. -/
theorem quotient_exists_family (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    (hinv : ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P)
    (A : flatStar D P) :
    ∃ γ : EuclideanSpace ℝ (Fin n) → flatStar D P, P.IsSmoothFamily (fun v => (γ v).1) ∧ γ 0 = A ∧
      Function.Surjective
        (mfderiv (𝓡 n) (𝓡 n) (fun v => StarModuli.mk D P (γ v)) 0) := by
  obtain ⟨⟨-, hsec, -, -⟩, -⟩ := h
  obtain ⟨U, s, hUo, hmU, hmk', hs⟩ := hsec (StarModuli.mk D P A)
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (StarModuli.mk D P A) with hc
  have hm : StarModuli.mk D P A ∈ c.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (c.isOpen_image_of_subset_source (c.open_source.inter hUo) inter_subset_left)
    (c (StarModuli.mk D P A))
    ⟨StarModuli.mk D P A, ⟨hm, hmU⟩, rfl⟩
  set u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    OpenPartialHomeomorph.univBall (c (StarModuli.mk D P A)) r with hu
  have hu0 : u 0 = c (StarModuli.mk D P A) := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hin : ∀ v, u v ∈ c.target ∧ c.symm (u v) ∈ U := fun v => by
    have hv : u v ∈ Metric.ball (c (StarModuli.mk D P A)) r := by
      simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using
        u.map_source (show v ∈ u.source by simp [hu])
    obtain ⟨x, hx, hxe⟩ := hball hv
    exact ⟨hxe ▸ c.map_source hx.1, by rw [← hxe, c.left_inv hx.1]; exact hx.2⟩
  set x : EuclideanSpace ℝ (Fin n) → StarModuli D P := fun v => c.symm (u v) with hxdef
  have hus : ContMDiff (𝓡 n) (𝓡 n) ∞ x :=
    (contMDiffOn_chart_symm (x := StarModuli.mk D P A)).comp_contMDiff
      OpenPartialHomeomorph.contDiff_univBall.contMDiff fun v => (hin v).1
  have hγ : P.IsSmoothFamily fun v => (s (x v)).1 :=
    hs.comp_contMDiff (f := fun z : EuclideanSpace ℝ (Fin n) ×
      TangentBundle P.IQ P.bundle.E => (x z.1, z.2))
      ((hus.comp contMDiff_fst).prodMk contMDiff_snd) fun z => ⟨(hin z.1).2, mem_univ _⟩
  have hx0 : x 0 = StarModuli.mk D P A := by simp only [hxdef, hu0, c.left_inv hm]
  obtain ⟨φ, hφ⟩ := (starModuli_mk_eq_iff (s (x 0)) A).1 ((hmk' _ (hin 0).2).trans hx0)
  choose g hg using fun v => SurfaceBundle.exists_isPullback φ (s (x v)).1
  refine ⟨fun v => ⟨g v, hinv φ _ _ (hg v) (s (x v)).2⟩, hγ.pullback hg,
    Subtype.ext (Subtype.ext (Eq.trans (hg 0) (Eq.symm hφ))), ?_⟩
  have e : (fun v => StarModuli.mk D P ⟨g v, hinv φ _ _ (hg v) (s (x v)).2⟩) = x := funext fun v =>
    ((starModuli_mk_eq_iff (s (x v)) ⟨g v, hinv φ _ _ (hg v) (s (x v)).2⟩).2 ⟨φ, hg v⟩).symm.trans
      (hmk' _ (hin v).2)
  rw [e]
  -- the chart inverts the parametrisation near zero
  set y : StarModuli D P → EuclideanSpace ℝ (Fin n) := fun m => u.symm (c m) with hydef
  have hym : y (StarModuli.mk D P A) = 0 := by
    show u.symm (c (StarModuli.mk D P A)) = 0
    rw [← hu0]
    exact u.left_inv (by simp [hu])
  have hO : IsOpen (c.source ∩ c ⁻¹' Metric.ball (c (StarModuli.mk D P A)) r) :=
    c.isOpen_inter_preimage Metric.isOpen_ball
  have hmem : StarModuli.mk D P A ∈ c.source ∩ c ⁻¹' Metric.ball (c (StarModuli.mk D P A)) r :=
    ⟨hm, Metric.mem_ball_self hr⟩
  have hy : MDifferentiableAt (𝓡 n) (𝓡 n) y (StarModuli.mk D P A) :=
    (((OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
      ((contMDiffOn_chart (x := StarModuli.mk D P A)).mono inter_subset_left)
      fun z hz => hz.2).contMDiffAt
        (hO.mem_nhds hmem))).mdifferentiableAt (n := ∞) (by simp)
  have hev : x ∘ y =ᶠ[nhds (StarModuli.mk D P A)] id := Filter.eventually_of_mem (hO.mem_nhds hmem)
    fun z hz => by
      show c.symm (u (u.symm (c z))) = z
      rw [u.right_inv (by simpa [hu, OpenPartialHomeomorph.univBall_target _ hr] using hz.2),
        c.left_inv hz.1]
  intro v
  refine ⟨mfderiv (𝓡 n) (𝓡 n) y (StarModuli.mk D P A) v, ?_⟩
  have h2 := mfderiv_comp (StarModuli.mk D P A) (g := x) (hus.mdifferentiableAt (by simp)) hy
  rw [hev.mfderiv_eq, mfderiv_id, hym] at h2
  exact (DFunLike.congr_fun h2 v).symm

/-- Every tangent vector of a quotient is the derivative of the classes of a smooth curve through
a given representative. -/
theorem quotient_exists_curve (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    (hinv : ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P)
    (A : flatStar D P) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) ∧ γ 0 = A ∧
      @id (EuclideanSpace ℝ (Fin n))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) 0 (1 : ℝ)) = w := by
  obtain ⟨Γ, hΓ, rfl, hsurj⟩ := quotient_exists_family h hinv A
  obtain ⟨v', hv⟩ := hsurj w
  set v : EuclideanSpace ℝ (Fin n) := @id (EuclideanSpace ℝ (Fin n)) v' with hvdef
  have hl : ContDiff ℝ ∞ fun t : ℝ => t • v := contDiff_id.smul contDiff_const
  refine ⟨fun t => Γ (t • v), ContMDiff.comp
    (f := fun z : ℝ × TangentBundle P.IQ P.bundle.E => (z.1 • v, z.2)) hΓ
      ((hl.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd), by simp only [zero_smul], ?_⟩
  have hd : HasFDerivAt (fun t : ℝ => t • v) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.smul_const v
  have hg : HasMFDerivAt (𝓡 n) (𝓡 n) (fun w => StarModuli.mk D P (Γ w)) ((0 : ℝ) • v)
      (mfderiv (𝓡 n) (𝓡 n) (fun w => StarModuli.mk D P (Γ w)) 0) := by
    rw [zero_smul]
    exact ((h.1.1 _ Γ hΓ).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (hg.comp (0 : ℝ) hd.hasMFDerivAt).mfderiv
  refine (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) => T 1) h1).trans ?_
  show (mfderiv (𝓡 n) (𝓡 n) (fun w => StarModuli.mk D P (Γ w)) 0) ((1 : ℝ) • v) = w
  rw [one_smul]
  exact hv

/-- The differential of the projection is determined on the flat variations, on which alone it
has meaning. -/
theorem quotient_differential_unique (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    (hinv : ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P)
    {dπ' : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A)}
    (h' : IsPrequantumQuotient D P dπ' B Φ ωbar') (A : flatStar D P) {a : P.Variation}
    (ha : a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1) : dπ A a = dπ' A a := by
  obtain ⟨γ, hγ, rfl, hw⟩ := quotient_exists_curve h hinv A (dπ A a)
  obtain ⟨d, hd, -⟩ := SurfaceBundle.exists_hasVariation hγ
  have hd1 := h.1.2.2.1 γ hγ (d 0 1) (hd 0 1)
  have hd1' := h'.1.2.2.1 γ hγ (d 0 1) (hd 0 1)
  have hbf := FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ
    (fun t => (γ t).2.1) (hd 0 1)
  have hab : dπ (γ 0) a = dπ (γ 0) (d 0 1) := hw.symm.trans hd1
  have hsub := FurtherTheory.ChernSimons.sub_mem_flatTangentSpace ha hbf
  have he : P.IsExactVariation (γ 0).1 (a - d 0 1) :=
    ((h.1.2.2.2 (γ 0)).2 _ hsub).1 (by rw [map_sub, hab, sub_self])
  have e : dπ' (γ 0) (a - d 0 1) = 0 := ((h'.1.2.2.2 (γ 0)).2 _ hsub).2 he
  rw [map_sub, sub_eq_zero] at e
  rw [e, hab, ← hd1, hd1']

/-- The stabilisers of the connections of a quotient act trivially on the lines. -/
theorem quotient_stabiliser_eq_id (h : IsPrequantumQuotient D P dπ B Φ ωbar) (A : flatStar D P)
    {φ : P.Gauge}
    {Ψ : D.line (P.field A.1).surface.orientation (P.field A.1).connection →ₗ[ℂ]
      D.line (P.field A.1).surface.orientation (P.field A.1).connection}
    (hA : P.IsPullback φ A.1 A.1) (hΨ : IsGaugeLift D P φ Ψ) : Ψ = LinearMap.id :=
  LinearMap.ext fun σ =>
    (Φ A).injective (eq_of_heq (Sigma.ext_iff.1 (h.2.2.1 A A φ Ψ hA hΨ σ)).2)

-- the lines unfold deeply when the isometries are checked
set_option maxHeartbeats 800000 in
/-- The line bundle of a quotient is unique: exactly one family of isometries of lines carries one
to the other over the Chern–Simons lines, and it carries the parallel sections of the cylinder
transports to parallel ones. -/
theorem quotient_existsUnique_isometry (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    (htr : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → ∀ a b,
      ∃ T, IsTransport D P γ a b T)
    {B' : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P)}
    {Φ' : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
        ≃ₗ[ℂ] B'.Line (StarModuli.mk D P A)}
    (h' : IsPrequantumQuotient D P dπ B' Φ' ωbar') :
    ∃! J : ∀ m, B.Line m ≃ₗᵢ[ℂ] B'.Line m,
      (∀ A σ, J (StarModuli.mk D P A) (Φ A σ) = Φ' A σ) ∧
      ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
        ∀ a b (x : B.Line (StarModuli.mk D P (γ a))),
          ∃ u u', B.IsParallel (fun t => StarModuli.mk D P (γ t)) u ∧
            B'.IsParallel (fun t => StarModuli.mk D P (γ t)) u' ∧
            u a = x ∧ u' a = J _ x ∧ u' b = J _ (u b) := by
  obtain ⟨-, hnorm, hequiv, hpar, -⟩ := h
  obtain ⟨-, hnorm', hequiv', hpar', -⟩ := h'
  have hiso : ∀ (A : flatStar D P) σ, ‖Φ' A σ‖ = ‖Φ A σ‖ := fun A σ => by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A.1)
    rw [hnorm A σ F y, hnorm' A σ F y]
  have hloc : ∀ m, ∃ J : B.Line m ≃ₗᵢ[ℂ] B'.Line m, ∀ (A : flatStar D P)
      (e : StarModuli.mk D P A = m) σ, J (e ▸ Φ A σ) = e ▸ Φ' A σ := fun m => by
    obtain ⟨A₀, rfl⟩ : ∃ A₀, StarModuli.mk D P A₀ = m := Quot.exists_rep m
    refine ⟨⟨(Φ A₀).symm.trans (Φ' A₀), fun x => ?_⟩, fun A e σ => ?_⟩
    · rw [LinearEquiv.trans_apply, hiso, LinearEquiv.apply_symm_apply]
    · obtain ⟨φ, hφ⟩ := (starModuli_mk_eq_iff A A₀).1 e
      obtain ⟨Ψ, hΨ, -⟩ := exists_isGaugeLift D hφ
      have e1 : ∀ (x : B.Line (StarModuli.mk D P A)) (y : B.Line (StarModuli.mk D P A₀)),
          (⟨StarModuli.mk D P A₀, y⟩ : Σ m, B.Line m) = ⟨StarModuli.mk D P A, x⟩ → e ▸ x = y :=
        fun x y hxy => eq_of_heq ((eqRec_heq e x).trans (Sigma.ext_iff.1 hxy).2.symm)
      have e2 : ∀ (x : B'.Line (StarModuli.mk D P A)) (y : B'.Line (StarModuli.mk D P A₀)),
          (⟨StarModuli.mk D P A₀, y⟩ : Σ m, B'.Line m) = ⟨StarModuli.mk D P A, x⟩ → e ▸ x = y :=
        fun x y hxy => eq_of_heq ((eqRec_heq e x).trans (Sigma.ext_iff.1 hxy).2.symm)
      rw [e1 _ _ (hequiv A₀ A φ Ψ hφ hΨ σ), e2 _ _ (hequiv' A₀ A φ Ψ hφ hΨ σ)]
      simp
  choose J hJ using hloc
  refine ⟨J, ⟨fun A σ => hJ _ A rfl σ, fun γ hγ a b x => ?_⟩, fun K hK => funext fun m => ?_⟩
  · obtain ⟨T, hT⟩ := htr _ hγ a b
    obtain ⟨u, hu, hua, hub⟩ := hpar γ hγ a b T hT ((Φ (γ a)).symm x)
    obtain ⟨u', hu', hua', hub'⟩ := hpar' γ hγ a b T hT ((Φ (γ a)).symm x)
    rw [LinearEquiv.apply_symm_apply] at hua
    refine ⟨u, u', hu, hu', hua, ?_, by rw [hub, hub', hJ _ (γ b) rfl]⟩
    refine hua'.trans ((hJ _ (γ a) rfl _).symm.trans ?_)
    show J (StarModuli.mk D P (γ a)) (Φ (γ a) ((Φ (γ a)).symm x)) = _
    rw [LinearEquiv.apply_symm_apply]
  · obtain ⟨A, rfl⟩ : ∃ A, StarModuli.mk D P A = m := Quot.exists_rep m
    refine LinearIsometryEquiv.ext fun x => ?_
    obtain ⟨σ, rfl⟩ := (Φ A).surjective x
    exact (hK.1 A σ).trans (hJ _ A rfl σ).symm

/-- **Holonomy.** In the line bundle of a quotient transport along the lower and right sides of a
square of flat connections is `exp (2πi ∫∫ w)` times transport along the left and upper sides, with
the form `w = -2 ∫ ⟨a ∧ b⟩` at the derivatives of the square. -/
theorem quotient_holonomy (h : IsPrequantumQuotient D P dπ B Φ ωbar)
    {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} (hw : IsAtiyahBottForm P D.form w)
    {Γ : ℝ × ℝ → flatStar D P} (hΓ : P.IsSmoothFamily fun z => (Γ z).1)
    {a b : ℝ × ℝ → P.Variation} (ha : ∀ z, P.HasVariation (fun z => (Γ z).1) z (1, 0) (a z))
    (hb : ∀ z, P.HasVariation (fun z => (Γ z).1) z (0, 1) (b z))
    {ub : ∀ s, B.Line (StarModuli.mk D P (Γ (s, 0)))}
    {ur : ∀ t, B.Line (StarModuli.mk D P (Γ (1, t)))}
    {ul : ∀ t, B.Line (StarModuli.mk D P (Γ (0, t)))}
    {ut : ∀ s, B.Line (StarModuli.mk D P (Γ (s, 1)))}
    (hub : B.IsParallel (fun s => StarModuli.mk D P (Γ (s, 0))) ub)
    (hur : B.IsParallel (fun t => StarModuli.mk D P (Γ (1, t))) ur)
    (hul : B.IsParallel (fun t => StarModuli.mk D P (Γ (0, t))) ul)
    (hut : B.IsParallel (fun s => StarModuli.mk D P (Γ (s, 1))) ut)
    (h00 : ub 0 = ul 0) (h10 : ur 0 = ub 1) (h01 : ut 0 = ul 1) :
    ur 1 = Complex.exp (2 * Real.pi * Complex.I *
      ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) : ℝ) : ℂ)) • ut 1 := by
  have key : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) → ∀ T,
      IsTransport D P (fun t => (γ t).1) 0 1 T → ∀ u,
      B.IsParallel (fun t => StarModuli.mk D P (γ t)) u → ∀ σ, u 0 = Φ (γ 0) σ →
        u 1 = Φ (γ 1) (T σ) := fun γ hγ T hT u hu σ hσ => by
    obtain ⟨u', hu', h0, h1⟩ := h.2.2.2.1 γ hγ 0 1 T hT σ
    rw [Manifold.HermitianLineConnectionSanity.eq_of_isParallel B (h.1.1 ℝ γ hγ).continuous hu hu'
      (hσ.trans h0.symm), h1]
  have hrow : ∀ r : ℝ, P.IsSmoothFamily fun s : ℝ => (Γ (s, r)).1 := fun r =>
    hΓ.comp (contDiff_id.prodMk contDiff_const)
  have hcol : ∀ r : ℝ, P.IsSmoothFamily fun t : ℝ => (Γ (r, t)).1 := fun r =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Tb, hTb, -⟩ := exists_isTransport (D := D) (hrow 0) 0 1
  obtain ⟨Tr, hTr, -⟩ := exists_isTransport (D := D) (hcol 1) 0 1
  obtain ⟨Tl, hTl, -⟩ := exists_isTransport (D := D) (hcol 0) 0 1
  obtain ⟨Tt, hTt, -⟩ := exists_isTransport (D := D) (hrow 1) 0 1
  obtain ⟨σ, hσ⟩ := (Φ (Γ (0, 0))).surjective (ub 0)
  have eb := key _ (hrow 0) Tb hTb ub hub σ hσ.symm
  have el := key _ (hcol 0) Tl hTl ul hul σ (h00.symm.trans hσ.symm)
  rw [key _ (hcol 1) Tr hTr ur hur (Tb σ) (h10.trans eb),
    key _ (hrow 1) Tt hTt ut hut (Tl σ) (h01.trans el), ← map_smul,
    square_transport (w := -w) ((neg_neg w).symm ▸ hw) hΓ ha hb Tb Tr Tl Tt hTb hTr hTl hTt σ]
  simp

end Quotient

variable (D P) in
/-- For every group, level and bundle the transports of cylinders are a connection of curvature form
`-2 ∫ ⟨a ∧ b⟩` that the gauge lifts preserve. -/
theorem isInvariantLift_isTransport :
    IsInvariantLift P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
        (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
            IsUnitVector D u})
        (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P)
        (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) ∧
      ∃ w, IsAtiyahBottForm P D.form w ∧
        HasCurvatureForm P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
          (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
              IsUnitVector D u})
          (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) (fun _ => w) :=
  let ⟨w, hw, _⟩ := exists_atiyahBottForm P D.form
  ⟨FurtherTheory.ChernSimons.isInvariantLift_isTransport D P, -w, hw,
    hasCurvatureForm_isTransport hw⟩

variable (D P) in
/-- **Descent.** For every compact group, level and bundle the classes are a Hausdorff manifold with
countable base that is a quotient. -/
theorem exists_isPrequantumQuotient_of_compactSpace [T2Space G] [SecondCountableTopology G]
    [CompactSpace G] :
    ∃ (n : ℕ) (_ : TopologicalSpace (StarModuli D P)) (_ : T2Space (StarModuli D P))
      (_ : SecondCountableTopology (StarModuli D P))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P))
      (_ : IsManifold (𝓡 n) ∞ (StarModuli D P))
      (dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A))
      (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
      (Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
          ≃ₗ[ℂ] B.Line (StarModuli.mk D P A))
      (ωbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ),
      IsPrequantumQuotient D P dπ B Φ ωbar := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  obtain ⟨n, top, ht2, hsc, hch, hman, dπ, hbase⟩ := StarModuli.exists_moduli D P
  obtain ⟨wbar, B, Φ, h, -⟩ := FurtherTheory.ChernSimons.exists_isPrequantumQuotient hw hbase
  exact ⟨n, top, ht2, hsc, hch, hman, dπ, B, Φ, -wbar, h⟩

end General

section Form

open CircleTorus

/-- The product of coordinates on the Lie algebra of the circle is nondegenerate. -/
theorem isNondegenerateForm_circleForm : IsNondegenerateForm circleForm := fun x h => by
  have e := h x
  change ∏ i : Fin 2, lieCoord (![x, x] i) = 0 at e
  rw [Fin.prod_univ_two] at e
  have hx : @id (EuclideanSpace ℝ (Fin 1)) x = 0 := PiLp.ext fun i => by
    rw [Subsingleton.elim i 0]
    exact mul_self_eq_zero.1 e
  exact hx

/-- On the Lie algebra of the circle the product of coordinates is such a bilinear form, and it
is nondegenerate in Mathlib's sense. -/
theorem nondegenerate_lieCoord_smulRight :
    LinearMap.BilinForm.Nondegenerate (lieCoord.smulRight lieCoord) :=
  (isNondegenerateForm_iff_nondegenerate circleForm _ fun x y =>
    (Fin.prod_univ_two fun i => lieCoord (![x, y] i)).symm).1 isNondegenerateForm_circleForm

/-- The zero form is degenerate. -/
theorem not_isNondegenerateForm_zero :
    ¬ IsNondegenerateForm (0 : LieGroup.invariantForms (𝓡 1) Circle 2) := fun h => by
  have e := h (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) fun _ => rfl
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) e
  simp only [PiLp.single_apply, if_pos] at e0
  exact one_ne_zero e0

open scoped Quaternion in
/-- For the units of the quaternions, which do not commute, the trace form `Re (x y)` is a
nondegenerate invariant form, and the nonzero form `Re x Re y` is degenerate. -/
theorem isNondegenerateForm_quaternion :
    (∃ a b : ℍ[ℝ]ˣ, a * b ≠ b * a) ∧
    (∃ pol : LieGroup.invariantForms 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ 2,
      (∀ x y : ℍ[ℝ], pol.1 ![x, y] = (x * y).re) ∧ IsNondegenerateForm pol) ∧
    ∃ pol : LieGroup.invariantForms 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ 2,
      (∀ x y : ℍ[ℝ], pol.1 ![x, y] = x.re * y.re) ∧ pol ≠ 0 ∧ ¬ IsNondegenerateForm pol := by
  have hcomm : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
    simp [Quaternion.re_mul]; ring
  have hconj : ∀ (g : ℍ[ℝ]ˣ) (a : ℍ[ℝ]), ((g : ℍ[ℝ]) * a * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])).re = a.re :=
    fun g a => by rw [hcomm, ← mul_assoc, Units.inv_mul, one_mul]
  have hperm : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  let re : ℍ[ℝ] →ₗ[ℝ] ℝ := ⟨⟨fun x => x.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let tr : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) ℝ :=
    re.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℝ 2 ℍ[ℝ]).compLinearMap
      fun _ => (LinearMap.id : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))
  have htr : ∀ v : Fin 2 → ℍ[ℝ], tr v = (v 0 * v 1).re := fun v => congrArg (fun q => q.re)
    ((MultilinearMap.mkPiAlgebraFin_apply (R := ℝ) v).trans (by simp [List.ofFn_succ]))
  let rr : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) ℝ :=
    (MultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compLinearMap fun _ => re
  have hrr : ∀ v : Fin 2 → ℍ[ℝ], rr v = (v 0).re * (v 1).re := fun v =>
    (MultilinearMap.mkPiAlgebra_apply (R := ℝ) fun i => (v i).re).trans
      (Fin.prod_univ_two fun i => (v i).re)
  refine ⟨⟨Units.mk0 ⟨0, 1, 0, 0⟩ fun h => by simpa using congrArg (fun q : ℍ[ℝ] => q.imI) h,
      Units.mk0 ⟨0, 0, 1, 0⟩ fun h => by simpa using congrArg (fun q : ℍ[ℝ] => q.imJ) h,
      fun h => ?_⟩,
    ⟨⟨tr, fun σ v => ?_, fun g v => ?_⟩, fun x y => htr ![x, y], fun x hx => ?_⟩,
    ⟨⟨rr, fun σ v => ?_, fun g v => ?_⟩, fun x y => hrr ![x, y], fun h => ?_, fun h => ?_⟩⟩
  · have h2 : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ :=
      congrArg Units.val h
    have := congrArg (fun q : ℍ[ℝ] => q.imK) h2
    simp at this
    norm_num at this
  · refine (htr _).trans (Eq.trans ?_ (htr v).symm)
    rcases hperm σ with rfl | rfl
    · rfl
    · exact hcomm _ _
  · refine (htr _).trans (Eq.trans ?_ (htr v).symm)
    refine (congrArg (fun q : ℍ[ℝ] => q.re) (congrArg₂ (fun a b : ℍ[ℝ] => a * b)
      (LieGroup.adjoint_units_apply g (v 0)) (LieGroup.adjoint_units_apply g (v 1)))).trans ?_
    have e : ∀ a b : ℍ[ℝ], (g : ℍ[ℝ]) * a * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) *
      ((g : ℍ[ℝ]) * b * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ])) = (g : ℍ[ℝ]) * (a * b) * ((g⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) :=
      fun a b => by simp [mul_assoc]
    exact (congrArg (fun q : ℍ[ℝ] => q.re) (e (v 0) (v 1))).trans (hconj g _)
  · have h1 : (@id ℍ[ℝ] x * star (@id ℍ[ℝ] x)).re = 0 :=
      (htr ![x, star (@id ℍ[ℝ] x)]).symm.trans (hx _)
    rw [Quaternion.self_mul_star] at h1
    exact Quaternion.normSq_eq_zero.1 h1
  · refine (hrr _).trans (Eq.trans ?_ (hrr v).symm)
    rcases hperm σ with rfl | rfl
    · rfl
    · exact mul_comm _ _
  · refine (hrr _).trans (Eq.trans ?_ (hrr v).symm)
    exact (congrArg₂ (fun a b : ℍ[ℝ] => a.re * b.re) (LieGroup.adjoint_units_apply g (v 0))
      (LieGroup.adjoint_units_apply g (v 1))).trans (congrArg₂ (· * ·) (hconj g _) (hconj g _))
  · have h1 := (hrr ![1, 1]).symm.trans (congrArg
      (fun q : LieGroup.invariantForms 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ 2 => q.1 ![(1 : ℍ[ℝ]), (1 : ℍ[ℝ])]) h)
    simp at h1
  · have h1 : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = 0 := h _ fun y => (hrr _).trans (by simp)
    simpa using congrArg (fun q : ℍ[ℝ] => q.imI) h1

attribute [local instance] torusAction

/-- The phases of `2 ∫ A₀ a₁` are a unitary connection whose curvature form is the form
`-2 ∫ ⟨a ∧ b⟩` of the source, of value `-2` on `dx` and `dy`. -/
theorem hasCurvatureForm_potential :
    HasCurvatureForm torusBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
        (IsPhaseTransport potential) (fun _ => -torusForm) ∧
      IsAtiyahBottForm torusBundle circleForm (-torusForm) ∧
      (-torusForm) (coordVariation 0) (coordVariation 1) = -2 :=
  ⟨hasCurvatureForm_phase isSmoothOneForm_potential isNegDerivative_potential,
    PrequantumSanity.isAtiyahBottForm_torusForm⟩

/-- These transports have no other curvature form. -/
theorem hasCurvatureForm_potential_iff
    (Ω : torusBundle.Connection → torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ) :
    HasCurvatureForm torusBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport potential) Ω ↔ Ω = fun _ => -torusForm :=
  ⟨fun h => hasCurvatureForm_unique h hasCurvatureForm_potential.1,
    fun h => h ▸ hasCurvatureForm_potential.1⟩

/-- They are not flat. -/
theorem not_hasCurvatureForm_zero :
    ¬ HasCurvatureForm torusBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport potential) 0 := fun h => by
  have e : (0 : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ) = -torusForm :=
    congrFun ((hasCurvatureForm_potential_iff _).1 h) flatConnection
  have e2 := LinearMap.congr_fun₂ e (coordVariation 0) (coordVariation 1)
  rw [hasCurvatureForm_potential.2.2] at e2
  norm_num at e2

/-- The opposite sign is wrong: `2 ∫ ⟨a ∧ b⟩` is not their curvature form. -/
theorem not_hasCurvatureForm_neg :
    ¬ HasCurvatureForm torusBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport potential) (fun _ => torusForm) := fun h => by
  have e : torusForm = -torusForm :=
    congrFun ((hasCurvatureForm_potential_iff _).1 h) flatConnection
  have e2 := LinearMap.congr_fun₂ e (coordVariation 0) (coordVariation 1)
  rw [hasCurvatureForm_potential.2.2, torusForm_coordVariation] at e2
  norm_num at e2

/-- With no transports there is no curvature. -/
theorem not_hasCurvatureForm_empty :
    ¬ HasCurvatureForm torusBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (fun _ _ _ _ => False) 0 := fun h =>
  (h.1.exists_transport (γ := fun _ => flatConnection)
    (ContMDiff.comp flatConnection.2.contMDiff contMDiff_snd) 0 0).choose_spec.1.elim

/-- The coefficient at the Maurer–Cartan connection is zero. -/
theorem coefficient_flatConnection (i : Fin 2) (x : Manifold.FlatTorus 2) :
    coefficient flatConnection i x = 0 := by
  show (@id (EuclideanSpace ℝ (Fin 1)) (flatConnection.1 ((x, 1) : torusBundle.bundle.E)
    ((EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) 0 = 0
  show (@id (EuclideanSpace ℝ (Fin 1)) (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 1)
    (fun y : Manifold.FlatTorus 2 × Circle => (1 : Circle)⁻¹ * y.2) (x, 1)
    ((EuclideanSpace.single i 1, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) 0 = 0
  rw [show (fun y : Manifold.FlatTorus 2 × Circle => (1 : Circle)⁻¹ * y.2) = Prod.snd from
    funext fun y => by rw [inv_one, one_mul]]
  erw [mfderiv_snd]
  rfl

/-- The potential along a curve `(t, f t)` in the square of `dx` and `dy`. -/
theorem potential_curve {f : ℝ → ℝ} {f' t : ℝ} :
    potential (affineSquare flatConnection (coordVariation 0) (coordVariation 1) (t, f t))
      ((1 : ℝ) • coordVariation 0 + f' • coordVariation 1) = 2 * (t * f') := by
  show 2 * Manifold.chainIntegral (𝓡 2) (coefficientForm fun x => coefficient
    (affineSquare flatConnection (coordVariation 0) (coordVariation 1) (t, f t)) 0 x *
    scalarForm ((1 : ℝ) • coordVariation 0 + f' • coordVariation 1) x
      (EuclideanSpace.single 1 1)) squareCycle.chain = _
  have hc : ∀ x, coefficient
      (affineSquare flatConnection (coordVariation 0) (coordVariation 1) (t, f t)) 0 x =
      t * scalarForm (coordVariation 0) x (EuclideanSpace.single 0 1) +
        f t * scalarForm (coordVariation 1) x (EuclideanSpace.single 0 1) +
          coefficient flatConnection 0 x := fun x => rfl
  simp only [hc, scalarForm_add, scalarForm_smul, scalarForm_coordVariation,
    coefficient_flatConnection]
  simp
  exact chainIntegral_square _

/-- The integral of the potential along a curve `(t, f t)` in the square. -/
theorem integral_potential_curve {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    {d : ℝ → torusBundle.Variation} (hd : ∀ t, torusBundle.HasVariation (fun s =>
      affineSquare flatConnection (coordVariation 0) (coordVariation 1) (s, f s)) t 1 (d t)) :
    (∫ t in (0 : ℝ)..1, potential (affineSquare flatConnection (coordVariation 0)
      (coordVariation 1) (t, f t)) (d t)) = ∫ t in (0 : ℝ)..1, 2 * (t * f' t) :=
  intervalIntegral.integral_congr fun t _ => by
    rw [(hd t).unique (hasVariation_affineSquare_comp flatConnection (coordVariation 0)
      (coordVariation 1) ((hasDerivAt_id t).prodMk (hf t)))]
    exact potential_curve

/-- Two paths with the same ends and phases `exp (-2πi)` and `exp (-8πi/3)`. -/
theorem exists_two_paths :
    ∃ γ γ' : ℝ → torusBundle.Connection, torusBundle.IsSmoothFamily γ ∧
      torusBundle.IsSmoothFamily γ' ∧ γ 0 = γ' 0 ∧ γ 1 = γ' 1 ∧
      (∀ d : ℝ → torusBundle.Variation, (∀ t, torusBundle.HasVariation γ t 1 (d t)) →
        (∫ t in (0 : ℝ)..1, potential (γ t) (d t)) = 1) ∧
      ∀ d : ℝ → torusBundle.Variation, (∀ t, torusBundle.HasVariation γ' t 1 (d t)) →
        (∫ t in (0 : ℝ)..1, potential (γ' t) (d t)) = 4 / 3 := by
  obtain ⟨hΓ, -⟩ := affineSquare_spec flatConnection (coordVariation 0) (coordVariation 1)
  refine ⟨fun t => affineSquare flatConnection (coordVariation 0) (coordVariation 1) (t, t),
    fun t => affineSquare flatConnection (coordVariation 0) (coordVariation 1) (t, t ^ 2),
    hΓ.comp (contDiff_id.prodMk contDiff_id),
    hΓ.comp (contDiff_id.prodMk (contDiff_id.pow 2)), by simp, by simp, fun d hd => ?_,
    fun d hd => ?_⟩
  · refine (integral_potential_curve (f := fun t => t) (fun t => hasDerivAt_id t) hd).trans ?_
    simp only [mul_one]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · refine (integral_potential_curve (f := fun t => t ^ 2) (f' := fun t => 2 * t)
      (fun t => by simpa using hasDerivAt_pow 2 t) hd).trans ?_
    rw [show (fun t : ℝ => 2 * (t * (2 * t))) = fun t => 4 * t ^ 2 from funext fun t => by ring,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num

/-- Transports depend on more than the ends of a path. -/
theorem transport_not_endpoints :
    ∃ γ γ' : ℝ → torusBundle.Connection, torusBundle.IsSmoothFamily γ ∧
      torusBundle.IsSmoothFamily γ' ∧ γ 0 = γ' 0 ∧ γ 1 = γ' 1 ∧ ∀ T T',
        IsPhaseTransport potential γ 0 1 T → IsPhaseTransport potential γ' 0 1 T' → T 1 ≠ T' 1 := by
  obtain ⟨γ, γ', hγ, hγ', h0, h1, hint, hint'⟩ := exists_two_paths
  refine ⟨γ, γ', hγ, hγ', h0, h1, ?_⟩
  rintro T T' ⟨d, hd, rfl⟩ ⟨d', hd', rfl⟩ e
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hint d hd, hint' d' hd', LinearMap.id_apply,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at e
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : ((3 * k - 1 : ℤ) : ℂ) = 0 := by
    refine (mul_eq_zero.1 (?_ : (2 * Real.pi * Complex.I : ℂ) * _ = 0)).resolve_left hπ
    push_cast at hk ⊢
    linear_combination -3 * hk
  have : 3 * k - 1 = 0 := by exact_mod_cast h3
  omega

end Form

section Lines

open CircleTorus CircleAction

attribute [local instance] torusAction

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  {D : UniversalData (𝓡 1) Circle ξ lam}

/-- On the Chern–Simons lines of the connections of the torus `i/2π` times the curvature of the
cylinder transports of circle data is `-κ` times the form of the product of coordinates, with
`κ = levelScale`, and nothing else. -/
theorem hasCurvatureForm_torus_iff (hD : D.form = CircleLevel.levelForm)
    {Ω : torusBundle.Connection → torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ} :
    HasCurvatureForm torusBundle (fun A => D.line (torusBundle.field A).surface.orientation
          (torusBundle.field A).connection)
        (fun A => {u : D.line (torusBundle.field A).surface.orientation (torusBundle.field
            A).connection | IsUnitVector D u})
        (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) (IsTransport D torusBundle) Ω ↔
      Ω = fun _ => -(levelScale • torusForm) := by
  have hc := hasCurvatureForm_torus hD
  constructor
  · intro h
    exact hasCurvatureForm_unique h hc
  · rintro rfl
    exact hc

/-- For universal data of the circle, which exist, the cylinder transports on the lines of the
connections of the torus are a unitary connection, and `i/2π` times its curvature is
`-2 ∫ ⟨a ∧ b⟩`, a form that is not zero at `dx` and `dy`. -/
theorem exists_curved_lines :
    ∃ (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
        (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)))
      (w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ),
      IsAtiyahBottForm torusBundle D.form w ∧ w (coordVariation 0) (coordVariation 1) ≠ 0 ∧
      IsUnitaryConnection torusBundle (fun A => D.line (torusBundle.field A).surface.orientation
          (torusBundle.field A).connection)
        (fun A => {u : D.line (torusBundle.field A).surface.orientation (torusBundle.field
            A).connection | IsUnitVector D u})
        (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) (IsTransport D torusBundle) ∧
      ∀ Ω, HasCurvatureForm torusBundle (fun A => D.line (torusBundle.field A).surface.orientation
          (torusBundle.field A).connection)
        (fun A => {u : D.line (torusBundle.field A).surface.orientation (torusBundle.field
            A).connection | IsUnitVector D u})
        (fun _ _ _ _ γ σ => IsSmoothSection D torusBundle γ σ) (IsTransport D torusBundle) Ω ↔
        Ω = fun _ => w :=
  PrequantumSanity.exists_circleData.imp fun _ hD =>
    ⟨-(levelScale • torusForm), isAtiyahBottForm_levelScale hD,
      by simp [torusForm_coordVariation, levelScale_ne_zero], isUnitaryConnection_torus hD,
      fun _ => hasCurvatureForm_torus_iff hD⟩

end Lines

section Units

open UnitsGauge UnitsTorus
open Manifold (FlatTorus)

attribute [local instance] PrincipalBundle.rightMulAction

/-- The identity lifts. -/
abbrev idLift (_ : (torusUnits ℝ).Gauge) (_ _ : (torusUnits ℝ).Connection) (Ψ : ℂ →ₗ[ℂ] ℂ) :
    Prop :=
  Ψ = LinearMap.id

/-- The identity lifts preserve the connection of the invariant one-form. -/
theorem isInvariantLift_loopForm :
    IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport loopForm) idLift := by
  refine ⟨isUnitaryConnection_phase isSmoothOneForm_loopForm,
    fun φ A => exists_isPullback φ A,
    fun φ A' A _ => ⟨LinearMap.id, rfl, fun _ h => h, Function.bijective_id, fun _ h => h⟩,
    fun φ ψ χ A'' A' A hχ h h' => ⟨IsPullback.trans hχ h h', fun _ _ _ e e' e'' => ?_⟩,
    fun V _ _ _ φ γ' γ σ' σ _ _ _ _ hQ hs => ?_,
    fun φ γ' γ hγ' hγ hpull a b T T' Ψa Ψb hT hT' ea eb => ?_⟩
  · rw [e, e', e'']
    rfl
  · rwa [show σ' = σ from funext fun v => (hQ v LinearMap.id rfl).symm]
  · obtain ⟨d, hd, rfl⟩ := hT
    obtain ⟨d', hd', rfl⟩ := hT'
    rw [ea, eb]
    simp only [fun t => (loopForm_of_isPullback hpull (hd' t) (hd t)).symm, LinearMap.comp_id,
      LinearMap.id_comp]

/-- The coefficient of the product connection. -/
theorem coeff_zero (i : Fin 2) (z : Plane) : coeff (UnitsGauge.zero ℝ) i z = 0 := by
  show @id ℝ (form (fun _ => (0 : Plane →L[ℝ] ℝ)) (unitSection z)
    ((EuclideanSpace.single i 1, 0) : Plane × ℝ)) = 0
  rw [form_apply]
  simp

/-- The coefficient of the difference of two potentials. -/
theorem varCoeff_formSub {A B : FlatTorus 2 → Plane →L[ℝ] ℝ}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ A) (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ B)
    (i : Fin 2) (z : Plane) :
    varCoeff i z ⟨form A - form B, form_sub_mem_direction hA hB⟩ =
      A (FlatTorus.proj z) (EuclideanSpace.single i 1) -
        B (FlatTorus.proj z) (EuclideanSpace.single i 1) := by
  refine (form_sub_apply A B (unitSection z)
    ((EuclideanSpace.single i 1, 0) : Plane × ℝ)).trans ?_
  simp [unitSection]

/-- They do not preserve the connection of the one-form at a point. -/
theorem not_isInvariantLift_pointForm :
    ¬ IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport pointForm) idLift := fun h => by
  let u : FlatTorus 2 → ℝˣ := fun x => Units.mk0 (Real.exp (wave x)) (Real.exp_ne_zero _)
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (Real.contDiff_exp.contMDiff.comp contMDiff_wave)
  let φ := leftMul u hu
  let k : ℝ := 1 / (4 * Real.pi)
  let P₁ : FlatTorus 2 → Plane →L[ℝ] ℝ := fun _ =>
    k • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)
  let a : (torusUnits ℝ).Variation :=
    ⟨form P₁ - form fun _ => 0, form_sub_mem_direction contMDiff_const contMDiff_const⟩
  obtain ⟨hΓ, hd⟩ := affineSquare_spec (UnitsGauge.zero ℝ) a 0
  set γ : ℝ → (torusUnits ℝ).Connection := fun t =>
    affineSquare (UnitsGauge.zero ℝ) a 0 (t, 0)
  have hγ : (torusUnits ℝ).IsSmoothFamily γ := hΓ.comp (contDiff_id.prodMk contDiff_const)
  choose γ' hpull using fun t => exists_isPullback φ (γ t)
  have hγ' : (torusUnits ℝ).IsSmoothFamily γ' := by
    refine (ContMDiff.comp hγ (contMDiff_fst.prodMk
      ((φ.toDiffeomorph.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp contMDiff_snd))).congr
      fun z => ?_
    exact congrArg (fun L => @id ℝ (L z.2.2)) (congrFun (hpull z.1) z.2.1)
  have hvar : ∀ t, (torusUnits ℝ).HasVariation γ t 1 a := fun t q v => by
    simpa [γ] using (hd (t, 0)).1 q v
  obtain ⟨L, hL, -⟩ := SurfaceBundle.exists_hasVariation hγ'
  have hva : ∀ i, varCoeff i 0 a = k * (EuclideanSpace.single i (1 : ℝ) : Plane) 1 := fun i =>
    (varCoeff_formSub contMDiff_const contMDiff_const i 0).trans (by simp)
  have hc : ∀ t, coeff (γ t) 0 0 = 0 := fun t => by
    show (t * varCoeff 0 0 a + 0 * 0) + coeff (UnitsGauge.zero ℝ) 0 0 = 0
    rw [hva, coeff_zero]
    simp
  have hlog : logDerivMultiplier φ 0 0 = 2 * Real.pi := by
    have hm : (fun z => (unitMultiplier φ z : ℝ)) = fun z => Real.exp (wave (FlatTorus.proj z)) :=
      funext fun z => mul_one _
    rw [logDerivMultiplier, hm, show (unitMultiplier φ 0 : ℝ) = _ from congrFun hm 0]
    have h1 : HasFDerivAt (fun z : Plane => wave (FlatTorus.proj z))
        ((2 * Real.pi) • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) 0 := by
      rw [funext wave_proj]
      refine (((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt).const_mul
        (2 * Real.pi)).sin.congr_fderiv ?_
      simp
    rw [h1.exp.fderiv, funext_iff.1 (funext wave_proj) 0]
    simp
  have ht : ∀ t, pointForm (γ t) a = 0 := fun t => by
    show coeff (γ t) 0 0 * _ = 0
    rw [hc, zero_mul]
  have ht' : ∀ t, pointForm (γ' t) (L t 1) = 1 / 2 := fun t => by
    show coeff (γ' t) 0 0 * varCoeff 1 0 (L t 1) = _
    rw [coeff_of_isPullback (hpull t), varCoeff_of_isPullback hpull (hL t 1) (hvar t), hc, hlog,
      hva]
    simp only [PiLp.single_apply, if_true, mul_one]
    simp only [k]
    field_simp
    ring
  have e := h.2.2.2.2.2 φ γ' γ hγ' hγ hpull 0 1 _ _ LinearMap.id LinearMap.id
    ⟨_, hvar, rfl⟩ ⟨_, fun t => hL t 1, rfl⟩ rfl rfl
  have e1 := LinearMap.congr_fun e 1
  simp only [ht, ht', LinearMap.comp_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, sub_zero, one_mul] at e1
  rw [show (-2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -(Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I] at e1
  norm_num at e1

/-- With no transports there is no connection that they could preserve. -/
theorem not_isInvariantLift_empty :
    ¬ IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (fun _ _ _ _ => False) idLift := fun h =>
  (lift_existsUnique_transport h (γ := fun _ => UnitsGauge.zero ℝ)
    (ContMDiff.comp (UnitsGauge.zero ℝ).2.contMDiff contMDiff_snd) 0 0).choose_spec.1

open FurtherTheorems.ChernSimonsMomentMap (IsAdditiveLift exists_addMonoidHom_not_continuous)

/-- For an additive function `a` on the reals the multiplications by `exp (2πi a(log |u(0)|))`, for
the multiplier `u` of a gauge transformation, are a lift exactly when `a` is continuous. -/
theorem isInvariantLift_additive_iff (a : ℝ →+ ℝ) :
    IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth
      (IsPhaseTransport fun _ => 0) (IsAdditiveLift a) ↔ Continuous a :=
  FurtherTheorems.ChernSimonsMomentMap.isInvariantLift_additive_iff a

/-- Some of them jump along smooth paths of gauge transformations and are no lift. -/
theorem exists_not_isInvariantLift_additive :
    ∃ a : ℝ →+ ℝ, ¬ IsInvariantLift (torusUnits ℝ) (fun _ => ℂ) (fun _ => Metric.sphere 0 1)
      IsCurvewiseSmooth (IsPhaseTransport fun _ => 0) (IsAdditiveLift a) :=
  exists_addMonoidHom_not_continuous.imp fun a ha h => ha ((isInvariantLift_additive_iff a).1 h)

end Units

section Sphere

open ChernSimons.TrivialGroup SphereBundle

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

variable [MulAction Unit Unit]

/-- The unit vectors of the lines. -/
abbrev sphereUnit (A : sphereBundle.Connection) :
    Set ((data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field A).connection)
        :=
  {u | IsUnitVector (data 0) u}

/-- The smooth sections of the lines. -/
abbrev sphereSmooth (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → sphereBundle.Connection)
    (σ : ∀ v, (data 0).line (sphereBundle.field (γ v)).surface.orientation (sphereBundle.field (γ
        v)).connection) : Prop :=
  IsSmoothSection (data 0) sphereBundle γ σ

/-- Parallel choices of vectors are smooth. -/
theorem smooth_parallel_sphere {γ : ℝ → sphereBundle.Connection}
    {σ : ∀ t, (data 0).line (sphereBundle.field (γ t)).surface.orientation (sphereBundle.field (γ
        t)).connection}
    (hσ : ∀ t T, IsTransport (data 0) sphereBundle γ 0 t T → T (σ 0) = σ t) :
    IsSmoothSection (data 0) sphereBundle γ σ := by
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field (γ 0))
  refine isSmoothSection_of_contDiff (f := fun _ => (σ 0).1 F₀ y₀) contDiff_const fun t F y => ?_
  obtain ⟨T, hT⟩ := exists_scales 1 (γ 0) (γ t)
  rw [← hσ t T (isTransport_iff_scales.2 hT), hT _ F y F₀ y₀, one_mul]

set_option maxHeartbeats 400000 in
/-- The cylinder transports are a unitary connection. -/
theorem isUnitaryConnection_sphere :
    IsUnitaryConnection sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (IsTransport (data 0) sphereBundle) := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm sphereBundle (data 0).form
  exact isUnitaryConnection_isTransport hw

set_option maxHeartbeats 400000 in
/-- The gauge lifts preserve the metric and the connection. -/
theorem isInvariantLift_sphere :
    IsInvariantLift sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (IsTransport (data 0) sphereBundle)
      (fun φ _ _ Ψ => IsGaugeLift (data 0) sphereBundle φ Ψ) := by
  have hpull : ∀ (φ : sphereBundle.Gauge) A' A, sphereBundle.IsPullback φ A' A := fun _ _ _ =>
    funext fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  refine ⟨isUnitaryConnection_sphere, fun φ A => ⟨A, hpull φ A A⟩, fun φ A' A _ => ?_,
    fun _ _ χ A'' _ A _ _ _ => ⟨hpull χ A'' A, fun Ψ Ψ' Ψ'' h h' h'' => ?_⟩,
    fun V _ _ _ φ γ' γ σ' σ _ _ _ _ hQ hs => ?_,
    fun φ γ' γ _ _ _ a b T T' Ψa Ψb hT hT' ha hb => ?_⟩
  · obtain ⟨T, hT⟩ := exists_scales 1 A A'
    have hi := hT.isIsometry norm_one
    exact ⟨T, isGaugeLift_iff_scales.2 hT, fun T' h' => hT.unique (isGaugeLift_iff_scales.1 h'),
      hi.2.1, hi.2.2⟩
  · have h2 := Scales.comp (isGaugeLift_iff_scales.1 h') (isGaugeLift_iff_scales.1 h)
    exact h2.unique ((one_mul (1 : ℂ)).symm ▸ isGaugeLift_iff_scales.1 h'')
  · exact isSmoothSection_of_scales (c := 1)
      (fun v T hT => hQ v T (isGaugeLift_iff_scales.2 hT)) hs
  · exact Scales.unique
      (Scales.comp (isTransport_iff_scales.1 hT') (isGaugeLift_iff_scales.1 ha))
      (Scales.comp (isGaugeLift_iff_scales.1 hb) (isTransport_iff_scales.1 hT))

/-- The connection of the cylinders is flat on the sphere. -/
theorem hasCurvatureForm_sphere :
    HasCurvatureForm sphereBundle (fun A => (data 0).line (sphereBundle.field A).surface.orientation
        (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (IsTransport (data 0) sphereBundle) 0 := by
  refine ⟨isUnitaryConnection_sphere, ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ _ =>
    ⟨fun _ _ => contDiff_const, fun _ _ _ _ => by simp⟩⟩, fun Γ _ => ?_⟩
  have hd : ∀ z u, sphereBundle.HasVariation Γ z u 0 := fun z u q w =>
    (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  refine ⟨fun _ => 0, fun _ => 0, fun z => ⟨hd z _, hd z _⟩, ?_⟩
  intro Tb Tr Tl Tt hb hr hl ht σ
  have h₁ := Scales.comp ((isTransport_iff_scales (γ := fun t => Γ (1, t))).1 hr)
    ((isTransport_iff_scales (γ := fun s => Γ (s, 0))).1 hb)
  have h₂ := Scales.comp ((isTransport_iff_scales (γ := fun s => Γ (s, 1))).1 ht)
    ((isTransport_iff_scales (γ := fun t => Γ (0, t))).1 hl)
  simp only [Pi.zero_apply, LinearMap.zero_apply, intervalIntegral.integral_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  exact LinearMap.congr_fun (h₂.unique h₁) σ

/-- A phase growing with the interval is no connection, as it depends on the parametrisation. -/
theorem not_isUnitaryConnection_twist :
    ¬ IsUnitaryConnection sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth
      (fun _ a b T => Scales (Complex.exp (((b - a : ℝ) : ℂ) * Complex.I)) T) := fun h => by
  obtain ⟨T, hT⟩ := exists_scales (Complex.exp (((Real.pi - 0 : ℝ) : ℂ) * Complex.I))
    sphereConnection sphereConnection
  obtain rfl := transport_const h sphereConnection (a := 0) (b := Real.pi) hT
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field sphereConnection)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field sphereConnection)
  have e := hT u F y F y
  rw [sub_zero, Complex.exp_pi_mul_I, LinearMap.id_apply] at e
  have h0 : u.1 F y = 0 := by linear_combination e / 2
  simpa [h0] using hu F y

/-- Lifts by `-1` do not compose. -/
theorem not_isInvariantLift_neg :
    ¬ IsInvariantLift sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (IsTransport (data 0) sphereBundle)
      (fun _ _ _ Ψ => Scales (-1) Ψ) := fun h => by
  obtain ⟨φ, hφ⟩ : ∃ φ : sphereBundle.Gauge, ∀ q, φ.toDiffeomorph q = q :=
    ⟨⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨T, hT⟩ := exists_scales (-1) sphereConnection sphereConnection
  obtain rfl := lift_id h hφ (Subtype.ext_iff.1 ((connection_eq _).trans
    (connection_eq ⟨φ.pullback (𝓡 0) sphereConnection.1, isConnection sphere.carrier (𝓡 2)⟩).symm))
    hT
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field sphereConnection)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field sphereConnection)
  have e := hT u F y F y
  have h0 : u.1 F y = 0 := by
    rw [LinearMap.id_apply] at e
    linear_combination e / 2
  simpa [h0] using hu F y

/-- Arbitrary maps are not transports invariant under the gauge lifts. -/
theorem not_isInvariantLift_true :
    ¬ IsInvariantLift sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (fun _ _ _ _ => True)
      (fun φ _ _ Ψ => IsGaugeLift (data 0) sphereBundle φ Ψ) := fun h => by
  obtain ⟨φ, hφ⟩ : ∃ φ : sphereBundle.Gauge, ∀ q, φ.toDiffeomorph q = q :=
    ⟨⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  have hs : sphereBundle.IsSmoothFamily fun _ : ℝ => sphereConnection :=
    sphereConnection.2.contMDiff.comp contMDiff_snd
  have hid : IsGaugeLift (data 0) sphereBundle φ
      (A' := sphereConnection) (A := sphereConnection) LinearMap.id :=
    isGaugeLift_iff_scales.2 fun σ F y F' y' =>
      (apply_eq_apply σ F F' y y').trans (one_mul _).symm
  have e := h.2.2.2.2.2 φ _ _ hs hs (fun _ => Subtype.ext_iff.1 ((connection_eq _).trans
      (connection_eq ⟨φ.pullback (𝓡 0) sphereConnection.1,
        isConnection sphere.carrier (𝓡 2)⟩).symm))
    0 1 LinearMap.id 0 LinearMap.id LinearMap.id trivial trivial hid hid
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field sphereConnection)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field sphereConnection)
  have h0 : u = 0 := LinearMap.congr_fun e u
  simpa [h0] using hu F y

/-- The zero maps are no connection, as they are not isometries. -/
theorem not_isUnitaryConnection_zero :
    ¬ IsUnitaryConnection sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (fun _ _ _ T => T = 0) := fun h => by
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field sphereConnection)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field sphereConnection)
  have h0 : u = 0 :=
    (LinearMap.congr_fun (transport_const h sphereConnection (a := 0) (b := 0) rfl) u).symm
  simpa [h0] using hu F y

/-- The zero maps are no lift of the gauge action, as they are not isometries. -/
theorem not_isInvariantLift_zero :
    ¬ IsInvariantLift sphereBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      sphereUnit sphereSmooth (IsTransport (data 0) sphereBundle)
      (fun _ _ _ Ψ => Ψ = 0) := fun h => by
  obtain ⟨φ, hφ⟩ : ∃ φ : sphereBundle.Gauge, ∀ q, φ.toDiffeomorph q = q :=
    ⟨⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field sphereConnection)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field sphereConnection)
  have h0 : u = 0 := (LinearMap.congr_fun (lift_id h hφ (A := sphereConnection)
    (Subtype.ext_iff.1 ((connection_eq _).trans (connection_eq
      ⟨φ.pullback (𝓡 0) sphereConnection.1, isConnection sphere.carrier (𝓡 2)⟩).symm))
    rfl) u).symm
  simpa [h0] using hu F y

/-- The values identify smooth sections along constant curves with smooth functions. -/
theorem contDiff_apply_sphere {A : sphereBundle.Connection}
    (ℓ : (data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field A).connection
        →ₗ[ℂ] ℂ)
    {σ : ℝ → (data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field
        A).connection}
    (hσ : IsSmoothSection (data 0) sphereBundle (fun _ : ℝ => A) σ) :
    ContDiff ℝ ∞ fun t => ℓ (σ t) := by
  obtain ⟨e, he⟩ := exists_value A
  have hsm : ContDiff ℝ ∞ fun t => e (σ t) :=
    (isSmoothSection_iff fun t F y => (he (σ t) F y).symm).1 hσ id contDiff_id
  have hℓ : ∀ x, ℓ x = e x * ℓ (e.symm 1) := fun x => by
    rw [← smul_eq_mul, ← map_smul, ← map_smul e.symm]
    simp
  simp only [fun t => hℓ (σ t)]
  exact hsm.mul contDiff_const

/-- The zero two-form is the form (3.18) of the sphere. -/
theorem isAtiyahBottForm_sphere :
    IsAtiyahBottForm sphereBundle (data 0).form 0 := fun a b =>
  ⟨0, Manifold.isSmoothForm_zero, fun q u v => by
    rw [(data 0).form.1.map_coord_zero (m := ![a.1 q u, b.1 q v]) 0
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _),
      (data 0).form.1.map_coord_zero (m := ![a.1 q v, b.1 q u]) 0
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _), sub_zero]
    rfl, fun y => by simp [Manifold.chainIntegral_zero]⟩

omit [MulAction Unit Unit] in
/-- The exterior derivative of a form on a manifold of dimension zero is zero. -/
theorem extDeriv_point {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] {k : ℕ}
    (η : (x : M) → TangentSpace (𝓡 0) x [⋀^Fin k]→L[ℝ] ℝ) (x : M) :
    Manifold.extDeriv (𝓡 0) η x = 0 :=
  ContinuousAlternatingMap.ext fun _ =>
    (Manifold.extDeriv (𝓡 0) η x).map_coord_zero 0
      (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

set_option maxHeartbeats 400000 in
/-- The point with the line `ℂ` and the two-form zero is the quotient: on the sphere with the
trivial group there is one class of connections. -/
theorem exists_isPrequantumQuotient :
    ∃ (_ : TopologicalSpace (StarModuli (data 0) sphereBundle))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (StarModuli (data 0) sphereBundle))
      (_ : IsManifold (𝓡 0) ∞ (StarModuli (data 0) sphereBundle))
      (B : Manifold.HermitianLineConnection (𝓡 0) (StarModuli (data 0) sphereBundle))
      (Φ : ∀ A : flatStar (data 0) sphereBundle,
        (data 0).line (sphereBundle.field A.1).surface.orientation (sphereBundle.field
            A.1).connection ≃ₗ[ℂ] B.Line (StarModuli.mk _ _ A)),
      IsPrequantumQuotient (data 0) sphereBundle (fun _ => 0) B Φ 0 := by
  let _ : TopologicalSpace (StarModuli (data 0) sphereBundle) := ⊥
  have : DiscreteTopology (StarModuli (data 0) sphereBundle) := ⟨rfl⟩
  let _ := ChartedSpace.ofDiscreteTopology (M := StarModuli (data 0) sphereBundle)
    (H := EuclideanSpace ℝ (Fin 0))
  have : IsManifold (𝓡 0) ∞ (StarModuli (data 0) sphereBundle) := IsManifold.of_discreteTopology _
  obtain ⟨Φ, hbase, hnorm, hlift, htr⟩ := exists_quotient_data (c := 1) one_ne_zero
  refine ⟨inferInstance, inferInstance, inferInstance, _, Φ, hbase,
    fun A σ F y => by rw [hnorm A σ F y, norm_one, one_mul], hlift, htr, fun γ σ hσ i => ?_,
    ⟨Manifold.isSmoothForm_zero, funext (extDeriv_point _),
      ⟨0, isAtiyahBottForm_sphere, fun A a b _ _ => rfl⟩,
      fun _ m v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, fun i x _ => ?_⟩
  · obtain ⟨A₀, rfl⟩ : ∃ A₀, γ = fun _ => A₀ :=
      ⟨γ 0, funext fun t => Subtype.ext ((connection_eq _).trans (connection_eq _).symm)⟩
    exact (contDiff_apply_sphere
      ((innerSL ℂ ((pointLine _).frame i (StarModuli.mk _ _ A₀))).toLinearMap ∘ₗ
        (Φ A₀).toLinearMap) hσ).contDiffOn
  · exact (extDeriv_point _ x).trans (by simp)

/-- Twice the value does not identify the lines with those of the quotient. -/
theorem not_isPrequantumQuotient_two [TopologicalSpace (StarModuli (data 0) sphereBundle)]
    [DiscreteTopology (StarModuli (data 0) sphereBundle)]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (StarModuli (data 0) sphereBundle)]
    [IsManifold (𝓡 0) ∞ (StarModuli (data 0) sphereBundle)]
    {Φ : ∀ A : flatStar (data 0) sphereBundle, (data 0).line
        (sphereBundle.field A.1).surface.orientation (sphereBundle.field A.1).connection ≃ₗ[ℂ]
      (pointLine (StarModuli (data 0) sphereBundle)).Line (StarModuli.mk _ _ A)}
    (hΦ : ∀ A σ F y, ‖Φ A σ‖ = 2 * ‖σ.1 F y‖) :
    ¬ IsPrequantumQuotient (data 0) sphereBundle (fun _ => 0) (pointLine _) Φ 0 := fun h => by
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field sphereConnection)
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field sphereConnection)
  have e := (hΦ ⟨_, mem_flatStar _⟩ u F y).symm.trans (h.2.1 ⟨_, mem_flatStar _⟩ u F y)
  rw [hu F y] at e
  norm_num at e

end Sphere

section TorusQuotient

open _root_.FurtherTheory.ChernSimons.TorusModuli CircleTorus

attribute [local instance] torusAction

/-- Example. For the circle bundle on the torus and universal data of level zero the quotient is
the two-torus: the periods are coordinates on the classes, `dπ` takes a flat variation to its
periods, with the exact ones as kernel, and the values take the lines to the trivial flat line,
compatibly with gauge lifts and transports. The periods are onto, so `dπ` is not zero. -/
theorem exists_isPrequantumQuotient_torus :
    ∃ D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
        (0 : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4),
      ∃ (_ : TopologicalSpace (StarModuli D torusBundle))
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (StarModuli D torusBundle))
        (_ : IsManifold (𝓡 2) ∞ (StarModuli D torusBundle))
        (B : Manifold.HermitianLineConnection (𝓡 2) (StarModuli D torusBundle))
        (Φ : ∀ A : flatStar D torusBundle,
          D.line (torusBundle.field A.1).surface.orientation (torusBundle.field A.1).connection
            ≃ₗ[ℂ] B.Line (StarModuli.mk D torusBundle A)),
        Nonempty (flatStar D torusBundle) ∧ Function.Surjective varPeriods ∧
          IsPrequantumQuotient D torusBundle (fun _ => varPeriods) B Φ 0 := by
  obtain ⟨D, hform, hD⟩ := exists_phaseFree_circle
  obtain ⟨e, he⟩ := exists_valueFamily hD torusBundle
  let _ := classTopology D
  let _ := classCharts D
  have := isManifold_classCharts D
  have hbase := base_clauses D
  refine ⟨D, inferInstance, inferInstance, inferInstance, constLine (classHomeomorph D) 0,
    fun A => e A.1, ⟨starModel D 0⟩, ?_, ?_⟩
  · exact fun v => ((hbase.2.2.2 (starModel D 0)).1 v).imp fun a ha => ha.2
  refine ⟨hbase, fun A σ F y => congrArg norm (he _ σ F y), fun A' A φ Ψ h hΨ σ => ?_,
    fun γ _ a b T hT σ => ⟨fun _ => e (γ a).1 σ, ?_, rfl, ?_⟩, fun γ σ hσ i => ?_,
    ⟨Manifold.isSmoothForm_zero, ?_, ⟨0, fun a b => ?_, fun A a b _ _ => rfl⟩, ?_⟩,
    hasCurvature_constLine _ _⟩
  · exact Sigma.ext (Quot.sound ⟨φ, h⟩ : StarModuli.mk D torusBundle A = _).symm
      (heq_of_eq (value_lift hD he hΨ σ))
  · refine (isParallel_constLine (classHomeomorph D) _).2 fun t => ?_
    simpa using hasDerivAt_const t (e (γ a).1 σ)
  · exact (value_transport hD he (γ := fun t => (γ t).1) hT σ).symm
  · refine (contDiff_value hD he hσ).contDiffOn.congr fun t _ => ?_
    simp [inner]
  · exact funext fun x => (congrFun (extDeriv_constForm (classHomeomorph D) (k := 2) 0) x)
  · refine ⟨0, Manifold.isSmoothForm_zero, fun q u v => ?_, fun y => by
      simp [Manifold.chainIntegral_zero]⟩
    rw [hform]
    simp
  · intro h
    obtain ⟨x, hx⟩ : ∃ x : GroupLieAlgebra (𝓡 1) Circle, x ≠ 0 :=
      exists_ne (α := EuclideanSpace ℝ (Fin 1)) 0
    exact absurd (h x fun y => by rw [hform]; rfl) hx

/-- At `k` times the square of the first Chern class, for `k` not zero, the form is
nondegenerate. -/
theorem isNondegenerateForm_level {k : ℤ} (hk : k ≠ 0)
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (k • Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    IsNondegenerateForm D.form := fun x h => by
  have e := (congrArg (fun pol : LieGroup.invariantForms (𝓡 1) Circle 2 => pol.1 ![x, x])
    (form_eq_zsmul D)).symm.trans (h x)
  replace e : (k : ℝ) * CircleLevel.levelForm.1 ![x, x] = 0 := e
  rw [CircleLevel.levelForm_apply] at e
  have hx : CircleLevel.levelCoord x = 0 := by
    have : (1 / (4 * Real.pi ^ 2) : ℝ) ≠ 0 := by positivity
    simpa [hk, this, Real.pi_ne_zero] using e
  rw [CircleLevel.eq_levelCoord_smul x, hx, zero_smul]

/-- Example. At `k` times the square of the first Chern class of the circle the quotient on the
torus is the two-torus of periods with the two-form `-2k dp₀ ∧ dp₁` and a line bundle of that
curvature. -/
theorem exists_isPrequantumQuotient_level {k : ℤ}
    (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (k • Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))) :
    ∃ (_ : TopologicalSpace (StarModuli D torusBundle))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (StarModuli D torusBundle))
      (_ : IsManifold (𝓡 2) ∞ (StarModuli D torusBundle))
      (e : StarModuli D torusBundle ≃ₜ Manifold.FlatTorus 2)
      (B : Manifold.HermitianLineConnection (𝓡 2) (StarModuli D torusBundle))
      (Φ : ∀ A : flatStar D torusBundle,
        D.line (torusBundle.field A.1).surface.orientation (torusBundle.field A.1).connection
          ≃ₗ[ℂ] B.Line (StarModuli.mk D torusBundle A))
      (ωbar : (m : StarModuli D torusBundle) → TangentSpace (𝓡 2) m [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ A, e (StarModuli.mk D torusBundle A) = Manifold.FlatTorus.proj (periods A.1)) ∧
      (∀ m, ωbar m ![axis 0, axis 1] = -2 * k) ∧
      IsPrequantumQuotient D torusBundle (fun _ => varPeriods) B Φ ωbar := by
  let _ := classTopology D
  let _ := classCharts D
  have := isManifold_classCharts D
  have hquot := _root_.FurtherTheory.ChernSimons.exists_isPrequantumQuotient (D := D)
    (P := torusBundle) (n := 2) (dπ := fun _ => varPeriods)
    (isAtiyahBottForm_level (form_eq_zsmul D)) (base_clauses D)
  obtain ⟨wbar, B, Φ, hq, hform, -⟩ := hquot
  refine ⟨inferInstance, inferInstance, inferInstance, classHomeomorph D, B, Φ, -wbar,
    fun A => rfl, fun m => Quot.ind (β := fun m => (-wbar) m ![axis 0, axis 1] = -2 * k)
      (fun A => ?_) m, hq⟩
  have h := (hform.2.2.1 A (axisVariation 0) (axisVariation 1)
    (axisVariation_mem_flatTangentSpace A.1 0) (axisVariation_mem_flatTangentSpace A.1 1)).trans
      (smul_torusForm_axisVariation k)
  have e : ![axis 0, axis 1] = ![varPeriods (axisVariation 0), varPeriods (axisVariation 1)] :=
    congrArg₂ (fun u v => ![u, v]) (varPeriods_axisVariation 0).symm
      (varPeriods_axisVariation 1).symm
  exact (congrArg Neg.neg ((congrArg (wbar (StarModuli.mk D torusBundle A)) e).trans h)).trans
    (neg_mul 2 (k : ℝ)).symm

section Level

variable {k : ℤ}
  {D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
    (k • Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj))}
  [TopologicalSpace (StarModuli D torusBundle)]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (StarModuli D torusBundle)]
  [IsManifold (𝓡 2) ∞ (StarModuli D torusBundle)]
  {dπ : ∀ A : flatStar D torusBundle,
    torusBundle.Variation →ₗ[ℝ] TangentSpace (𝓡 2) (StarModuli.mk D torusBundle A)}
  {B : Manifold.HermitianLineConnection (𝓡 2) (StarModuli D torusBundle)}
  {Φ Φ' : ∀ A : flatStar D torusBundle,
    D.line (torusBundle.field A.1).surface.orientation (torusBundle.field A.1).connection
      ≃ₗ[ℂ] B.Line (StarModuli.mk D torusBundle A)}
  {ωbar : (m : StarModuli D torusBundle) → TangentSpace (𝓡 2) m [⋀^Fin 2]→L[ℝ] ℝ}

/-- At a level that is not zero no other multiple of the two-form will do, so neither the opposite
sign nor another normalisation. -/
theorem not_isPrequantumQuotient_smul (hk : k ≠ 0)
    (h : IsPrequantumQuotient D torusBundle dπ B Φ ωbar) {c : ℝ} (hc : c ≠ 1) :
    ¬ IsPrequantumQuotient D torusBundle dπ B Φ' (c • ωbar) := fun h' => by
  have hv := ((quotient_pullback_eq h (isAtiyahBottForm_level (form_eq_zsmul D))).2 (starModel D 0)
    (axisVariation 0) (axisVariation 1) (axisVariation_mem_flatTangentSpace _ 0)
    (axisVariation_mem_flatTangentSpace _ 1)).trans
      (congrArg Neg.neg (smul_torusForm_axisVariation k))
  have e := DFunLike.congr_fun (congrFun (quotient_form_unique h h')
    (StarModuli.mk D torusBundle (starModel D 0)))
      ![dπ _ (axisVariation 0), dπ _ (axisVariation 1)]
  replace e := hv.symm.trans (e.trans (congrArg (c * ·) hv))
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  exact hc (mul_right_cancel₀ (neg_ne_zero.2 (mul_ne_zero two_ne_zero hk'))
    ((one_mul _).trans e)).symm

/-- At `k` times the square of the first Chern class transport along the lower and right sides of a
rectangle of periods with sides `r` and `s` is `exp (-4πi k r s)` times transport along the left and
upper sides. -/
theorem quotient_holonomy_level (h : IsPrequantumQuotient D torusBundle dπ B Φ ωbar) (r s : ℝ)
    {R : ℝ × ℝ → flatStar D torusBundle}
    (hR : R = fun z => starModel D ((r * z.1) • axis 0 + (s * z.2) • axis 1))
    {ub : ∀ x, B.Line (StarModuli.mk D torusBundle (R (x, 0)))}
    {ur : ∀ y, B.Line (StarModuli.mk D torusBundle (R (1, y)))}
    {ul : ∀ y, B.Line (StarModuli.mk D torusBundle (R (0, y)))}
    {ut : ∀ x, B.Line (StarModuli.mk D torusBundle (R (x, 1)))}
    (hub : B.IsParallel (fun x => StarModuli.mk D torusBundle (R (x, 0))) ub)
    (hur : B.IsParallel (fun y => StarModuli.mk D torusBundle (R (1, y))) ur)
    (hul : B.IsParallel (fun y => StarModuli.mk D torusBundle (R (0, y))) ul)
    (hut : B.IsParallel (fun x => StarModuli.mk D torusBundle (R (x, 1))) ut)
    (h00 : ub 0 = ul 0) (h10 : ur 0 = ub 1) (h01 : ut 0 = ul 1) :
    ur 1 = Complex.exp (-4 * Real.pi * Complex.I * (k * r * s)) • ut 1 := by
  subst hR
  obtain ⟨hsm, hv⟩ := model_rectangle r s
  have key : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V),
      (-w) (r • x) (s • y) = -(r * s * w x y) := fun w x y => by simp [mul_assoc, mul_left_comm s]
  have hval := (key ((k : ℝ) • CircleAction.levelScale • torusForm) (axisVariation 0)
    (axisVariation 1)).trans (congrArg (fun x => -(r * s * x)) (smul_torusForm_axisVariation k))
  refine (quotient_holonomy h (isAtiyahBottForm_level (form_eq_zsmul D))
    (Γ := fun z => starModel D ((r * z.1) • axis 0 + (s * z.2) • axis 1)) (ub := ub) (ur := ur)
    (ul := ul) (ut := ut) hsm (fun z => (hv z).1) (fun z => (hv z).2) hub hur hul hut h00 h10
      h01).trans ?_
  rw [hval, intervalIntegral.integral_const, intervalIntegral.integral_const]
  congr 2
  simp only [sub_zero, one_smul]
  push_cast
  ring

end Level

end TorusQuotient

end

end ChernSimons.PrequantumBundleSanity
