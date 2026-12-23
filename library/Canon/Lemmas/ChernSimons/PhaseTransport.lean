/-
Phases of one-forms on the space of connections as parallel transports of the trivial line.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.ChernSimons.Variations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Phases of one-forms on connections

A one-form `θ` on the space of connections of a surface bundle gives the connection
`d + 2πi θ` on the trivial line: its transport along a path is `exp (-2πi ∫ θ)`. The transports
compose, do not depend on the parametrisation and depend smoothly on paths, and around a square
they differ by the integral of `-dθ`, which is closed.

## Main definitions

* `ChernSimons.SurfaceBundle.IsCurvewiseSmooth`: the smooth sections of the trivial line.
* `ChernSimons.SurfaceBundle.IsSmoothOneForm`: smooth one-forms on the connections.
* `ChernSimons.SurfaceBundle.IsPhaseTransport`: the transports of the phase of a one-form.
* `ChernSimons.SurfaceBundle.IsNegDerivative`: the two-form `-dθ`.
* `ChernSimons.SurfaceBundle.affineSquare`: the square through a connection in two directions.

## Main results

* `ChernSimons.SurfaceBundle.isSmoothHermitianLineBundle_trivialLine`: the trivial line.
* `ChernSimons.SurfaceBundle.exists_isPhaseTransport`, `IsPhaseTransport.comp_eq`,
  `IsPhaseTransport.reparam_eq`, `contDiff_phaseTransport`, `contDiff_phaseTransport_family`.
* `ChernSimons.SurfaceBundle.IsNegDerivative.isClosedTwoForm`,
  `ChernSimons.SurfaceBundle.IsNegDerivative.square`.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

/-- The integral of the curl of a pair of functions over the unit square. -/
theorem integral_curl {p q : ℝ × ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (fderiv ℝ p (s, t) (1, 0) - fderiv ℝ q (s, t) (0, 1))) =
      (∫ t in (0 : ℝ)..1, p (1, t)) - (∫ t in (0 : ℝ)..1, p (0, t)) -
        ((∫ s in (0 : ℝ)..1, q (s, 1)) - ∫ s in (0 : ℝ)..1, q (s, 0)) := by
  have hn : ∀ x, fderiv ℝ (fun z => -q z) x = -fderiv ℝ q x := fun x => fderiv_fun_neg
  have h := integral2_divergence_prod_of_hasFDerivAt p (fun z => -q z) (fderiv ℝ p)
    (fderiv ℝ fun z => -q z) 0 0 1 1 hp.continuous.continuousOn hq.neg.continuous.continuousOn
    (fun x _ => ((hp.differentiable (by simp)) x).hasFDerivAt)
    (fun x _ => ((hq.neg.differentiable (by simp)) x).hasFDerivAt)
    (Continuous.continuousOn (by
      exact ((hp.continuous_fderiv (by simp)).clm_apply continuous_const).add
        ((hq.neg.continuous_fderiv (by simp)).clm_apply continuous_const))
      |>.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  simp only [hn, neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  rw [h]
  ring

/-- A choice of numbers along a family is smooth on the curves of parameters: the smooth sections
of the trivial line. -/
def IsCurvewiseSmooth (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (_γ : V → P.Connection) (σ : V → ℂ) : Prop :=
  ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => σ (c t)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
variable (P) in
/-- The trivial line with the circle is a smooth Hermitian line bundle. -/
theorem isSmoothHermitianLineBundle_trivialLine :
    P.IsSmoothHermitianLineBundle (fun _ => ℂ) (fun _ => Metric.sphere 0 1) IsCurvewiseSmooth :=
  ⟨fun _ => ⟨Module.finrank_self ℂ, 1, one_ne_zero, Set.ext fun z =>
      ⟨fun hz => ⟨⟨z, hz⟩, mul_one z⟩, fun ⟨c, hc⟩ => by simp [← hc, Circle.norm_coe]⟩⟩,
    fun V _ _ _ γ _ => ⟨⟨fun _ => (1 : ℂ), fun _ => by simp,
        fun f => by simp [IsCurvewiseSmooth]⟩,
      fun W _ _ _ r hr σ hσ c hc => hσ _ (hr.comp hc)⟩⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The variation of a path read through a change of the parameter. -/
theorem HasVariation.reparam {γ : ℝ → P.Connection} {r : ℝ → ℝ} {r' t : ℝ} (hr : HasDerivAt r r' t)
    {a : P.Variation} (h : P.HasVariation γ (r t) 1 a) :
    P.HasVariation (fun s => γ (r s)) t 1 (r' • a) := fun q u => by
  have h0 := h q u
  simp only [smul_eq_mul, mul_one] at h0
  rw [← sub_self (r t)] at h0
  have hg : HasDerivAt (fun s => @id E ((γ s).1 q u)) (@id E (a.1 q u)) (r t) := by
    simpa using h0.comp_sub_const (r t) (r t)
  have hr0 : HasDerivAt (fun s : ℝ => r (t + s • (1 : ℝ))) r' 0 := by
    rw [← add_zero t] at hr
    simpa using hr.comp_const_add t (0 : ℝ)
  exact (hg.scomp_of_eq (0 : ℝ) hr0 (by simp) :)

variable (θ : P.Connection → P.Variation →ₗ[ℝ] ℝ)

variable (P) in
/-- A one-form on the connections is smooth when its pullbacks along smooth families are. -/
def IsSmoothOneForm : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : V → P.Connection) (d : V → V → P.Variation), P.IsSmoothFamily Γ →
    (∀ v u, P.HasVariation Γ v u (d v u)) → ∀ u, ContDiff ℝ ∞ fun v => θ (Γ v) (d v u)

/-- The map `T` is the transport `exp (-2πi ∫ θ)` of the trivial line along the path `γ` from `a`
to `b`. -/
def IsPhaseTransport (γ : ℝ → P.Connection) (a b : ℝ) (T : ℂ →ₗ[ℂ] ℂ) : Prop :=
  ∃ d : ℝ → P.Variation, (∀ t, P.HasVariation γ t 1 (d t)) ∧
    T = Complex.exp (-2 * Real.pi * Complex.I * ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) •
      LinearMap.id

/-- The two-form `Ω` is `-dθ`: it is alternating and so are its pullbacks along families. -/
def IsNegDerivative (Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ) : Prop :=
  (∀ A a, Ω A a a = 0) ∧
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Γ : V → P.Connection) (d : V → V → P.Variation), P.IsSmoothFamily Γ →
    (∀ v u, P.HasVariation Γ v u (d v u)) → ∀ v x y, Ω (Γ v) (d v x) (d v y) =
      fderiv ℝ (fun v' => θ (Γ v') (d v' x)) v y - fderiv ℝ (fun v' => θ (Γ v') (d v' y)) v x

variable {θ} (hθ : P.IsSmoothOneForm θ)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- The integrand of a phase is smooth along a smooth path. -/
theorem contDiff_integrand {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    {d : ℝ → P.Variation} (hd : ∀ t, P.HasVariation γ t 1 (d t)) :
    ContDiff ℝ ∞ fun t => θ (γ t) (d t) := by
  obtain ⟨L, hL, -⟩ := exists_hasVariation hγ
  have e : ∀ t, d t = L t 1 := fun t => (hd t).unique (hL t 1)
  simpa only [e] using hθ ℝ γ (fun t u => L t u) hγ hL 1

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transport along a path is the map that takes `1` to the phase. -/
theorem isPhaseTransport_iff {γ : ℝ → P.Connection} {a b : ℝ} {T : ℂ →ₗ[ℂ] ℂ} :
    IsPhaseTransport θ γ a b T ↔ ∃ d : ℝ → P.Variation, (∀ t, P.HasVariation γ t 1 (d t)) ∧
      T 1 = Complex.exp (-2 * Real.pi * Complex.I * ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) •
        (1 : ℂ) :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h => LinearMap.congr_fun h 1,
    fun h => LinearMap.ext_ring h⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transport along a path is unique. -/
theorem IsPhaseTransport.unique {γ : ℝ → P.Connection} {a b : ℝ} {T T' : ℂ →ₗ[ℂ] ℂ}
    (h : IsPhaseTransport θ γ a b T) (h' : IsPhaseTransport θ γ a b T') : T' = T := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', rfl⟩ := h'
  rw [show d' = d from funext fun t => (hd' t).unique (hd t)]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The transport along a smooth path exists, is bijective and keeps the circle. -/
theorem exists_isPhaseTransport {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) (a b : ℝ) :
    ∃ T, IsPhaseTransport θ γ a b T ∧ (∀ T', IsPhaseTransport θ γ a b T' → T' = T) ∧
      Function.Bijective T ∧ MapsTo T (Metric.sphere 0 1) (Metric.sphere 0 1) := by
  obtain ⟨L, hL, -⟩ := exists_hasVariation hγ
  have h : IsPhaseTransport θ γ a b _ := ⟨fun t => L t 1, fun t => hL t 1, rfl⟩
  set c : ℂ := Complex.exp (-2 * Real.pi * Complex.I *
    ((∫ t in a..b, θ (γ t) (L t 1) : ℝ) : ℂ)) with hcdef
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  refine ⟨_, h, fun T' h' => h.unique h', ⟨fun z w e => mul_left_cancel₀ hc e,
    fun z => ⟨c⁻¹ * z, mul_inv_cancel_left₀ hc z⟩⟩, fun z hz => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      mem_sphere_zero_iff_norm, norm_mul] at hz ⊢
    rw [hz, mul_one, Complex.norm_exp]
    simp

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- The transports compose. -/
theorem IsPhaseTransport.comp_eq {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {a b c : ℝ}
    {T T' T'' : ℂ →ₗ[ℂ] ℂ} (h : IsPhaseTransport θ γ a b T) (h' : IsPhaseTransport θ γ b c T')
    (h'' : IsPhaseTransport θ γ a c T'') : T'' = T'.comp T := by
  obtain ⟨d, hd, rfl⟩ := h
  obtain ⟨d', hd', rfl⟩ := h'
  obtain ⟨d'', hd'', rfl⟩ := h''
  obtain rfl : d' = d := funext fun t => (hd' t).unique (hd t)
  obtain rfl : d'' = d' := funext fun t => (hd'' t).unique (hd t)
  have hc := (contDiff_integrand hθ hγ hd).continuous
  refine LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b)
      (hc.intervalIntegrable b c), Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- The transports do not depend on the parametrisation. -/
theorem IsPhaseTransport.reparam_eq {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {a b : ℝ} {T T' : ℂ →ₗ[ℂ] ℂ}
    (h : IsPhaseTransport θ (fun t => γ (r t)) a b T)
    (h' : IsPhaseTransport θ γ (r a) (r b) T') : T = T' := by
  obtain ⟨d', hd', rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  have hdr : ∀ t, HasDerivAt r (deriv r t) t := fun t =>
    (hr.differentiable (by simp) t).hasDerivAt
  have e : ∀ t, d' t = deriv r t • d (r t) := fun t => (hd' t).unique ((hd (r t)).reparam (hdr t))
  have hc := (contDiff_integrand hθ hγ hd).continuous
  rw [← intervalIntegral.integral_comp_mul_deriv (g := fun t => θ (γ t) (d t))
    (fun t _ => hdr t) (hr.continuous_deriv (by simp)).continuousOn hc]
  simp only [e, map_smul, smul_eq_mul, Function.comp_def, mul_comm]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- Parallel choices along a path are smooth. -/
theorem contDiff_phaseTransport {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) {σ : ℝ → ℂ}
    (hσ : ∀ t T, IsPhaseTransport θ γ 0 t T → T (σ 0) = σ t) : ContDiff ℝ ∞ σ := by
  obtain ⟨L, hL, -⟩ := exists_hasVariation hγ
  have hf := contDiff_integrand hθ hγ (fun t => hL t 1)
  have hF : ContDiff ℝ ∞ fun t => ∫ u in (0 : ℝ)..t, θ (γ u) (L u 1) := by
    have hd : ∀ t, HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, θ (γ u) (L u 1)) (θ (γ t) (L t 1)) t :=
      fun t => intervalIntegral.integral_hasDerivAt_right
        (hf.continuous.intervalIntegrable 0 t)
        hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
    exact contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt,
      by rw [deriv_eq hd]; exact hf⟩
  have e : σ = fun t => Complex.exp (-2 * Real.pi * Complex.I *
      ((∫ u in (0 : ℝ)..t, θ (γ u) (L u 1) : ℝ) : ℂ)) * σ 0 := funext fun t =>
    (hσ t _ ⟨fun u => L u 1, fun u => hL u 1, rfl⟩).symm
  rw [e]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hF)).cexp.mul contDiff_const

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- Transports along a smooth family of paths carry smooth choices to smooth choices. -/
theorem contDiff_phaseTransport_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Γ : V × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ) {σ τ : V → ℂ}
    (hτ : ∀ v T, IsPhaseTransport θ (fun t => Γ (v, t)) 0 1 T → T (σ v) = τ v) {c : ℝ → V}
    (hc : ContDiff ℝ ∞ c) (hσ : ContDiff ℝ ∞ fun s => σ (c s)) :
    ContDiff ℝ ∞ fun s => τ (c s) := by
  obtain ⟨L, hL, -⟩ := exists_hasVariation hΓ
  have hf := hθ _ Γ (fun z u => L z u) hΓ hL (0, 1)
  have hg : ContDiff ℝ ∞ fun v => ∫ t in (0 : ℝ)..1, θ (Γ (v, t)) (L (v, t) (0, 1)) :=
    contDiff_intervalIntegral_of_contDiff hf
  have hd : ∀ v t, P.HasVariation (fun t => Γ (v, t)) t 1 (L (v, t) (0, 1)) := fun v t q w => by
    simpa using hL (v, t) ((0 : V), (1 : ℝ)) q w
  have e : τ = fun v => Complex.exp (-2 * Real.pi * Complex.I *
      ((∫ t in (0 : ℝ)..1, θ (Γ (v, t)) (L (v, t) (0, 1)) : ℝ) : ℂ)) * σ v := funext fun v =>
    (hτ v _ ⟨fun t => L (v, t) (0, 1), hd v, rfl⟩).symm
  rw [e]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hg.comp hc))).cexp.mul hσ

variable {Ω : P.Connection → P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- The two-form `-dθ` is closed. -/
theorem IsNegDerivative.isClosedTwoForm (hΩ : IsNegDerivative θ Ω) : P.IsClosedTwoForm Ω := by
  refine ⟨hΩ.1, fun V _ _ _ Γ d hΓ hd => ?_⟩
  have hg := hθ V Γ d hΓ hd
  have hg1 : ∀ x y, ContDiff ℝ ∞ fun v => fderiv ℝ (fun v' => θ (Γ v') (d v' x)) v y :=
    fun x y => ((hg x).fderiv_right (by simp)).clm_apply contDiff_const
  simp only [hΩ.2 V Γ d hΓ hd]
  refine ⟨fun x y => (hg1 x y).sub (hg1 y x), fun v x y z => ?_⟩
  have h2 : ∀ p q u, fderiv ℝ (fun v' => fderiv ℝ (fun v'' => θ (Γ v'') (d v'' p)) v' q -
      fderiv ℝ (fun v'' => θ (Γ v'') (d v'' q)) v' p) v u =
      fderiv ℝ (fderiv ℝ fun v'' => θ (Γ v'') (d v'' p)) v u q -
        fderiv ℝ (fderiv ℝ fun v'' => θ (Γ v'') (d v'' q)) v u p := fun p q u => by
    rw [fderiv_fun_sub ((hg1 p q).differentiable (by simp) v)
      ((hg1 q p).differentiable (by simp) v)]
    simp [fderiv_clm_apply (((hg p).fderiv_right (m := ∞) (by simp)).differentiable (by simp) v),
      fderiv_clm_apply (((hg q).fderiv_right (m := ∞) (by simp)).differentiable (by simp) v)]
  have hs := fun p => ((hg p).contDiffAt (x := v)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [h2, h2, h2, hs x y z, hs y z x, hs z x y]
  ring

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
include hθ in
/-- **The phases around a square differ by the integral of `-dθ`.** -/
theorem IsNegDerivative.square (hΩ : IsNegDerivative θ Ω) {Γ : ℝ × ℝ → P.Connection}
    (hΓ : P.IsSmoothFamily Γ) :
    ∃ a b : ℝ × ℝ → P.Variation,
      (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
      ∀ Tb Tr Tl Tt, IsPhaseTransport θ (fun s => Γ (s, 0)) 0 1 Tb →
        IsPhaseTransport θ (fun t => Γ (1, t)) 0 1 Tr →
        IsPhaseTransport θ (fun t => Γ (0, t)) 0 1 Tl →
        IsPhaseTransport θ (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
          Tr (Tb σ) = Complex.exp (2 * Real.pi * Complex.I *
            ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
              Ω (Γ (s, t)) (a (s, t)) (b (s, t)) : ℝ) : ℂ)) • Tt (Tl σ) := by
  obtain ⟨L, hL, -⟩ := exists_hasVariation hΓ
  refine ⟨fun z => L z (1, 0), fun z => L z (0, 1), fun z => ⟨hL z _, hL z _⟩, ?_⟩
  have hh : ∀ u s, P.HasVariation (fun s => Γ (s, u)) s 1 (L (s, u) (1, 0)) := fun u s q w => by
    simpa using hL (s, u) ((1 : ℝ), (0 : ℝ)) q w
  have hv : ∀ u t, P.HasVariation (fun t => Γ (u, t)) t 1 (L (u, t) (0, 1)) := fun u t q w => by
    simpa using hL (u, t) ((0 : ℝ), (1 : ℝ)) q w
  rintro _ _ _ _ ⟨db, hb, rfl⟩ ⟨dr, hr, rfl⟩ ⟨dl, hl, rfl⟩ ⟨dt, ht, rfl⟩ σ
  obtain rfl : db = _ := funext fun s => (hb s).unique (hh 0 s)
  obtain rfl : dr = _ := funext fun t => (hr t).unique (hv 1 t)
  obtain rfl : dl = _ := funext fun t => (hl t).unique (hv 0 t)
  obtain rfl : dt = _ := funext fun s => (ht s).unique (hh 1 s)
  have hq := hθ _ Γ (fun z u => L z u) hΓ hL (1, 0)
  have hp := hθ _ Γ (fun z u => L z u) hΓ hL (0, 1)
  have hI : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      Ω (Γ (s, t)) (L (s, t) (1, 0)) (L (s, t) (0, 1))) =
      -((∫ t in (0 : ℝ)..1, θ (Γ (1, t)) (L (1, t) (0, 1))) -
        (∫ t in (0 : ℝ)..1, θ (Γ (0, t)) (L (0, t) (0, 1))) -
        ((∫ s in (0 : ℝ)..1, θ (Γ (s, 1)) (L (s, 1) (1, 0))) -
          ∫ s in (0 : ℝ)..1, θ (Γ (s, 0)) (L (s, 0) (1, 0)))) := by
    rw [← integral_curl hp hq]
    simp only [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
    rw [hΩ.2 _ Γ (fun z u => L z u) hΓ hL (s, t) (1, 0) (0, 1)]
    ring
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, ← mul_assoc,
    ← Complex.exp_add, hI]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The connection `A + a`. -/
theorem vadd_mem_connection (A : P.Connection) (a : P.Variation) :
    a.1 +ᵥ A.1 ∈ P.bundle.connections I P.IQ P.isSmooth :=
  AffineSubspace.vadd_mem_of_mem_direction a.2 A.2

/-- The square `(s, t) ↦ A + s a + t b`. -/
def affineSquare (A : P.Connection) (a b : P.Variation) (z : ℝ × ℝ) : P.Connection :=
  ⟨_, vadd_mem_connection A (z.1 • a + z.2 • b)⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The square is smooth and has the variations `a` and `b`. -/
theorem affineSquare_spec (A : P.Connection) (a b : P.Variation) :
    P.IsSmoothFamily (affineSquare A a b) ∧
      ∀ z, P.HasVariation (affineSquare A a b) z (1, 0) a ∧
        P.HasVariation (affineSquare A a b) z (0, 1) b := by
  refine ⟨?_, fun z => ⟨fun q u => ?_, fun q u => ?_⟩⟩
  · exact ((((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).smul
      ((variation_contMDiff a).comp contMDiff_snd)).add
        (((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).smul
          ((variation_contMDiff b).comp contMDiff_snd))).add (A.2.contMDiff.comp contMDiff_snd)
  · have h := ((((hasDerivAt_id (0 : ℝ)).const_add z.1).smul_const (@id E (a.1 q u))).add_const
      (z.2 • @id E (b.1 q u))).add_const (@id E (A.1 q u))
    convert h using 1
    · funext t
      simp [affineSquare, vadd_eq_add]
      rfl
    · simp
  · have h := ((((hasDerivAt_id (0 : ℝ)).const_add z.2).smul_const (@id E (b.1 q u))).const_add
      (z.1 • @id E (a.1 q u))).add_const (@id E (A.1 q u))
    convert h using 1
    · funext t
      simp [affineSquare, vadd_eq_add]
      rfl
    · simp

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The variation of a curve in an affine square. -/
theorem hasVariation_affineSquare_comp (A : P.Connection) (a b : P.Variation) {r : ℝ → ℝ × ℝ}
    {r' : ℝ × ℝ} {t : ℝ} (hr : HasDerivAt r r' t) :
    P.HasVariation (fun s => affineSquare A a b (r s)) t 1 (r'.1 • a + r'.2 • b) := fun q u => by
  have h := (((hasFDerivAt_fst.comp_hasDerivAt t hr).smul_const (@id E (a.1 q u))).fun_add
    ((hasFDerivAt_snd.comp_hasDerivAt t hr).smul_const (@id E (b.1 q u)))).add_const
      (@id E (A.1 q u))
  have h' : HasDerivAt (fun s => @id E ((affineSquare A a b (r s)).1 q u))
      (@id E ((r'.1 • a + r'.2 • b).1 q u)) (t + 0) := by
    rw [add_zero]
    exact h
  simpa using h'.comp_const_add t 0

end ChernSimons.SurfaceBundle

end
