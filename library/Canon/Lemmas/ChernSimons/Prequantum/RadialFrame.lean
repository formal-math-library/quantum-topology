/-
A frame of the Chern–Simons lines over all connections, in which the transports are phases.
-/
import Canon.Lemmas.ChernSimons.PhaseTransport
import Canon.Lemmas.ChernSimons.Prequantum.Curvature
import Canon.Lemmas.ChernSimons.Prequantum.SmoothBundle
import Canon.Lemmas.ChernSimons.Prequantum.TwoFormFamily
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights

/-!
# The radial frame of the Chern–Simons lines

Transport along the rays from a fixed connection gives a unit vector in the line of every
connection. By the curvature formula the transport along a path multiplies this frame by the phase
of the one-form `∫ ⟨(A - A₀) ∧ ·⟩`, so the connection of the cylinders is `d + 2πi θ` in it.

## Main results

* `ChernSimons.exists_radialFrame`: the frame and the one-form.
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

namespace SurfaceBundle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The difference of two connections. -/
def difference (A A₀ : P.Connection) : P.Variation :=
  ⟨A.1 - A₀.1, AffineSubspace.vsub_mem_direction A.2 A₀.2⟩

/-- The point `A₀ + t (A - A₀)` of the ray from one connection to another. -/
def rayPoint (A₀ A : P.Connection) (t : ℝ) : P.Connection :=
  ⟨_, vadd_mem_connection A₀ (t • difference A A₀)⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem rayPoint_zero (A₀ A : P.Connection) : rayPoint A₀ A 0 = A₀ :=
  Subtype.ext (by simp [rayPoint])

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem rayPoint_one (A₀ A : P.Connection) : rayPoint A₀ A 1 = A :=
  Subtype.ext (by simp [rayPoint, difference])

variable (V) in
omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A constant family is smooth. -/
theorem isSmoothFamily_const (A : P.Connection) : P.IsSmoothFamily fun _ : V => A :=
  A.2.contMDiff.comp contMDiff_snd

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The differences of two smooth families are a smooth family. -/
theorem isSmoothVariationFamily_difference {γ α : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    (hα : P.IsSmoothFamily α) : P.IsSmoothVariationFamily fun v => difference (γ v) (α v) :=
  ContMDiff.sub (G := E) hγ hα

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The points of the rays between two smooth families are a smooth family. -/
theorem isSmoothFamily_rayPoint {α γ : V → P.Connection} (hα : P.IsSmoothFamily α)
    (hγ : P.IsSmoothFamily γ) {r : V → ℝ} (hr : ContDiff ℝ ∞ r) :
    P.IsSmoothFamily fun v => rayPoint (α v) (γ v) (r v) :=
  ContMDiff.add (G := E) ((isSmoothVariationFamily_difference hγ hα).smul hr) hα

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The variations of the cone over a path `γ` with the derivatives `d`. -/
theorem hasVariation_rayPoint {γ : ℝ → P.Connection} {d : ℝ → P.Variation}
    (hd : ∀ t, P.HasVariation γ t 1 (d t)) (A₀ : P.Connection) (z : ℝ × ℝ) :
    P.HasVariation (fun z : ℝ × ℝ => rayPoint A₀ (γ z.1) z.2) z (1, 0) (z.2 • d z.1) ∧
      P.HasVariation (fun z : ℝ × ℝ => rayPoint A₀ (γ z.1) z.2) z (0, 1)
        (difference (γ z.1) A₀) := by
  refine ⟨fun q u => ?_, fun q u => ?_⟩
  · have h := (((hd z.1 q u).sub_const (@id E (A₀.1 q u))).const_smul z.2).add_const
      (@id E (A₀.1 q u))
    convert h using 1
    · funext t
      simp [rayPoint, difference, vadd_eq_add]
      rfl
    · rfl
  · have h := (((hasDerivAt_id (0 : ℝ)).const_add z.2).smul_const
      (@id E ((difference (γ z.1) A₀).1 q u))).add_const (@id E (A₀.1 q u))
    convert h using 1
    · funext t
      simp [rayPoint, vadd_eq_add]
      rfl
    · simp

end SurfaceBundle

open SurfaceBundle RadialSection

/-- The transport of a path is one of the same path written differently. -/
theorem IsTransport.congr {γ γ' : ℝ → P.Connection} (h : ∀ t, γ t = γ' t) {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ]
      D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (hT : IsTransport D P γ a b T) : IsTransport D P γ' a b (castMap T (h a) (h b)) := by
  obtain rfl : γ = γ' := funext h
  exact hT

/-- The identification of the lines of equal connections keeps unit vectors. -/
theorem isUnitVector_lineCast {A B : P.Connection} (h : A = B)
    {u : D.line (P.field A).surface.orientation (P.field A).connection} (hu : IsUnitVector D u) :
    IsUnitVector D (lineCast h u) := by
  subst h
  exact hu

/-- A law of maps between lines of connections, one side of them being the identity, holds for the
lines of equal connections. -/
theorem lineCast_square {A₀ C C' A A' B B' : P.Connection} (hC : C = A₀) (hC' : C' = A₀)
    (hA : A' = A) (hB : B' = B) {c : ℂ}
    (u : D.line (P.field A₀).surface.orientation (P.field A₀).connection)
    {S : D.line (P.field C).surface.orientation (P.field C).connection →ₗ[ℂ]
      D.line (P.field A').surface.orientation (P.field A').connection}
    {S' : D.line (P.field C').surface.orientation (P.field C').connection →ₗ[ℂ]
      D.line (P.field B').surface.orientation (P.field B').connection}
    {T : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field B).surface.orientation (P.field B).connection}
    (h : S' (castMap LinearMap.id hC.symm hC'.symm (lineCast hC.symm u)) =
      c • castMap T hA.symm hB.symm (S (lineCast hC.symm u))) :
    lineCast hB (S' (lineCast hC'.symm u)) = c • T (lineCast hA (S (lineCast hC.symm u))) := by
  subst hC hC' hA hB
  exact h

variable (D) in
/-- In the frame `e` of unit vectors the transports of the Chern–Simons lines are the phases of the
smooth one-form `θ`: their connection is `d + 2πi θ`. -/
structure IsTransportFrame
    (e : ∀ A : P.Connection, D.line (P.field A).surface.orientation (P.field A).connection)
    (θ : P.Connection → P.Variation →ₗ[ℝ] ℝ) : Prop where
  isUnitVector : ∀ A, IsUnitVector D (e A)
  isSmoothOneForm : P.IsSmoothOneForm θ
  transport_eq : ∀ {γ : ℝ → P.Connection} {d : ℝ → P.Variation}, P.IsSmoothFamily γ →
    (∀ t, P.HasVariation γ t 1 (d t)) → ∀ {a b T}, IsTransport D P γ a b T → T (e (γ a)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) • e (γ b)

/-- The frame is a smooth section along every smooth family of connections. -/
theorem IsTransportFrame.isSmoothSection
    {e : ∀ A : P.Connection, D.line (P.field A).surface.orientation (P.field A).connection}
    {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ} (he : IsTransportFrame D e θ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    IsSmoothSection D P γ fun v => e (γ v) := by
  refine ⟨hγ, fun c hc K k hk hK hkK F hF y => ?_⟩
  have hδ : P.IsSmoothFamily fun t => γ (c t) := hγ.comp hc
  obtain ⟨d, hd, -⟩ := exists_hasVariation hδ
  have h : ∀ t, (e (γ (c t))).1 (F t) y /
      D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain =
        Complex.exp (2 * Real.pi * Complex.I * ((∫ s in (0 : ℝ)..t, θ (γ (c s)) (d s 1) : ℝ) : ℂ)) *
          (e (γ (c 0))).1 (F 0) y := fun t => by
    obtain ⟨T, hT, -⟩ := exists_isTransport (D := D) hδ 0 t
    have h1 := hT.2 (e (γ (c 0))) K k hk hK hkK (F 0) (F t) (hF 0) (hF t) y
    have h0 : D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain ≠ 0 :=
      norm_ne_zero_iff.1 (by
        rw [UniversalData.productPhase, D.norm_cochainPhase]
        exact one_ne_zero)
    rw [he.transport_eq hδ (fun t => hd t 1) hT] at h1
    change Complex.exp _ * (e (γ (c t))).1 (F t) y = _ at h1
    rw [div_eq_iff h0, mul_assoc, mul_comm _ (D.productPhase _ _ _), ← h1, ← mul_assoc,
      ← Complex.exp_add]
    simp
  simp only [h]
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (FurtherNotions.MongeAmpere.contDiff_integral (contDiff_integrand he.isSmoothOneForm hδ fun t =>
      hd t 1) 0).1)).cexp.mul contDiff_const

/-- The transports are the maps that multiply the frame by the phases of the one-form. -/
theorem IsTransportFrame.isTransport_iff
    {e : ∀ A : P.Connection, D.line (P.field A).surface.orientation (P.field A).connection}
    {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ} (he : IsTransportFrame D e θ) {γ : ℝ → P.Connection}
    (hγ : P.IsSmoothFamily γ) {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ]
      D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection} :
    IsTransport D P γ a b T ↔ ∃ d : ℝ → P.Variation, (∀ t, P.HasVariation γ t 1 (d t)) ∧
      T (e (γ a)) = Complex.exp (-2 * Real.pi * Complex.I *
        ((∫ t in a..b, θ (γ t) (d t) : ℝ) : ℂ)) • e (γ b) := by
  refine ⟨fun hT => ?_, fun ⟨d, hd, h⟩ => ?_⟩
  · obtain ⟨d, hd, -⟩ := exists_hasVariation hγ
    exact ⟨fun t => d t 1, fun t => hd t 1, he.transport_eq hγ (fun t => hd t 1) hT⟩
  · obtain ⟨T', hT', -⟩ := exists_isTransport (D := D) hγ a b
    obtain ⟨f, hf⟩ := exists_coefficient
      (V := D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection)
      (γ := fun _ => γ a) (fun _ => he.isUnitVector (γ a)) fun x => x
    obtain rfl : T = T' := LinearMap.ext fun x => by
      rw [show x = f x • e (γ a) from congrFun hf x, map_smul, map_smul, h,
        he.transport_eq hγ hd hT']
    exact hT'

variable {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

/-- **The radial frame of the Chern–Simons lines**: transport of a unit vector along the rays from a
fixed connection. -/
theorem exists_radialFrame (hw : IsAtiyahBottForm P D.form (-w)) :
    ∃ e θ, IsTransportFrame (P := P) D e θ := by
  rcases isEmpty_or_nonempty P.Connection with h | ⟨⟨A₀⟩⟩
  · exact ⟨fun A => isEmptyElim A, fun A => isEmptyElim A, fun A => isEmptyElim A,
      fun V _ _ _ Γ => isEmptyElim (Γ 0), fun {γ} => isEmptyElim (γ 0)⟩
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field A₀)
  choose R hR hRu hRi using fun A => exists_isTransport (D := D)
    (isSmoothFamily_rayPoint (isSmoothFamily_const ℝ A₀) (isSmoothFamily_const ℝ A)
      contDiff_id) 0 1
  let e : ∀ A : P.Connection, D.line (P.field A).surface.orientation (P.field A).connection :=
    fun A => lineCast (rayPoint_one A₀ A) (R A (lineCast (rayPoint_zero A₀ A).symm u))
  have key : ∀ (γ : ℝ → P.Connection) (d : ℝ → P.Variation), P.IsSmoothFamily γ →
      (∀ t, P.HasVariation γ t 1 (d t)) → ∀ T, IsTransport D P γ 0 1 T → e (γ 1) =
        Complex.exp (-2 * Real.pi * Complex.I * ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          w (t • d s) (difference (γ s) A₀) : ℝ) : ℂ)) • T (e (γ 0)) := fun γ d hγ hd T hT => by
    have hΓ : P.IsSmoothFamily fun z : ℝ × ℝ => rayPoint A₀ (γ z.1) z.2 :=
      isSmoothFamily_rayPoint (isSmoothFamily_const _ A₀) (hγ.comp contDiff_fst) contDiff_snd
    exact lineCast_square (rayPoint_zero A₀ (γ 0)) (rayPoint_zero A₀ (γ 1)) (rayPoint_one A₀ (γ 0))
      (rayPoint_one A₀ (γ 1)) u (square_transport hw hΓ
        (fun z => (hasVariation_rayPoint hd A₀ z).1) (fun z => (hasVariation_rayPoint hd A₀ z).2)
        _ _ _ _ ((isTransport_const A₀ 0 1).congr fun s => (rayPoint_zero A₀ (γ s)).symm)
        (hR (γ 1)) (hR (γ 0)) (hT.congr fun s => (rayPoint_one A₀ (γ s)).symm) _)
  refine ⟨e, fun A => (1 / 2 : ℝ) • w (difference A A₀), fun A => isUnitVector_lineCast _
    ((hRi A).2.2 _ (isUnitVector_lineCast _ hu)), fun V _ _ _ γ d hγ hd x => ?_,
    fun {γ d} hγ hd {a b T} hT => ?_⟩
  · obtain ⟨d', hd', hs⟩ := exists_hasVariation hγ
    simp only [fun v => (hd v x).unique (hd' v x)]
    exact (hw.contDiff (isSmoothVariationFamily_difference hγ (isSmoothFamily_const V A₀))
      (hs x)).const_smul (1 / 2 : ℝ)
  have hr : ContDiff ℝ ∞ fun s : ℝ => a + (b - a) * s :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have h : ∀ a' b' (ha : a + (b - a) * 0 = a') (hb : a + (b - a) * 1 = b') T,
      IsTransport D P γ a' b' T → e (γ b') =
        Complex.exp (-2 * Real.pi * Complex.I * ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          w (t • (b - a) • d (a + (b - a) * s)) (difference (γ (a + (b - a) * s)) A₀) : ℝ) : ℂ)) •
            T (e (γ a')) := by
    rintro _ _ rfl rfl T hT
    exact key _ _ (hγ.comp hr) (fun t => (hd _).reparam
      (((hasDerivAt_id t).const_mul (b - a)).const_add a |>.congr_deriv (mul_one _))) T
        (hT.reparam hγ hr)
  let f : ℝ → ℝ := fun t => ((1 / 2 : ℝ) • w (difference (γ t) A₀)) (d t)
  have h1 : ∀ s, (∫ t in (0 : ℝ)..1, w (t • (b - a) • d (a + (b - a) * s))
      (difference (γ (a + (b - a) * s)) A₀)) = -((b - a) • f (a + (b - a) * s)) := fun s => by
    simp only [f, map_smul, LinearMap.smul_apply, smul_eq_mul,
      intervalIntegral.integral_mul_const, integral_id, hw.apply_swap (d _)]
    ring
  rw [h a b (by simp) (by simp) T hT, smul_smul, ← Complex.exp_add]
  simp only [h1, intervalIntegral.integral_neg, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_add_mul]
  simp [f]

end ChernSimons

end
