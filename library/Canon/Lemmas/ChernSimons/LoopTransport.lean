/-
The transport of the Chern–Simons lines around a circle of connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Curvature
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.ChernSimons.PhaseTransport

/-!
# Transport around a circle of connections

For a connection `A` and two variations `a`, `b` the loop `s ↦ A + cos 2πs a + sin 2πs b` bounds
the disc of the connections `A + t (cos 2πs a + sin 2πs b)`.  By the curvature on squares the
transport around it is multiplication by `exp (-2π² i w(a, b))`, with `w = 2 ∫ ⟨· ∧ ·⟩`.

## Main definitions

* `ChernSimons.SurfaceBundle.circleLoop`: the loop.

## Main results

* `ChernSimons.IsTransport.circleLoop_heq`: the transport around the loop.
* `ChernSimons.IsTransport.circleLoop_apply`: its values at a classifying map.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real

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

/-- The loop `s ↦ A + cos 2πs a + sin 2πs b`. -/
def circleLoop (A : P.Connection) (a b : P.Variation) (s : ℝ) : P.Connection :=
  affineSquare A a b (1 * Real.cos (2 * π * s), 1 * Real.sin (2 * π * s))

/-- The disc `(s, t) ↦ A + t (cos 2πs a + sin 2πs b)` that the loop bounds. -/
def circleDisc (A : P.Connection) (a b : P.Variation) (z : ℝ × ℝ) : P.Connection :=
  affineSquare A a b (z.2 * Real.cos (2 * π * z.1), z.2 * Real.sin (2 * π * z.1))

variable (A : P.Connection) (a b : P.Variation)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The loop closes. -/
theorem circleLoop_one : circleLoop A a b 1 = circleLoop A a b 0 := by
  simp [circleLoop]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The loop is not constant unless its first variation vanishes. -/
theorem circleLoop_half_ne (ha : a ≠ 0) : circleLoop A a b (1 / 2) ≠ circleLoop A a b 0 := by
  intro h
  have h1 := congrArg Subtype.val h
  simp only [circleLoop, affineSquare] at h1
  simp only [show 2 * π * (1 / 2) = π by ring, mul_zero, Real.cos_pi, Real.sin_pi, Real.cos_zero,
    Real.sin_zero, zero_smul, add_zero, one_mul] at h1
  have h2 : (-1 : ℝ) • a = (1 : ℝ) • a := Subtype.ext (vadd_right_cancel _ h1)
  have h3 : (2 : ℝ) • a = 0 :=
    (show (2 : ℝ) • a = (1 : ℝ) • a - (-1 : ℝ) • a by module).trans (sub_eq_zero.2 h2.symm)
  exact ha ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The disc is smooth. -/
theorem isSmoothFamily_circleDisc : P.IsSmoothFamily (circleDisc A a b) :=
  (affineSquare_spec A a b).1.comp (by fun_prop)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The loop is smooth. -/
theorem isSmoothFamily_circleLoop : P.IsSmoothFamily (circleLoop A a b) :=
  (affineSquare_spec A a b).1.comp (by fun_prop)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The derivative of the disc around the loops. -/
theorem hasVariation_circleDisc_fst (z : ℝ × ℝ) :
    P.HasVariation (circleDisc A a b) z (1, 0)
      ((-(2 * π * z.2 * Real.sin (2 * π * z.1))) • a +
        (2 * π * z.2 * Real.cos (2 * π * z.1)) • b) := fun q u => by
  have hs : HasDerivAt (fun r : ℝ => 2 * π * (z.1 + r)) (2 * π) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.1).const_mul (2 * π)
  have h := (((hs.cos.const_mul z.2).smul_const (@id E (a.1 q u))).add
    ((hs.sin.const_mul z.2).smul_const (@id E (b.1 q u)))).add_const (@id E (A.1 q u))
  convert h using 1
  · funext r
    simp [circleDisc, affineSquare, vadd_eq_add]
    rfl
  · show (-(2 * π * z.2 * Real.sin (2 * π * z.1))) • @id E (a.1 q u) +
      (2 * π * z.2 * Real.cos (2 * π * z.1)) • @id E (b.1 q u) = _
    rw [add_zero]
    congr 2 <;> ring

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The derivative of the disc along the radii. -/
theorem hasVariation_circleDisc_snd (z : ℝ × ℝ) :
    P.HasVariation (circleDisc A a b) z (0, 1)
      (Real.cos (2 * π * z.1) • a + Real.sin (2 * π * z.1) • b) := fun q u => by
  have hs : HasDerivAt (fun r : ℝ => z.2 + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add z.2
  have h := (((hs.mul_const (Real.cos (2 * π * z.1))).smul_const (@id E (a.1 q u))).add
    ((hs.mul_const (Real.sin (2 * π * z.1))).smul_const (@id E (b.1 q u)))).add_const
      (@id E (A.1 q u))
  convert h using 1
  · funext r
    simp [circleDisc, affineSquare, vadd_eq_add]
    rfl
  · show Real.cos (2 * π * z.1) • @id E (a.1 q u) +
      Real.sin (2 * π * z.1) • @id E (b.1 q u) = _
    rw [one_mul, one_mul]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The two-form at the two derivatives of the disc. -/
theorem form_circleDisc (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ) (halt : ∀ c, w c c = 0)
    (θ t : ℝ) :
    w ((-(2 * π * t * Real.sin θ)) • a + (2 * π * t * Real.cos θ) • b)
      (Real.cos θ • a + Real.sin θ • b) = -(2 * π * w a b) * t := by
  have hba : w b a = -w a b := by
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    linarith
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, halt,
    hba]
  linear_combination (-(2 * π * t * w a b)) * Real.sin_sq_add_cos_sq θ

end SurfaceBundle

open SurfaceBundle (circleLoop circleDisc)

/-- Transports along equal paths agree. -/
theorem IsTransport.heq_apply {γ γ' : ℝ → P.Connection} (h : γ = γ') {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    {T' : D.line (P.field (γ' a)).surface.orientation (P.field (γ' a)).connection →ₗ[ℂ] D.line
        (P.field (γ' b)).surface.orientation (P.field (γ' b)).connection}
    (hT : IsTransport D P γ a b T) (hT' : IsTransport D P γ' a b T')
    {σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection}
    {σ' : D.line (P.field (γ' a)).surface.orientation (P.field (γ' a)).connection}
    (hσ : HEq σ σ') : HEq (T σ) (T' σ') := by
  subst h
  rw [IsTransport.unique hT.1 hT hT', eq_of_heq hσ]

/-- The lines of equal connections have the same vectors. -/
theorem exists_heq {B B' : P.Connection} (h : B = B')
    (u : D.line (P.field B).surface.orientation (P.field B).connection) :
    ∃ u' : D.line (P.field B').surface.orientation (P.field B').connection, HEq u u' := by
  subst h
  exact ⟨u, HEq.rfl⟩

/-- Equal vectors of lines of equal connections have equal multiples. -/
theorem heq_smul {B B' : P.Connection} (h : B = B') (c : ℂ)
    {u : D.line (P.field B).surface.orientation (P.field B).connection}
    {u' : D.line (P.field B').surface.orientation (P.field B').connection}
    (hu : HEq u u') : HEq (c • u) (c • u') := by
  subst h
  rw [eq_of_heq hu]

/-- Equal vectors of lines of equal connections have equal values at a common classifying map. -/
theorem apply_eq_of_heq {B B' : P.Connection} (h : B = B')
    {u : D.line (P.field B).surface.orientation (P.field B).connection}
    {u' : D.line (P.field B').surface.orientation (P.field B').connection}
    (hu : HEq u u') (F : PrincipalBundle.connectionMaps D.connection B.1)
    (F' : PrincipalBundle.connectionMaps D.connection B'.1) (hF : F.1 = F'.1)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) : u.1 F y = u'.1 F' y := by
  subst h
  rw [eq_of_heq hu, Subtype.ext hF]

/-- **The transport around a circle of connections** is multiplication by
`exp (-2π² i w(a, b))`. -/
theorem IsTransport.circleLoop_heq {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P D.form (-w)) (halt : ∀ c, w c c = 0) {A : P.Connection}
    {a b : P.Variation}
    {T : D.line (P.field (circleLoop A a b 0)).surface.orientation
        (P.field (circleLoop A a b 0)).connection →ₗ[ℂ] D.line
      (P.field (circleLoop A a b 1)).surface.orientation
        (P.field (circleLoop A a b 1)).connection}
    (hT : IsTransport D P (circleLoop A a b) 0 1 T)
    (σ : D.line (P.field (circleLoop A a b 0)).surface.orientation
      (P.field (circleLoop A a b 0)).connection) :
    HEq (T σ) (Complex.exp (-(2 * π ^ 2 * w a b : ℝ) * Complex.I) • σ) := by
  set Γ := circleDisc A a b with hΓdef
  have hΓ : P.IsSmoothFamily Γ := SurfaceBundle.isSmoothFamily_circleDisc A a b
  have hline₁ : ∀ t : ℝ, P.IsSmoothFamily fun s => Γ (s, t) := fun t =>
    hΓ.comp (contDiff_id.prodMk contDiff_const)
  have hline₂ : ∀ s : ℝ, P.IsSmoothFamily fun t => Γ (s, t) := fun s =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨Tb, hTb, -⟩ := exists_isTransport (D := D) (hline₁ 0) 0 1
  obtain ⟨Tr, hTr, -⟩ := exists_isTransport (D := D) (hline₂ 1) 0 1
  obtain ⟨Tl, hTl, -⟩ := exists_isTransport (D := D) (hline₂ 0) 0 1
  obtain ⟨Tl', hTl', -⟩ := exists_isTransport (D := D) (hline₂ 0) 1 0
  have hsq := square_transport hw hΓ (SurfaceBundle.hasVariation_circleDisc_fst A a b)
    (SurfaceBundle.hasVariation_circleDisc_snd A a b) Tb Tr Tl T hTb hTr hTl hT
  have hb : (fun s => Γ (s, 0)) = fun _ : ℝ => A := funext fun s => Subtype.ext (by
    simp [hΓdef, circleDisc, SurfaceBundle.affineSquare])
  have hr : (fun t => Γ (1, t)) = fun t => Γ (0, t) := funext fun t => by
    simp [hΓdef, circleDisc]
  have hid : IsTransport D P (fun _ : ℝ => A) 0 1 LinearMap.id := isTransport_const A 0 1
  have hint : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      w ((-(2 * π * t * Real.sin (2 * π * s))) • a + (2 * π * t * Real.cos (2 * π * s)) • b)
        (Real.cos (2 * π * s) • a + Real.sin (2 * π * s) • b)) = -(π * w a b) := by
    simp only [SurfaceBundle.form_circleDisc a b w halt]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    ring
  set c := Complex.exp (-(2 * π ^ 2 * w a b : ℝ) * Complex.I) with hc
  have key : ∀ v, HEq (Complex.exp (-2 * Real.pi * Complex.I * ((-(π * w a b) : ℝ) : ℂ)) •
      T (Tl v)) (Tl v) := fun v => by
    have h := hsq v
    rw [hint] at h
    refine (heq_of_eq h.symm).trans (IsTransport.heq_apply hr hTr hTl ?_)
    obtain ⟨v', hv'⟩ := exists_heq (congrFun hb 0) v
    exact (IsTransport.heq_apply hb hTb hid hv').trans hv'.symm
  obtain ⟨v, hv⟩ : ∃ v, Tl v = σ := ⟨Tl' σ, by
    have h := IsTransport.unique (hline₂ 0) (hTl'.trans hTl) (isTransport_id (hline₂ 0) 1)
    exact LinearMap.congr_fun h.symm σ⟩
  have h := key v
  rw [hv] at h
  refine (heq_of_eq ?_).trans (heq_smul (SurfaceBundle.circleLoop_one A a b) c h)
  rw [smul_smul, hc, ← Complex.exp_add]
  refine (one_smul ℂ _).symm.trans (congrArg (· • T σ) ?_)
  rw [← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- The transport around a circle of connections, read at one classifying map. -/
theorem IsTransport.circleLoop_apply {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P D.form (-w)) (halt : ∀ c, w c c = 0) {A : P.Connection}
    {a b : P.Variation} {γ : ℝ → P.Connection} (hγ : γ = circleLoop A a b)
    {T : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection →ₗ[ℂ] D.line
      (P.field (γ 1)).surface.orientation (P.field (γ 1)).connection}
    (hT : IsTransport D P γ 0 1 T)
    (σ : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection)
    (F₀ : PrincipalBundle.connectionMaps D.connection (γ 0).1)
    (F₁ : PrincipalBundle.connectionMaps D.connection (γ 1).1) (hF : F₁.1 = F₀.1)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    (T σ).1 F₁ y = Complex.exp (-(2 * π ^ 2 * w a b : ℝ) * Complex.I) * σ.1 F₀ y := by
  subst hγ
  exact apply_eq_of_heq (SurfaceBundle.circleLoop_one A a b) (hT.circleLoop_heq hw halt σ)
    F₁ F₀ hF y

end ChernSimons

end
