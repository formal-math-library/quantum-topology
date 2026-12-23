/-
Smooth unit sections of the Chern–Simons lines over a family of connections, by radial transport.
-/
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.Analysis.RadialPrimitive
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.LineOperations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Radial sections of the Chern–Simons lines

Over a smooth family of connections with parameters in a finite-dimensional vector space, the
transport of a unit vector along the rays from the origin is a smooth unit section.  By the
curvature formula for squares its transport is given by the radial primitive `θ` of the two-form
of the family, so `dθ = 2π w`.

* `ChernSimons.exists_radialSection`: the section and the one-form.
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

namespace RadialSection

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A family of connections read through a smooth map of parameters is smooth. -/
theorem isSmoothFamily_comp {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {p : V' → V}
    (hp : ContDiff ℝ ∞ p) : P.IsSmoothFamily fun v => γ (p v) := by
  have h : ContMDiff (𝓘(ℝ, V').prod P.IQ.tangent) (𝓘(ℝ, V).prod P.IQ.tangent) ∞
      fun z : V' × TangentBundle P.IQ P.bundle.E => (p z.1, z.2) :=
    (hp.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact ContMDiff.comp (show ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
    (fun z : V × TangentBundle P.IQ P.bundle.E => @id E ((γ z.1).1 z.2.1 z.2.2)) from hγ) h

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The values of a smooth family on a tangent vector are differentiable in the parameter. -/
theorem differentiable_apply {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) (q : P.bundle.E)
    (x : TangentSpace P.IQ q) : Differentiable ℝ fun v => @id E ((γ v).1 q x) := by
  have h : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod P.IQ.tangent) ∞
      fun v : V => (v, (⟨q, x⟩ : TangentBundle P.IQ P.bundle.E)) :=
    contMDiff_id.prodMk contMDiff_const
  exact (ContMDiff.comp (show ContMDiff (𝓘(ℝ, V).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
    (fun z : V × TangentBundle P.IQ P.bundle.E => @id E ((γ z.1).1 z.2.1 z.2.2)) from hγ)
      h).contDiff.differentiable (by simp)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A variation of a smooth family is the differential of its values. -/
theorem fderiv_eq_of_hasVariation {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {v u : V}
    {a : P.Variation} (h : P.HasVariation γ v u a) (q : P.bundle.E) (x : TangentSpace P.IQ q) :
    fderiv ℝ (fun v => @id E ((γ v).1 q x)) v u = @id E (a.1 q x) := by
  have h1 : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  exact (((differentiable_apply hγ q x v).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
    (by simp)).unique (h q x) :)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The variation of a family read through a map of parameters is the variation of the family
along the differential of the map. -/
theorem variation_comp {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) {p : V' → V}
    (hp : ContDiff ℝ ∞ p) {z e : V'} {u : V} (hu : fderiv ℝ p z e = u) {a a' : P.Variation}
    (ha : P.HasVariation γ (p z) u a) (ha' : P.HasVariation (fun v => γ (p v)) z e a') :
    a' = a := by
  refine Subtype.ext (funext fun q => ContinuousLinearMap.ext fun x => ?_)
  have h1 : fderiv ℝ (fun v => @id E ((γ (p v)).1 q x)) z e =
      fderiv ℝ (fun v => @id E ((γ v).1 q x)) (p z) (fderiv ℝ p z e) := by
    rw [show (fun v => @id E ((γ (p v)).1 q x)) = (fun v => @id E ((γ v).1 q x)) ∘ p from rfl,
      fderiv_comp z (differentiable_apply hγ q x _) ((hp.differentiable (by simp)) z)]
    rfl
  rw [fderiv_eq_of_hasVariation (isSmoothFamily_comp hγ hp) ha' q x, hu,
    fderiv_eq_of_hasVariation hγ ha q x] at h1
  exact h1

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The variations of a smooth family are linear in the direction. -/
theorem exists_linear_variation {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ)
    {d : V → V → P.Variation} (hd : ∀ v u, P.HasVariation γ v u (d v u)) (v : V) :
    ∃ L : V →ₗ[ℝ] P.Variation, ∀ u, L u = d v u := by
  refine ⟨{ toFun := d v, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ }, fun _ => rfl⟩
  · refine Subtype.ext (funext fun q => ContinuousLinearMap.ext fun z => ?_)
    have h := fderiv_eq_of_hasVariation hγ (hd v (x + y)) q z
    rw [map_add, fderiv_eq_of_hasVariation hγ (hd v x) q z,
      fderiv_eq_of_hasVariation hγ (hd v y) q z] at h
    exact h.symm
  · refine Subtype.ext (funext fun q => ContinuousLinearMap.ext fun z => ?_)
    have h := fderiv_eq_of_hasVariation hγ (hd v (r • x)) q z
    rw [map_smul, fderiv_eq_of_hasVariation hγ (hd v x) q z] at h
    exact h.symm

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
set_option maxSynthPendingDepth 3 in
/-- The pullback of the two-form along a family is a smooth form on the parameters. -/
theorem exists_form {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ} {γ : V → P.Connection}
    (hγ : P.IsSmoothFamily γ) {d : V → V → P.Variation}
    (hd : ∀ v u, P.HasVariation γ v u (d v u))
    (hsmooth : ∀ x y, ContDiff ℝ ∞ fun v => w (d v x) (d v y)) :
    ∃ W : V → V →L[ℝ] V →L[ℝ] ℝ, ContDiff ℝ ∞ W ∧
      (∀ v x y, W v x y = w (d v x) (d v y)) ∧
      ∀ v u x y, fderiv ℝ W v u x y = fderiv ℝ (fun v' => w (d v' x) (d v' y)) v u := by
  choose L hL using exists_linear_variation hγ hd
  let W : V → V →L[ℝ] V →L[ℝ] ℝ := fun v => LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] V →L[ℝ] ℝ).toLinearMap.comp
      (w.compl₁₂ (L v) (L v)))
  have hW : ∀ v x y, W v x y = w (d v x) (d v y) := fun v x y => by simp [W, hL]
  have hWs : ContDiff ℝ ∞ W := contDiff_clm_apply_iff.2 fun x =>
    contDiff_clm_apply_iff.2 fun y => by
      rw [show (fun v => W v x y) = fun v => w (d v x) (d v y) from funext fun v => hW v x y]
      exact hsmooth x y
  refine ⟨W, hWs, hW, fun v u x y => ?_⟩
  have h : HasFDerivAt (fun v' => W v' x y)
      ((ContinuousLinearMap.apply ℝ ℝ y).comp
        ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) x).comp (fderiv ℝ W v))) v := by
    have h1 := (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) x).hasFDerivAt (x := W v)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt (x := W v x)
    exact h2.comp v (h1.comp v ((hWs.differentiable (by simp)) v).hasFDerivAt)
  rw [show (fun v' => w (d v' x) (d v' y)) = fun v' => W v' x y from funext fun v' =>
    (hW v' x y).symm, h.fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
/-- The double integral of the two-form over the square swept by the rays to a curve. -/
theorem integral_square {W : V → V →L[ℝ] V →L[ℝ] ℝ} (hW : ContDiff ℝ ∞ W)
    (halt : ∀ v x, W v x x = 0) (c : ℝ → V) (a b : ℝ) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      W (t • c (a + (b - a) * s)) ((t * (b - a)) • deriv c (a + (b - a) * s))
        (c (a + (b - a) * s))) =
      -∫ s in a..b, RadialPrimitive.primitive W (c s) (deriv c s) := by
  have hanti : ∀ p x y, W p x y = -W p y x := by
    intro p x y
    have h := halt p (x + y)
    simp only [map_add, add_apply, halt, zero_add, add_zero] at h
    linarith
  have h1 : ∀ s, (∫ t in (0 : ℝ)..1,
      W (t • c (a + (b - a) * s)) ((t * (b - a)) • deriv c (a + (b - a) * s))
        (c (a + (b - a) * s))) = -((b - a) *
      RadialPrimitive.primitive W (c (a + (b - a) * s)) (deriv c (a + (b - a) * s))) := by
    intro s
    rw [RadialPrimitive.primitive_apply hW, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [hanti]
    ring
  simp only [h1, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul
    (f := fun s => RadialPrimitive.primitive W (c s) (deriv c s)) (b - a) a]
  simp

/-- The identification of the lines of equal connections. -/
def lineCast {A B : P.Connection} (h : A = B) :
    D.line (P.field A).surface.orientation (P.field A).connection ≃ₗ[ℂ] D.line
        (P.field B).surface.orientation (P.field B).connection := by
  subst h
  exact LinearEquiv.refl ℂ _

/-- A map of lines read between equal connections. -/
def castMap {A A' B B' : P.Connection} (T : D.line (P.field A).surface.orientation
    (P.field A).connection →ₗ[ℂ] D.line (P.field B).surface.orientation (P.field B).connection)
    (hA : A = A') (hB : B = B') : D.line (P.field A').surface.orientation
        (P.field A').connection →ₗ[ℂ] D.line (P.field B').surface.orientation
            (P.field B').connection :=
  (lineCast hB).toLinearMap ∘ₗ T ∘ₗ (lineCast hA.symm).toLinearMap

/-- A commutation law of four maps of lines holds between equal connections. -/
theorem castMap_square {A₀ A₁ B₀ B₁ A₀' A₁' B₀' B₁' C₀ C₀' : P.Connection}
    (Tb : D.line (P.field A₀).surface.orientation (P.field A₀).connection →ₗ[ℂ] D.line
        (P.field B₀).surface.orientation (P.field B₀).connection)
    (Tr : D.line (P.field B₀).surface.orientation (P.field B₀).connection →ₗ[ℂ] D.line
        (P.field B₁).surface.orientation (P.field B₁).connection)
    (Tl : D.line (P.field C₀).surface.orientation (P.field C₀).connection →ₗ[ℂ] D.line
        (P.field A₁).surface.orientation (P.field A₁).connection)
    (Tt : D.line (P.field A₁).surface.orientation (P.field A₁).connection →ₗ[ℂ] D.line
        (P.field B₁).surface.orientation (P.field B₁).connection) {e : ℂ} (hC : C₀ = A₀)
    (h : ∀ x, Tr (Tb x) = e • Tt (Tl (lineCast hC.symm x)))
    (h₀ : A₀ = A₀') (h₀' : C₀ = C₀') (h₁ : A₁ = A₁') (k₀ : B₀ = B₀') (k₁ : B₁ = B₁')
    (hC' : C₀' = A₀') (x : D.line (P.field A₀').surface.orientation (P.field A₀').connection) :
    castMap Tr k₀ k₁ (castMap Tb h₀ k₀ x) =
      e • castMap Tt h₁ k₁ (castMap Tl h₀' h₁ (lineCast hC'.symm x)) := by
  subst h₀ h₀' h₁ k₀ k₁
  exact h x

/-- The identification of a line with itself is the identity. -/
@[simp] theorem lineCast_self {A : P.Connection} (h : A = A) (x : D.line
    (P.field A).surface.orientation (P.field A).connection) :
    lineCast h x = x :=
  rfl

end RadialSection

open RadialSection

/-- **Radial sections.**  Given the parallel transport of the lines along paths of connections
and its curvature formula on squares, every smooth family of connections with finite-dimensional
parameters has a smooth unit section `σ` and a smooth one-form `θ` on the parameters with
`T (σ (c a)) = exp (-i ∫ θ (ċ)) σ (c b)` for the transports along the curves of parameters and
`dθ = 2π w`. -/
theorem exists_radialSection [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ)
    (halt : ∀ a, w a a = 0)
    (hconn : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ →
      (∀ a b, ∃ T, IsTransport D P γ a b T ∧ (∀ T', IsTransport D P γ a b T' → T' = T) ∧
        IsIsometry D T) ∧
      (∀ a b c T T' T'', IsTransport D P γ a b T → IsTransport D P γ b c T' →
        IsTransport D P γ a c T'' → T'' = T'.comp T) ∧
      ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r → ∀ a b T T', IsTransport D P (fun t => γ (r t)) a b T →
        IsTransport D P γ (r a) (r b) T' → T = T')
    (hcurv : ∀ Γ : ℝ × ℝ → P.Connection, P.IsSmoothFamily Γ → ∃ a b : ℝ × ℝ → P.Variation,
      (∀ z, P.HasVariation Γ z (1, 0) (a z) ∧ P.HasVariation Γ z (0, 1) (b z)) ∧
      ∀ Tb Tr Tl Tt, IsTransport D P (fun s => Γ (s, 0)) 0 1 Tb →
        IsTransport D P (fun t => Γ (1, t)) 0 1 Tr →
        IsTransport D P (fun t => Γ (0, t)) 0 1 Tl →
        IsTransport D P (fun s => Γ (s, 1)) 0 1 Tt → ∀ σ,
          Tr (Tb σ) = Complex.exp (-2 * Real.pi * Complex.I *
            ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (a (s, t)) (b (s, t)) : ℝ) : ℂ)) •
              Tt (Tl σ))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (γ : V → P.Connection) (hγ : P.IsSmoothFamily γ) (d : V → V → P.Variation)
    (hd : ∀ v u, P.HasVariation γ v u (d v u))
    (hsmooth : ∀ x y, ContDiff ℝ ∞ fun v => w (d v x) (d v y))
    (hclosed : ∀ v x y z : V, fderiv ℝ (fun v' => w (d v' y) (d v' z)) v x +
      fderiv ℝ (fun v' => w (d v' z) (d v' x)) v y +
      fderiv ℝ (fun v' => w (d v' x) (d v' y)) v z = 0) :
    ∃ (σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection) (θ : V →
        V →L[ℝ] ℝ),
      (∀ v, IsUnitVector D (σ v)) ∧ IsSmoothSection D P γ σ ∧ ContDiff ℝ ∞ θ ∧
      (∀ c : ℝ → V, ContDiff ℝ ∞ c → ∀ a b T, IsTransport D P (fun t => γ (c t)) a b T →
        T (σ (c a)) = Complex.exp (-Complex.I *
          ((∫ t in a..b, θ (c t) (deriv c t) : ℝ) : ℂ)) • σ (c b)) ∧
      ∀ v x y, fderiv ℝ θ v x y - fderiv ℝ θ v y x = 2 * Real.pi * w (d v x) (d v y) := by
  classical
  obtain ⟨W, hW, hWw, hDW⟩ := exists_form hγ hd hsmooth
  have hWalt : ∀ v x, W v x x = 0 := fun v x => by rw [hWw, halt]
  -- the transports, with their ends read as given connections
  choose τ₀ hτ₀ hτ₀u hτ₀i using fun (δ : ℝ → P.Connection) (hδ : P.IsSmoothFamily δ) a b =>
    (hconn δ hδ).1 a b
  let τ : ∀ (δ : ℝ → P.Connection), P.IsSmoothFamily δ → ∀ (a b : ℝ) (A B : P.Connection),
      δ a = A → δ b = B → D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
          D.line (P.field B).surface.orientation (P.field B).connection :=
    fun δ hδ a b A B hA hB => castMap (τ₀ δ hδ a b) hA hB
  have eq_τ : ∀ δ hδ a b T, IsTransport D P δ a b T → T = τ δ hδ a b _ _ rfl rfl :=
    fun δ hδ a b T hT => by
      rw [hτ₀u δ hδ a b T hT]
      exact LinearMap.ext fun x => rfl
  have τ_congr : ∀ δ hδ δ' hδ', δ = δ' → ∀ a b A B hA hB hA' hB',
      τ δ hδ a b A B hA hB = τ δ' hδ' a b A B hA' hB' := by
    intro δ hδ δ' hδ' h
    subst h
    intros
    rfl
  have τ_comp : ∀ δ hδ a b c A B C hA hB hC x,
      τ δ hδ b c B C hB hC (τ δ hδ a b A B hA hB x) = τ δ hδ a c A C hA hC x := by
    intro δ hδ a b c A B C hA hB hC x
    subst hA hB hC
    exact (LinearMap.congr_fun ((hconn δ hδ).2.1 a b c _ _ _ (hτ₀ δ hδ a b) (hτ₀ δ hδ b c)
      (hτ₀ δ hδ a c)) x).symm
  have τ_inj : ∀ δ hδ a b A B hA hB, Function.Injective (τ δ hδ a b A B hA hB) := by
    intro δ hδ a b A B hA hB
    subst hA hB
    exact (hτ₀i δ hδ a b).2.1.1
  have τ_self : ∀ δ hδ a A hA hA' x, τ δ hδ a a A A hA hA' x = x := fun δ hδ a A hA hA' x =>
    τ_inj δ hδ a a A A hA hA' (τ_comp δ hδ a a a A A A hA hA' hA' x)
  have τ_reparam : ∀ (δ : ℝ → P.Connection) hδ (r : ℝ → ℝ), ContDiff ℝ ∞ r →
      ∀ hδr a b A B hA hB hA' hB' x, τ (fun t => δ (r t)) hδr a b A B hA hB x =
        τ δ hδ (r a) (r b) A B hA' hB' x := by
    intro δ hδ r hr hδr a b A B hA hB hA' hB' x
    subst hA hB
    exact LinearMap.congr_fun ((hconn δ hδ).2.2 r hr a b _ _ (hτ₀ _ hδr a b)
      (hτ₀ δ hδ (r a) (r b))) x
  have hfam : ∀ {p : ℝ → V}, ContDiff ℝ ∞ p → P.IsSmoothFamily fun t => γ (p t) :=
    fun hp => isSmoothFamily_comp hγ hp
  -- the transports along the rays
  have hray : ∀ v : V, P.IsSmoothFamily fun t : ℝ => γ (t • v) := fun v =>
    hfam (contDiff_id.smul contDiff_const)
  obtain ⟨e, he, henorm, -⟩ :=
    D.exists_line_generator (P.field (γ 0)).isConnection P.surface.orientation
  let u : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection := ⟨e, he⟩
  let σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection := fun v =>
    τ _ (hray v) 0 1 (γ 0) (γ v) (by simp) (by simp) u
  have hσ : ∀ c : ℝ → V, ∀ (hc : ContDiff ℝ ∞ c) a b,
      τ _ (hfam hc) a b _ _ rfl rfl (σ (c a)) = Complex.exp (-Complex.I *
        ((∫ t in a..b, ((2 * Real.pi) • RadialPrimitive.primitive W (c t)) (deriv c t) : ℝ) :
          ℂ)) • σ (c b) := by
    intro c hc a b
    let p : ℝ × ℝ → V := fun z => z.2 • c (a + (b - a) * z.1)
    have hr : ContDiff ℝ ∞ fun s : ℝ => a + (b - a) * s :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hp : ContDiff ℝ ∞ p := contDiff_snd.smul ((hc.comp hr).comp contDiff_fst)
    obtain ⟨va, vb, hvar, hsq⟩ := hcurv (fun z => γ (p z)) (isSmoothFamily_comp hγ hp)
    -- the variations of the square
    have hdp : ∀ z : ℝ × ℝ,
        fderiv ℝ p z (1, 0) = (z.2 * (b - a)) • deriv c (a + (b - a) * z.1) ∧
          fderiv ℝ p z (0, 1) = c (a + (b - a) * z.1) := by
      intro z
      have h1 : HasFDerivAt (fun z : ℝ × ℝ => a + (b - a) * z.1)
          ((b - a) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        (hasFDerivAt_fst.const_mul (b - a)).const_add a
      have h2 := ((hc.differentiable (by simp))
        (a + (b - a) * z.1)).hasDerivAt.hasFDerivAt.comp z h1
      have h3 : HasFDerivAt p _ z := hasFDerivAt_snd.fun_smul h2
      rw [h3.fderiv]
      constructor <;>
        simp [mul_smul]
    have hvals : ∀ s t, w (va (s, t)) (vb (s, t)) =
        W (t • c (a + (b - a) * s)) ((t * (b - a)) • deriv c (a + (b - a) * s))
          (c (a + (b - a) * s)) := by
      intro s t
      rw [hWw, variation_comp hγ hp (hdp (s, t)).1 (hd _ _) (hvar (s, t)).1,
        variation_comp hγ hp (hdp (s, t)).2 (hd _ _) (hvar (s, t)).2]
    -- the square formula with given corners
    have hsquare : ∀ A00 A10 A01 A11 h1 h2 h3 h4 h5 h6 h7 h8 x,
        τ (fun t => γ (p (1, t))) (hfam (hp.comp (contDiff_const.prodMk contDiff_id)))
            0 1 A10 A11 h1 h2
            (τ (fun s => γ (p (s, 0))) (hfam (hp.comp (contDiff_id.prodMk contDiff_const)))
              0 1 A00 A10 h3 h4 x) =
          Complex.exp (-2 * Real.pi * Complex.I *
            ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, w (va (s, t)) (vb (s, t)) : ℝ) : ℂ)) •
          τ (fun s => γ (p (s, 1))) (hfam (hp.comp (contDiff_id.prodMk contDiff_const)))
            0 1 A01 A11 h5 h6
            (τ (fun t => γ (p (0, t))) (hfam (hp.comp (contDiff_const.prodMk contDiff_id)))
              0 1 A00 A01 h7 h8 x) := by
      intro A00 A10 A01 A11 h1 h2 h3 h4 h5 h6 h7 h8 x
      exact castMap_square _ _ _ _ rfl
        (fun x => hsq _ _ _ _ (hτ₀ _ _ 0 1) (hτ₀ _ _ 0 1) (hτ₀ _ _ 0 1) (hτ₀ _ _ 0 1) x)
        h3 h3 h8 h1 h2 rfl x
    have key := hsquare (γ 0) (γ 0) (γ (c a)) (γ (c b)) (by simp [p]) (by simp [p]) (by simp [p])
      (by simp [p]) (by simp [p]) (by simp [p]) (by simp [p]) (by simp [p]) u
    -- the four sides
    have hR : ∀ hδ h h', τ (fun t => γ (p (1, t))) hδ 0 1 (γ 0) (γ (c b)) h h' u = σ (c b) := by
      intros
      exact LinearMap.congr_fun (τ_congr _ _ _ (hray (c b)) (funext fun t => by simp [p])
        _ _ _ _ _ _ _ _) u
    have hL : ∀ hδ h h', τ (fun t => γ (p (0, t))) hδ 0 1 (γ 0) (γ (c a)) h h' u = σ (c a) := by
      intros
      exact LinearMap.congr_fun (τ_congr _ _ _ (hray (c a)) (funext fun t => by simp [p])
        _ _ _ _ _ _ _ _) u
    have hB : ∀ hδ h h', τ (fun s => γ (p (s, 0))) hδ 0 1 (γ 0) (γ 0) h h' u = u := by
      intro hδ h h'
      have hconst : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ) := contDiff_const
      rw [τ_congr _ hδ (fun s => (fun t : ℝ => γ (t • c a)) ((fun _ : ℝ => (0 : ℝ)) s))
        (hfam (hconst.smul contDiff_const)) (funext fun s => by simp [p]) 0 1 _ _ h h'
          (by simp) (by simp),
        τ_reparam _ (hray (c a)) _ hconst _ 0 1 _ _ _ _ (by simp) (by simp) u, τ_self]
    have hT : ∀ hδ h h' x, τ (fun s => γ (p (s, 1))) hδ 0 1 (γ (c a)) (γ (c b)) h h' x =
        τ _ (hfam hc) a b _ _ rfl rfl x := by
      intro hδ h h' x
      rw [τ_congr _ hδ (fun s => (fun t => γ (c t)) (a + (b - a) * s)) (hfam (hc.comp hr))
        (funext fun s => by simp [p]) 0 1 _ _ h h' (by simp) (by simp),
        τ_reparam (fun t => γ (c t)) (hfam hc) _ hr _ 0 1 _ _ _ _ (by simp) (by simp) x]
      have : ∀ a' b' hA hB, a' = a → b' = b →
          τ _ (hfam hc) a' b' (γ (c a)) (γ (c b)) hA hB x = τ _ (hfam hc) a b _ _ rfl rfl x := by
        intro a' b' hA hB ha' hb'
        subst ha' hb'
        rfl
      exact this _ _ _ _ (by simp) (by simp)
    rw [hB, hR, hL, hT] at key
    rw [key, smul_smul, ← Complex.exp_add]
    refine (one_smul ℂ _).symm.trans (congrArg (· • _) ?_)
    rw [← Complex.exp_zero]
    congr 1
    simp only [hvals, integral_square hW hWalt, smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    push_cast
    ring
  have hθ : ContDiff ℝ ∞ fun v => (2 * Real.pi) • RadialPrimitive.primitive W v :=
    (RadialPrimitive.contDiff_primitive hW).const_smul _
  refine ⟨σ, fun v => (2 * Real.pi) • RadialPrimitive.primitive W v, ?_, ?_, hθ, ?_, ?_⟩
  · intro v F y
    have h : ∀ δ hδ a b A B hA hB (x : D.line (P.field A).surface.orientation
        (P.field A).connection), IsUnitVector D x →
        IsUnitVector D (τ δ hδ a b A B hA hB x) := by
      intro δ hδ a b A B hA hB x hx
      subst hA hB
      intro F y
      obtain ⟨F', hF'⟩ := D.connectionMaps_nonempty (P.field (δ a)).isConnection
      exact (IsIsometry.norm_eq (hτ₀i δ hδ a b) x F y ⟨F', hF'⟩ y).trans (hx _ _)
    exact h _ _ _ _ _ _ _ _ u henorm F y
  · refine ⟨hγ, fun c hc K k hk hK hkK F hF y => ?_⟩
    let f : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..t, ((2 * Real.pi) • RadialPrimitive.primitive W (c s)) (deriv c s)
    have hval : ∀ t, (σ (c t)).1 (F t) y /
        D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain =
          Complex.exp (Complex.I * (f t : ℂ)) * (σ (c 0)).1 (F 0) y := by
      intro t
      have h := (hτ₀ _ (hfam hc) 0 t).2 (σ (c 0)) K k hk hK hkK (F 0) (F t) (hF 0) (hF t) y
      have hne : D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain ≠ 0 := fun h0 => by
        rw [UniversalData.productPhase] at h0
        simpa [h0] using D.norm_cochainPhase
          (Manifold.pushChain hk 3 (Manifold.crossOne 2
              (Finsupp.single (segmentPath 0 t) 1) y.chain))
      rw [show τ₀ _ (hfam hc) 0 t (σ (c 0)) = _ from hσ c hc 0 t] at h
      change Complex.exp (-Complex.I * (f t : ℂ)) * (σ (c t)).1 (F t) y = _ at h
      rw [neg_mul, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] at h
      rw [h]
      field_simp
    have hg : ContDiff ℝ ∞ fun s =>
        ((2 * Real.pi) • RadialPrimitive.primitive W (c s)) (deriv c s) :=
      (hθ.comp hc).clm_apply (contDiff_infty_iff_deriv.1 hc).2
    have hf : ContDiff ℝ ∞ f := by
      have hd' : ∀ t, HasDerivAt f
          (((2 * Real.pi) • RadialPrimitive.primitive W (c t)) (deriv c t)) t := fun t =>
        (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
      refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd' t).differentiableAt, ?_⟩
      rw [show deriv f = _ from funext fun t => (hd' t).deriv]
      exact hg
    simp only [hval]
    exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)).cexp).mul contDiff_const
  · intro c hc a b T hT
    rw [eq_τ _ (hfam hc) a b T hT]
    exact hσ c hc a b
  · intro v x y
    have hP : ∀ p q, fderiv ℝ (fun v => (2 * Real.pi) • RadialPrimitive.primitive W v) v p q =
        2 * Real.pi * fderiv ℝ (RadialPrimitive.primitive W) v p q := fun p q => by
      rw [fderiv_fun_const_smul
          ((RadialPrimitive.contDiff_primitive hW).differentiable (by simp) v)]
      rfl
    rw [hP, hP, ← mul_sub, RadialPrimitive.fderiv_primitive_sub hW hWalt
      (fun p u v z => by
        simp only [hDW]
        exact hclosed p u v z), hWw]

end ChernSimons
