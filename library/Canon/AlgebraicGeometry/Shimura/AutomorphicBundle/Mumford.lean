import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Trace

noncomputable section

open scoped Manifold ContDiff

namespace LieGroup

variable {H : Type*} [TopologicalSpace H] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (I : ModelWithCorners ℝ F H) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {K : Subgroup G} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The homogeneous vector bundle `G ×_K E`: pairs `(h, e)` modulo `(h, e) ~ (hk, λ(k)⁻¹ e)`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-homogeneous-vector-bundle. -/
def HomogeneousVectorBundle (ρ : K →* (E →L[ℂ] E)ˣ) : Type _ :=
  Quot fun p q : G × E => ∃ k : K, q = (p.1 * k, ρ k⁻¹ • p.2)

namespace HomogeneousVectorBundle

variable {ρ : K →* (E →L[ℂ] E)ˣ}

/-- The class `[h, e] ∈ G ×_K E` of `(h, e) ∈ G × E`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-homogeneous-vector-bundle. -/
def mk (h : G) (e : E) : HomogeneousVectorBundle ρ :=
  Quot.mk _ (h, e)

/-- The projection `G ×_K E → D = G/K`, `[h, e] ↦ hK`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-homogeneous-vector-bundle. -/
def proj : HomogeneousVectorBundle ρ → G ⧸ K :=
  Quot.lift (fun p => (p.1 : G ⧸ K)) fun p _ ⟨k, e⟩ => by
    subst e; exact QuotientGroup.eq.2 (by simp only [inv_mul_cancel_left, SetLike.coe_mem])

/-- `G` acts on `G ×_K E` by `g · [h, e] = [gh, e]`, covering its action on `D`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-homogeneous-vector-bundle. -/
instance instMulAction : MulAction G (HomogeneousVectorBundle ρ) where
  smul g := Quot.lift (fun p => Quot.mk _ (g * p.1, p.2)) fun _ _ ⟨k, e⟩ =>
    Quot.sound ⟨k, by subst e; exact Prod.ext (mul_assoc ..).symm rfl⟩
  one_smul := Quot.ind fun _ => congrArg (Quot.mk _) (Prod.ext (one_mul _) rfl)
  mul_smul _ _ := Quot.ind fun _ => congrArg (Quot.mk _) (Prod.ext (mul_assoc ..) rfl)

end HomogeneousVectorBundle

/-- Smooth sections of `E_Γ`, as the smooth `f : G → E` with `f(γgk) = λ(k⁻¹) f(g)`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-sections-of-a-homogeneous-vector-bundle-as-equivariant-funct. -/
def smoothSections (Γ : Subgroup G) (ρ : K →* (E →L[ℂ] E)ˣ) : Submodule ℂ (G → E) where
  carrier := {f | ContMDiff I 𝓘(ℝ, E) ∞ f ∧ ∀ γ ∈ Γ, ∀ g (k : K), f (γ * g * k) = ρ k⁻¹ • f g}
  add_mem' hf hf' := ⟨hf.1.add hf'.1, fun γ hγ g k => by
    simp only [Pi.add_apply, hf.2 γ hγ g k, hf'.2 γ hγ g k, smul_add]⟩
  zero_mem' := ⟨contMDiff_const, fun _ _ _ _ => by simp only [Pi.zero_apply, smul_zero]⟩
  smul_mem' c f hf := ⟨((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ).contMDiff.comp hf.1,
    fun γ hγ g k => by simp only [Pi.smul_apply, hf.2 γ hγ g k, smul_comm c]⟩

/-- The Harish-Chandra norm `‖g‖_G = tr(Ad(θ(g⁻¹)) Ad(g))` on `𝔤 = T_1 G`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered (parenthetical).
Catalogue: nt-not-harish-chandra-norm-function. -/
def harishChandraNorm [FiniteDimensional ℝ F] (θ : G →* G) (g : G) : ℝ :=
  LinearMap.trace ℝ F ((show F →L[ℝ] F from (mfderiv I I (fun h => θ g⁻¹ * h * (θ g⁻¹)⁻¹) 1).comp
    (mfderiv I I (fun h => g * h * g⁻¹) 1)) : F →ₗ[ℝ] F)

/-- `f` is a holomorphic section: a smooth section with `V f = X f + i (JX) f = 0` for all
`V = X + iJX ∈ 𝔭⁻` (the Cauchy–Riemann equations).
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-holomorphic-section-via-cauchy-riemann-equations-for-an-auto. -/
def IsHolomorphicSection (Γ : Subgroup G) (ρ : K →* (E →L[ℂ] E)ˣ) (𝔭 : Submodule ℝ F)
    (J : F →ₗ[ℝ] F) (f : G → E) : Prop :=
  f ∈ smoothSections I Γ ρ ∧ ∀ X ∈ 𝔭, ∀ g : G,
    (show E from mfderiv I 𝓘(ℝ, E) (fun h => f (g * h)) 1 X) +
      Complex.I • (show E from mfderiv I 𝓘(ℝ, E) (fun h => f (g * h)) 1 (J X)) = 0

/-- A holomorphic automorphic form: a holomorphic section with `‖f(g)‖ ≤ C ‖g‖_G ^ n`
for some `C > 0`, `n ≥ 1`.
See more: clay-harmonic-analysis-trace-formula, §3.3, unnumbered.
Catalogue: nt-def-holomorphic-automorphic-form. -/
def IsHolomorphicAutomorphicForm [FiniteDimensional ℝ F] (θ : G →* G) (Γ : Subgroup G)
    (ρ : K →* (E →L[ℂ] E)ˣ) (𝔭 : Submodule ℝ F) (J : F →ₗ[ℝ] F) (f : G → E) : Prop :=
  IsHolomorphicSection I Γ ρ 𝔭 J f ∧
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ g, ‖f g‖ ≤ C * harishChandraNorm I θ g ^ n

/-- An automorphy factor for `λ`: `J : G × D → GL(E)`, smooth, with `J(gg', x) = J(g, g'x) J(g', x)`
and `J(k, x₀) = λ(k)` for `k ∈ K`.
See more: clay-harmonic-analysis-trace-formula, §3.5, unnumbered.
Catalogue: nt-def-automorphy-factor. -/
structure AutomorphyFactor (ρ : K →* (E →L[ℂ] E)ˣ) where
  /-- The factor `J(g, x)`. -/
  toFun : G → G ⧸ K → (E →L[ℂ] E)ˣ
  /-- The cocycle law `J(gg', x) = J(g, g'x) J(g', x)`. -/
  cocycle : ∀ (g g' : G) (x : G ⧸ K), toFun (g * g') x = toFun g (g' • x) * toFun g' x
  /-- `J(k, x₀) = λ(k)` at the basepoint `x₀ = K`. -/
  basepoint : ∀ k : K, toFun k (1 : G) = ρ k
  /-- Smoothness: `(g, h) ↦ J(g, h x₀)` is smooth on `G × G`. -/
  smooth : ContMDiff (I.prod I) 𝓘(ℝ, E →L[ℂ] E) ∞ fun q : G × G => (toFun q.1 q.2 : E →L[ℂ] E)

variable {I} in
/-- The trivialization `Φ_J : G ×_K E ≃ D × E`, `[g, v] ↦ (gK, J(g, x₀) v)`.
See more: clay-harmonic-analysis-trace-formula, equation (3.5.1), §3.5.
Catalogue: nt-con-trivialization-j-associated-to-an-automorphy-factor. -/
def AutomorphyFactor.trivialization {ρ : K →* (E →L[ℂ] E)ˣ} (J : AutomorphyFactor I ρ) :
    HomogeneousVectorBundle ρ ≃ (G ⧸ K) × E :=
  have hk (g : G) (k : K) : J.toFun (g * k) (1 : G) = J.toFun g (1 : G) * ρ k := by
    rw [J.cocycle, J.basepoint, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one,
      (QuotientGroup.eq (s := K) (a := (k : G)) (b := 1)).2
        (by simp only [mul_one, inv_mem_iff, SetLike.coe_mem])]
  { toFun := Quot.lift (fun p => (p.1, J.toFun p.1 (1 : G) • p.2)) fun p _ ⟨k, e⟩ => by
      subst e
      exact Prod.ext (QuotientGroup.eq.2 (by simp only [inv_mul_cancel_left, SetLike.coe_mem]))
        (by rw [hk, map_inv, mul_smul, smul_inv_smul])
    invFun y := Quotient.liftOn' y.1 (fun g => Quot.mk _ (g, (J.toFun g (1 : G))⁻¹ • y.2))
      fun a b hab => by
        obtain ⟨k, rfl⟩ : ∃ k : K, b = a * k :=
          ⟨⟨_, QuotientGroup.leftRel_apply.1 hab⟩, (mul_inv_cancel_left a b).symm⟩
        exact Quot.sound ⟨k, Prod.ext rfl (by rw [hk, mul_inv_rev, mul_smul, map_inv])⟩
    left_inv := Quot.ind fun _ => congrArg (Quot.mk _) (Prod.ext rfl (inv_smul_smul _ _))
    right_inv := fun ⟨x, v⟩ => by
      induction x using QuotientGroup.induction_on
      exact Prod.ext rfl (smul_inv_smul _ _) }

variable (K) in
/-- A `Kc`-valued automorphy factor `J₀ : G × D → Kc` along an injective `ι : K →* Kc`. `Kc` and `ι`
are arbitrary (the source's `K(ℂ)` and its inclusion are one instance); Satake's canonical `J₀`,
through the Harish-Chandra embedding, is one inhabitant in the source's setting and is not
constructed here.
See more: clay-harmonic-analysis-trace-formula, §3.5, unnumbered.
Catalogue: nt-con-canonical-automorphy-factor-j-0. -/
structure ComplexAutomorphyFactor {Hc Fc : Type*} [TopologicalSpace Hc] [NormedAddCommGroup Fc]
    [NormedSpace ℝ Fc] (Ic : ModelWithCorners ℝ Fc Hc) (Kc : Type*) [Group Kc] [TopologicalSpace Kc]
    [ChartedSpace Hc Kc] where
  /-- The injective hom `ι : K → Kc` (the inclusion `K ↪ K(ℂ)` in the source). -/
  ι : K →* Kc
  /-- `ι : K → Kc` is injective. -/
  injective : Function.Injective ι
  /-- The factor `J₀(g, x)`. -/
  toFun : G → G ⧸ K → Kc
  /-- The cocycle law `J₀(gg', x) = J₀(g, g'x) J₀(g', x)`. -/
  cocycle : ∀ (g g' : G) (x : G ⧸ K), toFun (g * g') x = toFun g (g' • x) * toFun g' x
  /-- `J₀(k, x₀) = ι(k)` in `Kc`. -/
  basepoint : ∀ k : K, toFun k (1 : G) = ι k
  /-- Smoothness: `(g, h) ↦ J₀(g, h x₀)` is smooth on `G × G`. -/
  smooth : ContMDiff (I.prod I) Ic ∞ fun q : G × G => toFun q.1 q.2

variable {I} in
/-- The automorphy factor `J = λ_ℂ ∘ J₀` for `λ = λ_ℂ ∘ ι`, for an arbitrary smooth
`λ_ℂ : Kc →* GL(E)` (not necessarily the complexification of a representation of `K`).
See more: clay-harmonic-analysis-trace-formula, §3.5, unnumbered.
Catalogue: nt-con-canonical-automorphy-factor-j-0. -/
def ComplexAutomorphyFactor.toAutomorphyFactor {Hc Fc : Type*} [TopologicalSpace Hc]
    [NormedAddCommGroup Fc] [NormedSpace ℝ Fc] {Ic : ModelWithCorners ℝ Fc Hc} {Kc : Type*}
    [Group Kc] [TopologicalSpace Kc] [ChartedSpace Hc Kc] (J₀ : ComplexAutomorphyFactor I K Ic Kc)
    (ρc : Kc →* (E →L[ℂ] E)ˣ) (hρc : ContMDiff Ic 𝓘(ℝ, E →L[ℂ] E) ∞ fun c => (ρc c : E →L[ℂ] E)) :
    AutomorphyFactor I (ρc.comp J₀.ι) where
  toFun g x := ρc (J₀.toFun g x)
  cocycle g g' x := by rw [J₀.cocycle, map_mul]
  basepoint k := by rw [J₀.basepoint, MonoidHom.comp_apply]
  smooth := hρc.comp J₀.smooth

end LieGroup
