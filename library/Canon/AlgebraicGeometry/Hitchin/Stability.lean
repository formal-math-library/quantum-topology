import Canon.AlgebraicGeometry.Hitchin.Fibration
import Canon.AlgebraicGeometry.Hitchin.Base
import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.AdicCompletion.Algebra

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

attribute [local instance] moduleSections

/-- The Euler characteristic `χ(M) = dim_k H⁰(X, M) - dim_k H¹(X, M)` of an `𝒪_X`-module on a curve
over `k` (`H¹` Čech, a dimension `0` if infinite).
See more: ngo-lemme-fondamental, §6.1.1, unnumbered.
See more: simpson-1992-higgs-local-systems, p. 18, Non-abelian Hodge theorem, unnumbered.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
def cechEulerChar (M : X.Modules) : ℤ :=
  Module.finrank k Γ(M, ⊤) - Module.finrank k (M.CechH1 k)

end Scheme.Modules

namespace HiggsPair

variable {X : Scheme.{u}} {Ω : X.Modules} {n : ℕ}

/-- A subsheaf `i : F ↪ E` is `θ`-invariant: `θ` restricts to `F → F ⊗ Ω` along `i`.
See more: ngo-lemme-fondamental, §6.1.1, unnumbered.
See more: simpson-1992-higgs-local-systems, p. 18, Non-abelian Hodge theorem, unnumbered.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
def IsInvariant (E : HiggsPair X Ω n) {F : X.Modules} (i : F ⟶ E.bundle) : Prop :=
  ∃ g : F ⟶ (Scheme.Modules.sheafTensorRight Ω).obj F,
    g ≫ (Scheme.Modules.sheafTensorRight Ω).map i = i ≫ E.field

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]

/-- `(E, θ)` is semistable: every `θ`-invariant subsheaf `F`, locally free of rank `0 < r < n`, has
`μ(F) ≤ μ(E)`, that is `χ(F) · n ≤ χ(E) · r`.
See more: ngo-lemme-fondamental, §6.1.1, unnumbered.
See more: simpson-1992-higgs-local-systems, p. 18, Non-abelian Hodge theorem, unnumbered.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
def IsSemistable (E : HiggsPair X Ω n) : Prop :=
  ∀ (r : ℕ) (F : X.Modules) (i : F ⟶ E.bundle), Mono i →
    Scheme.Modules.IsLocallyFreeOfRank r F → 0 < r → r < n → E.IsInvariant i →
      F.cechEulerChar k * n ≤ E.bundle.cechEulerChar k * r

/-- `(E, θ)` is stable: every `θ`-invariant subsheaf `F`, locally free of rank `0 < r < n`, has
`μ(F) < μ(E)`, that is `χ(F) · n < χ(E) · r`.
See more: ngo-lemme-fondamental, §6.1.1, unnumbered.
See more: simpson-1992-higgs-local-systems, p. 18, Non-abelian Hodge theorem, unnumbered.
Catalogue: nt-def-stable-semistable-higgs-bundle. -/
def IsStable (E : HiggsPair X Ω n) : Prop :=
  ∀ (r : ℕ) (F : X.Modules) (i : F ⟶ E.bundle), Mono i →
    Scheme.Modules.IsLocallyFreeOfRank r F → 0 < r → r < n → E.IsInvariant i →
      F.cechEulerChar k * n < E.bundle.cechEulerChar k * r

end HiggsPair

namespace Scheme

/-- A torsor under a finite group `Γ` over `Y`: `π : P → Y` finite étale surjective with a right
`Γ`-action over `Y` (`act γ` is `x ↦ x γ`) whose shear `∐_Γ P → P ×_Y P`, `(γ, x) ↦ (x γ, x)`, is an
isomorphism.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
structure FiniteGroupTorsor (Γ : Type u) [Group Γ] [Finite Γ] (Y : Scheme.{u}) where
  /-- The total space `P`. -/
  tot : Scheme.{u}
  /-- The projection `π : P → Y`. -/
  proj : tot ⟶ Y
  /-- The right action `x ↦ x γ`. -/
  act : Γ → (tot ⟶ tot)
  act_one : act 1 = 𝟙 tot
  act_mul (γ δ : Γ) : act (γ * δ) = act γ ≫ act δ
  act_proj (γ : Γ) : act γ ≫ proj = proj
  isFinite : IsFinite proj
  etale : Etale proj
  surjective : Surjective proj
  isIso_shear : IsIso (Sigma.desc fun γ : Γ => pullback.lift (act γ) (𝟙 tot)
    ((act_proj γ).trans (Category.id_comp proj).symm) : (∐ fun _ : Γ => tot) ⟶ pullback proj proj)

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The point of `X` underlying a `k`-point `x : Spec k → X`.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
abbrev rationalPoint (x : Spec (.of k) ⟶ X) : X := x.base (IsLocalRing.closedPoint k)

variable (X) in
/-- The completed local ring `𝒪̂_{X,x}`: the `𝔪_x`-adic completion of the stalk.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
abbrev completedStalk (x : X) : Type u :=
  AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)

/-- The scalars `k → Γ(X, 𝒪_X) → 𝒪_{X,x}` of a `k`-scheme `s : X → Spec k`.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
def stalkScalars (s : X ⟶ Spec (.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫ X.presheaf.germ ⊤ x trivial).hom

/-- The map `X_v = Spec O_v ≅ Spec 𝒪̂_{X,x} → Spec 𝒪_{X,x} → X` of an isomorphism `O_v ≅ 𝒪̂_{X,x}`.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
def completionMap {O : Type u} [CommRing O] (x : X) (e : O ≃+* X.completedStalk x) :
    Spec (.of O) ⟶ X :=
  Spec.map (CommRingCat.ofHom ((e.symm : X.completedStalk x →+* O).comp
    (algebraMap (X.presheaf.stalk x) (X.completedStalk x)))) ≫ X.fromSpecStalk x

/-- A global curve realising local data at `v`, trivialised at `∞` (Ngô §8.6.3): a proper smooth
geometrically connected curve `X/k`, distinct `k`-points `v, ∞`, a `k`-isomorphism
`O_v ≅ 𝒪̂_{X,v}`, a `Γ`-torsor `ρ_κ` on `X` (`Γ = π₀(κ)`), a point `α_∞` of `ρ_κ` over `∞`, and an
equivariant `α_v : ρ_{κ,v} → ρ_κ` over `X_v → X` identifying `ρ_{κ,v}` with `ρ_κ|_{X_v}`.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
structure GlobalCurveDatum (k Γ O : Type u) [Field k] [Group Γ] [Finite Γ] [CommRing O]
    [Algebra k O] (ρv : FiniteGroupTorsor Γ (Spec (.of O))) where
  /-- The curve `X`. -/
  curve : Scheme.{u}
  /-- The structure map `X → Spec k`. -/
  toSpec : curve ⟶ Spec (.of k)
  isProper : IsProper toSpec
  smooth : SmoothOfRelativeDimension 1 toSpec
  geometricallyConnected : GeometricallyConnected toSpec
  /-- The `k`-point `v`. -/
  v : Spec (.of k) ⟶ curve
  v_toSpec : v ≫ toSpec = 𝟙 _
  /-- The `k`-point `∞`. -/
  infty : Spec (.of k) ⟶ curve
  infty_toSpec : infty ≫ toSpec = 𝟙 _
  rationalPoint_ne : rationalPoint v ≠ rationalPoint infty
  /-- The identification `O_v ≅ 𝒪̂_{X,v}`. -/
  complIso : O ≃+* curve.completedStalk (rationalPoint v)
  complIso_algebraMap (c : k) : complIso (algebraMap k O c) =
    algebraMap (curve.presheaf.stalk (rationalPoint v)) (curve.completedStalk (rationalPoint v))
      (stalkScalars toSpec (rationalPoint v) c)
  /-- The `Γ`-torsor `ρ_κ` on `X`. -/
  torsor : FiniteGroupTorsor Γ curve
  /-- The trivialisation `α_∞`: a point of `ρ_κ` over `∞`. -/
  trivInfty : Spec (.of k) ⟶ torsor.tot
  trivInfty_proj : trivInfty ≫ torsor.proj = infty
  /-- The isomorphism `α_v : ρ_{κ,v} ≅ ρ_κ|_{X_v}`, as a map to `ρ_κ`. -/
  locIso : ρv.tot ⟶ torsor.tot
  locIso_act (γ : Γ) : ρv.act γ ≫ locIso = locIso ≫ torsor.act γ
  isPullback : IsPullback locIso ρv.proj torsor.proj (completionMap _ complIso)

end Scheme

end AlgebraicGeometry
