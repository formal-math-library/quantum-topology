import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Canon.NumberTheory.PAdicHodge.Kisin.Robba
import Mathlib.Algebra.CharP.Lemmas

set_option backward.isDefEq.respectTransparency.types false

universe u v

noncomputable section

open CategoryTheory
open scoped Isocrystal

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
  {R : Type*} [CommRing R] [Algebra K(p, k) R] (σR : R ≃+* R)

variable (p k) in
/-- `(M, Φ)` has slope `μ = deg / rk`: it has a degree `d` (`IsOfDegree`), its rank
`rk = finrank_R M` is nonzero, and `μ = d / rk`. The zero bundle has no slope.
See more: fargues-scholze-geometrization, p. 68, prose.
See more: caraiani-scholze-generic-part, Remark 3.2.6.
Catalogue: nt-def-slope-of-a-vector-bundle. -/
def IsOfSlope {M : Type*} [AddCommGroup M] [Module R M] (Φ : M →+ M) (μ : ℚ) : Prop :=
  ∃ d : ℤ, IsOfDegree p k σR Φ d ∧ Module.finrank R M ≠ 0 ∧ μ = d / Module.finrank R M

variable {σR}

variable (p k) in
/-- `E` is semistable: `μ(F) ≤ μ(E)` for every proper nonzero subbundle `0 ≠ F ⊊ E` (`Φ`-stable,
`E/F` projective) and all slopes `μ(F)`, `μ(E)`. The zero bundle is (vacuously) semistable.
See more: fargues-scholze-geometrization, p. 69, prose.
Catalogue: nt-def-semistable-vector-bundle. -/
def PhiModule.IsSemistable {M : Type*} [AddCommGroup M] [Module R M] (E : PhiModule σR M) :
    Prop :=
  ∀ (F : Submodule R M) (hF : ∀ x ∈ F, E.frob x ∈ F), F ≠ ⊥ → F ≠ ⊤ →
    Module.Projective R (M ⧸ F) → ∀ μF μE : ℚ, IsOfSlope p k σR (M := F)
      (AddMonoidHom.restrict (M' := F.toAddSubmonoid) (N' := F.toAddSubmonoid)
        (f := E.frob.toAddMonoidHom) hF) μF → IsOfSlope p k σR E.frob.toAddMonoidHom μE → μF ≤ μE

variable (p k) in
/-- `E` is stable: `μ(F) < μ(E)` for every proper nonzero subbundle `0 ≠ F ⊊ E`.
See more: fargues-scholze-geometrization, p. 69, prose.
Catalogue: nt-def-semistable-vector-bundle. -/
def PhiModule.IsStable {M : Type*} [AddCommGroup M] [Module R M] (E : PhiModule σR M) : Prop :=
  ∀ (F : Submodule R M) (hF : ∀ x ∈ F, E.frob x ∈ F), F ≠ ⊥ → F ≠ ⊤ →
    Module.Projective R (M ⧸ F) → ∀ μF μE : ℚ, IsOfSlope p k σR (M := F)
      (AddMonoidHom.restrict (M' := F.toAddSubmonoid) (N' := F.toAddSubmonoid)
        (f := E.frob.toAddMonoidHom) hF) μF → IsOfSlope p k σR E.frob.toAddMonoidHom μE → μF < μE

variable {L : Type*} [CommRing L] (σ : L ≃+* L) (π : Lˣ)

/-- The Frobenius of `V_λ`, `λ = s/r` (`r = λ.den`, `s = λ.num`): `x ↦ A σ(x)` on `L^r`, `A` with
`1`'s directly above the diagonal and `π^s` in the bottom-left entry, i.e.
`φ(x)_i = x_{i+1}` (`i < r - 1`), `φ(x)_{r-1} = π^s σ(x_0)`: `φ(e_0) = π^s e_{r-1}`,
`φ(e_j) = e_{j-1}`.
See more: fargues-scholze-geometrization, §I.2, unnumbered.
Catalogue: nt-con-explicit-model-of-the-simple-isocrystal-v. -/
def simpleIsocrystalFrobenius (s : ℚ) : (Fin s.den → L) ≃+ (Fin s.den → L) :=
  let c : Fin s.den → Lˣ := fun i => if (i : ℕ) + 1 = s.den then π ^ s.num else 1
  { toFun := fun x i => (c i : L) * σ (x (finRotate _ i))
    invFun := fun y j => σ.symm (((c ((finRotate _).symm j))⁻¹ : Lˣ) * y ((finRotate _).symm j))
    left_inv := fun x => funext fun j => by
      simp only [Equiv.apply_symm_apply, Units.inv_mul_cancel_left, RingEquiv.symm_apply_apply]
    right_inv := fun y => funext fun i => by
      simp only [Equiv.symm_apply_apply, RingEquiv.apply_symm_apply, Units.mul_inv_cancel_left]
    map_add' := fun x y => funext fun i => by simp only [Pi.add_apply, map_add, mul_add] }

/-- `V_λ`'s Frobenius on coordinates: `φ(x)_i = c_i σ(x_{i+1 mod r})`, `c_{r-1} = π^s`, else `1`.
See more: fargues-scholze-geometrization, §I.2, unnumbered.
Catalogue: nt-con-explicit-model-of-the-simple-isocrystal-v. -/
@[simp] lemma simpleIsocrystalFrobenius_apply (s : ℚ) (x : Fin s.den → L) (i : Fin s.den) :
    simpleIsocrystalFrobenius σ π s x i =
      ((if (i : ℕ) + 1 = s.den then π ^ s.num else 1 : Lˣ) : L) * σ (x (finRotate _ i)) := rfl

/-- The simple isocrystal `V_λ` of slope `λ = s/r` in lowest terms (`r = λ.den > 0`): `L^r` with the
Frobenius `simpleIsocrystalFrobenius`, so `φ^r = π^s` when `σ(π) = π`; `V_0 = (L, σ)`. For `L = Ĕ`
and `π` a uniformizer of `E` this is the source's model, of rank `r`.
See more: fargues-scholze-geometrization, §I.2, unnumbered.
Catalogue: nt-con-explicit-model-of-the-simple-isocrystal-v. -/
def simpleIsocrystal (s : ℚ) : PhiModule σ (Fin s.den → L) where
  finite := inferInstance
  projective := inferInstance
  frob := simpleIsocrystalFrobenius σ π s
  frob_smul a x := funext fun i => by
    simp only [simpleIsocrystalFrobenius_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    ring

end FarguesFontaine

namespace PowerSeries.openUnitDiscAlgebra.RobbaRing

variable {K₀ : Type u} [NormedField K₀] [IsUltrametricDist K₀] {R : RobbaRing K₀}
  {σ : K₀ →+* K₀} {hσ : ∀ a, ‖σ a‖ = ‖a‖} {p : ℕ} [Fact p.Prime]

/-- The slope filtration of an object `(M, φ_M)` of `Mod^φ_{/R}`, `R` the Robba ring:
`0 = M_0 ⊊ M_1 ⊊ ⋯ ⊊ M_r = M`, `φ_M`-stable and saturated (`M/M_i` projective), with `M_i/M_{i-1}`
and the Frobenius `φ_M` induces on it pure of slope `s_i` (Kedlaya's `RobbaRing.IsPureOfSlope`),
and `s_1 < ⋯ < s_r` (increasing, unlike HN slopes). That every nonzero `M` has exactly one is
Theorem 10.3.6, not part of the definition.
See more: brinon-conrad-cmi, §10.3, unnumbered (naming following Theorem 10.3.6).
Catalogue: nt-def-slope-filtration. -/
structure Frobenius.SlopeFiltration (φ : R.Frobenius σ hσ p) (M : φ.PhiModule) where
  /-- The length `r`. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  length : ℕ
  /-- The steps `M_0, …, M_r`. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  step : Fin (length + 1) → Submodule R.carrier M.carrier
  /-- `M_0 ⊊ ⋯ ⊊ M_r` (nonzero quotients). See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  strictMono : StrictMono step
  /-- `M_0 = 0`. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  step_zero : step 0 = ⊥
  /-- `M_r = M`. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  step_last : step (Fin.last length) = ⊤
  /-- Each `M_i` is `φ_M`-stable. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  phi_mem : ∀ i, ∀ x ∈ step i, M.phi x ∈ step i
  /-- Each `M/M_i` is projective. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  projective : ∀ i, Module.Projective R.carrier (M.carrier ⧸ step i)
  /-- The slope `s_i` of `M_i/M_{i-1}`. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  slope : Fin length → ℚ
  /-- `s_1 < ⋯ < s_r`. See more: brinon-conrad-cmi, §10.3, unnumbered.
  Catalogue: nt-def-slope-filtration. -/
  slope_strictMono : StrictMono slope
  /-- `M_i/M_{i-1}` (as `M_i ⧸ (M_{i-1} ∩ M_i)`), with the Frobenius induced by `φ_M`, is pure of
  slope `s_i`. See more: brinon-conrad-cmi, §10.3, unnumbered; Definition 10.3.4.
  Catalogue: nt-def-slope-filtration. -/
  isPure_step : ∀ i : Fin length, R.IsPureOfSlope p
    (((step i.castSucc).comap (step i.succ).subtype).mapQ
      ((step i.castSucc).comap (step i.succ).subtype) (M.phi.restrict (phi_mem i.succ))
      fun _ hx => phi_mem i.castSucc _ hx).toAddMonoidHom (slope i)

end PowerSeries.openUnitDiscAlgebra.RobbaRing

/-- The category `𝔐_{K,σ}` (Fontaine): objects are finite-dimensional `K`-vector spaces `D`
(`char K = p`) with an injective `σ`-semilinear Frobenius `φ : D → D`, `σ(x) = x^q`, `q = p^f`
(`q = #E`); `f = 0` (`σ = id`) is allowed. Morphisms are in `FontainePhiModuleCat.instCategory`.
See more: fontaine-semistables, §2.1.2, unnumbered.
Catalogue: nt-def-module-isocrystal-type-category. -/
structure FontainePhiModuleCat (K : Type u) [Field K] (p f : ℕ) [Fact p.Prime] [CharP K p] where
  /-- The `K`-vector space `D`. See more: fontaine-semistables, §2.1.2, unnumbered.
  Catalogue: nt-def-module-isocrystal-type-category. -/
  carrier : Type v
  /-- See more: fontaine-semistables, §2.1.2, unnumbered.
  Catalogue: nt-def-module-isocrystal-type-category. -/
  [isAddCommGroup : AddCommGroup carrier]
  /-- See more: fontaine-semistables, §2.1.2, unnumbered.
  Catalogue: nt-def-module-isocrystal-type-category. -/
  [isModule : Module K carrier]
  /-- `dim_K D < ∞`. See more: fontaine-semistables, §2.1.2, unnumbered.
  Catalogue: nt-def-module-isocrystal-type-category. -/
  [isFiniteDimensional : FiniteDimensional K carrier]
  /-- The Frobenius `φ`, `σ`-semilinear. See more: fontaine-semistables, §2.1.2, unnumbered.
  Catalogue: nt-def-module-isocrystal-type-category. -/
  frob : carrier →ₛₗ[iterateFrobenius K p f] carrier
  /-- `φ` is injective. See more: fontaine-semistables, §2.1.2, unnumbered.
  Catalogue: nt-def-module-isocrystal-type-category. -/
  frob_injective : Function.Injective frob

attribute [instance] FontainePhiModuleCat.isAddCommGroup FontainePhiModuleCat.isModule
  FontainePhiModuleCat.isFiniteDimensional

/-- Morphisms of `𝔐_{K,σ}`: `K`-linear maps `g` with `g ∘ φ = φ ∘ g`.
See more: fontaine-semistables, §2.1.2, unnumbered.
Catalogue: nt-def-module-isocrystal-type-category. -/
instance FontainePhiModuleCat.instCategory (K : Type u) [Field K] (p f : ℕ) [Fact p.Prime]
    [CharP K p] : Category.{v} (FontainePhiModuleCat.{u, v} K p f) where
  Hom D D' := {g : D.carrier →ₗ[K] D'.carrier // ∀ x, g (D.frob x) = D'.frob (g x)}
  id _ := ⟨LinearMap.id, fun _ => rfl⟩
  comp g h := ⟨h.1 ∘ₗ g.1, fun x => by simp only [LinearMap.comp_apply, g.2, h.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
