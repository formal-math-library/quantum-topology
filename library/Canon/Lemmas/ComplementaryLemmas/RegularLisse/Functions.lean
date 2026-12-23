import Canon.ClassicalLanglands.DModule.IntegrableConnection
import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Bundle
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.AffineOpen
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Mathlib.RingTheory.LaurentSeries

/-!
# The functions as a connection with regular singularities

The functions on a smooth scheme are an integrable connection. Along every arc, a map of an affine
open set `U` from the spectrum of the Laurent series in `t` over a field `K`, the power series form
a lattice that is stable under the operator `t d/dt` of the connection (`exists_lattice`).
-/

universe u v

noncomputable section

namespace ComplementaryLemmas.RegularLisse

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TensorProduct
open scoped LaurentSeries PowerSeries

section Euler

variable {K : Type v} [Field K]

/-- The derivation `t d/dt` of the field of Laurent series in `t`. -/
def euler : K⸨X⸩ →+ K⸨X⸩ where
  toFun f := (PowerSeries.X : K⟦X⟧) • LaurentSeries.derivative K f
  map_zero' := by rw [map_zero, smul_zero]
  map_add' f g := by rw [map_add, smul_add]

theorem coeff_euler (f : K⸨X⸩) (n : ℤ) : (euler f).coeff n = n * f.coeff n := by
  have h : euler f = HahnSeries.single (1 : ℤ) (1 : K) * LaurentSeries.derivative K f := by
    rw [← PowerSeries.coe_X]
    rfl
  rw [h, HahnSeries.coeff_single_mul, one_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff]
  simp

theorem euler_mul (f g : K⸨X⸩) : euler (f * g) = f * euler g + g * euler f := by
  ext n
  have hf : (euler f).support ⊆ f.support := fun m hm h => hm (by rw [coeff_euler, h, mul_zero])
  have hg : (euler g).support ⊆ g.support := fun m hm h => hm (by rw [coeff_euler, h, mul_zero])
  rw [coeff_euler, HahnSeries.coeff_add, mul_comm g, HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_right' g.isPWO_support hg, HahnSeries.coeff_mul_left' f.isPWO_support hf,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij h => ?_
  rw [coeff_euler, coeff_euler, ← (Finset.mem_antidiagonal.1 h).2.2]
  push_cast
  ring

/-- `t d/dt` maps power series to power series. -/
theorem euler_coe (p : K⟦X⟧) :
    euler (p : K⸨X⸩) = (PowerSeries.mk fun n => n * PowerSeries.coeff n p : K⟦X⟧) := by
  ext n
  rw [coeff_euler, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with h
  · rw [mul_zero]
  · rw [PowerSeries.coeff_mk]
    lift n to ℕ using not_lt.1 h
    simp

theorem euler_algebraMap {k : Type u} [CommSemiring k] [Algebra k K] (c : k) :
    euler (algebraMap k K⸨X⸩ c) = 0 := by
  have h : algebraMap k K⸨X⸩ c = (PowerSeries.C (algebraMap k K c) : K⟦X⟧) :=
    congrArg (HahnSeries.ofPowerSeries ℤ K) (PowerSeries.algebraMap_apply (r := c))
  have h' : (PowerSeries.mk fun n => n * PowerSeries.coeff n (PowerSeries.C (algebraMap k K c))) =
      (0 : K⟦X⟧) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C, map_zero]
    split_ifs with hn
    · rw [hn, Nat.cast_zero, zero_mul]
    · rw [mul_zero]
  rw [h, euler_coe, h', map_zero]

end Euler

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- On functions `∑ d(a i) ⊗ n i` represents the derivative of `m` when every vector field `v`
satisfies `v m = ∑ v (a i) n i`. -/
theorem representsDerivative_iff {U : X.left.Opens} {m : Γ(X.left, U)} {r : ℕ}
    {a n : Fin r → Γ(X.left, U)} :
    RepresentsDerivative (structureModule X) U m a n ↔
      ∀ (U' : X.left.Opens) (h : U' ≤ U) (v : differentialOperatorsOn X U'), IsVectorField v →
        v.1 ⟨U', le_rfl⟩ (restrictSections X h m) = ∑ i,
          v.1 ⟨U', le_rfl⟩ (restrictSections X h (a i)) * restrictSections X h (n i) := by
  refine forall₄_congr fun U' h v hv => ?_
  change v.1 ⟨U', le_rfl⟩ (restrictSections X h m) = ∑ i, restrictSections X le_rfl
    (v.1 ⟨U', le_rfl⟩ (restrictSections X h (a i))) * restrictSections X h (n i) ↔ _
  simp only [restrictSections_self]

variable [Smooth X.hom] {U : X.left.Opens}

/-- If `∑ d(a i) ⊗ n i` represents the derivative of a function `m` on a smooth affine scheme, then
`D m = ∑ n i • D (a i)` for every derivation `D`. -/
theorem derivation_eq_sum (hU : IsAffineOpen U) {m : Γ(X.left, U)} {r : ℕ}
    {a n : Fin r → Γ(X.left, U)} (h : RepresentsDerivative (structureModule X) U m a n)
    {N : Type v} [AddCommGroup N] [Module Γ(X.left, U) N] (D : Γ(X.left, U) →+ N)
    (hD : ∀ a b, D (a * b) = a • D b + b • D a)
    (hk : ∀ c, D (algebraMap k Γ(X.left, U) c) = 0) : D m = ∑ i, n i • D (a i) := by
  have := smooth_sections (k := k) hU
  let := Module.compHom N (algebraMap k Γ(X.left, U))
  have : IsScalarTower k Γ(X.left, U) N := .of_algebraMap_smul fun _ _ => rfl
  let D' : Derivation k Γ(X.left, U) N := .mk'
    { D with
      map_smul' c a := by
        change D (c • a) = algebraMap k Γ(X.left, U) c • D a
        rw [Algebra.smul_def, hD, hk, smul_zero, add_zero] } hD
  have key : KaehlerDifferential.D k Γ(X.left, U) m -
      ∑ i, n i • KaehlerDifferential.D k Γ(X.left, U) (a i) = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff Γ(X.left, U) _).1 fun φ => ?_
    obtain ⟨v, hv, hv'⟩ := exists_extension hU (φ.compDer (KaehlerDifferential.D k Γ(X.left, U)))
    have h1 := representsDerivative_iff.1 h U le_rfl v hv
    simp only [restrictSections_self, hv'] at h1
    rw [map_sub, map_sum, sub_eq_zero]
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have h2 := congrArg D'.liftKaehlerDifferential key
  simp only [map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    sub_eq_zero] at h2
  exact h2

omit [Smooth X.hom] in
/-- The functions are an integrable connection. -/
theorem isIntegrableConnection_structureModule (X : Over (Spec (CommRingCat.of k))) :
    IsIntegrableConnection (structureModule X) := by
  refine Scheme.Modules.IsLocallyFreeOfRank.isVectorBundle (n := 1)
    (Scheme.Modules.isLocallyFreeOfRank_of_frames fun _ =>
      ⟨⊤, fun _ => (1 : Γ(X.left, ⊤)), trivial, fun W hW => ?_⟩)
  have e (c : Fin 1 → Γ(X.left, W)) :
      restrictSections X le_rfl (c 0) * restrictSections X hW 1 = c 0 := by
    rw [restrictSections_self, map_one, mul_one]
  refine Function.bijective_iff_has_inverse.2 ⟨fun (a : Γ(X.left, W)) _ => a,
    fun c => funext fun i => (Fin.sum_univ_one _).trans ((e c).trans ?_),
    fun (a : Γ(X.left, W)) => (Fin.sum_univ_one _).trans (e fun _ => a)⟩
  rw [Subsingleton.elim i 0]

/-- The sections on an open set `U` of a sheaf of left `D_X`-modules, as a module over the
functions on `U`. -/
abbrev sectionsModule (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (U : X.left.Opens) :
    Module Γ(X.left, U) (DSections M U) :=
  Module.compHom (R := (differentialOperatorSheaf X).obj.obj (op U)) _ (mulOn X U)

attribute [local instance] sectionsModule

omit [Smooth X.hom] in
variable (X U) in
/-- The functions on `U` as the sections of the D-module of functions. -/
def functionsEquiv : DSections (structureModule X) U ≃ₗ[Γ(X.left, U)] Γ(X.left, U) where
  __ := Equiv.refl Γ(X.left, U)
  map_add' _ _ := rfl
  map_smul' a (b : Γ(X.left, U)) := congrArg (· * b) (restrictSections_self X U a)

/-- **The connection on functions is regular** along every arc in a smooth affine scheme. -/
theorem exists_lattice (hU : IsAffineOpen U) {K : Type v} [Field K] [Algebra k K]
    (φ : Γ(X.left, U) →ₐ[k] K⸨X⸩) :
    letI := φ.toRingHom.toAlgebra
    ∃ (θ : K⸨X⸩ ⊗[Γ(X.left, U)] DSections (structureModule X) U →+
        K⸨X⸩ ⊗[Γ(X.left, U)] DSections (structureModule X) U)
      (Λ : Submodule K⟦X⟧ (K⸨X⸩ ⊗[Γ(X.left, U)] DSections (structureModule X) U)),
      (∀ (f : K⸨X⸩) v, θ (f • v) = euler f • v + f • θ v) ∧
      (∀ m (r : ℕ) (a : Fin r → Γ(X.left, U)) n,
        RepresentsDerivative (structureModule X) U m a n →
          θ (1 ⊗ₜ m) = ∑ i, euler (φ (a i)) ⊗ₜ n i) ∧
      Λ.FG ∧ Submodule.span K⸨X⸩
        (Λ : Set (K⸨X⸩ ⊗[Γ(X.left, U)] DSections (structureModule X) U)) = ⊤ ∧
      ∀ v ∈ Λ, θ v ∈ Λ := by
  let := φ.toRingHom.toAlgebra
  let e : K⸨X⸩ ⊗[Γ(X.left, U)] DSections (structureModule X) U ≃ₗ[K⸨X⸩] K⸨X⸩ :=
    TensorProduct.AlgebraTensorModule.congr (.refl K⸨X⸩ K⸨X⸩) (functionsEquiv X U) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid Γ(X.left, U) K⸨X⸩ K⸨X⸩
  have he (f : K⸨X⸩) (m : DSections (structureModule X) U) :
      e (f ⊗ₜ m) = φ (functionsEquiv X U m) * f := rfl
  have hX (p : K⟦X⟧) (f : K⸨X⸩) : e.symm (p • f) = p • e.symm f :=
    e.symm.toLinearMap.map_smul_of_tower p f
  refine ⟨e.symm.toLinearMap.toAddMonoidHom.comp (euler.comp e.toLinearMap.toAddMonoidHom),
    Submodule.span K⟦X⟧ {e.symm 1}, fun f v => e.injective ?_, fun m r a n h => e.injective ?_,
    Submodule.fg_span_singleton _, ?_, ?_⟩
  · change e (e.symm (euler (e (f • v)))) = e (euler f • v + f • e.symm (euler (e v)))
    rw [e.apply_symm_apply, map_add, e.map_smul, e.map_smul, e.map_smul, e.apply_symm_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, euler_mul, mul_comm (e v), add_comm]
  · change e (e.symm (euler (e (1 ⊗ₜ m)))) = _
    rw [e.apply_symm_apply, he, mul_one, map_sum]
    simp only [he]
    exact derivation_eq_sum hU h (euler.comp (φ : Γ(X.left, U) →+ K⸨X⸩))
      (fun a b => (congrArg euler (map_mul φ a b)).trans (euler_mul _ _))
      fun c => (congrArg euler (φ.commutes c)).trans (euler_algebraMap c)
  · refine eq_top_iff.2 fun v _ => ?_
    have hv : v = e v • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.mem_span_singleton_self _))
  · intro v hv
    obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.1 hv
    change e.symm (euler (e (p • e.symm 1))) ∈ _
    have hp : e (p • e.symm 1) = p := by
      rw [← hX, e.apply_symm_apply]
      exact mul_one _
    have hq (q : K⟦X⟧) : (q : K⸨X⸩) = q • 1 := (mul_one (q : K⸨X⸩)).symm
    rw [hp, euler_coe, hq, hX]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end ComplementaryLemmas.RegularLisse
