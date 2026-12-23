/-
Involutions of the generic skein algebra that are trivial at `A = -1`.
-/
import Canon.Lemmas.Skein.SurfaceFree
import Canon.Lemmas.Skein.AlgebraBaseChange
import Canon.Lemmas.Skein.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Analysis.Complex.Basic

/-!
# Involutions of the generic skein algebra trivial at `A = -1`

Let `Φ` be the map induced on skein algebras by a surface map `f`.  Over `ℂ[T;T⁻¹]` at `A = T` put
`d = Φ - 1`.  If `Φ² = 1` then `d² = -2 d`; if moreover `Φ` is trivial at `A = -1` then, the
generic algebra being free, every value of `d` is divisible by `T + 1`, hence by each of its
powers, hence zero.  By change of coefficients `Φ` is then trivial at every parameter.

## Main statements

* `Export.map_eq_self_generic`: triviality over the Laurent polynomials.
* `Export.map_eq_self_of_generic_involution`: triviality over every ring under `ℂ`.
-/

open scoped Manifold ContDiff LaurentPolynomial TensorProduct
open Function Module LaurentPolynomial

noncomputable section

namespace Export

/-- A Laurent polynomial over a field that vanishes at `-1` is a multiple of `T + 1`. -/
theorem laurent_dvd_of_eval_neg_one {K : Type*} [Field K] (p : K[T;T⁻¹])
    (h : LaurentPolynomial.eval₂ (RingHom.id K) (-1 : Kˣ) p = 0) :
    (T 1 + 1 : K[T;T⁻¹]) ∣ p := by
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hq0 : Polynomial.eval (-1 : K) q = 0 := by
    have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (-1 : Kˣ)) hq
    rw [map_mul, h, zero_mul, eval₂_toLaurent, Polynomial.eval₂_id] at h'
    simpa using h'
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hq0
  refine ((isUnit_T (n : ℤ)).dvd_mul_right).1 ?_
  rw [← hq, map_mul]
  exact Dvd.intro (Polynomial.toLaurent r) (by simp)

/-- An element of the Laurent polynomials over `ℂ` divisible by every power of `T + 1` is zero. -/
theorem laurent_eq_zero_of_forall_pow_dvd (p : ℂ[T;T⁻¹])
    (h : ∀ k : ℕ, (T 1 + 1 : ℂ[T;T⁻¹]) ^ k ∣ p) : p = 0 := by
  by_contra hp
  have : IsNoetherianRing ℂ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial ℂ)) _
      inferInstance
  have hu : ¬IsUnit (T 1 + 1 : ℂ[T;T⁻¹]) := fun hu => by
    have := hu.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ))
    simp at this
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit hu hp
  exact hk (h _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Manifold.Orientation I F} {f : F → F}

/-- The homomorphisms induced by a map of surfaces commute with a change of coefficients. -/
theorem coeffAddHom_map (hf : ContMDiff I I ∞ f) (hinj : Injective f) (ho : o.Preserves o f)
    {R : Type*} [CommRing R] (A : Rˣ) (R' : Type*) [CommRing R'] [Algebra R R']
    (x : Skein.SkeinAlgebra o R A) :
    Skein.SkeinAlgebra.coeffAddHom o R A R' (Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o) R A (Prod.map f id) x) =
      Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R'
        (Units.map (algebraMap R R' : R →* R') A) (Prod.map f id)
        (Skein.SkeinAlgebra.coeffAddHom o R A R' x) := by
  induction x using Skein.SkeinModule.induction_on with
  | hmk L =>
    rw [Skein.SkeinModule.map_prodMap_id_mk hf hinj ho, Skein.SkeinAlgebra.coeffAddHom_mk,
      Skein.SkeinAlgebra.coeffAddHom_mk, Skein.SkeinModule.map_prodMap_id_mk hf hinj ho]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha =>
    rw [map_smul, Skein.SkeinAlgebra.coeffAddHom_smul, Skein.SkeinAlgebra.coeffAddHom_smul,
      map_smul, ha]

/-- In a free algebra the kernel of the change of coefficients is read on coordinates. -/
theorem repr_map_eq_zero_of_coeffAddHom_eq_zero {R : Type*} [CommRing R] {A : Rˣ}
    (R' : Type*) [CommRing R'] [Algebra R R'] {ι : Type*}
    (b : Basis ι R (Skein.SkeinAlgebra o R A)) {x : Skein.SkeinAlgebra o R A}
    (h : Skein.SkeinAlgebra.coeffAddHom o R A R' x = 0) (i : ι) :
    algebraMap R R' (b.repr x i) = 0 := by
  have h0 : (1 : R') ⊗ₜ[R] x = 0 :=
    (Skein.SkeinModule.baseChangeEquiv (Skein.thickenedOrientation o) R A R').injective
      (h.trans (map_zero _).symm)
  have h1 := congrArg (fun y => (b.baseChange R').repr y i) h0
  simpa [Algebra.smul_def] using h1

/-- A map whose induced map on the generic skein algebra is an involution and which is trivial at
`A = -1` is trivial on the generic skein algebra. -/
theorem map_eq_self_generic (hE : finrank ℝ E = 2) (hf : ContMDiff I I ∞ f) (hinj : Injective f)
    (ho : o.Preserves o f) {τ : ℂ[T;T⁻¹]ˣ} (hτ : (τ : ℂ[T;T⁻¹]) = T 1)
    (hinv : ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o) ℂ[T;T⁻¹] τ (Prod.map f id)
        (Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o)
          ℂ[T;T⁻¹] τ (Prod.map f id) x) = x)
    (h : ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o) ℂ (-1 : ℂˣ) (Prod.map f id) x = x)
    (x : Skein.SkeinAlgebra o ℂ[T;T⁻¹] τ) :
    Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o)
      ℂ[T;T⁻¹] τ (Prod.map f id) x = x := by
  classical
  let _ : Algebra ℂ[T;T⁻¹] ℂ := (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ)).toAlgebra
  have hA : Units.map (algebraMap ℂ[T;T⁻¹] ℂ : ℂ[T;T⁻¹] →* ℂ) τ = -1 := Units.ext <| by
    rw [Units.coe_map, MonoidHom.coe_coe, hτ, RingHom.algebraMap_toAlgebra]
    simp
  have h' : ∀ y, Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o) ℂ (Units.map (algebraMap ℂ[T;T⁻¹] ℂ : ℂ[T;T⁻¹] →* ℂ) τ)
      (Prod.map f id) y = y := by
    rw [hA]
    exact h
  have := Skein.SkeinAlgebra.free hE o ℂ[T;T⁻¹] τ
  let b := Free.chooseBasis ℂ[T;T⁻¹] (Skein.SkeinAlgebra o ℂ[T;T⁻¹] τ)
  let Φ := Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o)
    ℂ[T;T⁻¹] τ (Prod.map f id)
  let d : Skein.SkeinAlgebra o ℂ[T;T⁻¹] τ →ₗ[ℂ[T;T⁻¹]] Skein.SkeinAlgebra o ℂ[T;T⁻¹] τ :=
    Φ - LinearMap.id
  have hd : ∀ z, d z = Φ z - z := fun _ => rfl
  let u : ℂ[T;T⁻¹] := T 1 + 1
  have h1 : ∀ z i, u ∣ b.repr (d z) i := fun z i => by
    refine laurent_dvd_of_eval_neg_one _ (repr_map_eq_zero_of_coeffAddHom_eq_zero ℂ b ?_ i)
    rw [hd, map_sub, coeffAddHom_map hf hinj ho, sub_eq_zero]
    exact h' _
  have hdd : ∀ z, d (d z) = -(2 : ℂ[T;T⁻¹]) • d z := fun z => by
    rw [hd (d z), hd z, map_sub, show Φ (Φ z) = z from hinv z]
    module
  have h2 : IsUnit (-2 : ℂ[T;T⁻¹]) := by
    have h3 : (-2 : ℂ[T;T⁻¹]) = C (-2) := by rw [map_neg, map_ofNat]
    rw [h3]
    exact (IsUnit.mk0 (-2 : ℂ) (by norm_num)).map C
  have hk : ∀ (k : ℕ) z i, u ^ k ∣ b.repr (d z) i := by
    intro k
    induction k with
    | zero => exact fun z i => by simp
    | succ k ih =>
      intro z i
      refine (h2.dvd_mul_left).1 ?_
      have key : b.repr (d (d z)) i = -2 * b.repr (d z) i := by
        rw [hdd, LinearEquiv.map_smul]
        rfl
      rw [← key, ← b.linearCombination_repr (d z), Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.dvd_sum fun j _ => ?_
      rw [LinearMap.map_smul, LinearEquiv.map_smul, pow_succ]
      exact mul_dvd_mul (ih z j) (h1 _ i)
  refine sub_eq_zero.1 (b.repr.injective (Finsupp.ext fun i => ?_))
  rw [map_zero, Finsupp.zero_apply]
  exact laurent_eq_zero_of_forall_pow_dvd _ fun k => hk k x i

/-- A map whose induced map on the generic skein algebra is an involution and which is trivial at
`A = -1` is trivial over every ring under `ℂ`, at every parameter. -/
theorem map_eq_self_of_generic_involution (hE : finrank ℝ E = 2) (hf : ContMDiff I I ∞ f)
    (hinj : Injective f) (ho : o.Preserves o f) {τ : ℂ[T;T⁻¹]ˣ} (hτ : (τ : ℂ[T;T⁻¹]) = T 1)
    (hinv : ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o) ℂ[T;T⁻¹] τ (Prod.map f id)
        (Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o)
          ℂ[T;T⁻¹] τ (Prod.map f id) x) = x)
    (h : ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation o)
      (Skein.thickenedOrientation o) ℂ (-1 : ℂˣ) (Prod.map f id) x = x)
    {S : Type*} [CommRing S] (g : ℂ →+* S) (a : Sˣ) (x : Skein.SkeinAlgebra o S a) :
    Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) S a
      (Prod.map f id) x = x := by
  have key : ∀ [Algebra ℂ[T;T⁻¹] S]
      (y : Skein.SkeinAlgebra o S (Units.map (algebraMap ℂ[T;T⁻¹] S : ℂ[T;T⁻¹] →* S) τ)),
      Skein.SkeinModule.map (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) S _
        (Prod.map f id) y = y := by
    intro _ y
    induction y using Skein.SkeinModule.induction_on with
    | hmk L =>
      rw [← Skein.SkeinAlgebra.coeffAddHom_mk, ← coeffAddHom_map hf hinj ho,
        map_eq_self_generic hE hf hinj ho hτ hinv h]
    | hadd v w hv hw => rw [map_add, hv, hw]
    | hsmul r v hv => rw [map_smul, hv]
  let _ : Algebra ℂ[T;T⁻¹] S := (LaurentPolynomial.eval₂ g a).toAlgebra
  have hA : Units.map (algebraMap ℂ[T;T⁻¹] S : ℂ[T;T⁻¹] →* S) τ = a := Units.ext <| by
    rw [Units.coe_map, MonoidHom.coe_coe, hτ, RingHom.algebraMap_toAlgebra]
    simp
  have key' := @key _
  rw [hA] at key'
  exact key' x

end Export
