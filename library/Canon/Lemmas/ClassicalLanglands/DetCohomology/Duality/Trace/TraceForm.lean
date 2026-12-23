import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.LocalGenerator
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.NormTrace

/-!
# Differentials and the trace form

For a Dedekind domain `A` finite and torsion-free over `k[X]`, `k` algebraically closed of
characteristic zero, with `t` the image of `X`, the differentials of `A` over `k` are the
`k[X]`-linear forms on `A`: `η` goes to `a ↦ Tr (a η / dt)`, so `dt` goes to the trace.

## Main statements

* `ClassicalLanglands.DetCohomology.Trace.exists_traceForm`.
* `ClassicalLanglands.DetCohomology.Trace.traceForm_unique`.
-/

open Polynomial KaehlerDifferential
open scoped nonZeroDivisors

universe u

namespace ClassicalLanglands.DetCohomology.Trace

variable {k A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [Algebra k[X] A] [IsScalarTower k k[X] A] [IsDedekindDomain A] [Module.Finite k[X] A]
  [Module.IsTorsionFree k[X] A]

section Fractions

variable {K L : Type u} [Field K] [Field L] [Algebra k[X] K] [IsFractionRing k[X] K] [Algebra A L]
  [IsFractionRing A L] [Algebra K L] [Algebra k[X] L] [IsScalarTower k[X] K L]
  [IsScalarTower k[X] A L] [Algebra k L] [IsScalarTower k k[X] L] [IsScalarTower k A L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- The elements of the fraction field whose traces against `A` are polynomials. -/
noncomputable def traceCodifferent (k A K L : Type u) [Field k] [CommRing A] [Field K]
    [Algebra k[X] K] [Field L] [Algebra A L] [Algebra K L] : Submodule A L where
  carrier := {x | ∀ a : A, Algebra.trace K L (algebraMap A L a * x) ∈
    (algebraMap k[X] K).range}
  add_mem' {x y} hx hy a := by
    rw [mul_add, map_add]
    exact add_mem (hx a) (hy a)
  zero_mem' a := by simp
  smul_mem' c x hx a := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
    exact hx _

variable (K) in
include K in
omit [IsAlgClosed k] [CharZero k] [IsScalarTower k k[X] A] [IsDedekindDomain A]
  [Module.Finite k[X] A] [Module.IsTorsionFree k[X] A] [IsFractionRing A L]
  [FiniteDimensional K L] in
/-- The derivation `d/dt` with values in the fraction field. -/
theorem exists_derivation_eq_one :
    ∃ δ : Derivation k A L, δ (algebraMap k[X] A X) = 1 := by
  let : Algebra k K := ((algebraMap k[X] K).comp C).toAlgebra
  have : IsScalarTower k k[X] K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] L, IsScalarTower.algebraMap_apply k[X] K L]
    rfl
  have := Algebra.FormallyEtale.of_isLocalization (R := k[X]) (Rₘ := K) k[X]⁰
  have := Algebra.FormallyEtale.of_isSeparable K L
  have := Algebra.FormallyEtale.comp k[X] K L
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] L
  let φ : Ω[L⁄k] →ₗ[L] L :=
    (TensorProduct.AlgebraTensorModule.rid k[X] L L).toLinearMap ∘ₗ
      (TensorProduct.AlgebraTensorModule.map LinearMap.id
        (polynomialEquiv k).toLinearMap) ∘ₗ e.symm.toLinearMap
  refine ⟨Derivation.compAlgebraMap A (φ.compDer (D k L)), ?_⟩
  show φ (D k L (algebraMap A L (algebraMap k[X] A X))) = 1
  rw [← IsScalarTower.algebraMap_apply]
  simp [φ, e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

omit [IsAlgClosed k] [CharZero k] [Algebra k A] [IsScalarTower k k[X] A] [Module.IsTorsionFree k[X] A]
  [Algebra k L] [IsScalarTower k k[X] L] [IsScalarTower k A L] in
/-- At a generator with conductor element `r`, the codifferent of `k[X][θ]` is `B / f'(θ)`. -/
theorem mem_dual_adjoin_iff {θ r : A} (hr0 : r ≠ 0)
    (hr : ∀ a, r * a ∈ Algebra.adjoin k[X] {θ}) (x : L) :
    (∀ b ∈ Algebra.adjoin k[X] {θ}, Algebra.trace K L (algebraMap A L b * x) ∈
        (algebraMap k[X] K).range) ↔
      ∃ b ∈ Algebra.adjoin k[X] {θ},
        algebraMap A L (aeval θ (derivative (minpoly k[X] θ))) * x = algebraMap A L b := by
  have hint : IsIntegral k[X] θ := Algebra.IsIntegral.isIntegral θ
  set θL := algebraMap A L θ
  have hintL : IsIntegral k[X] θL := hint.map (IsScalarTower.toAlgHom k[X] A L)
  have hmin : aeval θL (derivative (minpoly K θL)) =
      algebraMap A L (aeval θ (derivative (minpoly k[X] θ))) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hint, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply]
  have hmap : ∀ y : L, y ∈ Algebra.adjoin k[X] {θL} ↔
      ∃ b ∈ Algebra.adjoin k[X] {θ}, algebraMap A L b = y := fun y => by
    rw [show ({θL} : Set L) = (IsScalarTower.toAlgHom k[X] A L) '' {θ} by simp [θL],
      ← AlgHom.map_adjoin]
    rfl
  have htop : Algebra.adjoin K {θL} = ⊤ := by
    refine eq_top_iff.2 fun l _ => ?_
    have hA : ∀ a : A, algebraMap A L a ∈ Algebra.adjoin K {θL} := by
      intro a
      have hle : ∀ b ∈ Algebra.adjoin k[X] {θ}, algebraMap A L b ∈ Algebra.adjoin K {θL} := by
        intro b hb
        have h₁ : algebraMap A L b ∈ Algebra.adjoin k[X] {θL} := (hmap _).2 ⟨b, hb, rfl⟩
        exact (Algebra.adjoin_le (S := (Algebra.adjoin K {θL}).restrictScalars k[X])
          (Algebra.subset_adjoin (R := K)) h₁ :)
      have h1 := hle _ (hr a)
      have h2 := Subalgebra.inv_mem_of_algebraic (Algebra.adjoin K {θL})
        (x := ⟨algebraMap A L r, hle _ (by simpa using hr 1)⟩)
        (Algebra.IsAlgebraic.isAlgebraic _)
      have hne : algebraMap A L r ≠ 0 := by
        rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective A L)]
      have := mul_mem h2 h1
      rwa [map_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A l
    rw [div_eq_mul_inv]
    exact mul_mem (hA a) (Subalgebra.inv_mem_of_algebraic (Algebra.adjoin K {θL})
      (x := ⟨algebraMap A L b, hA b⟩) (Algebra.IsAlgebraic.isAlgebraic _))
  have hdual := traceForm_dualSubmodule_adjoin k[X] K htop hintL
  rw [hmin] at hdual
  set d := algebraMap A L (aeval θ (derivative (minpoly k[X] θ)))
  have hd : d ≠ 0 := by
    rw [← hmin]
    exact (Algebra.IsSeparable.isSeparable K θL).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hiff : x ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin k[X] {θL})) ↔
      ∀ b ∈ Algebra.adjoin k[X] {θ}, Algebra.trace K L (algebraMap A L b * x) ∈
        (algebraMap k[X] K).range := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    constructor
    · intro h b hb
      have := h (algebraMap A L b) ((hmap _).2 ⟨b, hb, rfl⟩)
      rw [Algebra.traceForm_apply, Submodule.mem_one, mul_comm] at this
      exact this
    · intro h y hy
      obtain ⟨b, hb, rfl⟩ := (hmap y).1 hy
      rw [Algebra.traceForm_apply, Submodule.mem_one, mul_comm]
      exact h b hb
  rw [← hiff, hdual]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨b, hb, rfl⟩ := (hmap y).1 hy
    exact ⟨b, hb, by rw [smul_eq_mul, mul_inv_cancel_left₀ hd]⟩
  · rintro ⟨b, hb, hbx⟩
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨_, (hmap _).2 ⟨b, hb, rfl⟩, by rw [smul_eq_mul, ← hbx, inv_mul_cancel_left₀ hd]⟩

omit [CharZero k] [IsScalarTower k k[X] L] in
/-- Near every maximal ideal the image of the differentials in the fraction field, by `d/dt`, is
the codifferent, and the map is injective there. -/
theorem exists_notMem_local (δ : Derivation k A L) (hδ : δ (algebraMap k[X] A X) = 1)
    (P : Ideal A) [P.IsMaximal] :
    ∃ c : A, c ∉ P ∧ (∀ a, c • δ a ∈ traceCodifferent k A K L) ∧
      (∀ η : Ω[A⁄k], δ.liftKaehlerDifferential η = 0 → c • η = 0) ∧
      ∀ x ∈ traceCodifferent k A K L, ∃ η : Ω[A⁄k], δ.liftKaehlerDifferential η = c • x := by
  obtain ⟨θ, r, hrP, hrA, huP⟩ := exists_localGenerator (k := k) P
  set f := minpoly k[X] θ
  set u := aeval θ (coeffDerivative f)
  set e := aeval θ (derivative f)
  have hr0 : r ≠ 0 := fun h => hrP (h ▸ P.zero_mem)
  have hu0 : algebraMap A L u ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A L)]
    exact fun h => huP (h ▸ P.zero_mem)
  have hB : ∀ h : k[X][X], aeval θ h ∈ Algebra.adjoin k[X] {θ} := fun h =>
    (Algebra.adjoin_singleton_eq_range_aeval k[X] θ).ge ⟨h, rfl⟩
  have hrel : algebraMap A L e * δ θ = -algebraMap A L u := by
    have h := derivation_aeval δ θ f
    rw [minpoly.aeval, map_zero, hδ, Algebra.smul_def, Algebra.smul_def, mul_one] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  -- `r • δθ` is in the codifferent
  have hg : r • δ θ ∈ traceCodifferent k A K L := fun a => by
    have h := (mem_dual_adjoin_iff (K := K) hr0 hrA (δ θ)).2
      ⟨-u, neg_mem (hB _), by rw [hrel, map_neg]⟩ (r * a) (hrA a)
    rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm a r]
  have : IsIntegralClosure A k[X] L := IsIntegralClosure.of_isIntegrallyClosed A k[X] L
  have := IsIntegralClosure.isLocalization k[X] K L A
  have h1 : (1 : L) ∈ traceCodifferent k A K L := fun a => by
    rw [mul_one, Algebra.trace_localization k[X] k[X]⁰ (Rₘ := K) (Sₘ := L) a]
    exact ⟨_, rfl⟩
  -- `r ^ 2` times a differential lies in `A dθ + A dt`
  have hgen : ∀ {M : Type u} [AddCommGroup M] [Module A M] [Module k M]
      (D' : Derivation k A M) (a : A), ∃ p q : A,
        r • D' a = p • D' θ + q • D' (algebraMap k[X] A X) := by
    intro M _ _ _ D' a
    obtain ⟨g, hg'⟩ : ∃ g, aeval θ g = r * a :=
      (AlgHom.mem_range _).1 ((Algebra.adjoin_singleton_eq_range_aeval k[X] θ).le (hrA a))
    obtain ⟨ρ, hρ⟩ : ∃ ρ, aeval θ ρ = r * 1 :=
      (AlgHom.mem_range _).1 ((Algebra.adjoin_singleton_eq_range_aeval k[X] θ).le (hrA 1))
    rw [mul_one] at hρ
    have h₁ := derivation_aeval D' θ g
    have h₂ := derivation_aeval D' θ ρ
    rw [hg', Derivation.leibniz] at h₁
    rw [hρ] at h₂
    refine ⟨aeval θ (derivative g) - a * aeval θ (derivative ρ),
      aeval θ (coeffDerivative g) - a * aeval θ (coeffDerivative ρ), ?_⟩
    rw [h₂, smul_add, smul_smul, smul_smul] at h₁
    rw [sub_smul, sub_smul]
    linear_combination (norm := module) h₁
  refine ⟨r ^ 2 * u, fun h => ?_, fun a => ?_, fun η hη => ?_, fun x hx => ?_⟩
  · rcases (Ideal.IsPrime.mem_or_mem ‹P.IsMaximal›.isPrime h) with h | h
    · exact hrP (Ideal.IsPrime.mem_of_pow_mem ‹P.IsMaximal›.isPrime 2 h)
    · exact huP h
  · obtain ⟨p, q, hpq⟩ := hgen δ a
    rw [hδ] at hpq
    rw [show (r ^ 2 * u) • δ a = (u * p) • (r • δ θ) + (u * r * q) • (1 : L) by
      linear_combination (norm := module) (u * r) • hpq]
    exact add_mem (Submodule.smul_mem _ _ hg) (Submodule.smul_mem _ _ h1)
  · -- `u r • η` is a multiple of `dθ`
    have hcyc : ∀ η : Ω[A⁄k], ∃ a : A, (u * r) • η = a • D k A θ := by
      intro η
      have hDt : u • D k A (algebraMap k[X] A X) = -(e • D k A θ) := by
        have h := derivation_aeval (D k A) θ f
        rw [minpoly.aeval, map_zero] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      induction (span_range_derivation k A ▸ Submodule.mem_top : η ∈ Submodule.span A
        (Set.range (D k A))) using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨p, q, hpq⟩ := hgen (D k A) a
        exact ⟨u * p - q * e,
          by linear_combination (norm := module) u • hpq + q • hDt⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a + b, by rw [smul_add, ha, hb, add_smul]⟩
      | smul c x _ hx =>
        obtain ⟨a, ha⟩ := hx
        exact ⟨c * a, by rw [smul_comm, ha, smul_smul]⟩
    obtain ⟨a, ha⟩ := hcyc η
    have hq := congrArg δ.liftKaehlerDifferential ha
    rw [map_smul, map_smul, hη, smul_zero, Derivation.liftKaehlerDifferential_comp_D,
      Algebra.smul_def] at hq
    have hδθ : δ θ ≠ 0 := fun h0 => hu0 (by simpa [h0] using hrel)
    have ha0 : a = 0 :=
      IsFractionRing.injective A L (by rw [map_zero]; exact (mul_eq_zero.1 hq.symm).resolve_right hδθ)
    rw [ha0, zero_smul] at ha
    rw [show r ^ 2 * u = r * (u * r) by ring, mul_smul, ha, smul_zero]
  · obtain ⟨b, -, hb⟩ := (mem_dual_adjoin_iff (K := K) hr0 hrA x).1 fun b _ => hx b
    refine ⟨-((r ^ 2 * b) • D k A θ), ?_⟩
    rw [map_neg, map_smul, Derivation.liftKaehlerDifferential_comp_D, Algebra.smul_def,
      Algebra.smul_def, map_mul, map_mul]
    linear_combination (algebraMap A L (r ^ 2) * δ θ) * hb - algebraMap A L (r ^ 2) * x * hrel

variable (K L) in
include K L in
omit [CharZero k] in
/-- The trace form, over given fraction fields. -/
theorem exists_traceForm_of_fractions :
    ∃ Φ : Ω[A⁄k] →ₗ[k] (A →ₗ[k[X]] k[X]), Function.Bijective Φ ∧
      (∀ (a : A) η b, Φ (a • η) b = Φ η (a * b)) ∧
      ∀ b, Φ (D k A (algebraMap k[X] A X)) b = Algebra.trace k[X] A b := by
  classical
  obtain ⟨δ, hδ⟩ := exists_derivation_eq_one (k := k) (A := A) (L := L) K
  set q := δ.liftKaehlerDifferential
  have key : ∀ J : Ideal A, (∀ P : Ideal A, P.IsMaximal → ∃ c ∈ J, c ∉ P) → (1 : A) ∈ J := by
    intro J hJ
    rw [← Ideal.eq_top_iff_one]
    by_contra hne
    obtain ⟨P, hP, hJP⟩ := J.exists_le_maximal hne
    obtain ⟨c, hc, hcP⟩ := hJ P hP
    exact hcP (hJP hc)
  have hmem : ∀ η, q η ∈ traceCodifferent k A K L := by
    intro η
    induction (span_range_derivation k A ▸ Submodule.mem_top : η ∈ Submodule.span A
      (Set.range (D k A))) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have := key (Submodule.comap (LinearMap.toSpanSingleton A L (q (D k A a)))
        (traceCodifferent k A K L)) fun P hP => by
          obtain ⟨c, hc, hc', -⟩ := exists_notMem_local (K := K) δ hδ P
          refine ⟨c, ?_, hc⟩
          show c • q (D k A a) ∈ traceCodifferent k A K L
          rw [Derivation.liftKaehlerDifferential_comp_D]
          exact hc' a
      simpa using this
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  have hinj : ∀ η, q η = 0 → η = 0 := by
    intro η hη
    have := key (LinearMap.ker (LinearMap.toSpanSingleton A Ω[A⁄k] η)) fun P hP => by
      obtain ⟨c, hc, -, hc', -⟩ := exists_notMem_local (K := K) δ hδ P
      exact ⟨c, hc' η hη, hc⟩
    simpa using this
  have hsurj : ∀ x ∈ traceCodifferent k A K L, ∃ η, q η = x := by
    intro x hx
    have := key (Submodule.comap (LinearMap.toSpanSingleton A L x) (LinearMap.range q)) fun P hP => by
      obtain ⟨c, hc, -, -, hc'⟩ := exists_notMem_local (K := K) δ hδ P
      exact ⟨c, hc' x hx, hc⟩
    simpa using this
  have hKinj := IsFractionRing.injective k[X] K
  choose F hF using fun η a => RingHom.mem_range.1 (hmem η a)
  have hscal : ∀ (p : k[X]) (a : A) (x : L),
      Algebra.trace K L (algebraMap A L (p • a) * x) =
        algebraMap k[X] K p * Algebra.trace K L (algebraMap A L a * x) := fun p a x => by
    rw [Algebra.smul_def, (algebraMap A L).map_mul, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k[X] K L, mul_assoc, ← Algebra.smul_def, map_smul,
      smul_eq_mul]
  let Φ : Ω[A⁄k] →ₗ[k] (A →ₗ[k[X]] k[X]) :=
    { toFun := fun η =>
        { toFun := F η
          map_add' := fun a b => hKinj (by rw [map_add, hF, hF, hF, map_add, add_mul, map_add])
          map_smul' := fun p a => hKinj (by
            rw [RingHom.id_apply, smul_eq_mul, map_mul, hF, hF, hscal]) }
      map_add' := fun η η' => LinearMap.ext fun a => hKinj (by
        show algebraMap k[X] K (F (η + η') a) = algebraMap k[X] K (F η a + F η' a)
        rw [map_add, hF, hF, hF, map_add, mul_add, map_add])
      map_smul' := fun c η => LinearMap.ext fun a => hKinj (by
        show algebraMap k[X] K (F (c • η) a) = algebraMap k[X] K (c • F η a)
        rw [Algebra.smul_def, map_mul, hF, hF, ← hscal, ← IsScalarTower.algebraMap_smul A c η,
          map_smul, Algebra.smul_def (A := L), ← mul_assoc, ← map_mul,
          Algebra.smul_def (A := A), Polynomial.algebraMap_eq]
        congr 3
        rw [mul_comm, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]) }
  have hΦ : ∀ η a, algebraMap k[X] K (Φ η a) = Algebra.trace K L (algebraMap A L a * q η) :=
    fun η a => hF η a
  have : IsIntegralClosure A k[X] L := IsIntegralClosure.of_isIntegrallyClosed A k[X] L
  have := IsIntegralClosure.isLocalization k[X] K L A
  have hnd := traceForm_nondegenerate K L
  let b := Module.Free.chooseBasis k[X] A
  let bL := b.localizationLocalization K k[X]⁰ L
  refine ⟨Φ, ⟨(injective_iff_map_eq_zero _).2 fun η hη => hinj η ?_, fun φ => ?_⟩,
    fun a η b => hKinj ?_, fun b => hKinj ?_⟩
  · refine ((Algebra.traceForm K L).toDual hnd).injective (bL.ext fun i => ?_)
    rw [map_zero, LinearMap.zero_apply, LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply,
      Module.Basis.localizationLocalization_apply, mul_comm, ← hΦ, hη, LinearMap.zero_apply,
      map_zero]
  · let ψ : L →ₗ[K] K := bL.constr K fun i => algebraMap k[X] K (φ (b i))
    obtain ⟨x, hx⟩ := ((Algebra.traceForm K L).toDual hnd).surjective ψ
    have hxb : ∀ i, Algebra.trace K L (algebraMap A L (b i) * x) = algebraMap k[X] K (φ (b i)) := by
      intro i
      rw [mul_comm, ← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hnd, hx,
        ← Module.Basis.localizationLocalization_apply K k[X]⁰ L b]
      exact bL.constr_basis K _ i
    have hall : ∀ a, Algebra.trace K L (algebraMap A L a * x) = algebraMap k[X] K (φ a) := by
      intro a
      induction (b.span_eq ▸ Submodule.mem_top : a ∈ Submodule.span k[X] (Set.range b))
        using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hxb i
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, add_mul, map_add, hy, hz, map_add, map_add]
      | smul p y _ hy => rw [hscal, hy, map_smul, smul_eq_mul, map_mul]
    obtain ⟨η, hη⟩ := hsurj x fun a => ⟨φ a, (hall a).symm⟩
    exact ⟨η, LinearMap.ext fun a => hKinj (by rw [hΦ, hη, hall])⟩
  · rw [hΦ, hΦ, map_smul, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_comm b a]
  · rw [hΦ, Derivation.liftKaehlerDifferential_comp_D, hδ, mul_one,
      Algebra.trace_localization k[X] k[X]⁰ (Rₘ := K) (Sₘ := L)]

variable (K L) in
include K L in
omit [CharZero k] in
/-- Up to a non-zero polynomial factor every differential is a multiple of `dt`. -/
theorem exists_smul_eq_smul_dt_of_fractions (η : Ω[A⁄k]) :
    ∃ p : k[X], p ≠ 0 ∧ ∃ a : A, p • η = a • D k A (algebraMap k[X] A X) := by
  obtain ⟨δ, hδ⟩ := exists_derivation_eq_one (k := k) (A := A) (L := L) K
  have : IsIntegralClosure A k[X] L := IsIntegralClosure.of_isIntegrallyClosed A k[X] L
  have := IsIntegralClosure.isLocalization k[X] K L A
  obtain ⟨⟨a, _, p, hp, rfl⟩, hap⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid A k[X]⁰) (δ.liftKaehlerDifferential η)
  refine ⟨p, nonZeroDivisors.ne_zero hp, a, ?_⟩
  have hinj : ∀ η : Ω[A⁄k], δ.liftKaehlerDifferential η = 0 → η = 0 := by
    intro η hη
    by_contra hne
    have hker : LinearMap.ker (LinearMap.toSpanSingleton A Ω[A⁄k] η) ≠ ⊤ := fun e =>
      hne (by simpa using LinearMap.congr_fun (LinearMap.ker_eq_top.1 e) (1 : A))
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hker
    obtain ⟨c, hc, -, hc', -⟩ := exists_notMem_local (K := K) δ hδ P
    exact hc (hle (hc' η hη))
  refine sub_eq_zero.1 (hinj _ ?_)
  rw [map_sub, ← IsScalarTower.algebraMap_smul A p η, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, hδ, Algebra.smul_def, Algebra.smul_def, mul_one,
    mul_comm, hap, sub_self]

end Fractions

attribute [local instance] FractionRing.liftAlgebra in
/-- **Differentials are the forms dual by the trace.** There is a bijection, linear over `A`, of
the differentials with the `k[X]`-linear forms on `A` taking `dt` to the trace. -/
theorem exists_traceForm :
    ∃ Φ : Ω[A⁄k] →ₗ[k] (A →ₗ[k[X]] k[X]), Function.Bijective Φ ∧
      (∀ (a : A) η b, Φ (a • η) b = Φ η (a * b)) ∧
      ∀ b, Φ (D k A (algebraMap k[X] A X)) b = Algebra.trace k[X] A b := by
  have : IsScalarTower k k[X] (FractionRing A) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A (FractionRing A),
      IsScalarTower.algebraMap_apply k[X] A (FractionRing A), ← IsScalarTower.algebraMap_apply k k[X] A]
  have : IsIntegralClosure A k[X] (FractionRing A) :=
    IsIntegralClosure.of_isIntegrallyClosed A k[X] _
  have := IsIntegralClosure.isLocalization k[X] (FractionRing k[X]) (FractionRing A) A
  have : FiniteDimensional (FractionRing k[X]) (FractionRing A) :=
    Module.Finite.of_isLocalization k[X] A k[X]⁰
  have : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective k[X] (FractionRing k[X]))
  exact exists_traceForm_of_fractions (FractionRing k[X]) (FractionRing A)

attribute [local instance] FractionRing.liftAlgebra in
/-- Up to a non-zero polynomial factor every differential is a multiple of `dt`. -/
theorem exists_smul_eq_smul_dt (η : Ω[A⁄k]) :
    ∃ p : k[X], p ≠ 0 ∧ ∃ a : A, p • η = a • D k A (algebraMap k[X] A X) := by
  have : IsScalarTower k k[X] (FractionRing A) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A (FractionRing A),
      IsScalarTower.algebraMap_apply k[X] A (FractionRing A), ← IsScalarTower.algebraMap_apply k k[X] A]
  have : IsIntegralClosure A k[X] (FractionRing A) :=
    IsIntegralClosure.of_isIntegrallyClosed A k[X] _
  have := IsIntegralClosure.isLocalization k[X] (FractionRing k[X]) (FractionRing A) A
  have : FiniteDimensional (FractionRing k[X]) (FractionRing A) :=
    Module.Finite.of_isLocalization k[X] A k[X]⁰
  have : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective k[X] (FractionRing k[X]))
  exact exists_smul_eq_smul_dt_of_fractions (FractionRing k[X]) (FractionRing A) η

/-- A map on differentials that is linear over `A` is determined by its value on `dt`. -/
theorem traceForm_unique {Φ Ψ : Ω[A⁄k] →ₗ[k] (A →ₗ[k[X]] k[X])}
    (hΦ : ∀ (a : A) η b, Φ (a • η) b = Φ η (a * b))
    (hΨ : ∀ (a : A) η b, Ψ (a • η) b = Ψ η (a * b))
    (hdt : Φ (D k A (algebraMap k[X] A X)) = Ψ (D k A (algebraMap k[X] A X))) : Φ = Ψ := by
  refine LinearMap.ext fun η => LinearMap.ext fun b => ?_
  obtain ⟨p, hp, a, ha⟩ := exists_smul_eq_smul_dt (k := k) η
  have e : ∀ F : Ω[A⁄k] →ₗ[k] (A →ₗ[k[X]] k[X]), (∀ (a : A) η b, F (a • η) b = F η (a * b)) →
      p * F η b = F (D k A (algebraMap k[X] A X)) (a * b) := fun F hF => by
    rw [← hF a, ← ha, ← smul_eq_mul, ← map_smul, ← IsScalarTower.algebraMap_smul A p η, hF,
      Algebra.smul_def]
  exact mul_left_cancel₀ hp (by rw [e Φ hΦ, e Ψ hΨ, hdt])

end ClassicalLanglands.DetCohomology.Trace
