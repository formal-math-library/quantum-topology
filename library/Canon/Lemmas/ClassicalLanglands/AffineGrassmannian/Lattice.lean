/-
Lattices between two powers of a parameter and their quotients.
-/
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Admissible
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Parameter
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.LatticeQuotient
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Bounded lattices

Let `f` be a regular element of `S` and `K = S[1/f]`. Every lattice in `Kⁿ` lies in some band
`fᴺ Sⁿ ⊆ Λ ⊆ f⁻ᴺ Sⁿ`. When `f` is a parameter over `R`, a submodule in the band is a lattice
exactly when its quotient in the upper bound is projective over `R`. The converse uses the
resolution `0 → S ⊗ Q → S ⊗ Q → Q → 0` by `f ⊗ 1 - 1 ⊗ f`, which is exact as `f` is nilpotent
on `Q` and regular on `S ⊗ Q`.

## Main definitions

* `HopfAlgebra.upperBound`, `HopfAlgebra.InBand`: the band.
* `HopfAlgebra.BandQuotient`: the quotient of a submodule in its upper bound.

## Main results

* `HopfAlgebra.IsFrameLattice.exists_inBand`: every lattice lies in a band.
* `HopfAlgebra.IsFrameLattice.projective_bandQuotient`: the quotient is projective over `R`.
* `HopfAlgebra.isFrameLattice_of_projective_bandQuotient`: conversely.
-/

noncomputable section

open TensorProduct Matrix

namespace HopfAlgebra

variable {S : Type*} [CommRing S] {K : Type*} [CommRing K] [Algebra S K] (f : S) {n : ℕ}

variable (K n) in
/-- The upper bound `f⁻ᴺ Sⁿ` of a band. -/
def upperBound (N : ℕ) : Submodule S (Fin n → K) where
  carrier := {w | ∀ i, algebraMap S K (f ^ N) * w i ∈ (algebraMap S K).range}
  add_mem' ha hb i := by rw [Pi.add_apply, mul_add]; exact add_mem (ha i) (hb i)
  zero_mem' i := by rw [Pi.zero_apply, mul_zero]; exact zero_mem _
  smul_mem' s w hw i := by
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm]
    exact mul_mem ⟨s, rfl⟩ (hw i)

/-- Membership in the upper bound. -/
theorem mem_upperBound {N : ℕ} {w : Fin n → K} :
    w ∈ upperBound K f n N ↔ ∀ i, algebraMap S K (f ^ N) * w i ∈ (algebraMap S K).range :=
  Iff.rfl

/-- A submodule **lies in the band** `fᴺ Sⁿ ⊆ Λ ⊆ f⁻ᴺ Sⁿ`. -/
structure InBand (N : ℕ) (Λ : Submodule S (Fin n → K)) : Prop where
  /-- The lower bound. -/
  lower : ∀ s : Fin n → S, (fun i ↦ algebraMap S K (f ^ N * s i)) ∈ Λ
  /-- The upper bound. -/
  upper : Λ ≤ upperBound K f n N

variable [IsLocalization.Away f K]

include f in
/-- Finitely many elements of `K` have a common denominator. -/
theorem exists_pow_mul_mem_range {ι : Type*} [Finite ι] (x : ι → K) :
    ∃ N : ℕ, ∀ i, algebraMap S K (f ^ N) * x i ∈ (algebraMap S K).range := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ i, ∃ N : ℕ, algebraMap S K (f ^ N) * x i ∈ (algebraMap S K).range := fun i ↦ by
    obtain ⟨⟨s, ⟨_, N, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) (x i)
    exact ⟨N, s, by rw [mul_comm]; exact hs.symm⟩
  choose M hM using h1
  refine ⟨Finset.univ.sum M, fun i ↦ ?_⟩
  obtain ⟨e, he⟩ : ∃ e, Finset.univ.sum M = M i + e :=
    ⟨Finset.univ.sum M - M i, (Nat.add_sub_cancel'
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (M j)) (Finset.mem_univ i))).symm⟩
  rw [he, pow_add, mul_comm (f ^ M i), map_mul, mul_assoc]
  exact mul_mem ⟨f ^ e, rfl⟩ (hM i)

/-- **Every lattice lies in a band.** -/
theorem IsFrameLattice.exists_inBand {Λ : Submodule S (Fin n → K)} (hΛ : IsFrameLattice Λ) :
    ∃ N, InBand f N Λ := by
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := hΛ
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_range f
    (Sum.elim (fun p : Fin m × Fin n ↦ v p.1 p.2) fun p : Fin m × Fin n ↦ φ p.1 p.2)
  have hexp : ∀ w, w = ∑ a, (φ a ⬝ᵥ w) • v a := fun w ↦ by
    conv_lhs => rw [← Matrix.one_mulVec w, ← hres, Matrix.sum_mulVec]
    simp [Matrix.vecMulVec_mulVec]
  refine ⟨N, fun s ↦ ?_, fun w hw i ↦ ?_⟩
  · rw [hexp fun i ↦ algebraMap S K (f ^ N * s i)]
    refine sum_mem fun a _ ↦ ?_
    obtain ⟨r, hr⟩ : φ a ⬝ᵥ (fun i ↦ algebraMap S K (f ^ N * s i)) ∈ (algebraMap S K).range := by
      refine sum_mem fun i _ ↦ ?_
      dsimp only
      rw [map_mul, mul_left_comm, ← mul_assoc]
      exact mul_mem (hN (Sum.inr (a, i))) ⟨_, rfl⟩
    rw [← hr, algebraMap_smul]
    exact Λ.smul_mem r (hv a)
  · rw [hexp w, Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun a _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_mem (hφ a w hw) (hN (Sum.inl (a, i)))

variable (K n) in
/-- The isomorphism `Sⁿ ≅ f⁻ᴺ Sⁿ` of modules is division by `fᴺ`. -/
def divPow (N : ℕ) : (Fin n → S) →ₗ[S] Fin n → K where
  toFun s i := IsLocalization.mk' K (s i) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)
  map_add' s t := funext fun i ↦ by
    refine (IsLocalization.mk'_eq_iff_eq_mul).mpr ?_
    rw [Pi.add_apply, Pi.add_apply, map_add, add_mul, IsLocalization.mk'_spec,
      IsLocalization.mk'_spec]
  map_smul' r s := funext fun i ↦ by
    refine (IsLocalization.mk'_eq_iff_eq_mul).mpr ?_
    rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      Algebra.smul_def r (IsLocalization.mk' K (s i) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)),
      mul_assoc, IsLocalization.mk'_spec]

/-- Division by `fᴺ`, times `fᴺ`. -/
theorem pow_mul_divPow (N : ℕ) (s : Fin n → S) (i : Fin n) :
    algebraMap S K (f ^ N) * divPow K f n N s i = algebraMap S K (s i) := by
  rw [mul_comm]
  exact IsLocalization.mk'_spec K (s i) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)

/-- The powers of `f` are units in `K`. -/
theorem isUnit_algebraMap_pow (N : ℕ) : IsUnit (algebraMap S K (f ^ N)) := by
  rw [map_pow]
  exact (IsLocalization.Away.algebraMap_isUnit f).pow N

/-- Division by `fᴺ` has image the upper bound. -/
theorem range_divPow (N : ℕ) : LinearMap.range (divPow K f n N) = upperBound K f n N := by
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨s, rfl⟩ i
    exact ⟨s i, (pow_mul_divPow f N s i).symm⟩
  · choose s hs using hw
    exact ⟨s, funext fun i ↦
      (isUnit_algebraMap_pow f N).mul_left_cancel ((pow_mul_divPow f N s i).trans (hs i))⟩

/-- The quotient of a submodule in the upper bound of a band. -/
abbrev BandQuotient (N : ℕ) (Λ : Submodule S (Fin n → K)) :=
  upperBound K f n N ⧸ Λ.comap (upperBound K f n N).subtype

variable [FaithfulSMul S K]

/-- The element of `S` with a given image in `K`. -/
def ofRange : LinearMap.range (Algebra.linearMap S K) →ₗ[S] S :=
  (LinearEquiv.ofInjective (Algebra.linearMap S K)
    (FaithfulSMul.algebraMap_injective S K)).symm.toLinearMap

/-- The element of `S` with a given image has that image. -/
theorem algebraMap_ofRange (x : LinearMap.range (Algebra.linearMap S K)) :
    algebraMap S K (ofRange x) = x :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (Algebra.linearMap S K)
      (FaithfulSMul.algebraMap_injective S K)).apply_symm_apply x)

variable (K n) in
/-- The numerators of the upper bound. -/
def numerator (N : ℕ) : upperBound K f n N →ₗ[S] Fin n → S :=
  LinearMap.pi fun i ↦ ofRange ∘ₗ
    ((algebraMap S K (f ^ N) • LinearMap.proj i : (Fin n → K) →ₗ[S] K) ∘ₗ
      (upperBound K f n N).subtype).codRestrict (LinearMap.range (Algebra.linearMap S K))
        fun w ↦ by simpa [LinearMap.mem_range] using w.2 i

omit [IsLocalization.Away f K] in
/-- The numerator of an element of the upper bound. -/
theorem algebraMap_numerator (N : ℕ) (w : upperBound K f n N) (i : Fin n) :
    algebraMap S K (numerator K f n N w i) = algebraMap S K (f ^ N) * (w : Fin n → K) i :=
  algebraMap_ofRange _

variable {R : Type*} [CommRing R] [Algebra R S] [Algebra R K] [IsScalarTower R S K] {f}
  (hf : Algebra.IsParameter R f)

include hf

/-- **The quotient of a lattice in a band is finite projective over the base**: it is a direct
summand of finitely many copies of `S ⧸ (f²ᴺ)`. -/
theorem IsFrameLattice.projective_bandQuotient {N : ℕ} {Λ : Submodule S (Fin n → K)}
    (hΛ : IsFrameLattice Λ) (hN : InBand f N Λ) :
    Module.Projective R (BandQuotient f N Λ) ∧ Module.Finite R (BandQuotient f N Λ) := by
  classical
  obtain ⟨m, v, φ, hv, hφ, hres⟩ := hΛ
  have hexp : ∀ w, w = ∑ a, (φ a ⬝ᵥ w) • v a := fun w ↦ by
    conv_lhs => rw [← Matrix.one_mulVec w, ← hres, Matrix.sum_mulVec]
    simp [Matrix.vecMulVec_mulVec]
  set U := upperBound K f n N
  let I := Ideal.span {f ^ (2 * N)}
  have hscale : ∀ (w : U) (a : Fin m), φ a ⬝ᵥ (algebraMap S K (f ^ (2 * N)) • (w : Fin n → K)) ∈
      LinearMap.range (Algebra.linearMap S K) := fun w a ↦ by
    choose s hs using w.2
    have : algebraMap S K (f ^ (2 * N)) • (w : Fin n → K) =
        fun i ↦ algebraMap S K (f ^ N * s i) := funext fun i ↦ by
      rw [Pi.smul_apply, smul_eq_mul, two_mul, pow_add, map_mul, mul_assoc, ← hs i, ← map_mul]
    rw [this]
    exact hφ a _ (hN.lower s)
  -- towards the copies of the truncated ring
  let α₀ : U →ₗ[S] Fin m → S := LinearMap.pi fun a ↦ ofRange ∘ₗ
    ({ toFun := fun w : U ↦ φ a ⬝ᵥ (algebraMap S K (f ^ (2 * N)) • (w : Fin n → K))
       map_add' := fun w w' ↦ by simp [smul_add, dotProduct_add]
       map_smul' := fun s w ↦ by
         rw [RingHom.id_apply, Submodule.coe_smul, smul_comm, dotProduct_smul] } :
      U →ₗ[S] K).codRestrict _ (hscale · a)
  have hα₀ : ∀ w a, algebraMap S K (α₀ w a) =
      φ a ⬝ᵥ (algebraMap S K (f ^ (2 * N)) • (w : Fin n → K)) := fun w a ↦ algebraMap_ofRange _
  let α : BandQuotient f N Λ →ₗ[R] Fin m → S ⧸ I :=
    (Submodule.liftQ _ ((Submodule.mkQ I).compLeft (Fin m) ∘ₗ α₀) fun w hw ↦ by
      refine LinearMap.mem_ker.mpr (funext fun a ↦ (Submodule.Quotient.mk_eq_zero I).mpr ?_)
      obtain ⟨s, hs⟩ := hφ a _ hw
      refine Ideal.mem_span_singleton'.mpr ⟨s, FaithfulSMul.algebraMap_injective S K ?_⟩
      rw [map_mul, hα₀, dotProduct_smul, smul_eq_mul, mul_comm, hs]
      rfl).restrictScalars R
  -- back, by the truncation of the common multiple
  let π : upperBound K f n (3 * N) →ₗ[R] upperBound K f n N :=
    LinearMap.codRestrict ((upperBound K f n N).restrictScalars R)
      ((upperBound K f n (3 * N)).subtype.restrictScalars R -
        ((divPow K f n (3 * N)).restrictScalars R ∘ₗ (hf.truncation (2 * N)).compLeft (Fin n) ∘ₗ
          (numerator K f n (3 * N)).restrictScalars R))
      fun w i ↦ by
        have hnum := algebraMap_numerator f (3 * N) w i
        obtain ⟨q, hq⟩ := hf.exists_truncation_add (2 * N) (numerator K f n (3 * N) w i)
        refine ⟨q, (isUnit_algebraMap_pow f (2 * N)).mul_left_cancel ?_⟩
        rw [← map_mul, ← mul_assoc (algebraMap S K _), ← map_mul, ← pow_add,
          show 2 * N + N = 3 * N by ring,
          show f ^ (2 * N) * q = numerator K f n (3 * N) w i -
            hf.truncation (2 * N) (numerator K f n (3 * N) w i) by linear_combination -hq,
          map_sub, hnum]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          Pi.sub_apply, mul_sub, pow_mul_divPow]
        rfl
  have hle : ∀ {x}, x ∈ upperBound K f n N → x ∈ upperBound K f n (3 * N) := fun {x} hx i ↦ by
    obtain ⟨s, hs⟩ := hx i
    exact ⟨f ^ (2 * N) * s, by
      rw [map_mul, hs, ← mul_assoc, ← map_mul, ← pow_add]; ring_nf⟩
  have hπ : ∀ (w : upperBound K f n (3 * N)) (hw : (w : Fin n → K) ∈ U), π w = ⟨w, hw⟩ :=
    fun w hw ↦ Subtype.ext (by
      have hzero : ∀ i, hf.truncation (2 * N) (numerator K f n (3 * N) w i) = 0 := fun i ↦ by
        obtain ⟨s, hs⟩ := hw i
        rw [show numerator K f n (3 * N) w i = f ^ (2 * N) * s from
          FaithfulSMul.algebraMap_injective S K (by
            rw [map_mul, hs, algebraMap_numerator f (3 * N) w i,
              ← mul_assoc, ← map_mul, ← pow_add]
            ring_nf)]
        exact hf.truncation_pow_mul s
      show (w : Fin n → K) - divPow K f n (3 * N)
        (fun i ↦ hf.truncation (2 * N) (numerator K f n (3 * N) w i)) = w
      rw [show (fun i ↦ hf.truncation (2 * N) (numerator K f n (3 * N) w i)) = 0 from funext hzero,
        map_zero, sub_zero])
  have hv3 : ∀ a (s : S), (IsLocalization.mk' K s
      (⟨f ^ (2 * N), 2 * N, rfl⟩ : Submonoid.powers f)) • v a ∈ upperBound K f n (3 * N) :=
    fun a s i ↦ by
      obtain ⟨r, hr⟩ := hN.upper (hv a) i
      refine ⟨s * r, ?_⟩
      rw [map_mul, hr, Pi.smul_apply, smul_eq_mul,
        ← IsLocalization.mk'_spec K s (⟨f ^ (2 * N), 2 * N, rfl⟩ : Submonoid.powers f),
        show f ^ (3 * N) = f ^ (2 * N) * f ^ N by ring, map_mul]
      ring
  let β₀ : Fin m → S →ₗ[S] upperBound K f n (3 * N) := fun a ↦
    LinearMap.codRestrict _
      (((LinearMap.lsmul K (Fin n → K)).flip (v a)).restrictScalars S ∘ₗ
        ({ toFun := fun s ↦ IsLocalization.mk' K s (⟨f ^ (2 * N), 2 * N, rfl⟩ : Submonoid.powers f)
           map_add' := fun s t ↦ by
             refine (IsLocalization.mk'_eq_iff_eq_mul).mpr ?_
             rw [map_add, add_mul, IsLocalization.mk'_spec, IsLocalization.mk'_spec]
           map_smul' := fun r s ↦ by
             refine (IsLocalization.mk'_eq_iff_eq_mul).mpr ?_
             rw [RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def r (IsLocalization.mk' K s
               (⟨f ^ (2 * N), 2 * N, rfl⟩ : Submonoid.powers f)), mul_assoc,
               IsLocalization.mk'_spec] } : S →ₗ[S] K))
      (hv3 a)
  let β₁ : Fin m → (S ⧸ I) →ₗ[R] BandQuotient f N Λ := fun a ↦
    Submodule.liftQ (I.restrictScalars R)
      ((Submodule.mkQ (Λ.comap U.subtype)).restrictScalars R ∘ₗ π ∘ₗ (β₀ a).restrictScalars R)
      (fun s hs ↦ by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hs
        have hval : ((β₀ a (r * f ^ (2 * N))) : Fin n → K) = r • v a := by
          show IsLocalization.mk' K (r * f ^ (2 * N)) _ • v a = r • v a
          rw [show IsLocalization.mk' K (r * f ^ (2 * N))
            (⟨f ^ (2 * N), 2 * N, rfl⟩ : Submonoid.powers f) = algebraMap S K r from
              IsLocalization.mk'_eq_iff_eq_mul.mpr (map_mul _ _ _), algebraMap_smul]
        have hmem : ((β₀ a (r * f ^ (2 * N))) : Fin n → K) ∈ Λ := hval ▸ Λ.smul_mem r (hv a)
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
          LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
          hπ _ (hN.upper hmem)]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hmem) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv R I).symm.toLinearMap
  let β : (Fin m → S ⧸ I) →ₗ[R] BandQuotient f N Λ := ∑ a, β₁ a ∘ₗ LinearMap.proj a
  have hβα : β ∘ₗ α = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
    have hsum : (∑ a, ((β₀ a (α₀ w a)) : Fin n → K)) = (w : Fin n → K) := by
      conv_rhs => rw [hexp (w : Fin n → K)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      show IsLocalization.mk' K (α₀ w a)
        (⟨f ^ (2 * N), 2 * N, rfl⟩ : Submonoid.powers f) • v a = _
      congr 1
      refine IsLocalization.mk'_eq_iff_eq_mul.mpr ?_
      rw [hα₀, dotProduct_smul, smul_eq_mul, mul_comm]
    calc β (α (Submodule.mkQ _ w))
        = ∑ a, Submodule.mkQ (Λ.comap U.subtype) (π (β₀ a (α₀ w a))) := by
          simp only [β, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
          rfl
      _ = Submodule.mkQ (Λ.comap U.subtype) (π ⟨w, hle w.2⟩) := by
          rw [← map_sum, ← map_sum,
            show ∑ a, β₀ a (α₀ w a) = ⟨w, hle w.2⟩ from Subtype.ext (by
              rw [Submodule.coe_sum]; exact hsum)]
      _ = _ := by rw [hπ ⟨w, hle w.2⟩ w.2]; rfl
  have := hf.projective_quotient (2 * N)
  have := hf.finite_quotient (2 * N)
  have : Module.Projective R (Fin m → S ⧸ I) :=
    .of_equiv (DirectSum.linearEquivFunOnFintype R (Fin m) fun _ ↦ S ⧸ I)
  exact ⟨Module.Projective.of_split α β hβα,
    Module.Finite.of_surjective β fun x ↦ ⟨α x, LinearMap.congr_fun hβα x⟩⟩

/-- The upper bound is finite projective, and so is the kernel of the band quotient when this is
projective over the base. -/
theorem projective_comap_of_projective_bandQuotient {N : ℕ} {Λ : Submodule S (Fin n → K)}
    (hN : InBand f N Λ) [Module.Projective R (BandQuotient f N Λ)]
    [Module.Finite R (BandQuotient f N Λ)] :
    Module.Projective S (Λ.comap (upperBound K f n N).subtype) ∧
      Module.Finite S (Λ.comap (upperBound K f n N).subtype) := by
  let e : (Fin n → S) ≃ₗ[S] upperBound K f n N :=
    LinearEquiv.ofInjective (divPow K f n N) (fun s t h ↦ funext fun i ↦
      FaithfulSMul.algebraMap_injective S K
        (by rw [← pow_mul_divPow f N s i, h, pow_mul_divPow])) ≪≫ₗ
      LinearEquiv.ofEq _ _ (range_divPow f N)
  have : Module.Projective S (upperBound K f n N) := .of_equiv e
  have : Module.Finite S (upperBound K f n N) := .equiv e
  set Q := BandQuotient f N Λ
  have hkill : ∀ q : Q, f ^ (2 * N) • q = 0 := fun q ↦ by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← map_smul]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    choose s hs using w.2
    show f ^ (2 * N) • (w : Fin n → K) ∈ Λ
    rw [show f ^ (2 * N) • (w : Fin n → K) = fun i ↦ algebraMap S K (f ^ N * s i) from
      funext fun i ↦ by
        rw [Pi.smul_apply, Algebra.smul_def, two_mul, pow_add, map_mul, mul_assoc, ← hs i,
          ← map_mul]]
    exact hN.lower s
  let g : Q →ₗ[R] Q := DistribSMul.toLinearMap R Q f
  have hinj : Function.Injective (BeilinsonDrinfeldGrassmannian.shiftSub f g) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    have hreg : ∀ z : S ⊗[R] Q, f • z = 0 → z = 0 := fun z hz ↦ by
      have hinj : Function.Injective ((LinearMap.mulLeft R f).rTensor Q) :=
        Module.Flat.rTensor_preserves_injective_linearMap _ fun a b h ↦
          sub_eq_zero.mp (hf.regular _ (by
            rw [mul_sub, sub_eq_zero]; exact h))
      refine hinj (?_ : (LinearMap.mulLeft R f).rTensor Q z = (LinearMap.mulLeft R f).rTensor Q 0)
      rw [map_zero, ← hz]
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a q => simp [TensorProduct.smul_tmul']
      | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    have hpow : ∀ j : ℕ, f ^ j • z = ((g ^ j).baseChange S) z := fun j ↦ by
      induction j with
      | zero => simp [Module.End.one_eq_id, LinearMap.baseChange_id]
      | succ j ih =>
        have hz' : f • z = g.baseChange S z := by
          simpa [BeilinsonDrinfeldGrassmannian.shiftSub, sub_eq_zero] using hz
        rw [pow_succ, mul_smul, hz', ← map_smul, pow_succ', Module.End.mul_eq_comp,
          LinearMap.baseChange_comp, LinearMap.comp_apply, ih]
    have hg : ∀ (j : ℕ) (q : Q), (g ^ j) q = f ^ j • q := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih => intro q; rw [pow_succ, Module.End.mul_apply, ih, pow_succ, mul_smul]; rfl
    have hzero : f ^ (2 * N) • z = 0 := by
      rw [hpow, show g ^ (2 * N) = 0 from LinearMap.ext fun q ↦ by rw [hg, hkill]; rfl,
        LinearMap.baseChange_zero]
      rfl
    have : ∀ j : ℕ, f ^ j • z = 0 → z = 0 := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih => intro h; rw [pow_succ', mul_smul] at h; exact ih (hreg _ h)
    exact this _ hzero
  let μ := LinearMap.liftBaseChange S (LinearMap.id : Q →ₗ[R] Q)
  have hμ : Function.Surjective μ := fun q => ⟨1 ⊗ₜ q, by simp [μ]⟩
  have hrange : LinearMap.range (BeilinsonDrinfeldGrassmannian.shiftSub f g) = LinearMap.ker μ :=
    BeilinsonDrinfeldGrassmannian.range_shiftSub f (f ^ (2 * N))
      (fun s ↦ by
        obtain ⟨q, hq⟩ := hf.exists_truncation_add (2 * N) s
        refine ⟨∑ j : Fin (2 * N), Polynomial.C (hf.coeffs (2 * N) s j) * Polynomial.X ^ (j : ℕ),
          q, ?_⟩
        conv_lhs => rw [hq]
        simp [Algebra.IsParameter.truncation, Algebra.IsParameter.taylor_apply,
          Algebra.smul_def])
      (Polynomial.X ^ (2 * N)) (by simp) hkill
  let eK : S ⊗[R] Q ≃ₗ[S] LinearMap.ker μ :=
    LinearEquiv.ofInjective _ hinj ≪≫ₗ LinearEquiv.ofEq _ _ hrange
  have : Module.Projective S (LinearMap.ker μ) := .of_equiv eK
  have : Module.Finite S (LinearMap.ker μ) := .equiv eK
  set π := Submodule.mkQ (Λ.comap (upperBound K f n N).subtype)
  obtain ⟨i, r, hir⟩ := BeilinsonDrinfeldGrassmannian.schanuel_ker μ hμ π
    (Submodule.mkQ_surjective _)
  have h1 : Module.Projective S (LinearMap.ker π) := Module.Projective.of_split i r hir
  have h2 : Module.Finite S (LinearMap.ker π) :=
    Module.Finite.of_surjective r fun x ↦ ⟨i x, LinearMap.congr_fun hir x⟩
  rw [Submodule.ker_mkQ] at h1 h2
  exact ⟨h1, h2⟩

/-- **A submodule in a band with projective quotient over the base is a lattice.** -/
theorem isFrameLattice_of_projective_bandQuotient {N : ℕ} {Λ : Submodule S (Fin n → K)}
    (hN : InBand f N Λ) [Module.Projective R (BandQuotient f N Λ)]
    [Module.Finite R (BandQuotient f N Λ)] : IsFrameLattice Λ := by
  classical
  obtain ⟨hp, hfin⟩ := projective_comap_of_projective_bandQuotient hf hN
  let e : Λ.comap (upperBound K f n N).subtype ≃ₗ[S] Λ :=
    Submodule.comapSubtypeEquivOfLe hN.upper
  have : Module.Projective S Λ := .of_equiv e
  have : Module.Finite S Λ := .equiv e
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' S Λ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  -- the dual basis, extended to covectors on `Kⁿ`
  let E : Fin n → Λ := fun i ↦
    ⟨fun l ↦ algebraMap S K (f ^ N * (Pi.single i 1 : Fin n → S) l), hN.lower _⟩
  let v : Fin m → Fin n → K := fun a ↦ (p (Pi.single a 1) : Fin n → K)
  let φ : Fin m → Fin n → K := fun a i ↦
    IsLocalization.mk' K (s (E i) a) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)
  have hφw : ∀ (a : Fin m) (w : Λ), φ a ⬝ᵥ (w : Fin n → K) = algebraMap S K (s w a) := by
    intro a w
    choose r hr using hN.upper w.2
    have hwE : f ^ (2 * N) • w = ∑ i, r i • E i := Subtype.ext (funext fun l ↦ by
      simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, E]
      simp only [Algebra.smul_def, ← map_mul]
      rw [← map_sum, Finset.sum_eq_single l (fun i _ hi ↦ by simp [Pi.single_eq_of_ne' hi])
        (by simp), Pi.single_eq_same, mul_one, two_mul, pow_add, map_mul, mul_assoc, ← hr l,
        ← map_mul, mul_comm])
    refine (isUnit_algebraMap_pow f (2 * N)).mul_left_cancel ?_
    rw [← map_mul, ← smul_eq_mul (f ^ (2 * N)), ← Pi.smul_apply, ← map_smul, hwE, map_sum,
      Finset.sum_apply, map_sum, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, ← IsLocalization.mk'_spec K (s (E i) a)
      (⟨f ^ N, N, rfl⟩ : Submonoid.powers f), hr i]
    simp only [φ, two_mul, pow_add, map_mul]
    ring
  refine ⟨m, v, φ, fun a ↦ (p (Pi.single a 1)).2,
    fun a w hw ↦ ⟨_, (hφw a ⟨w, hw⟩).symm⟩, ?_⟩
  ext l i
  refine (isUnit_algebraMap_pow f N).mul_left_cancel ?_
  have hE : E i = ∑ a, s (E i) a • p (Pi.single a 1) := by
    conv_lhs => rw [← LinearMap.id_apply (R := S) (E i), ← hs, LinearMap.comp_apply,
      pi_eq_sum_univ (s (E i)), map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul]
    congr 2
    exact funext fun b ↦ by simp [Pi.single_apply, eq_comm]
  have hl := congrArg (fun x : Λ ↦ (x : Fin n → K) l) hE
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, E] at hl
  simp only [Algebra.smul_def] at hl
  rw [Matrix.sum_apply, Finset.mul_sum]
  simp only [Matrix.vecMulVec_apply, φ, v]
  calc ∑ a, algebraMap S K (f ^ N) * ((p (Pi.single a 1) : Fin n → K) l *
        IsLocalization.mk' K (s (E i) a) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f))
      = ∑ a, algebraMap S K (s (E i) a) * (p (Pi.single a 1) : Fin n → K) l := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← IsLocalization.mk'_spec K (s (E i) a) (⟨f ^ N, N, rfl⟩ : Submonoid.powers f)]
        ring
    _ = _ := by
        rw [← hl, Matrix.one_apply, Pi.single_apply, map_mul]
        split_ifs <;> simp

end HopfAlgebra

end
