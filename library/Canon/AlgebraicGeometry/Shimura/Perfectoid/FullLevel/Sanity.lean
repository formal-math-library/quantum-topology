import Canon.AlgebraicGeometry.Shimura.Perfectoid.FullLevel
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

noncomputable section
open TensorProduct

namespace SiegelModularVariety

/-- Every element of `(ℤ/2)²` is killed by `2`. -/
theorem two_zsmul_zmod_two_sq (x : ZMod 2 × ZMod 2) : ((2 : ℕ) : ℤ) • x = 0 := by
  revert x; decide

/-- Every element of `(ℤ/2)²` is `2^1`-torsion. -/
theorem mem_torsionBy_zmod_two_sq (x : ZMod 2 × ZMod 2) :
    x ∈ AddSubgroup.torsionBy (ZMod 2 × ZMod 2) (((2 : ℕ) : ℤ) ^ 1) := by
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, pow_one]
  exact two_zsmul_zmod_two_sq x

/-- **Model** `ε = 0` over `ℚ[t]`: `(t^ε, t^{1-ε}) = (1, t)`. -/
def tiltedParam : TiltedStrictNbhdParam (Polynomial.X : Polynomial ℚ) :=
  ⟨1, Polynomial.X, one_mul _, Polynomial.not_isUnit_X,
    Ideal.le_radical (Ideal.mem_span_singleton_self _),
    mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero⟩

/-- In `D'_1` for `A[2] = (ℤ/2)²`, `C'_1 = 0 × ℤ/2`, the class of `(0, 1) ∈ C'_1` is zero. -/
theorem tiltedLevelQuotient_mk_zero :
    (QuotientAddGroup.mk (⟨(0, 1), mem_torsionBy_zmod_two_sq _⟩ :
      AddSubgroup.torsionBy (ZMod 2 × ZMod 2) (((2 : ℕ) : ℤ) ^ 1)) :
      TiltedLevelQuotient 2 1 ((⊥ : AddSubgroup (ZMod 2)).prod ⊤)) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  exact ⟨rfl, AddSubgroup.mem_top _⟩

/-- In the same `D'_1`, the class of `(1, 0)` is not zero. -/
theorem tiltedLevelQuotient_mk_ne_zero :
    (QuotientAddGroup.mk (⟨(1, 0), mem_torsionBy_zmod_two_sq _⟩ :
      AddSubgroup.torsionBy (ZMod 2 × ZMod 2) (((2 : ℕ) : ℤ) ^ 1)) :
      TiltedLevelQuotient 2 1 ((⊥ : AddSubgroup (ZMod 2)).prod ⊤)) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  exact fun h => one_ne_zero (AddSubgroup.mem_bot.1 h.1)

/-- When the canonical subgroup is all of `A[2] = (ℤ/2)²` no `D ≅ ℤ/2` meets it trivially: the
fibre of `Y_1 → X` is empty. -/
theorem isEmpty_anticanonicalGammaOneFibre_top :
    IsEmpty (AnticanonicalGammaOneFibre 2 1 1 0 (⊤ : AddSubgroup (ZMod 2 × ZMod 2))) := by
  refine ⟨fun ⟨⟨D, hD⟩, φ⟩ => ?_⟩
  let φ' : ↥D ≃+ (Fin 1 → ZMod (2 ^ 1)) := φ
  have hx := hD.2.2.2 _ (φ'.symm fun _ => 1).2 (AddSubgroup.mem_top _) (two_zsmul_zmod_two_sq _)
  have h : (fun _ : Fin 1 => (1 : ZMod (2 ^ 1))) = 0 := by
    simpa using congrArg φ' (Subtype.ext hx : φ'.symm (fun _ => 1) = 0)
  exact absurd (congrFun h 0) (by decide)

/-- For `C = ℤ/2 × 0` the anticanonical `D = 0 × ℤ/2` carries a `Γ₁(2)`-structure. -/
theorem nonempty_anticanonicalGammaOneFibre :
    Nonempty (AnticanonicalGammaOneFibre 2 1 1 0
      ((⊤ : AddSubgroup (ZMod 2)).prod (⊥ : AddSubgroup (ZMod 2)))) := by
  refine ⟨⟨⟨(⊥ : AddSubgroup (ZMod 2)).prod ⊤, fun x _ => mem_torsionBy_zmod_two_sq x, ⟨?_⟩,
    fun _ _ _ _ => rfl, fun x hx hc _ => ?_⟩, ?_⟩⟩
  · exact
      { toFun := fun x _ => x.1.2
        invFun := fun y => ⟨(0, y 0), AddSubgroup.mem_prod.2
          ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_top _⟩⟩
        left_inv := fun x => Subtype.ext (Prod.ext
          (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 x.2).1).symm rfl)
        right_inv := fun y => funext fun i => by rw [Subsingleton.elim i 0]
        map_add' := fun _ _ => rfl }
  · rw [AddSubgroup.mem_prod, AddSubgroup.mem_bot] at hx hc
    exact Prod.ext hx.1 hc.2
  · exact
      { toFun := fun x _ => x.1.2
        invFun := fun y => ⟨(0, y 0), AddSubgroup.mem_prod.2
          ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_top _⟩⟩
        left_inv := fun x => Subtype.ext (Prod.ext
          (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 x.2).1).symm rfl)
        right_inv := fun y => funext fun i => by rw [Subsingleton.elim i 0]
        map_add' := fun _ _ => rfl }

/-- Over a point with `Ha = 0` (not in `X'(ε)`, `t^ε = 1`) the fibre of `X'_{Γ₁(2)}(ε)` is empty,
although `D'_1 = ℤ/2` (for `A[2] = ℤ/2`, `C' = 0`) carries level structures. -/
theorem isEmpty_tiltedGammaOneFibre_ha_zero :
    IsEmpty (TiltedGammaOneFibre (0 : Polynomial ℚ) tiltedParam 2 1 1
      (⊥ : AddSubgroup (ZMod 2))) := by
  refine ⟨fun x => ?_⟩
  have h : x.1.1 * 0 = 1 := x.1.2
  simp at h

/-- Over an ordinary point (`Ha = 1`) with `C' = A[2] = ℤ/2`, `D'_1 = 0` carries no isomorphism
with `ℤ/2`: the fibre is empty. -/
theorem isEmpty_tiltedGammaOneFibre_top :
    IsEmpty (TiltedGammaOneFibre (1 : Polynomial ℚ) tiltedParam 2 1 1
      (⊤ : AddSubgroup (ZMod 2))) := by
  refine ⟨fun x => ?_⟩
  have hz : ∀ q : TiltedLevelQuotient 2 1 (⊤ : AddSubgroup (ZMod 2)), q = 0 := fun q =>
    QuotientAddGroup.induction_on q fun a => (QuotientAddGroup.eq_zero_iff a).2
      (AddSubgroup.mem_addSubgroupOf.2 (AddSubgroup.mem_top _))
  let φ : TiltedLevelQuotient 2 1 (⊤ : AddSubgroup (ZMod 2)) ≃+ (Fin 1 → ZMod (2 ^ 1)) := x.2
  have h : (fun _ : Fin 1 => (1 : ZMod (2 ^ 1))) = 0 := by
    simpa using congrArg φ (hz (φ.symm fun _ => 1))
  exact absurd (congrFun h 0) (by decide)

/-- Over an ordinary point (`Ha = 1`) with `C' = 0` and `A[2] = ℤ/2`, `D'_1 = ℤ/2` carries a
`Γ₁(2)`-structure: the fibre of `X'_{Γ₁(2)}(ε)` at positive level is nonempty. -/
theorem nonempty_tiltedGammaOneFibre :
    Nonempty (TiltedGammaOneFibre (1 : Polynomial ℚ) tiltedParam 2 1 1
      (⊥ : AddSubgroup (ZMod 2))) := by
  have hmem : ∀ x : ZMod 2, x ∈ AddSubgroup.torsionBy (ZMod 2) (((2 : ℕ) : ℤ) ^ 1) := by
    intro x
    rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, pow_one]
    revert x; decide
  let e₁ : AddSubgroup.torsionBy (ZMod 2) (((2 : ℕ) : ℤ) ^ 1) ≃+ ZMod 2 :=
    { toFun := fun x => x.1
      invFun := fun y => ⟨y, hmem y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e₀ : TiltedLevelQuotient 2 1 (⊥ : AddSubgroup (ZMod 2)) ≃+
      AddSubgroup.torsionBy (ZMod 2) (((2 : ℕ) : ℤ) ^ 1) :=
    QuotientAddGroup.quotientBot.symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq (by simp)) |>.symm
  refine ⟨⟨⟨1, show (1 : Polynomial ℚ) * 1 = 1 from one_mul 1⟩, ?_⟩⟩
  exact e₀.trans (e₁.trans (AddEquiv.funUnique (Fin 1) (ZMod (2 ^ 1))).symm)

/-- The boundary pulled back from the unit ideal is empty. -/
theorem tiltedGammaOneBoundary_top :
    tiltedGammaOneBoundary (RingHom.id ℤ) ⊤ = ∅ := by
  rw [tiltedGammaOneBoundary, Ideal.map_top]
  exact PrimeSpectrum.zeroLocus_empty_of_one_mem (Submodule.mem_top)

/-- Along the identity chart the boundary is Mathlib's `V(2)`. -/
theorem tiltedGammaOneBoundary_id :
    tiltedGammaOneBoundary (RingHom.id ℤ) (Ideal.span {2}) = PrimeSpectrum.zeroLocus {2} := by
  rw [tiltedGammaOneBoundary, Ideal.map_id, PrimeSpectrum.zeroLocus_span]

end SiegelModularVariety

namespace ShimuraVariety

/-- **Model** the point `(2) ∈ Spec ℤ`. -/
def twoPrime : PrimeSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two⟩

/-- **Model** `ℤ ⊆ ℚ`. -/
def intSubring : Subring ℚ := (Int.castRingHom ℚ).range

/-- `tr_{(ℚ × ℚ)/ℚ}` maps `ℤ × ℤ` into `ℤ`. -/
theorem trace_mem_intSubring :
    ∀ b ∈ intSubring.prod intSubring, Algebra.trace ℚ (ℚ × ℚ) b ∈ intSubring := by
  rintro b hb
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := Subring.mem_prod.1 hb
  rw [Algebra.trace_prod_apply, Algebra.trace_self_apply, Algebra.trace_self_apply, ← hm, ← hn]
  exact ⟨m + n, by simp⟩

/-- **Model** the transition functions of a line bundle on two charts of `ℚ`: `g₀₁ = 1/2`,
`g₁₀ = 2`. -/
def cocycle : Fin 2 → Fin 2 → ℚˣ :=
  ![![1, (Units.mk0 2 two_ne_zero)⁻¹], ![Units.mk0 2 two_ne_zero, 1]]

/-- With no boundary the ideal sheaf is the unit ideal. -/
theorem boundaryIdeal_empty : boundaryIdeal (∅ : Set (PrimeSpectrum ℤ)) = ⊤ :=
  PrimeSpectrum.vanishingIdeal_empty

/-- The boundary ideal of the point `(2)` is `(2)`. -/
theorem boundaryIdeal_twoPrime : boundaryIdeal {twoPrime} = Ideal.span {2} :=
  PrimeSpectrum.vanishingIdeal_singleton twoPrime

/-- The boundary ideal is Mathlib's vanishing ideal (of `Z`, not of its complement). -/
theorem boundaryIdeal_eq_vanishingIdeal {A : Type*} [CommRing A] (Z : Set (PrimeSpectrum A)) :
    boundaryIdeal Z = PrimeSpectrum.vanishingIdeal Z := rfl

/-- `1 ∉ I⁺` for the boundary `(2)` of `Spec ℤ`, `A⁺ = ℤ`. -/
theorem one_notMem_integralBoundaryIdeal :
    (1 : (⊤ : Subring ℤ)) ∉ integralBoundaryIdeal ⊤ {twoPrime} := by
  rw [integralBoundaryIdeal, Ideal.mem_comap, boundaryIdeal_twoPrime, Ideal.mem_span_singleton]
  decide

/-- `I⁺` for the boundary `(2)` of `Spec ℤ` is the pullback of `(2)` along `ℤ⁺ ⊆ ℤ`. -/
theorem integralBoundaryIdeal_twoPrime :
    integralBoundaryIdeal ⊤ {twoPrime} =
      Ideal.comap (⊤ : Subring ℤ).subtype (Ideal.span {2}) := by
  rw [integralBoundaryIdeal, boundaryIdeal_twoPrime]

/-- The split cover `ℚ × ℚ → ℚ` with `B⁺ = ℤ × ℤ`: `tr(1) = 2` in `ℤ/3`. -/
theorem integralTraceModPow_prod_one :
    integralTraceModPow intSubring (intSubring.prod intSubring) trace_mem_intSubring 3 1
      (QuotientAddGroup.mk 1) = QuotientAddGroup.mk ⟨2, 2, by simp⟩ := by
  rw [integralTraceModPow, QuotientAddGroup.map_mk]
  refine congrArg _ (Subtype.ext ?_)
  show Algebra.trace ℚ (ℚ × ℚ) 1 = 2
  rw [← map_one (algebraMap ℚ (ℚ × ℚ)), Algebra.trace_algebraMap, Module.finrank_prod,
    Module.finrank_self]
  norm_num

/-- For the trivial cover `ℚ → ℚ` the trace mod `p^n` is Mathlib's induced identity map. -/
theorem integralTraceModPow_self (p n : ℕ) :
    integralTraceModPow (⊤ : Subring ℚ) ⊤ (fun _ _ => Subring.mem_top _) p n =
      QuotientAddGroup.map (Ideal.span {(p : (⊤ : Subring ℚ)) ^ n}).toAddSubgroup
        (Ideal.span {(p : (⊤ : Subring ℚ)) ^ n}).toAddSubgroup (AddMonoidHom.id _)
        (AddSubgroup.comap_id _).ge := by
  refine AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun b => ?_
  rw [integralTraceModPow, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk]
  exact congrArg _ (Subtype.ext (Algebra.trace_self_apply (b : ℚ)))

/-- For free `B` the generic trace of `1` is Mathlib's `tr_{B/A}(1) = [B : A]`. -/
theorem genericTrace_one_eq_algebraMap_trace (A B : Type*) [CommRing A] [IsDomain A]
    [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B] :
    genericTrace A B 1 = algebraMap A (FractionRing A) (Algebra.trace A B 1) := by
  simp only [genericTrace, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    AlgHom.toLinearMap_apply, map_one]
  rw [← map_one (algebraMap (FractionRing A) (FractionRing A ⊗[A] B)), Algebra.trace_algebraMap,
    Module.finrank_baseChange, ← map_one (algebraMap A B), Algebra.trace_algebraMap, map_nsmul,
    map_one]

/-- The split degree-2 cover `ℤ × ℤ` of `ℤ`: `tr(1) = 2`. -/
theorem genericTrace_prod_one : genericTrace ℤ (ℤ × ℤ) 1 = 2 := by
  rw [genericTrace_one_eq_algebraMap_trace, ← map_one (algebraMap ℤ (ℤ × ℤ)),
    Algebra.trace_algebraMap, Module.finrank_prod, Module.finrank_self]
  norm_num

/-- For `A`, `B` integrally closed domains, `B` finite and torsion-free over `A`, the generic trace
is Mathlib's `Algebra.intTrace` (the trace of `Frac B / Frac A` restricted to `B`), read in
`Frac A`: `K ⊗_A B` is `Frac B`. -/
theorem genericTrace_eq_algebraMap_intTrace (A B : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra A B]
    [Module.Finite A B] [Module.IsTorsionFree A B] (b : B) :
    genericTrace A B b = algebraMap A (FractionRing A) (Algebra.intTrace A B b) := by
  let := FractionRing.liftAlgebra A (FractionRing B)
  have : IsIntegralClosure B A (FractionRing B) :=
    IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic (FractionRing A) (FractionRing B) :=
    isAlgebraic_of_isFractionRing A B ..
  have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (FractionRing B) :=
    IsIntegralClosure.isLocalization _ (FractionRing A) _ _
  have : Algebra.IsPushout A B (FractionRing A) (FractionRing B) :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors A) _ _ _
  have : Algebra.IsPushout A (FractionRing A) B (FractionRing B) := this.symm
  have e : algebraMap B (FractionRing B) b =
      Algebra.IsPushout.equiv A (FractionRing A) B (FractionRing B) (1 ⊗ₜ b) := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rw [Algebra.algebraMap_intTrace_fractionRing, e, Algebra.trace_eq_of_algEquiv]
  rfl

/-- `(1, 2)` glues to a section of weight `1` (`1 = ½ · 2`, `2 = 2 · 1`). -/
theorem mem_pAdicAutomorphicForms_one :
    (![1, 2] : Fin 2 → ℚ) ∈ pAdicAutomorphicForms (C := ℚ) (R := fun _ => ℚ)
      (R₂ := fun _ _ => ℚ) (fun _ _ => AlgHom.id ℚ ℚ) (fun _ _ => AlgHom.id ℚ ℚ) cocycle 1 := by
  simp only [pAdicAutomorphicForms, Submodule.mem_iInf, LinearMap.mem_ker, Fin.forall_fin_two]
  simp [cocycle]

/-- `(1, 2)` is not a section of weight `0` (the weight enters through `g^k`). -/
theorem notMem_pAdicAutomorphicForms_zero :
    (![1, 2] : Fin 2 → ℚ) ∉ pAdicAutomorphicForms (C := ℚ) (R := fun _ => ℚ)
      (R₂ := fun _ _ => ℚ) (fun _ _ => AlgHom.id ℚ ℚ) (fun _ _ => AlgHom.id ℚ ℚ) cocycle 0 := by
  simp only [pAdicAutomorphicForms, Submodule.mem_iInf, LinearMap.mem_ker, Fin.forall_fin_two]
  norm_num [cocycle]

/-- A section over `U` extending to `U_1` (but only as `0` to `U_0`) is overconvergent. -/
theorem overconvergentForms_eq_top :
    overconvergentForms (C := ℚ) (N := fun _ => ℚ)
      (fun n => if n = 0 then 0 else LinearMap.id) = ⊤ :=
  eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 1 ⟨x, rfl⟩

/-- If no strict neighbourhood carries a nonzero restriction, nothing is overconvergent. -/
theorem overconvergentForms_zero :
    overconvergentForms (C := ℚ) (N := fun _ => ℚ) (fun _ => (0 : ℚ →ₗ[ℚ] ℚ)) = ⊥ := by
  simp [overconvergentForms]

end ShimuraVariety
