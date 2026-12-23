import Canon.AlgebraicGeometry.FarguesFontaine.Basic
import Mathlib.Data.Real.Pointwise
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Semicontinuity.Basic

universe u

open CategoryTheory Limits Opposite

open scoped Pointwise

namespace FarguesFontaine

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {ϖ : O}

/-- `Y_(0,∞)` is empty when `ϖ = 0`: `p[0] = 0` vanishes at every point.
Catalogue: nt-con-the-space-y-0. -/
theorem Y.isEmpty_of_zero : IsEmpty (Y p (0 : O)) := by
  refine ⟨fun x => x.2.2.2 ?_⟩
  let _ : ValuativeRel (WittVector p O) := x.1
  have h0 : (p : WittVector p O) * WittVector.teichmuller p 0 = 0 := by
    rw [WittVector.teichmuller_zero, mul_zero]
  exact (congrArg (· ≤ᵥ (0 : WittVector p O)) h0).mpr ValuativeRel.vle_rfl

/-- At every point of `Y_(0,∞)`, `|p| < 1` and `|[ϖ]| < 1` (both are topologically nilpotent).
Catalogue: nt-con-the-space-y-0. -/
theorem Y.not_one_vle (x : Y p ϖ) :
    ¬ x.1.vle 1 (p : WittVector p O) ∧ ¬ x.1.vle 1 (WittVector.teichmuller p ϖ) := by
  let _ : ValuativeRel (WittVector p O) := x.1
  let _ : TopologicalSpace (WittVector p O) := (idealOfDefinition p ϖ).adicTopology
  have hU : {a : WittVector p O | ¬ x.1.vle 1 a} ∈ nhds (0 : WittVector p O) :=
    (x.2.1 1).mem_nhds x.1.not_vle_one_zero
  obtain ⟨n, -, hn⟩ := (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_iff.1 hU
  have key : ∀ a ∈ idealOfDefinition p ϖ, ¬ x.1.vle 1 a := fun a ha h => by
    have h' := ValuativeRel.pow_vle_pow h n
    rw [one_pow] at h'
    exact hn (Ideal.pow_mem_pow ha n) h'
  exact ⟨key _ (Ideal.subset_span (Set.mem_insert _ _)),
    key _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))⟩

omit [CommRing O] in
theorem frobenius_teichmuller {R : Type u} [CommRing R] [CharP R p] (a : R) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p a ^ p := by
  rw [WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def, map_pow]

/-- `φ` pulls back `|[ϖ]ⁿ| ≤ |pᵐ|` to `|[ϖ]^{pn}| ≤ |pᵐ|`: it raises `[ϖ]` to the `p`-th power
and fixes `p`.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
theorem Y.frobenius_vle [CharP O p] (x : Y p ϖ) (m n : ℕ) :
    (Y.frobenius x).1.vle (WittVector.teichmuller p ϖ ^ n) ((p : WittVector p O) ^ m) ↔
      x.1.vle (WittVector.teichmuller p ϖ ^ (p * n)) ((p : WittVector p O) ^ m) := by
  show x.1.vle (WittVector.frobenius _) (WittVector.frobenius _) ↔ _
  rw [map_pow, map_pow, map_natCast, frobenius_teichmuller, ← pow_mul]

/-- `α` is `φ`-equivariant for `φ` acting on `(0, ∞)` by multiplication by `p`:
`α(φ(x)) = p · α(x)`.
Catalogue: nt-con-the-radius-map. -/
theorem Y.radius_frobenius [CharP O p] (x : Y p ϖ) : (Y.frobenius x).radius = p * x.radius := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  let _ : ValuativeRel (WittVector p O) := x.1
  have key : {q : ℝ | ∃ m n : ℕ, 0 < n ∧ q = m / n ∧ (Y.frobenius x).1.vle
      (WittVector.teichmuller p ϖ ^ n) ((p : WittVector p O) ^ m)} = (p : ℝ) • {q : ℝ |
        ∃ m n : ℕ, 0 < n ∧ q = m / n ∧ x.1.vle (WittVector.teichmuller p ϖ ^ n)
          ((p : WittVector p O) ^ m)} := by
    ext q
    simp only [Set.mem_smul_set, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨m, n, hn, rfl, h⟩
      refine ⟨(m : ℝ) / (p * n : ℕ), ⟨m, p * n, Nat.mul_pos (Fact.out : p.Prime).pos hn, rfl,
        (Y.frobenius_vle x m n).1 h⟩, ?_⟩
      push_cast
      rw [mul_div_assoc', mul_div_mul_left _ _ hp.ne']
    · rintro ⟨_, ⟨m, n, hn, rfl, h⟩, rfl⟩
      refine ⟨p * m, n, hn, by push_cast; ring, (Y.frobenius_vle x _ n).2 ?_⟩
      have h' := ValuativeRel.pow_vle_pow h p
      rwa [← pow_mul, ← pow_mul, mul_comm n, mul_comm m] at h'
  unfold Y.radius
  rw [key, Real.sSup_smul_of_nonneg hp.le, smul_eq_mul]

/-- `φ` is continuous (any `O` of characteristic `p`): it pulls `{|f| ≤ |g| ≠ 0}` back to
`{|F f| ≤ |F g| ≠ 0}`.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
theorem Y.continuous_frobenius [CharP O p] : Continuous (Y.frobenius : Y p ϖ → Y p ϖ) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨(WittVector.frobenius a, WittVector.frobenius b), ?_⟩
  ext x
  show x.1.vle (WittVector.frobenius a) (WittVector.frobenius b) ∧
      ¬ x.1.vle (WittVector.frobenius b) 0 ↔
    x.1.vle (WittVector.frobenius a) (WittVector.frobenius b) ∧
      ¬ x.1.vle (WittVector.frobenius b) (WittVector.frobenius 0)
  rw [map_zero]

/-- For `O` perfect, the homeomorphism `φ` of `Y_(0,∞)` is `Y.frobenius`.
Catalogue: nt-con-frobenius-action-on-the-fargues-fontaine-curve-s-underlying. -/
@[simp]
theorem Y.coe_frobeniusHomeomorph [CharP O p] [PerfectRing O p] :
    ⇑(Y.frobeniusHomeomorph : Y p ϖ ≃ₜ Y p ϖ) = Y.frobenius :=
  rfl

/-- `α(x) ≥ m/n` whenever `|[ϖ]ⁿ(x)| ≤ |pᵐ(x)|` (the set defining `α(x)` is bounded above).
Catalogue: nt-con-the-radius-map. -/
theorem Y.le_radius (x : Y p ϖ) {m n : ℕ} (hn : 0 < n)
    (h : x.1.vle (WittVector.teichmuller p ϖ ^ n) ((p : WittVector p O) ^ m)) :
    (m : ℝ) / n ≤ x.radius := by
  let _ : ValuativeRel (WittVector p O) := x.1
  let _ : TopologicalSpace (WittVector p O) := (idealOfDefinition p ϖ).adicTopology
  refine le_csSup ?_ ⟨m, n, hn, rfl, h⟩
  have hϖ : ¬ x.1.vle (WittVector.teichmuller p ϖ) 0 := fun h0 =>
    x.2.2.2 (by simpa using ValuativeRel.mul_vle_mul_right h0 (p : WittVector p O))
  have hU : {a : WittVector p O | ¬ x.1.vle (WittVector.teichmuller p ϖ) a} ∈
      nhds (0 : WittVector p O) := (x.2.1 _).mem_nhds hϖ
  obtain ⟨N, -, hN⟩ := (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_iff.1 hU
  have hpN : ¬ x.1.vle (WittVector.teichmuller p ϖ) ((p : WittVector p O) ^ N) :=
    hN (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert _ _)) N)
  refine ⟨N, ?_⟩
  rintro _ ⟨m', n', hn', rfl, h'⟩
  rw [div_le_iff₀ (by exact_mod_cast hn')]
  by_contra hlt
  have hle : N * n' ≤ m' := by exact_mod_cast (not_le.1 hlt).le
  have h1 := ValuativeRel.pow_vle_pow_of_vle_one (x.2.2.1 (p : WittVector p O)) hle
  have h2 := ValuativeRel.pow_vlt_pow hpN hn'.ne'
  rw [← pow_mul] at h2
  exact h2 (ValuativeRel.vle_trans h' h1)

/-- `α` takes values in `(0, ∞)`: `[ϖ]^{N+1} ∈ (p, [ϖ])^N` has `|[ϖ]^{N+1}| < |p|` for large `N`.
Catalogue: nt-con-the-radius-map. -/
theorem Y.radius_pos (x : Y p ϖ) : 0 < x.radius := by
  let _ : ValuativeRel (WittVector p O) := x.1
  let _ : TopologicalSpace (WittVector p O) := (idealOfDefinition p ϖ).adicTopology
  have hp0 : ¬ x.1.vle (p : WittVector p O) 0 := fun h0 =>
    x.2.2.2 (by simpa [mul_comm] using
      ValuativeRel.mul_vle_mul_right h0 (WittVector.teichmuller p ϖ))
  have hU : {a : WittVector p O | ¬ x.1.vle (p : WittVector p O) a} ∈
      nhds (0 : WittVector p O) := (x.2.1 _).mem_nhds hp0
  obtain ⟨N, -, hN⟩ := (idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.mem_iff.1 hU
  have hmem : WittVector.teichmuller p ϖ ^ (N + 1) ∈ idealOfDefinition p ϖ ^ N := by
    have hϖI : WittVector.teichmuller p ϖ ∈ idealOfDefinition p ϖ :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖI N)
  have h : x.1.vle (WittVector.teichmuller p ϖ ^ (N + 1)) ((p : WittVector p O) ^ 1) := by
    rw [pow_one]; exact (x.1.vle_total _ _).resolve_left (hN hmem)
  refine lt_of_lt_of_le ?_ (Y.le_radius x (Nat.succ_pos N) h)
  exact div_pos (by norm_num) (by exact_mod_cast Nat.succ_pos N)

/-- `Y_∅ = ∅`.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_empty : Y.interval p ϖ ∅ = ⊥ := by
  ext x
  simp [Y.interval]

/-- `Y_I ⊆ α⁻¹(I)`.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_subset (I : Set ℝ) :
    (Y.interval p ϖ I : Set (Y p ϖ)) ⊆ Y.radius ⁻¹' I :=
  interior_subset

/-- `I ⊆ J` implies `Y_I ⊆ Y_J`.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_mono {I J : Set ℝ} (h : I ⊆ J) : Y.interval p ϖ I ≤ Y.interval p ϖ J :=
  interior_mono (Set.preimage_mono h)

/-- `Y_(0,∞)` is all of `Y_(0,∞)`: `α > 0` everywhere.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_Ioi_zero : Y.interval p ϖ (Set.Ioi 0) = ⊤ := by
  refine TopologicalSpace.Opens.ext ?_
  show interior (Y.radius ⁻¹' Set.Ioi 0) = Set.univ
  have h : Y.radius ⁻¹' Set.Ioi 0 = (Set.univ : Set (Y p ϖ)) :=
    Set.eq_univ_of_forall fun x => Y.radius_pos x
  rw [h, interior_univ]

/-- The ring `W(O)[1/(p[ϖ])]`. -/
local notation "𝔹" => Localization.Away ((p : WittVector p O) * WittVector.teichmuller p ϖ)

variable (p ϖ) in
/-- The completion map into `R_F^{[s,r],+}`.
Catalogue: nt-con-period-ring-r-f-s-r. -/
noncomputable def intervalRingPlus.ofClosure (s r : ℚ) :
    intervalClosure p ϖ s r →+* intervalRingPlus p ϖ s r :=
  @algebraMap _ _ _ _ (@AdicCompletion.instAlgebra _ _ _ _ _ (Algebra.id _))

variable (p ϖ) in
/-- The structure map `W(O) → R_F^{[s,r],+}`.
Catalogue: nt-con-period-ring-r-f-s-r. -/
noncomputable def intervalRingPlus.ι (s r : ℚ) : WittVector p O →+* intervalRingPlus p ϖ s r :=
  (intervalRingPlus.ofClosure p ϖ s r).comp ((algebraMap (intervalRingPre p ϖ s r)
    (intervalClosure p ϖ s r)).comp (algebraMap _ _))

/-- `[ϖ^{1/s}]/p` is integral on `Y_[s,r]`: some `h ∈ R_F^{[s,r],+}` has `pᵈ h = [ϖ]ᶜ`
(`s = d/c`).
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.exists_s (s r : ℚ) : ∃ h : intervalRingPlus p ϖ s r,
    (p : intervalRingPlus p ϖ s r) ^ s.num.toNat * h =
      intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ) ^ s.den := by
  let S := intervalRingPre p ϖ s r
  let g : S := ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  have hu := IsLocalization.Away.mul_invSelf (S := 𝔹)
    ((p : WittVector p O) * WittVector.teichmuller p ϖ)
  rw [map_mul, map_natCast] at hu
  have hg : (p : S) ^ s.num.toNat * g =
      algebraMap (WittVector p O) S (WittVector.teichmuller p ϖ) ^ s.den := by
    apply Subtype.ext
    show (p : 𝔹) ^ s.num.toNat * (algebraMap _ _ (WittVector.teichmuller p ϖ ^
      (s.den + s.num.toNat)) * IsLocalization.Away.invSelf _ ^ s.num.toNat) =
        algebraMap _ _ (WittVector.teichmuller p ϖ) ^ s.den
    rw [map_pow, pow_add]
    have hu' := congrArg (· ^ s.num.toNat) hu
    simp only [one_pow] at hu'
    linear_combination (algebraMap _ (𝔹) (WittVector.teichmuller p ϖ) ^ s.den) *
      hu'
  refine ⟨intervalRingPlus.ofClosure p ϖ s r (algebraMap S (intervalClosure p ϖ s r) g), ?_⟩
  have := congrArg ((intervalRingPlus.ofClosure p ϖ s r).comp
    (algebraMap S (intervalClosure p ϖ s r))) hg
  simpa only [map_mul, map_pow, map_natCast, RingHom.comp_apply, intervalRingPlus.ι] using this

/-- `p/[ϖ^{1/r}]` is integral on `Y_[s,r]`: some `g ∈ R_F^{[s,r],+}` has `[ϖ]ᵇ g = pᵃ`
(`r = a/b`).
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.exists_r (s r : ℚ) : ∃ g : intervalRingPlus p ϖ s r,
    intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ) ^ r.den * g =
      (p : intervalRingPlus p ϖ s r) ^ r.num.toNat := by
  let S := intervalRingPre p ϖ s r
  let g : S := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hu := IsLocalization.Away.mul_invSelf (S := 𝔹)
    ((p : WittVector p O) * WittVector.teichmuller p ϖ)
  rw [map_mul, map_natCast] at hu
  have hg : algebraMap (WittVector p O) S (WittVector.teichmuller p ϖ) ^ r.den * g =
      (p : S) ^ r.num.toNat := by
    apply Subtype.ext
    show algebraMap _ _ (WittVector.teichmuller p ϖ) ^ r.den * (algebraMap _ _
      ((p : WittVector p O) ^ (r.num.toNat + r.den)) * IsLocalization.Away.invSelf _ ^ r.den) =
        (p : 𝔹) ^ r.num.toNat
    rw [map_pow, pow_add, map_natCast]
    have hu' := congrArg (· ^ r.den) hu
    simp only [one_pow] at hu'
    linear_combination (p : 𝔹) ^ r.num.toNat * hu'
  refine ⟨intervalRingPlus.ofClosure p ϖ s r (algebraMap S (intervalClosure p ϖ s r) g), ?_⟩
  have := congrArg ((intervalRingPlus.ofClosure p ϖ s r).comp
    (algebraMap S (intervalClosure p ϖ s r))) hg
  simpa only [map_mul, map_pow, map_natCast, RingHom.comp_apply, intervalRingPlus.ι] using this

/-- `p` is a unit in `R_F^{[s,r]}`.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRing.isUnit_p (s r : ℚ) : IsUnit (p : intervalRing p ϖ s r) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := intervalRing p ϖ s r)
    (p : intervalRingPlus p ϖ s r)

/-- `R` itself, with `Φ = σ`, is a `φ`-module over `(R, σ)`.
Catalogue: nt-def-module-over-the-robba-ring. -/
theorem PhiModule.nonempty_self {R : Type u} [CommRing R] (σ : R ≃+* R) :
    Nonempty (PhiModule σ R) :=
  ⟨{ finite := inferInstance, projective := inferInstance, frob := σ.toAddEquiv,
     frob_smul := fun a m => map_mul σ a m }⟩

/-- `ℚ^{(ℕ)}` (infinite rank) carries no `φ`-module structure over `(ℚ, id)`.
Catalogue: nt-def-module-over-the-robba-ring. -/
theorem PhiModule.not_nonempty_finsupp : ¬ Nonempty (PhiModule (RingEquiv.refl ℚ) (ℕ →₀ ℚ)) := by
  rintro ⟨M⟩
  have := M.finite
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

variable (p) (C : Type u) [NormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : (NormedField.valuation (K := C)).valuationSubring)]
  [IsAdicComplete (Ideal.span {(p : (NormedField.valuation (K := C)).valuationSubring)})
    (NormedField.valuation (K := C)).valuationSubring]

/-- At `∞`, `|[x]| = |x^♯|_C`: `|[x](∞)| ≤ |[y](∞)|` iff `‖x^♯‖ ≤ ‖y^♯‖` in `C`.
Catalogue: nt-con-the-point-of-the-fargues-fontaine-curve. -/
theorem infinityPoint_vle_teichmuller
    (x y : PreTilt (NormedField.valuation (K := C)).valuationSubring p) :
    (infinityPoint p C).vle (WittVector.teichmuller p x) (WittVector.teichmuller p y) ↔
      ‖((PreTilt.untilt x : (NormedField.valuation (K := C)).valuationSubring) : C)‖₊ ≤
        ‖((PreTilt.untilt y : (NormedField.valuation (K := C)).valuationSubring) : C)‖₊ := by
  show NormedField.valuation _ ≤ NormedField.valuation _ ↔ _
  simp [WittVector.fontaineTheta_teichmuller]

/-- If `C` has characteristic `0`, then `|p(∞)| ≠ 0`.
Catalogue: nt-con-the-point-of-the-fargues-fontaine-curve. -/
theorem infinityPoint_not_vle_zero [CharZero C] :
    ¬ (infinityPoint p C).vle
      (p : WittVector p (PreTilt (NormedField.valuation (K := C)).valuationSubring p)) 0 := by
  show ¬ NormedField.valuation _ ≤ NormedField.valuation _
  simpa using (Fact.out : p.Prime).ne_zero

/-- The point `∞ ∈ Y_(0,∞)` has underlying valuation `a ↦ |θ(a)|_C`, i.e. `infinityPoint p C`.
Catalogue: nt-con-the-point-of-the-fargues-fontaine-curve. -/
theorem Y.infinity_val [CharZero C]
    (ϖ : PreTilt (NormedField.valuation (K := C)).valuationSubring p)
    (h0 : 0 < ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : (NormedField.valuation (K := C)).valuationSubring) : C)‖ < 1) :
    (Y.infinity p C ϖ h0 h1).1 = infinityPoint p C :=
  rfl

end FarguesFontaine

noncomputable section

open WittVector

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.Basic

/-- The standard one-dimensional isocrystal of slope `m` over `W(k)[1/p]`, `k` perfect of
characteristic `p`, as a `φ`-module over `(W(k)[1/p], σ)` with `Φ(x) = p^m σ(x)`. -/
def standardOneDimPhiModule (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k]
    [CharP k p] [PerfectRing k p] (m : ℤ) :
    FarguesFontaine.PhiModule (FractionRing.frobenius p k) (StandardOneDimIsocrystal p k m) where
  finite := Module.Finite.self _
  projective := Module.Projective.of_free
  frob := (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)).toAddEquiv
  frob_smul a x :=
    (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)).map_smulₛₗ a x

/-- The isocrystal of slope `1` over `W(𝔽̄_2)[1/2]` (`Φ(x) = 2 σ(x)`, `σ` the Witt vector
Frobenius), as a `φ`-module; its base change to `R̃_F` is `O(-1)`.
See more: caraiani-scholze-generic-part, Definition 3.2.11.
Catalogue: nt-def-module-over-the-robba-ring. -/
def slopeOne :
    FarguesFontaine.PhiModule (FractionRing.frobenius 2 (AlgebraicClosure (ZMod 2)))
      (StandardOneDimIsocrystal 2 (AlgebraicClosure (ZMod 2)) 1) :=
  standardOneDimPhiModule 2 (AlgebraicClosure (ZMod 2)) 1

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.Basic

namespace FarguesFontaine

section IdealOfDefinition

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]

/-- `p` lies in `(p, [ϖ])`. -/
theorem natCast_mem_idealOfDefinition (ϖ : O) :
    (p : WittVector p O) ∈ idealOfDefinition p ϖ :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- `[ϖ]` lies in `(p, [ϖ])`. -/
theorem teichmuller_mem_idealOfDefinition (ϖ : O) :
    WittVector.teichmuller p ϖ ∈ idealOfDefinition p ϖ :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- In characteristic `p`, every element of `(p, [ϖ])` has zeroth Witt component divisible by
`ϖ`: the component map `W(O) → O` kills `p` and sends `[ϖ]` to `ϖ`. -/
theorem dvd_coeff_zero_of_mem_idealOfDefinition [CharP O p] {ϖ : O} {x : WittVector p O}
    (hx : x ∈ idealOfDefinition p ϖ) : ϖ ∣ x.coeff 0 := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  have h := map_add (WittVector.constantCoeff (p := p) (R := O))
    (a * (p : WittVector p O)) (b * WittVector.teichmuller p ϖ)
  simp only [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, zero_add] at h
  have h2 : WittVector.constantCoeff (WittVector.teichmuller p ϖ) = ϖ :=
    WittVector.teichmuller_coeff_zero p ϖ
  rw [h2] at h
  exact ⟨_, h.trans (mul_comm _ _)⟩

/-- For `O` perfect of characteristic `p`, `(p, [ϖ])` is exactly the set of Witt vectors whose
zeroth component is divisible by `ϖ`: the kernel of `W(O) → O → O/ϖ`. -/
theorem mem_idealOfDefinition_iff [CharP O p] [PerfectRing O p] {ϖ : O} {x : WittVector p O} :
    x ∈ idealOfDefinition p ϖ ↔ ϖ ∣ x.coeff 0 := by
  refine ⟨dvd_coeff_zero_of_mem_idealOfDefinition, ?_⟩
  rintro ⟨c, hc⟩
  have h0 : (x - WittVector.teichmuller p ϖ * WittVector.teichmuller p c).coeff 0 = 0 := by
    have h := map_sub (WittVector.constantCoeff (p := p) (R := O)) x
      (WittVector.teichmuller p ϖ * WittVector.teichmuller p c)
    rw [← map_mul (WittVector.teichmuller p)] at h
    have h2 : WittVector.constantCoeff (WittVector.teichmuller p (ϖ * c)) = ϖ * c :=
      WittVector.teichmuller_coeff_zero p _
    rw [h2] at h
    rw [← map_mul (WittVector.teichmuller p)]
    exact h.trans (sub_eq_zero.2 hc)
  have h1 := (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 h0
  have h3 : x = (x - WittVector.teichmuller p ϖ * WittVector.teichmuller p c) +
      WittVector.teichmuller p ϖ * WittVector.teichmuller p c := by ring
  rw [h3]
  exact Ideal.add_mem _
    (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1)
    (Ideal.mul_mem_right _ _ (teichmuller_mem_idealOfDefinition ϖ))

/-- In characteristic `p`, `(p, [ϖ])` is a proper ideal when `ϖ` is not a unit. -/
theorem idealOfDefinition_ne_top [CharP O p] {ϖ : O} (h : ¬ IsUnit ϖ) :
    idealOfDefinition p ϖ ≠ ⊤ := by
  intro htop
  have h1 : (1 : WittVector p O) ∈ idealOfDefinition p ϖ := htop ▸ Submodule.mem_top
  have h2 := dvd_coeff_zero_of_mem_idealOfDefinition h1
  rw [WittVector.one_coeff_zero] at h2
  exact h (isUnit_of_dvd_one h2)

/-- `(p, [u])` is the unit ideal for a unit `u`. -/
theorem idealOfDefinition_eq_top_of_isUnit {ϖ : O} (h : IsUnit ϖ) :
    idealOfDefinition p ϖ = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (teichmuller_mem_idealOfDefinition ϖ)
    (h.map (WittVector.teichmuller p))

/-- `(p, [0]) = (p)`. -/
theorem idealOfDefinition_zero :
    idealOfDefinition p (0 : O) = Ideal.span {(p : WittVector p O)} := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ (rfl | rfl)
    · exact Ideal.subset_span rfl
    · rw [WittVector.teichmuller_zero]
      exact Ideal.zero_mem _
  · rintro _ rfl
    exact natCast_mem_idealOfDefinition 0

/-- The degenerate case `ϖ = 0`: the ideal of definition is `(p)`, and no point is left, since
`p[0] = 0` vanishes at every valuation. -/
theorem idealOfDefinition_zero_and_isEmpty :
    idealOfDefinition p (0 : O) = Ideal.span {(p : WittVector p O)} ∧ IsEmpty (Y p (0 : O)) :=
  ⟨idealOfDefinition_zero, Y.isEmpty_of_zero⟩

end IdealOfDefinition

section Independence

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {ϖ ϖ' : O}

/-- If `ϖ'` divides a power of `ϖ`, then `(p, [ϖ])` lies in the radical of `(p, [ϖ'])`. -/
theorem idealOfDefinition_le_radical {n : ℕ} (h : ϖ' ∣ ϖ ^ n) :
    idealOfDefinition p ϖ ≤ (idealOfDefinition p ϖ').radical := by
  refine Ideal.span_le.2 ?_
  rintro _ (rfl | rfl)
  · exact Ideal.le_radical (natCast_mem_idealOfDefinition ϖ')
  · obtain ⟨c, hc⟩ := h
    refine ⟨n, ?_⟩
    rw [← map_pow, hc, map_mul]
    exact Ideal.mul_mem_right _ _ (teichmuller_mem_idealOfDefinition ϖ')

/-- If `ϖ'` divides a power of `ϖ`, every `(p, [ϖ'])`-adic neighbourhood of `0` is a
`(p, [ϖ])`-adic one. -/
theorem nhds_zero_adic_idealOfDefinition_le {n : ℕ} (h : ϖ' ∣ ϖ ^ n) :
    @nhds _ (idealOfDefinition p ϖ).adicTopology (0 : WittVector p O) ≤
      @nhds _ (idealOfDefinition p ϖ').adicTopology 0 := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (idealOfDefinition_le_radical (p := p) h) (idealOfDefinition_fg p ϖ)
  refine ((idealOfDefinition p ϖ).hasBasis_nhds_zero_adic.le_basis_iff
    (idealOfDefinition p ϖ').hasBasis_nhds_zero_adic).2 fun N _ => ⟨k * N, trivial, ?_⟩
  rw [pow_mul]
  exact Ideal.pow_right_mono hk N

/-- The adic topology on `W(O)` does not depend on `ϖ`: if each of `ϖ`, `ϖ'` divides a power
of the other, then `(p, [ϖ])` and `(p, [ϖ'])` define the same topology. -/
theorem adicTopology_idealOfDefinition_eq {m n : ℕ} (h : ϖ' ∣ ϖ ^ n) (h' : ϖ ∣ ϖ' ^ m) :
    (idealOfDefinition p ϖ).adicTopology = (idealOfDefinition p ϖ').adicTopology :=
  IsTopologicalAddGroup.ext
    (@IsTopologicalRing.to_topologicalAddGroup _ _ (idealOfDefinition p ϖ).adicTopology
      (idealOfDefinition p ϖ).nonarchimedean.toIsTopologicalRing)
    (@IsTopologicalRing.to_topologicalAddGroup _ _ (idealOfDefinition p ϖ').adicTopology
      (idealOfDefinition p ϖ').nonarchimedean.toIsTopologicalRing)
    (le_antisymm (nhds_zero_adic_idealOfDefinition_le h)
      (nhds_zero_adic_idealOfDefinition_le h'))

/-- If `ϖ'` divides a power of `ϖ`, a valuation vanishing at `p[ϖ']` vanishes at `p[ϖ]`. -/
theorem vle_zero_of_dvd_pow (v : ValuativeRel (WittVector p O)) {n : ℕ} (h : ϖ' ∣ ϖ ^ n)
    (hv : v.vle ((p : WittVector p O) * WittVector.teichmuller p ϖ') 0) :
    v.vle ((p : WittVector p O) * WittVector.teichmuller p ϖ) 0 := by
  let _ : ValuativeRel (WittVector p O) := v
  obtain ⟨c, hc⟩ := h
  have h1 := ValuativeRel.valuation_eq_zero_iff.2 hv
  rw [map_mul] at h1
  refine ValuativeRel.valuation_eq_zero_iff.1 ?_
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [map_mul, h2, zero_mul]
  · have h3 : ValuativeRel.valuation _ (WittVector.teichmuller p ϖ) ^ n = 0 := by
      rw [← map_pow, ← map_pow, hc, map_mul, map_mul, h2, zero_mul]
    rw [map_mul, eq_zero_of_pow_eq_zero h3, mul_zero]

/-- A point of `Y p ϖ` satisfies the conditions defining `Y p ϖ'` when each of `ϖ`, `ϖ'`
divides a power of the other. -/
theorem Y.property_of_dvd_pow {m n : ℕ} (h : ϖ' ∣ ϖ ^ n) (h' : ϖ ∣ ϖ' ^ m) (x : Y p ϖ) :
    @ValuativeRel.IsContinuous _ _ (idealOfDefinition p ϖ').adicTopology x.1 ∧
      (∀ c, x.1.vle c 1) ∧
        ¬ x.1.vle ((p : WittVector p O) * WittVector.teichmuller p ϖ') 0 := by
  refine ⟨?_, x.2.2.1, fun hv => x.2.2.2 (vle_zero_of_dvd_pow x.1 h hv)⟩
  rw [← adicTopology_idealOfDefinition_eq h h']
  exact x.2.1

/-- The points of `Y_(0,∞)`, as valuations on `W(O)`, do not depend on `ϖ`: if each of `ϖ`, `ϖ'`
divides a power of the other, then `Y p ϖ` and `Y p ϖ'` consist of the same valuations. -/
theorem Y.range_val_eq_of_dvd_pow {m n : ℕ} (h : ϖ' ∣ ϖ ^ n) (h' : ϖ ∣ ϖ' ^ m) :
    Set.range (Subtype.val : Y p ϖ → ValuativeRel (WittVector p O)) =
      Set.range (Subtype.val : Y p ϖ' → ValuativeRel (WittVector p O)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.1, Y.property_of_dvd_pow h h' x⟩, Subtype.coe_mk _ _⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.1, Y.property_of_dvd_pow h' h x⟩, Subtype.coe_mk _ _⟩

/-- The identity on valuations, as a map `Y p ϖ → Y p ϖ'`, when each of `ϖ`, `ϖ'` divides a
power of the other. -/
def Y.mapOfDvdPow {m n : ℕ} (h : ϖ' ∣ ϖ ^ n) (h' : ϖ ∣ ϖ' ^ m) (x : Y p ϖ) : Y p ϖ' :=
  ⟨x.1, Y.property_of_dvd_pow h h' x⟩

/-- `Y.mapOfDvdPow` does not change the underlying valuation. -/
theorem Y.mapOfDvdPow_val {m n : ℕ} (h : ϖ' ∣ ϖ ^ n) (h' : ϖ ∣ ϖ' ^ m) (x : Y p ϖ) :
    (Y.mapOfDvdPow h h' x).1 = x.1 :=
  Subtype.coe_mk _ _

/-- A map `Y p ϖ → Y p ϖ'` that does not change the underlying valuations is continuous: it
pulls `{|f| ≤ |g| ≠ 0}` back to `{|f| ≤ |g| ≠ 0}`. -/
theorem Y.continuous_of_val_eq (f : Y p ϖ → Y p ϖ') (hf : ∀ x, (f x).1 = x.1) :
    Continuous f := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨q, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, ?_⟩
  ext x
  show x.1.vle q.1 q.2 ∧ ¬ x.1.vle q.2 0 ↔ (f x).1.vle q.1 q.2 ∧ ¬ (f x).1.vle q.2 0
  rw [hf x]

/-- `Y_(0,∞)` does not depend on `ϖ`, as a topological space: if each of `ϖ`, `ϖ'` divides a
power of the other, there is a homeomorphism `Y p ϖ ≃ₜ Y p ϖ'` fixing the underlying
valuations. -/
theorem Y.exists_homeomorph_of_dvd_pow {m n : ℕ} (h : ϖ' ∣ ϖ ^ n) (h' : ϖ ∣ ϖ' ^ m) :
    ∃ e : Y p ϖ ≃ₜ Y p ϖ', ∀ x, (e x).1 = x.1 :=
  ⟨{ toFun := Y.mapOfDvdPow h h'
     invFun := Y.mapOfDvdPow h' h
     left_inv := fun x => Subtype.ext
       ((Y.mapOfDvdPow_val h' h _).trans (Y.mapOfDvdPow_val h h' x))
     right_inv := fun x => Subtype.ext
       ((Y.mapOfDvdPow_val h h' _).trans (Y.mapOfDvdPow_val h' h x))
     continuous_toFun := Y.continuous_of_val_eq _ (Y.mapOfDvdPow_val h h')
     continuous_invFun := Y.continuous_of_val_eq _ (Y.mapOfDvdPow_val h' h) },
    Y.mapOfDvdPow_val h h'⟩

/-- `Y_(0,∞)` does not depend on the choice of `ϖ` with `0 < |ϖ| < 1` in the ring of integers
`O_F = {|x| ≤ 1}` of a nonarchimedean field `F`: two choices give the same valuations on
`W(O_F)`, and homeomorphic spaces. -/
theorem Y.exists_homeomorph_of_norm_lt_one {F : Type u} [NormedField F] [IsUltrametricDist F]
    (ϖ ϖ' : (NormedField.valuation (K := F)).valuationSubring)
    (h0 : 0 < ‖(ϖ : F)‖) (h1 : ‖(ϖ : F)‖ < 1) (h0' : 0 < ‖(ϖ' : F)‖) (h1' : ‖(ϖ' : F)‖ < 1) :
    ∃ e : Y p ϖ ≃ₜ Y p ϖ', ∀ x, (e x).1 = x.1 := by
  have key : ∀ a b : (NormedField.valuation (K := F)).valuationSubring,
      0 < ‖(b : F)‖ → ‖(a : F)‖ < 1 → ∃ n : ℕ, b ∣ a ^ n := by
    intro a b hb ha
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hb ha
    have hb0 : (b : F) ≠ 0 := norm_pos_iff.1 hb
    have hc : (a : F) ^ n * (b : F)⁻¹ ∈ (NormedField.valuation (K := F)).valuationSubring := by
      rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
        coe_nnnorm, norm_mul, norm_pow, norm_inv, NNReal.coe_one]
      exact (mul_inv_le_iff₀ hb).2 (by rw [one_mul]; exact hn.le)
    refine ⟨n, ⟨⟨_, hc⟩, Subtype.ext ?_⟩⟩
    show (a : F) ^ n = (b : F) * ((a : F) ^ n * (b : F)⁻¹)
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  obtain ⟨n, hn⟩ := key ϖ ϖ' h0' h1
  obtain ⟨m, hm⟩ := key ϖ' ϖ h0 h1'
  exact Y.exists_homeomorph_of_dvd_pow hn hm

end Independence

end FarguesFontaine

namespace FarguesFontaine

section Comap

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- Pulling back along the identity changes nothing. -/
theorem comap_id (v : ValuativeRel A) : v.comap (RingHom.id A) = v :=
  ValuativeRel.ext rfl

/-- Pulling back along a composite is pulling back twice. -/
theorem comap_comp (f : A →+* B) (g : B →+* C) (v : ValuativeRel C) :
    v.comap (g.comp f) = (v.comap g).comap f :=
  ValuativeRel.ext rfl

/-- The pullback of the relation of a valuation `w` is the relation of the valuation
`a ↦ w (f a)`. -/
theorem comap_ofValuation {Γ : Type u} [LinearOrderedCommGroupWithZero Γ] (f : A →+* B)
    (w : Valuation B Γ) :
    (ValuativeRel.ofValuation w).comap f = ValuativeRel.ofValuation (w.comap f) :=
  ValuativeRel.ext rfl

/-- The `2`-adic relation of `ℚ₂`, pulled back to `ℤ`, has `|2| ≤ |1|` and not `|1| ≤ |2|`. -/
theorem comap_intCast_padic :
    ((ValuativeRel.ofValuation (NormedField.valuation (K := ℚ_[2]))).comap
        (Int.castRingHom ℚ_[2])).vle 2 1 ∧
      ¬ ((ValuativeRel.ofValuation (NormedField.valuation (K := ℚ_[2]))).comap
        (Int.castRingHom ℚ_[2])).vle 1 2 := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    simpa using this
  constructor
  · show NormedField.valuation ((Int.castRingHom ℚ_[2]) 2) ≤
      NormedField.valuation ((Int.castRingHom ℚ_[2]) 1)
    rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe,
      coe_nnnorm, coe_nnnorm]
    simp only [eq_intCast, Int.cast_ofNat, Int.cast_one, norm_one, h2]
    norm_num
  · show ¬ NormedField.valuation ((Int.castRingHom ℚ_[2]) 1) ≤
      NormedField.valuation ((Int.castRingHom ℚ_[2]) 2)
    rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe,
      coe_nnnorm, coe_nnnorm]
    simp only [eq_intCast, Int.cast_ofNat, Int.cast_one, norm_one, h2]
    norm_num

/-- The support of the pullback is the preimage of the support: `|a| = 0` for `v.comap f` iff
`|f a| = 0` for `v`. -/
theorem comap_vle_zero_iff (f : A →+* B) (v : ValuativeRel B) (a : A) :
    (v.comap f).vle a 0 ↔ v.vle (f a) 0 := by
  show v.vle (f a) (f 0) ↔ _
  rw [map_zero]

end Comap

section FrobeniusAction

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {ϖ : O}

/-- Neither `p` nor `[ϖ]` vanishes at a point of `Y_(0,∞)`. -/
theorem Y.not_vle_zero (x : Y p ϖ) :
    ¬ x.1.vle (p : WittVector p O) 0 ∧ ¬ x.1.vle (WittVector.teichmuller p ϖ) 0 := by
  let _ : ValuativeRel (WittVector p O) := x.1
  exact ⟨fun h0 => x.2.2.2 (by simpa [mul_comm] using
      ValuativeRel.mul_vle_mul_right h0 (WittVector.teichmuller p ϖ)),
    fun h0 => x.2.2.2 (by simpa using ValuativeRel.mul_vle_mul_right h0 (p : WittVector p O))⟩

/-- `α(x) ≤ m/n` whenever `|pᵐ(x)| ≤ |[ϖ]ⁿ(x)|`: the bound opposite to `Y.le_radius`. -/
theorem Y.radius_le (x : Y p ϖ) {m n : ℕ} (hn : 0 < n)
    (h : x.1.vle ((p : WittVector p O) ^ m) (WittVector.teichmuller p ϖ ^ n)) :
    x.radius ≤ (m : ℝ) / n := by
  let _ : ValuativeRel (WittVector p O) := x.1
  refine csSup_le ⟨0, 0, 1, one_pos, by simp, by simpa using x.2.2.1 _⟩ ?_
  rintro _ ⟨m', n', hn', rfl, h'⟩
  rw [div_le_div_iff₀ (by exact_mod_cast hn') (by exact_mod_cast hn)]
  by_contra hlt
  have hlt' : m * n' < m' * n := by exact_mod_cast not_le.1 hlt
  have h1 := ValuativeRel.pow_vle_pow h' n
  have h2 := ValuativeRel.pow_vle_pow h n'
  rw [← pow_mul, ← pow_mul] at h1 h2
  rw [mul_comm n n'] at h2
  have h3 := ValuativeRel.vle_trans h2 h1
  have hp1 : (p : WittVector p O) <ᵥ 1 := (Y.not_one_vle x).1
  have hp0 : (0 : WittVector p O) <ᵥ (p : WittVector p O) := (Y.not_vle_zero x).1
  let v := ValuativeRel.valuation (WittVector p O)
  have hv1 : v (p : WittVector p O) < 1 := (v.vlt_one_iff).1 hp1
  have hv0 : 0 < v (p : WittVector p O) := by
    have := (v.vlt_iff_lt).1 hp0
    rwa [map_zero] at this
  have h4 := (v.vle_iff_le).1 h3
  rw [map_pow, map_pow] at h4
  exact absurd h4 (not_le.2 (pow_lt_pow_right_of_lt_one₀ hv0 hv1 hlt'))

/-- The radius map `α : Y_(0,∞) → ℝ` is continuous: `{α > c}` is the union of the rational sets
`{|[ϖ]ⁿ| ≤ |pᵐ| ≠ 0}` with `m/n > c`, and `{α < c}` that of the `{|pᵐ| ≤ |[ϖ]ⁿ| ≠ 0}` with
`m/n < c`. -/
theorem Y.continuous_radius : Continuous (Y.radius : Y p ϖ → ℝ) := by
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨fun x c hc => ?_, fun x c hc => ?_⟩
  · have hne : {q : ℝ | ∃ m n : ℕ, 0 < n ∧ q = m / n ∧
        x.1.vle (WittVector.teichmuller p ϖ ^ n) ((p : WittVector p O) ^ m)}.Nonempty :=
      ⟨0, 0, 1, one_pos, by simp, by simpa using x.2.2.1 _⟩
    obtain ⟨_, ⟨m, n, hn, rfl, h⟩, hq⟩ := exists_lt_of_lt_csSup hne hc
    let _ : ValuativeRel (WittVector p O) := x.1
    have hpm : ¬ x.1.vle ((p : WittVector p O) ^ m) 0 := fun h0 =>
      (Y.not_vle_zero x).1 (ValuativeRel.valuation_eq_zero_iff.1 (eq_zero_of_pow_eq_zero
        (by rw [← map_pow]; exact ValuativeRel.valuation_eq_zero_iff.2 h0)))
    have hU : IsOpen {y : Y p ϖ | y.1.vle (WittVector.teichmuller p ϖ ^ n)
        ((p : WittVector p O) ^ m) ∧ ¬ y.1.vle ((p : WittVector p O) ^ m) 0} :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨(WittVector.teichmuller p ϖ ^ n, (p : WittVector p O) ^ m), rfl⟩
    filter_upwards [hU.mem_nhds (show x ∈ _ from ⟨h, hpm⟩)] with y hy
    exact hq.trans_le (Y.le_radius y hn hy.1)
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc
    have hq0 : (0 : ℝ) < q := (Y.radius_pos x).trans hq1
    have hq0' : 0 < q := by exact_mod_cast hq0
    have hnum : (q.num.toNat : ℝ) / q.den = q := by
      have h1 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
        rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0'.le)]
      rw [← Int.cast_natCast, h1]
      exact_mod_cast Rat.num_div_den q
    let _ : ValuativeRel (WittVector p O) := x.1
    have hx : x.1.vle ((p : WittVector p O) ^ q.num.toNat)
        (WittVector.teichmuller p ϖ ^ q.den) := by
      refine (x.1.vle_total _ _).resolve_right fun h => ?_
      have := Y.le_radius x q.den_pos h
      rw [hnum] at this
      exact absurd hq1 (not_lt.2 this)
    have hϖn : ¬ x.1.vle (WittVector.teichmuller p ϖ ^ q.den) 0 := fun h0 =>
      (Y.not_vle_zero x).2 (ValuativeRel.valuation_eq_zero_iff.1 (eq_zero_of_pow_eq_zero
        (by rw [← map_pow]; exact ValuativeRel.valuation_eq_zero_iff.2 h0)))
    have hU : IsOpen {y : Y p ϖ | y.1.vle ((p : WittVector p O) ^ q.num.toNat)
        (WittVector.teichmuller p ϖ ^ q.den) ∧ ¬ y.1.vle (WittVector.teichmuller p ϖ ^ q.den) 0} :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨((p : WittVector p O) ^ q.num.toNat, WittVector.teichmuller p ϖ ^ q.den), rfl⟩
    filter_upwards [hU.mem_nhds (show x ∈ _ from ⟨hx, hϖn⟩)] with y hy
    refine lt_of_le_of_lt ?_ hq2
    rw [← hnum]
    exact Y.radius_le y q.den_pos hy.1

/-- `φ` is the action induced by the lifted Frobenius `F` of `W(O)`: `|a(φ(x))| ≤ |b(φ(x))|` iff
`|F(a)(x)| ≤ |F(b)(x)|`. -/
theorem Y.frobeniusHomeomorph_vle [CharP O p] [PerfectRing O p] (x : Y p ϖ)
    (a b : WittVector p O) :
    (Y.frobeniusHomeomorph x).1.vle a b ↔
      x.1.vle (WittVector.frobenius a) (WittVector.frobenius b) :=
  Iff.rfl

/-- The inverse `φ⁻¹` undoes the lifted Frobenius: `|F(a)| ≤ |F(b)|` at `φ⁻¹(x)` iff
`|a| ≤ |b|` at `x`. -/
theorem Y.frobeniusHomeomorph_symm_vle [CharP O p] [PerfectRing O p] (x : Y p ϖ)
    (a b : WittVector p O) :
    (Y.frobeniusHomeomorph.symm x).1.vle (WittVector.frobenius a) (WittVector.frobenius b) ↔
      x.1.vle a b := by
  rw [← Y.frobeniusHomeomorph_vle, Homeomorph.apply_symm_apply]

/-- `α(φ(x)) = p · α(x)` for the homeomorphism `φ`: the radius map is `φ`-equivariant for
multiplication by `p` on `(0, ∞)`. -/
theorem Y.radius_frobeniusHomeomorph [CharP O p] [PerfectRing O p] (x : Y p ϖ) :
    (Y.frobeniusHomeomorph x).radius = p * x.radius :=
  Y.radius_frobenius x

/-- `α(φ⁻¹(x)) = α(x) / p`. -/
theorem Y.radius_frobeniusHomeomorph_symm [CharP O p] [PerfectRing O p] (x : Y p ϖ) :
    (Y.frobeniusHomeomorph.symm x).radius = x.radius / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := Y.radius_frobeniusHomeomorph (Y.frobeniusHomeomorph.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h, mul_div_cancel_left₀ _ hp]

/-- `α(φⁿ(x)) = pⁿ · α(x)` for every integer `n`. -/
theorem Y.radius_zpow_frobeniusHomeomorph [CharP O p] [PerfectRing O p] (n : ℤ) (x : Y p ϖ) :
    ((Y.frobeniusHomeomorph ^ n : Y p ϖ ≃ₜ Y p ϖ) x).radius = (p : ℝ) ^ n * x.radius := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, Y.radius_frobeniusHomeomorph, zpow_add_one₀ hp,
      mul_assoc]
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, Homeomorph.inv_apply,
      Y.radius_frobeniusHomeomorph_symm, zpow_sub_one₀ hp, div_eq_mul_inv, mul_assoc,
      mul_comm x.radius]

/-- The action of `φ^ℤ` on `Y_(0,∞)` is free: `φⁿ(x) ≠ x` for `n ≠ 0`. -/
theorem Y.zpow_frobeniusHomeomorph_ne [CharP O p] [PerfectRing O p] {n : ℤ} (hn : n ≠ 0)
    (x : Y p ϖ) : (Y.frobeniusHomeomorph ^ n : Y p ϖ ≃ₜ Y p ϖ) x ≠ x := by
  intro h
  have h1 := Y.radius_zpow_frobeniusHomeomorph n x
  rw [h] at h1
  have h2 : (p : ℝ) ^ n = 1 := by
    have := mul_right_cancel₀ (Y.radius_pos x).ne' (h1.symm.trans (one_mul _).symm)
    exact this
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact hn ((zpow_eq_one_iff_right₀ (by positivity) hp.ne').1 h2)

/-- `φ` has no fixed point on `Y_(0,∞)`. -/
theorem Y.frobeniusHomeomorph_ne [CharP O p] [PerfectRing O p] (x : Y p ϖ) :
    Y.frobeniusHomeomorph x ≠ x := by
  simpa using Y.zpow_frobeniusHomeomorph_ne one_ne_zero x

/-- The action of `φ^ℤ` on `Y_(0,∞)` is properly discontinuous: every point has a neighbourhood
`U` disjoint from all its translates `φⁿ(U)`, `n ≠ 0` (take `U = {2α(x)/3 < α < 4α(x)/3}`). -/
theorem Y.exists_nhds_disjoint_zpow_frobeniusHomeomorph [CharP O p] [PerfectRing O p]
    (x : Y p ϖ) : ∃ U ∈ nhds x, ∀ n : ℤ, n ≠ 0 →
      Disjoint ((Y.frobeniusHomeomorph ^ n : Y p ϖ ≃ₜ Y p ϖ) '' U) U := by
  have ha := Y.radius_pos x
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨Y.radius ⁻¹' Set.Ioo (x.radius * (2 / 3)) (x.radius * (4 / 3)),
    Y.continuous_radius.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by nlinarith) (by nlinarith)), fun n hn => ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ hz
  have hr := Y.radius_zpow_frobeniusHomeomorph n y
  have hy0 := Y.radius_pos y
  simp only [Set.mem_preimage, Set.mem_Ioo] at hy hz
  rw [hr] at hz
  rcases lt_or_gt_of_ne hn with h | h
  · have h1 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    have h2 : (p : ℝ) ^ (-1 : ℤ) ≤ 1 / 2 := by
      rw [zpow_neg_one, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hp
    nlinarith [mul_le_mul_of_nonneg_right (h1.trans h2) hy0.le]
  · have h1 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ n :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    rw [zpow_one] at h1
    nlinarith [mul_le_mul_of_nonneg_right (hp.trans h1) hy0.le]

/-- The action of `φ^ℤ` on `Y_(0,∞)` is properly discontinuous, in the form for compact sets:
for compact `K`, `L`, only finitely many translates `φⁿ(K)` meet `L`. -/
theorem Y.finite_zpow_frobeniusHomeomorph_inter [CharP O p] [PerfectRing O p]
    {K L : Set (Y p ϖ)} (hK : IsCompact K) (hL : IsCompact L) :
    {n : ℤ | ((Y.frobeniusHomeomorph ^ n : Y p ϖ ≃ₜ Y p ϖ) '' K ∩ L).Nonempty}.Finite := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simp
  obtain ⟨x₁, -, hx₁⟩ := hK.exists_isMinOn hKne Y.continuous_radius.continuousOn
  obtain ⟨x₂, -, hx₂⟩ := hK.exists_isMaxOn hKne Y.continuous_radius.continuousOn
  obtain ⟨y₁, -, hy₁⟩ := hL.exists_isMinOn hLne Y.continuous_radius.continuousOn
  obtain ⟨y₂, -, hy₂⟩ := hL.exists_isMaxOn hLne Y.continuous_radius.continuousOn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (y₂.radius / x₁.radius) hp
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (x₂.radius / y₁.radius) hp
  refine (Set.finite_Icc (-(M : ℤ)) N).subset ?_
  rintro n ⟨_, ⟨y, hyK, rfl⟩, hyL⟩
  have hr := Y.radius_zpow_frobeniusHomeomorph n y
  have h1 : x₁.radius ≤ y.radius := hx₁ hyK
  have h2 : y.radius ≤ x₂.radius := hx₂ hyK
  have h3 : y₁.radius ≤ (p : ℝ) ^ n * y.radius := hr ▸ hy₁ hyL
  have h4 : (p : ℝ) ^ n * y.radius ≤ y₂.radius := hr ▸ hy₂ hyL
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := zpow_pos (by linarith) n
  constructor
  · by_contra hlt
    have hle : n ≤ -(M : ℤ) := by omega
    have h5 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (-(M : ℤ)) := zpow_le_zpow_right₀ hp.le hle
    rw [zpow_neg, zpow_natCast] at h5
    have h6 : (p : ℝ) ^ M * y₁.radius ≤ x₂.radius := by
      have hpM : (0 : ℝ) < (p : ℝ) ^ M := pow_pos (by linarith) M
      calc (p : ℝ) ^ M * y₁.radius ≤ (p : ℝ) ^ M * ((p : ℝ) ^ n * y.radius) :=
            mul_le_mul_of_nonneg_left h3 hpM.le
        _ ≤ (p : ℝ) ^ M * (((p : ℝ) ^ M)⁻¹ * y.radius) := by
            gcongr
            exact (Y.radius_pos y).le
        _ = y.radius := by rw [← mul_assoc, mul_inv_cancel₀ hpM.ne', one_mul]
        _ ≤ x₂.radius := h2
    rw [div_lt_iff₀ (Y.radius_pos y₁)] at hM
    linarith
  · by_contra hlt
    have hle : (N : ℤ) ≤ n := by omega
    have h5 : (p : ℝ) ^ (N : ℤ) ≤ (p : ℝ) ^ n := zpow_le_zpow_right₀ hp.le hle
    rw [zpow_natCast] at h5
    have h6 : (p : ℝ) ^ N * x₁.radius ≤ y₂.radius :=
      (mul_le_mul h5 h1 (Y.radius_pos x₁).le hpn.le).trans h4
    rw [div_lt_iff₀ (Y.radius_pos x₁)] at hN
    linarith

end FrobeniusAction

end FarguesFontaine
