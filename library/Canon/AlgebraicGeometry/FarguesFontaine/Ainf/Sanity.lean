import Canon.AlgebraicGeometry.FarguesFontaine.Ainf
import Canon.RingTheory.Perfectoid.PeriodRing.Sanity

universe u

open CategoryTheory TopologicalSpace WittVector
open scoped NNReal ENNReal

noncomputable section

section Ainf

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- `A_inf` is perfect: its Witt vector Frobenius is bijective (it is not for `W(O)`, `O` not a
perfect ring of characteristic `p`).
Catalogue: nt-def-fontaine-s-period-ring-a-inf. -/
theorem Ainf.frobenius_bijective :
    Function.Bijective (WittVector.frobenius : Ainf O p →+* Ainf O p) := by
  simpa only [WittVector.frobeniusEquiv_apply] using
    (WittVector.frobeniusEquiv p (PreTilt O p)).bijective

/-- Agreement with Mathlib: `θ : A_inf → O`, `[x] ↦ x♯`, is surjective when the Frobenius of
`O/p` is.
Catalogue: nt-def-fontaine-s-period-ring-a-inf. -/
theorem Ainf.exists_theta [IsAdicComplete (Ideal.span {(p : O)}) O]
    (hF : Function.Surjective (frobenius (ModP O p) p)) :
    ∃ θ : Ainf O p →+* O, Function.Surjective θ ∧
      ∀ x : PreTilt O p, θ (teichmuller p x) = x.untilt :=
  ⟨fontaineTheta O p, surjective_fontaineTheta hF, fontaineTheta_teichmuller⟩

variable {O p}

/-- `θ(μ) = 0` when `ε♯ = 1`: `μ ∈ ker θ`.
Catalogue: nt-not-the-element-mu-epsilon-1-in-ainf. -/
theorem Ainf.fontaineTheta_mu [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p)
    (hε : ε.untilt = 1) : fontaineTheta O p (Ainf.mu ε) = 0 := by
  rw [Ainf.mu, map_sub, map_one, fontaineTheta_teichmuller, hε, sub_self]

/-- `φ(μ) = (1 + μ)ᵖ - 1`, i.e. `φ([ε]) = [ε]ᵖ`.
Catalogue: nt-not-the-element-mu-epsilon-1-in-ainf. -/
theorem Ainf.frobenius_mu (ε : PreTilt O p) :
    WittVector.frobenius (Ainf.mu ε) = (1 + Ainf.mu ε) ^ p - 1 := by
  rw [Ainf.mu, map_sub, map_one, WittVector.frobenius_eq_map_frobenius,
    WittVector.map_teichmuller, frobenius_def, map_pow]
  ring

/-- `μ ≠ 0` for `ε ≠ 1`.
Catalogue: nt-not-the-element-mu-epsilon-1-in-ainf. -/
theorem Ainf.mu_ne_zero {ε : PreTilt O p} (hε : ε ≠ 1) : Ainf.mu ε ≠ 0 := fun h => hε <| by
  have h' := congrArg WittVector.constantCoeff h
  rwa [Ainf.mu, map_sub, map_one, map_zero, constantCoeff_apply, teichmuller_coeff_zero,
    sub_eq_zero] at h'

end Ainf

namespace FarguesFontaine

variable (p : ℕ) [Fact p.Prime] (C : Type u) [NormedField C] [IsUltrametricDist C]
  [Fact ¬IsUnit (p : Valuation.valuationSubring (NormedField.valuation (K := C)))]

local notation "𝒪" => Valuation.valuationSubring (NormedField.valuation (K := C))

omit [Fact p.Prime] in
private theorem residue_natCast_eq_zero : (p : IsLocalRing.ResidueField 𝒪) = 0 := by
  rw [← map_natCast (IsLocalRing.residue 𝒪), IsLocalRing.residue_eq_zero_iff]
  exact (IsLocalRing.mem_maximalIdeal _).2 (Fact.out : ¬IsUnit (p : 𝒪))

/-- `x_k` is non-analytic: `|p|(x_k) = 0` and `|[ϖ]|(x_k) = 0` for `ϖ` in the maximal ideal.
Catalogue: nt-def-the-four-special-points-of-spa-ainf. -/
theorem xk_vle_zero (ϖ : PreTilt 𝒪 p) (hϖ : tiltResidue p C ϖ = 0) :
    (xk p C).vle (p : WittVector p (PreTilt 𝒪 p)) 0 ∧ (xk p C).vle (teichmuller p ϖ) 0 := by
  constructor <;> change _ ≤ _
  · simp only [map_natCast, residue_natCast_eq_zero, map_zero, le_refl]
  · simp only [RingHom.comp_apply, constantCoeff_apply, teichmuller_coeff_zero, hϖ, map_zero,
      le_refl]

/-- `x_{C♭}` lies over `p = 0` but not over `[ϖ] = 0`: `|p| = 0 ≠ |[ϖ]|` for `ϖ ≠ 0`.
Catalogue: nt-def-the-four-special-points-of-spa-ainf. -/
theorem xCTilt_vle_p {ϖ : PreTilt 𝒪 p} (hϖ : ϖ ≠ 0) :
    (xCTilt p C).vle (p : WittVector p (PreTilt 𝒪 p)) 0 ∧
      ¬ (xCTilt p C).vle (teichmuller p ϖ) 0 := by
  refine ⟨?_, fun h => hϖ ?_⟩
  · change _ ≤ _
    simp only [map_natCast, CharP.cast_eq_zero, map_zero, le_refl]
  · change _ ≤ _ at h
    rw [constantCoeff_apply, teichmuller_coeff_zero, map_zero, map_zero] at h
    exact (PreTilt.map_eq_zero _).1 (le_antisymm h zero_le)

/-- `κ(x_{C♭}) = 0`, for `ϖ ≠ 0`.
Catalogue: nt-con-the-adic-space-y-spa-w-o-c-xk-and-the-map-y-0. -/
theorem kappa_xCTilt {ϖ : PreTilt 𝒪 p} (hϖ : ϖ ≠ 0) : kappa p ϖ (xCTilt p C) = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨m, n, hn, rfl, h⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [CharP.cast_eq_zero, ENNReal.zero_div, le_refl]
  · exfalso
    change _ ≤ _ at h
    simp only [map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hm.ne', map_zero] at h
    rw [constantCoeff_apply, teichmuller_coeff_zero] at h
    exact hϖ ((PreTilt.map_eq_zero _).1 ((pow_eq_zero_iff hn.ne').1 (le_antisymm h zero_le)))

private theorem kappa_eq_natCast {O : Type u} [CommRing O] (ϖ : O)
    (v : ValuativeRel (WittVector p O)) (c : ℕ)
    (h : ∀ m n : ℕ, 0 < n →
      (v.vle (teichmuller p ϖ ^ n) ((p : WittVector p O) ^ m) ↔ m ≤ c * n)) :
    kappa p ϖ v = c := by
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨c, 1, one_pos, by rw [Nat.cast_one, div_one],
    (h c 1 one_pos).2 (mul_one c).ge⟩)
  rintro _ ⟨m, n, hn, rfl, hv⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.2 hn.ne'))
    (Or.inl (ENNReal.natCast_ne_top n))]
  exact_mod_cast (h m n hn).1 hv

private theorem norm_natCast_pos_lt_one [CharZero C] : 0 < ‖(p : C)‖ ∧ ‖(p : C)‖ < 1 := by
  refine ⟨norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), ?_⟩
  have := (Valuation.valuationSubring.integers _).isUnit_iff_valuation_eq_one.not.1
    (Fact.out : ¬IsUnit (p : 𝒪))
  have := lt_of_le_of_ne ((Valuation.valuationSubring.integers _).map_le_one _) this
  simpa only [map_natCast, NormedField.valuation_apply, ← NNReal.coe_lt_coe, coe_nnnorm,
    NNReal.coe_one] using this

private theorem iterate_frobenius_teichmuller (n : ℕ) (x : PreTilt 𝒪 p) :
    (WittVector.frobenius : WittVector p (PreTilt 𝒪 p) →+* _)^[n] (teichmuller p x) =
      teichmuller p x ^ p ^ n := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero, pow_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_pow, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, map_pow, ← pow_mul, ← pow_succ']

section PointC

variable
  [IsAdicComplete (Ideal.span {(p : Valuation.valuationSubring (NormedField.valuation (K := C)))})
    (Valuation.valuationSubring (NormedField.valuation (K := C)))]
  [CharZero C]

/-- `κ(φⁿ(x_C)) = pⁿ`, for `ϖ♯ = p` (the source's `ϖ = p♭`); `φ` acts on points by
pullback along the Witt vector Frobenius.
Catalogue: nt-def-the-four-special-points-of-spa-ainf. -/
theorem kappa_comap_frobenius_pow_infinityPoint (ϖ : PreTilt 𝒪 p)
    (hϖ : PreTilt.untilt ϖ = (p : 𝒪)) (n : ℕ) :
    kappa p ϖ ((infinityPoint p C).comap ((WittVector.frobenius :
      WittVector p (PreTilt 𝒪 p) →+* WittVector p (PreTilt 𝒪 p)) ^ n)) = (p : ℝ≥0∞) ^ n := by
  rw [← Nat.cast_pow]
  refine kappa_eq_natCast p ϖ _ _ fun m k hk => ?_
  obtain ⟨h0, h1⟩ := norm_natCast_pos_lt_one p C
  change NormedField.valuation _ ≤ NormedField.valuation _ ↔ _
  simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, RingHom.coe_pow, map_pow,
    map_natCast, RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
    iterate_frobenius_teichmuller, WittVector.fontaineTheta_teichmuller, hϖ,
    SubringClass.coe_natCast, ← pow_mul]
  rw [NNReal.coe_pow, NNReal.coe_pow, coe_nnnorm, pow_le_pow_iff_right_of_lt_one₀ h0 h1]

/-- `κ(x_C) = 1` , for `ϖ♯ = p` (the source's `ϖ = p♭`).
Catalogue: nt-def-the-four-special-points-of-spa-ainf. -/
theorem kappa_infinityPoint (ϖ : PreTilt 𝒪 p) (hϖ : PreTilt.untilt ϖ = (p : 𝒪)) :
    kappa p ϖ (infinityPoint p C) = 1 := by
  have := kappa_eq_natCast p ϖ (infinityPoint p C) 1 fun m k hk => by
    obtain ⟨h0, h1⟩ := norm_natCast_pos_lt_one p C
    change NormedField.valuation _ ≤ NormedField.valuation _ ↔ _
    simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, map_pow, map_natCast,
      RingHom.coe_comp, Function.comp_apply, ValuationSubring.coe_subtype,
      WittVector.fontaineTheta_teichmuller, hϖ, SubringClass.coe_natCast, one_mul]
    rw [NNReal.coe_pow, NNReal.coe_pow, coe_nnnorm, pow_le_pow_iff_right_of_lt_one₀ h0 h1]
  rwa [Nat.cast_one] at this

end PointC

section PointL

variable
  [CharP (IsLocalRing.ResidueField (Valuation.valuationSubring (NormedField.valuation (K := C)))) p]
  [PerfectRing (IsLocalRing.ResidueField
    (Valuation.valuationSubring (NormedField.valuation (K := C)))) p]

/-- `x_L` is the `p`-adic point: `0 < |p|(x_L) < 1`.
Catalogue: nt-def-the-four-special-points-of-spa-ainf. -/
theorem xL_p : ¬ (xL p C).vle (p : WittVector p (PreTilt 𝒪 p)) 0 ∧
    ¬ (xL p C).vle 1 (p : WittVector p (PreTilt 𝒪 p)) := by
  have hirr := WittVector.irreducible p (k := IsLocalRing.ResidueField 𝒪)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change _ ≤ _ at h
    simp only [map_natCast, map_zero] at h
    exact (wittResiduePrime p C).intValuation_ne_zero _ hirr.ne_zero (le_antisymm h zero_le)
  · change _ ≤ _ at h
    simp only [map_one, map_natCast] at h
    exact not_le.2 (((wittResiduePrime p C).intValuation_lt_one_iff_mem _).2
      ((IsLocalRing.mem_maximalIdeal _).2 hirr.not_isUnit)) h

/-- `κ(x_L) = ∞`, for `ϖ` in the maximal ideal.
Catalogue: nt-def-the-four-special-points-of-spa-ainf. -/
theorem kappa_xL {ϖ : PreTilt 𝒪 p} (hϖ : tiltResidue p C ϖ = 0) : kappa p ϖ (xL p C) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r =>
    le_sSup_of_le ⟨⌈r⌉₊, 1, one_pos, rfl, ?_⟩ ?_
  · change _ ≤ _
    rw [pow_one, map_teichmuller, hϖ, teichmuller_zero, map_zero]
    exact zero_le
  · rw [Nat.cast_one, div_one, ← ENNReal.coe_natCast, ENNReal.coe_le_coe]
    exact Nat.le_ceil r

end PointL

open scoped Classical in
/-- `x_k` is a point of `Spa A_inf` for `ϖ` over the maximal ideal, so `Y` removes an actual point
(`ker(W(O_C♭) → k) ⊇ (p, [ϖ])` is open, and the trivial valuation is bounded by `1`).
Catalogue: nt-con-the-adic-space-y-spa-w-o-c-xk-and-the-map-y-0. -/
theorem exists_spaAinf_eq_xk (ϖ : PreTilt 𝒪 p) (hϖ : tiltResidue p C ϖ = 0) :
    ∃ x : SpaAinf p ϖ, x.1 = xk p C := by
  let r := (tiltResidue p C).comp (WittVector.constantCoeff (p := p) (R := PreTilt 𝒪 p))
  have hI : idealOfDefinition p ϖ ≤ RingHom.ker r := Ideal.span_le.2 <| by
    rintro _ (rfl | rfl)
    · exact (RingHom.mem_ker).2 (by rw [map_natCast, residue_natCast_eq_zero])
    · exact (RingHom.mem_ker).2 (by
        rw [RingHom.comp_apply, constantCoeff_apply, teichmuller_coeff_zero, hϖ])
  refine ⟨⟨xk p C, fun b => ?_, fun a => ?_⟩, rfl⟩
  · let _ := (idealOfDefinition p ϖ).adicTopology
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    change ¬ (1 : Valuation _ ℝ≥0) (r b) ≤ (1 : Valuation _ ℝ≥0) (r a) at ha
    refine ((idealOfDefinition p ϖ).hasBasis_nhds_adic a).mem_iff.2 ⟨1, trivial, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ idealOfDefinition p ϖ := by simpa only [pow_one, SetLike.mem_coe] using hy
    have hry : r (a + y) = r a := by rw [map_add, RingHom.mem_ker.1 (hI hy'), add_zero]
    change ¬ (1 : Valuation _ ℝ≥0) (r b) ≤ (1 : Valuation _ ℝ≥0) (r (a + y))
    rwa [hry]
  · change (1 : Valuation _ ℝ≥0) (r a) ≤ (1 : Valuation _ ℝ≥0) (r 1)
    rw [map_one, Valuation.map_one]
    exact Valuation.one_apply_le_one _

/-- Agreement with Canon's `Spa`: `SpaAinf p ϖ` is homeomorphic to `Spa P` for every Huber pair `P`
on `W(O)` with the `(p, [ϖ])`-adic topology and `P⁺ = W(O)`.
Catalogue: nt-con-the-adic-space-y-spa-w-o-c-xk-and-the-map-y-0. -/
theorem SpaAinf.nonempty_homeomorph_spa {O : Type u} [CommRing O] (ϖ : O) :
    letI := (idealOfDefinition p ϖ).adicTopology
    ∀ P : HuberPair (WittVector p O), P.plus = ⊤ → Nonempty (SpaAinf p ϖ ≃ₜ Spa P) := by
  let _ := (idealOfDefinition p ϖ).adicTopology
  intro P hP
  let e : SpaAinf p ϖ ≃ Spa P := Equiv.subtypeEquivRight fun v =>
    and_congr Iff.rfl (by simp only [hP, Subring.mem_top, forall_const])
  refine ⟨{ toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }⟩ <;>
    refine continuous_generateFrom_iff.2 ?_ <;>
    rintro _ ⟨q, rfl⟩ <;>
    exact isOpen_generateFrom_of_mem ⟨q, rfl⟩

/-- `x_C` (Basic's `infinityPoint`, `a ↦ |θ(a)|`) is a point of `Y`, for `0 < |ϖ♯| < 1`.
Catalogue: nt-con-the-adic-space-y-spa-w-o-c-xk-and-the-map-y-0. -/
theorem YAinf.exists_infinityPoint [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪] [CharZero C]
    (ϖ : PreTilt 𝒪 p) (h0 : 0 < ‖((PreTilt.untilt ϖ : 𝒪) : C)‖)
    (h1 : ‖((PreTilt.untilt ϖ : 𝒪) : C)‖ < 1) :
    ∃ y : YAinf p C ϖ, y.1.1 = infinityPoint p C :=
  ⟨⟨⟨infinityPoint p C, (Y.infinity p C ϖ h0 h1).2.1, (Y.infinity p C ϖ h0 h1).2.2.1⟩,
    fun h => (Y.infinity p C ϖ h0 h1).2.2.2 <| by
    have hk := (xk_vle_zero p C 0 (map_zero _)).1
    rw [← h] at hk
    have h2 := (infinityPoint p C).mul_vle_mul_left hk (teichmuller p ϖ)
    rw [zero_mul] at h2
    exact h2⟩, rfl⟩

/-- `Y_[0,∞] = Y`.
Catalogue: nt-not-notation-y-i-for-the-space-y-spa-ainf-xk. -/
theorem YAinf.interval_univ (ϖ : PreTilt 𝒪 p) : YAinf.interval p C ϖ Set.univ = ⊤ := by
  refine Opens.ext ?_
  simp only [YAinf.interval, ne_eq, Set.preimage_univ, interior_univ, Opens.mk_univ,
    Opens.coe_top]

/-- `Y_{I ∩ J} = Y_I ∩ Y_J`.
Catalogue: nt-not-notation-y-i-for-the-space-y-spa-ainf-xk. -/
theorem YAinf.interval_inter (ϖ : PreTilt 𝒪 p) (I J : Set ℝ≥0∞) :
    YAinf.interval p C ϖ (I ∩ J) = YAinf.interval p C ϖ I ⊓ YAinf.interval p C ϖ J := by
  refine Opens.ext ?_
  simp only [YAinf.interval, ne_eq, Set.preimage_inter, interior_inter, Opens.coe_mk,
    Opens.mk_inf_mk, Set.inf_eq_inter]

/-- Degenerate case: `Y_∅ = ∅`.
Catalogue: nt-not-notation-y-i-for-the-space-y-spa-ainf-xk. -/
theorem YAinf.interval_empty (ϖ : PreTilt 𝒪 p) : YAinf.interval p C ϖ ∅ = ⊥ := by
  refine Opens.ext ?_
  simp only [YAinf.interval, Set.preimage_empty, interior_empty, Opens.mk_empty,
    Opens.coe_bot]

/-- `x_C ∉ Y_I` when `1 ∉ I`, for `ϖ♯ = p` (`κ(x_C) = 1`).
Catalogue: nt-not-notation-y-i-for-the-space-y-spa-ainf-xk. -/
theorem YAinf.not_mem_interval_of_infinityPoint [IsAdicComplete (Ideal.span {(p : 𝒪)}) 𝒪]
    [CharZero C] (ϖ : PreTilt 𝒪 p) (hϖ : PreTilt.untilt ϖ = (p : 𝒪)) (y : YAinf p C ϖ)
    (hy : y.1.1 = infinityPoint p C) (I : Set ℝ≥0∞) (hI : (1 : ℝ≥0∞) ∉ I) :
    y ∉ YAinf.interval p C ϖ I := fun h => hI <| by
  have := interior_subset h
  simpa only [Set.mem_preimage, hy, kappa_infinityPoint p C ϖ hϖ] using this

end FarguesFontaine

section Newton

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- The Newton polygon of the zero series is empty.
Catalogue: nt-def-newton-polygon-3. -/
theorem Valuation.newtonPolygon_zero : v.newtonPolygon 0 = ∅ := by
  simp only [Valuation.newtonPolygon, Pi.zero_apply, ne_eq, not_true_eq_false, map_zero,
    NNReal.coe_zero, Real.log_zero, neg_zero, false_and, exists_const, Set.ofPred_false,
    convexHull_empty]

/-- The Newton polygon of `[x] pⁱ` is the point `(val x, i) = (-log v(x), i)`.
Catalogue: nt-def-newton-polygon-3. -/
theorem Valuation.newtonPolygon_single (i : ℤ) {x : K} (hx : x ≠ 0) :
    v.newtonPolygon (Pi.single i x) = {(-Real.log (v x : ℝ), (i : ℝ))} := by
  rw [Valuation.newtonPolygon, ← convexHull_singleton (𝕜 := ℝ)]
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain rfl : j = i := by
      by_contra h
      simp only [ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, not_true_eq_false] at hj
    rw [Pi.single_eq_same]
  · rintro rfl
    exact ⟨i, by rwa [Pi.single_eq_same], by rw [Pi.single_eq_same]⟩

end Newton

/-- The trivial rank-one `φ`-module `(B, φ)` (the case `T = ℤ_p`), `φ_M(1 ⊗ m) = φ(m)`.
Catalogue: nt-def-module-4. -/
theorem DieudonneModule.trivial_frob_one_tmul {B : Type u} [CommRing B] (φ : B →+* B) (m : B) :
    (DieudonneModule.rankOne φ 1).frob.hom.hom (TensorProduct.tmul B
        (show (ModuleCat.restrictScalars φ).obj (ModuleCat.of B B) from (1 : B))
        (show (DieudonneModule.rankOne φ 1).carrier from m)) = (φ m : B) := by
  rw [DieudonneModule.rankOne_frob_one_tmul, Units.val_one, one_mul]

/-- Degenerate case: the zero module is a terminal `φ`-module, every `M` having exactly one
morphism to it.
Catalogue: nt-def-module-4. -/
theorem DieudonneModule.exists_subsingleton_unique_hom {B : Type u} [CommRing B] (φ : B →+* B) :
    ∃ Z : DieudonneModule φ, Subsingleton Z.carrier ∧ ∀ M : DieudonneModule φ,
      Nonempty (Unique (M ⟶ Z)) := by
  obtain ⟨Z, hZ⟩ := DieudonneModule.exists_subsingleton φ
  have h0 := ModuleCat.isZero_of_subsingleton Z.carrier
  refine ⟨Z, hZ, fun M => ⟨⟨⟨⟨0, h0.eq_of_tgt _ _⟩⟩, fun f => ?_⟩⟩⟩
  exact DieudonneModule.Hom.hom_injective (h0.eq_of_tgt _ _)
