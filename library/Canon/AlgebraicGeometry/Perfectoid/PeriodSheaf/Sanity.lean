import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf
import Canon.Lemmas.ComplementaryLemmas.PerfectoidTorus.Basic
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Completion
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Constants
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Disc
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.LineConnection
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Localisation
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.PowerSeriesDerivation
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.ZMod
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.MetricSpace.Ultra.Basic

namespace PeriodSheaf.Sanity

open TensorProduct PeriodSheaf Polynomial ComplementaryLemmas

universe u

private theorem subsingleton_adicCompletion_top (R : Type*) [CommRing R] :
    Subsingleton (AdicCompletion (⊤ : Ideal R) R) := by
  refine ⟨fun x y => AdicCompletion.ext_evalₐ fun n => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (⊤ : Ideal R) n x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (⊤ : Ideal R) n y)
  rw [← ha, ← hb, Ideal.Quotient.eq, Ideal.top_pow]
  trivial

private theorem nontrivial_away {S : Type*} [CommRing S] (x : S) (h : ∀ n : ℕ, x ^ n ≠ 0) :
    Nontrivial (Localization.Away x) := by
  refine ⟨0, 1, fun h0 => ?_⟩
  rw [← map_one (algebraMap S (Localization.Away x)), eq_comm,
    IsLocalization.map_eq_zero_iff (Submonoid.powers x)] at h0
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h0
  exact h n (by simpa using hn)

/-- In the rank-one case `K⁺ = O_K = {‖x‖ ≤ 1}` is an open bounded valuation subring. -/
theorem isOpenBounded_integers (K : Type*) [NormedField K] [IsUltrametricDist K] :
    (NormedField.valuation (K := K)).valuationSubring.IsOpenBounded := by
  have hset : ((NormedField.valuation (K := K)).valuationSubring : Set K) =
      Metric.closedBall 0 1 := by
    ext x
    simp [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  refine ⟨hset ▸ IsUltrametricDist.isOpen_closedBall 0 one_ne_zero, fun U hU => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun v hv s hs => hball ?_⟩
  rw [hset, Metric.mem_closedBall, dist_zero_right] at hs
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_mul]
  calc ‖v‖ * ‖s‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ < ε := by rwa [mul_one]

/-- The whole field is not bounded, so `⊤` is not an admissible `K⁺`. -/
theorem not_isOpenBounded_top (K : Type*) [NontriviallyNormedField K] :
    ¬ (⊤ : ValuationSubring K).IsOpenBounded := by
  rintro ⟨-, hb⟩
  obtain ⟨V, hV, hVU⟩ := hb (Metric.ball 0 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨x, hx0, hxε⟩ := NormedField.exists_norm_lt K hε
  have hx : x ≠ 0 := norm_pos_iff.mp hx0
  have h := hVU x (hεV (mem_ball_zero_iff.mpr hxε)) x⁻¹ (ValuationSubring.mem_top x⁻¹)
  rw [mul_inv_cancel₀ hx, mem_ball_zero_iff, norm_one] at h
  exact lt_irrefl _ h

/-- If `p` is invertible in `O_X⁺(U)` (e.g. `U = ∅`, or a `ℚ`-algebra), `Ô_X⁺(U) = 0`. -/
theorem completedPlus_subsingleton_of_isUnit (R : Type*) [CommRing R] (p : ℕ)
    (hp : IsUnit (p : R)) : Subsingleton (CompletedPlus R p) := by
  unfold CompletedPlus
  rw [Ideal.span_singleton_eq_top.mpr hp]
  exact subsingleton_adicCompletion_top R

private theorem int_adicCompletion_pow_ne_zero (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (p : AdicCompletion (Ideal.span {((p : ℕ) : ℤ)}) ℤ) ^ n ≠ 0 := by
  intro h
  have h2 := congrArg (AdicCompletion.evalₐ (Ideal.span {((p : ℕ) : ℤ)}) (n + 1)) h
  rw [map_pow, map_natCast, map_zero, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
  have hle := Int.le_of_dvd (pow_pos (by omega) n) h2
  have hlt : (p : ℤ) ^ n < (p : ℤ) ^ (n + 1) := pow_lt_pow_right₀ hp1 (Nat.lt_succ_self n)
  omega

/-- `p` is not nilpotent in `Ô⁺` for `O⁺ = ℤ` (`Ô⁺ = ℤ_p`): `pⁿ ≠ 0` for every `n`. -/
theorem completedPlus_int_pow_ne_zero (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (p : CompletedPlus ℤ p) ^ n ≠ 0 :=
  int_adicCompletion_pow_ne_zero p n

/-- `p` is a unit in `Ô_X(U)`. -/
theorem completed_isUnit_p (R : Type*) [CommRing R] (p : ℕ) : IsUnit (p : Completed R p) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Completed R p) (p : CompletedPlus R p)

/-- `Ô(U) ≠ 0` for `O⁺(U) = ℤ` (`Ô = ℚ_p`). -/
theorem completed_int_nontrivial (p : ℕ) [Fact p.Prime] : Nontrivial (Completed ℤ p) :=
  nontrivial_away _ (completedPlus_int_pow_ne_zero p)

/-- `Ô⁺(U) = O⁺(U)` when `O⁺(U)` is already `p`-adically complete. -/
theorem completedPlus_ringEquiv_of_isAdicComplete (R : Type*) [CommRing R] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p : R)}) R] : Nonempty (CompletedPlus R p ≃+* R) :=
  ⟨(AdicCompletion.ofAlgEquiv (Ideal.span {(p : R)})).symm.toRingEquiv⟩

/-- The pseudo-uniformizer `ϖ` is a unit in `Ô^♭(U) = Ô^{♭+}(U)[1/ϖ]`. -/
theorem completedTilt_isUnit (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : CompletedPlus R p)] (ϖ : PreTilt (CompletedPlus R p) p) :
    IsUnit (algebraMap _ (CompletedTilt R p ϖ) ϖ) :=
  IsLocalization.Away.algebraMap_isUnit ϖ

/-- Inverting `ϖ = 0` (not a pseudo-uniformizer) gives the zero ring. -/
theorem completedTilt_zero_subsingleton (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : CompletedPlus R p)] : Subsingleton (CompletedTilt R p 0) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := CompletedTilt R p 0)
    (0 : PreTilt (CompletedPlus R p) p)
  rw [map_zero, isUnit_zero_iff] at h
  exact subsingleton_of_zero_eq_one h

/-- Mathlib's Fontaine map at `R = Ô⁺(U)` lands in `Ô(U) = Completed R p`. -/
theorem fontaineThetaInvertP_completedPlus (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : CompletedPlus R p)] :
    Nonempty (Localization.Away (p : WittVector p (PreTilt (CompletedPlus R p) p)) →+*
      Completed R p) :=
  ⟨fontaineThetaInvertP (CompletedPlus R p) p⟩

/-- Test, general integral perfectoid `R`: `BdRPlus` at Mathlib's `θ` is Mathlib's `B_dR⁺`. -/
theorem bdRPlus_fontaineThetaInvertP (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R] :
    Nonempty (BdRPlus (fontaineThetaInvertP R p) ≃+* BDeRhamPlus R p) :=
  ⟨RingEquiv.refl _⟩

/-- `B_dR⁺(U)` at `R = Ô⁺(U)`, using the module's completeness instance for `CompletedPlus`. -/
theorem bdRPlus_completedPlus (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : CompletedPlus R p)] :
    Nonempty (BdRPlus (fontaineThetaInvertP (CompletedPlus R p) p) ≃+*
      BDeRhamPlus (CompletedPlus R p) p) :=
  ⟨RingEquiv.refl _⟩

/-- For `X = Spa(ℂ_p, O_{ℂ_p})`: Fontaine's classical `B_dR⁺`. -/
theorem bdRPlus_padicComplexInt (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : 𝓞_ℂ_[p])]
    [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]] :
    Nonempty (BdRPlus (fontaineThetaInvertP 𝓞_ℂ_[p] p) ≃+* BDeRhamPlus 𝓞_ℂ_[p] p) :=
  ⟨RingEquiv.refl _⟩

/-- Test, `B_dR` half: for `ξ` a generator of `ker θ`, `BdR` at Mathlib's `θ` is Mathlib's
choice-free `BDeRham R p` (written out, as `BDeRham` carries no ring instance): inverting one
generator of `ker θ` inverts every generator. -/
theorem bdR_ringEquiv_bDeRham (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
    (ξ : Localization.Away (p : WittVector p (PreTilt R p)))
    (hξ : RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {ξ}) :
    Nonempty (BdR (fontaineThetaInvertP R p) ξ ≃+*
      Localization (M := BDeRhamPlus R p) (Submonoid.closure
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
          {a | RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {a}}))) := by
  let S : Submonoid (BdRPlus (fontaineThetaInvertP R p)) := Submonoid.closure
    (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ''
      {a | RingHom.ker (fontaineThetaInvertP R p) = Ideal.span {a}})
  have h₁ : Submonoid.powers (algebraMap _ (BdRPlus (fontaineThetaInvertP R p)) ξ) ≤ S :=
    Submonoid.powers_le.mpr (Submonoid.subset_closure ⟨ξ, hξ, rfl⟩)
  have h₂ : ∀ s ∈ S, ∃ m ∈ Submonoid.powers
      (algebraMap _ (BdRPlus (fontaineThetaInvertP R p)) ξ), s ∣ m := by
    intro s hs
    induction hs using Submonoid.closure_induction with
    | mem s hs =>
      obtain ⟨a, ha, rfl⟩ := hs
      refine ⟨_, Submonoid.mem_powers _, ?_⟩
      change algebraMap _ (BdRPlus (fontaineThetaInvertP R p)) a ∣ _
      refine map_dvd _ ?_
      rw [← Ideal.mem_span_singleton, ← (ha : _ = Ideal.span {a}), hξ]
      exact Ideal.mem_span_singleton_self ξ
    | one => exact ⟨1, one_mem _, dvd_rfl⟩
    | mul s t _ _ hs ht =>
      obtain ⟨m, hm, hsm⟩ := hs
      obtain ⟨n, hn, htn⟩ := ht
      exact ⟨m * n, mul_mem hm hn, mul_dvd_mul hsm htn⟩
  have : IsLocalization S (BdR (fontaineThetaInvertP R p) ξ) :=
    IsLocalization.of_le_of_exists_dvd _ S h₁ h₂
  exact ⟨(IsLocalization.algEquiv S (BdR (fontaineThetaInvertP R p) ξ)
    (Localization S)).toRingEquiv⟩

/-- If `Ô_X(U) = 0` (e.g. `U = ∅`) then `B_dR⁺(U) = 0`. -/
theorem bdRPlus_subsingleton {A B : Type*} [CommRing A] [CommRing B] [Subsingleton B]
    (θ : A →+* B) : Subsingleton (BdRPlus θ) := by
  have h : RingHom.ker θ = ⊤ :=
    eq_top_iff.mpr fun x _ => (RingHom.mem_ker).mpr (Subsingleton.elim _ _)
  unfold BdRPlus
  rw [h]
  exact subsingleton_adicCompletion_top A

/-- If `Ô_X(U) ≠ 0` then `B_dR⁺(U) ≠ 0`. -/
theorem bdRPlus_nontrivial {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (θ : A →+* B) : Nontrivial (BdRPlus θ) := by
  refine ⟨0, 1, fun h => ?_⟩
  have h2 := congrArg (AdicCompletion.evalₐ (RingHom.ker θ) 1) h
  rw [map_zero, map_one, eq_comm, pow_one, ← map_one (Ideal.Quotient.mk _),
    Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, map_one] at h2
  exact one_ne_zero h2

/-- Toy model `θ : ℤ → 𝔽_p`: `B_dR⁺ = ℤ_p` is a completion, not the quotient `A/ker θ = Ô`:
`p ≠ 0` in it. -/
theorem bdRPlus_natCast_ne_zero (p : ℕ) [Fact p.Prime] :
    (p : BdRPlus (Int.castRingHom (ZMod p))) ≠ 0 := by
  unfold BdRPlus
  rw [ZMod.ker_intCastRingHom]
  simpa using int_adicCompletion_pow_ne_zero p 1

/-- `ξ` is a unit in `B_dR`. -/
theorem bdR_isUnit_xi {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (ξ : A) :
    IsUnit (algebraMap (BdRPlus θ) (BdR θ ξ) (algebraMap A (BdRPlus θ) ξ)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- Toy model `θ : ℤ → 𝔽_p`, `ξ = p`: `B_dR = ℚ_p ≠ 0`. -/
theorem bdR_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial (BdR (Int.castRingHom (ZMod p)) (p : ℤ)) := by
  unfold BdR BdRPlus
  rw [ZMod.ker_intCastRingHom]
  exact nontrivial_away _ fun n => by simpa using int_adicCompletion_pow_ne_zero p n

/-- `Fil^i B_dR = ξ^i B_dR⁺` for `i ≥ 0`. -/
theorem bdR_fil_natCast {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (ξ : A) (i : ℕ) :
    BdR.fil θ ξ i = Submodule.span (BdRPlus θ)
      {algebraMap (BdRPlus θ) (BdR θ ξ) (algebraMap A (BdRPlus θ) ξ) ^ i} := by
  ext z
  simp [BdR.fil]

/-- `ξ⁻¹ ∈ Fil^{-1} B_dR`. -/
theorem bdR_inv_xi_mem_fil_neg_one {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B)
    (ξ : A) : (((bdR_isUnit_xi θ ξ).unit⁻¹ : (BdR θ ξ)ˣ) : BdR θ ξ) ∈ BdR.fil θ ξ (-1) := by
  rw [BdR.fil, Submodule.mem_comap, LinearMap.mulLeft_apply]
  simp only [neg_neg, Int.reduceToNat, pow_one, pow_zero]
  rw [IsUnit.mul_val_inv]
  exact Submodule.subset_span rfl

/-- `Fil^{i+1} B_dR ⊆ Fil^i B_dR` for `i ≥ 0`. -/
theorem bdR_fil_succ_le {A B : Type*} [CommRing A] [CommRing B] (θ : A →+* B) (ξ : A) (i : ℕ) :
    BdR.fil θ ξ (i + 1 : ℕ) ≤ BdR.fil θ ξ i := by
  rw [bdR_fil_natCast, bdR_fil_natCast, Submodule.span_singleton_le_iff_mem, pow_succ',
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

section Structural

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

/-- If `Ô_X(U) = 0` then `OB_dR⁺(U) = 0`. -/
theorem oBdRPlus_subsingleton [Subsingleton (Localization.Away (p : O))] :
    Subsingleton (OBdRPlus p ι θ) :=
  bdRPlus_subsingleton (thetaO p ι θ)

/-- If `Ô_X(U) ≠ 0` then `OB_dR⁺(U) ≠ 0`. -/
theorem oBdRPlus_nontrivial [Nontrivial (Localization.Away (p : O))] :
    Nontrivial (OBdRPlus p ι θ) :=
  bdRPlus_nontrivial (thetaO p ι θ)

/-- `1 ⊗ ξ` is a unit in `OB_dR`. -/
theorem oBdR_isUnit_xi (ξ : Ainf) :
    IsUnit (algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ)
      (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ))) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- If `Ô_X(U) = 0` then `OB_dR(U) = 0`. -/
theorem oBdR_subsingleton [Subsingleton (Localization.Away (p : O))] (ξ : Ainf) :
    Subsingleton (OBdR p ι θ ξ) := by
  have := oBdRPlus_subsingleton p ι θ
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ)),
    ← map_one (algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ)),
    Subsingleton.elim (0 : OBdRPlus p ι θ) 1]

/-- `B_dR → OB_dR` extends `B_dR⁺ → OB_dR⁺`. -/
theorem toOBdR_algebraMap (ξ : Ainf) (x : BdRPlus (thetaInvertP p θ)) :
    BdR.toOBdR p ι θ ξ (algebraMap _ _ x) =
      algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ) (BdRPlus.toOBdRPlus p ι θ x) :=
  IsLocalization.lift_eq _ _

/-- `Fil^0 OB_dR⁺ = OB_dR⁺`. -/
theorem oBdRPlus_fil_zero : OBdRPlus.fil p ι θ 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (kerThetaO p ι θ) 0 x)
  refine hy.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
  rw [pow_zero, Ideal.one_eq_top]
  trivial

/-- `(ker θ_O)^i ⊆ Fil^i OB_dR⁺`: the filtration is the `ker θ_O`-adic one. -/
theorem algebraMap_mem_oBdRPlus_fil (i : ℕ) {t : CompletedOBinf p W A Ainf}
    (ht : t ∈ kerThetaO p ι θ ^ i) :
    algebraMap (CompletedOBinf p W A Ainf) (OBdRPlus p ι θ) t ∈ OBdRPlus.fil p ι θ i :=
  (AdicCompletion.evalₐ_of (kerThetaO p ι θ) i t).trans (Ideal.Quotient.eq_zero_iff_mem.mpr ht)

/-- `Fil^i OB_dR⁺ ⊆ Fil^i OB_dR`. -/
theorem algebraMap_mem_oBdR_fil (ξ : Ainf) (i : ℕ) {x : OBdRPlus p ι θ}
    (hx : x ∈ OBdRPlus.fil p ι θ i) :
    algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ) x ∈ OBdR.fil p ι θ ξ i :=
  Submodule.subset_span ⟨0, x, by simpa using hx,
    (IsLocalization.mk'_one (OBdR p ι θ ξ) x).symm.trans
      (congrArg (IsLocalization.mk' (OBdR p ι θ ξ) x) (Subtype.ext (pow_zero _).symm))⟩

variable {Ω : Type u} [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]
  (d : Derivation W A Ω)

/-- The connection of `OB_dR` extends the connection of `OB_dR⁺`. -/
theorem connectionOBdR_algebraMap (ξ : Ainf) (x : OBdRPlus p ι θ) :
    connectionOBdR p ι θ d ξ (algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ) x) =
      1 ⊗ₜ connection p ι θ d x := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := OBdR p ι θ ξ)
    (Submonoid.powers (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ)))
  exact etaleDerivation_algebraMap (OBdR p ι θ ξ) (connection p ι θ d) x

end Structural

section Lattice

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]
  (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (d : Derivation W A Ω)

/-- For `E = O_X(U)` with the connection `f ↦ d f + f ω`, the elements of `M₀` are the solutions of
`∇x + x ω = 0`. -/
theorem tmul_one_mem_deRhamLattice_iff (ω : Localization.Away (p : A) ⊗[A] Ω)
    (x : OBdRPlus p ι θ) :
    x ⊗ₜ (1 : Localization.Away (p : A)) ∈ deRhamLattice p ι θ d
        (lineConnection (derivationInvertP p d) ω) (lineConnection_leibniz _ ω) ↔
      connection p ι θ d x + x • omegaToOBdRPlus p ι θ Ω ω = 0 := by
  rw [deRhamLattice, AddMonoidHom.mem_ker, connectionTensor, pullbackConnection,
    TensorProduct.liftAddHom_tmul]
  simp only [lineConnection, AddMonoidHom.mk'_apply, Derivation.map_one_eq_zero, zero_add, one_smul,
    LinearMap.rTensor_tmul, ← add_tmul]
  constructor
  · intro h
    simpa using congrArg (TensorProduct.rid (Localization.Away (p : A)) (OBdRPlusOmega p ι θ Ω)) h
  · intro h
    exact (congrArg (· ⊗ₜ (1 : Localization.Away (p : A))) h).trans (zero_tmul _ _)

/-- The connection of `OB_dR⁺ ⊗ E` is linear over the horizontal elements of `OB_dR⁺`. -/
theorem connectionTensor_smul {E : Type u} [AddCommGroup E] [Module (Localization.Away (p : A)) E]
    (nablaE : E →+ (Localization.Away (p : A) ⊗[A] Ω) ⊗[Localization.Away (p : A)] E)
    (hE : ∀ (a : Localization.Away (p : A)) (e : E),
      nablaE (a • e) = a • nablaE e + derivationInvertP p d a ⊗ₜ e) {y : OBdRPlus p ι θ}
    (hy : connection p ι θ d y = 0) (z : OBdRPlus p ι θ ⊗[Localization.Away (p : A)] E) :
    connectionTensor p ι θ d nablaE hE (y • z) = y • connectionTensor p ι θ d nablaE hE z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add z z' h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
  | tmul x e =>
    rw [smul_tmul', connectionTensor, pullbackConnection, liftAddHom_tmul, liftAddHom_tmul]
    simp only [AddMonoidHom.mk'_apply]
    rw [smul_eq_mul, Derivation.leibniz, hy, smul_zero, add_zero, smul_add, smul_tmul']
    congr 1
    induction nablaE e using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add w w' h h' => rw [map_add, h, h', map_add, smul_add]
    | tmul ω e =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul']
      exact congrArg (· ⊗ₜ e) (mul_smul y x _)

end Lattice

/-- The zero local system gives `M = 0`. -/
theorem etaleLattice_subsingleton (Zp Bp L : Type) [CommRing Zp] [CommRing Bp] [Algebra Zp Bp]
    [AddCommGroup L] [Module Zp L] [Subsingleton L] : Subsingleton (EtaleLattice Zp Bp L) := by
  have h : ∀ z : Bp ⊗[Zp] L, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul b l => rw [Subsingleton.elim l 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-- The trivial local system `Ẑ_p` gives `M ≅ B_dR⁺`, free of rank one. -/
theorem etaleLattice_self (Zp Bp : Type) [CommRing Zp] [CommRing Bp] [Algebra Zp Bp] :
    Nonempty (EtaleLattice Zp Bp Zp ≃ₗ[Bp] Bp) :=
  ⟨TensorProduct.AlgebraTensorModule.rid Zp Bp Bp⟩

section HodgeTate

variable {Bp : Type} [CommRing Bp]

/-- Trivial Hodge filtration `Fil^j M₀ = ξ^j M₀` with `M = M₀ = B_dR⁺` (Hodge–Tate weight 0):
`Fil_{-1} = 0`. -/
theorem hodgeTateFil_trivial_neg_one (ξ : Bp) :
    hodgeTateFil ξ (⊤ : Submodule Bp Bp) (fun j => Ideal.span {ξ ^ j.toNat}) (-1) = ⊥ := by
  rw [eq_bot_iff, hodgeTateFil, Submodule.map_le_iff_le_comap, Submodule.comap_bot,
    Submodule.ker_mkQ]
  rintro ⟨x, hx0⟩ hx
  simp only [neg_neg, Submodule.mem_comap, Submodule.subtype_apply] at hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (by simpa using hx)
  have he : (⟨c * ξ, hx0⟩ : (⊤ : Submodule Bp Bp)) = ξ • ⟨c, trivial⟩ := by
    ext; simp [mul_comm]
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ξ) trivial

/-- Trivial Hodge filtration with `M = M₀ = B_dR⁺`: `Fil_0` is everything. -/
theorem hodgeTateFil_trivial_zero (ξ : Bp) :
    hodgeTateFil ξ (⊤ : Submodule Bp Bp) (fun j => Ideal.span {ξ ^ j.toNat}) 0 = ⊤ := by
  simp [hodgeTateFil, Submodule.range_mkQ]

/-- A decreasing `Fil^• M₀` gives an ascending Hodge–Tate filtration. -/
theorem hodgeTateFil_monotone {V : Type} [AddCommGroup V] [Module Bp V] (ξ : Bp)
    (M : Submodule Bp V) (F : ℤ → Submodule Bp V) (hF : Antitone F) :
    Monotone (hodgeTateFil ξ M F) :=
  fun _ _ hij => Submodule.map_mono (Submodule.comap_mono (hF (neg_le_neg hij)))

end HodgeTate

end PeriodSheaf.Sanity

namespace ComplementaryLemmas.PeriodSheafSanity

open TensorProduct PeriodSheaf PeriodSheaf.Sanity Polynomial ComplementaryLemmas.PeriodRing

universe u

/-- The map on completions induced by `f : R → S` is `f` on residue classes. -/
theorem evalₐ_adicMap {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    (f : R →+* S) (hf : I ≤ J.comap f) (x : AdicCompletion I R) (n : ℕ) {b : R}
    (hb : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk (I ^ n) b) :
    AdicCompletion.evalₐ J n (adicMap I J f hf x) = Ideal.Quotient.mk (J ^ n) (f b) := by
  have h := congrArg (Ideal.quotientMap (J ^ n) f
    ((Ideal.pow_right_mono hf n).trans (Ideal.le_comap_pow f n))) hb
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  exact h

/-- The completion of a ring with a coordinate, with the elements of the completion of `B`. -/
theorem exists_completionEquiv {B C : Type*} [CommRing B] [CommRing C] {f : B →+* C} {x : C}
    (hx : IsCoordinate f x) (J : Ideal B) (I : Ideal C) (hI : I = J.map f ⊔ Ideal.span {x})
    (h : J ≤ I.comap f) : ∃ e : PowerSeries (AdicCompletion J B) ≃+* AdicCompletion I C,
      e PowerSeries.X = algebraMap C _ x ∧ ∀ b, e (PowerSeries.C b) = adicMap J I f h b := by
  subst hI
  refine ⟨hx.completionEquiv J, hx.completionEquiv_X J, fun b => AdicCompletion.ext_evalₐ fun n => ?_⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ J n b)
  refine (IsCoordinate.evalₐ_seriesMap J n _).trans ?_
  rw [IsCoordinate.seriesEval, ← Polynomial.coe_C, nilpotentEval_coe, Polynomial.eval₂_C,
    evalₐ_adicMap J _ f h b n ha.symm]
  exact congrArg (IsCoordinate.quotientPowMap f J x n) ha.symm

/-- A free module of rank one stays free after extension of scalars. -/
theorem bijective_smul_one_tmul {R N : Type*} (C : Type*) [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup N] [Module R N] (e : N ≃ₗ[R] R) {n : N} (hn : e n = 1) :
    Function.Bijective fun c : C => c • ((1 : C) ⊗ₜ[R] n) := by
  let e' : C ⊗[R] N ≃ₗ[C] C :=
    AlgebraTensorModule.congr (LinearEquiv.refl C C) e ≪≫ₗ AlgebraTensorModule.rid R C C
  have h (c : C) : c • ((1 : C) ⊗ₜ[R] n) = e'.symm c := by
    rw [LinearEquiv.eq_symm_apply, map_smul]
    simp [e', hn]
  simp only [h]
  exact e'.symm.bijective

/-- The positive integers are units of `𝔹_inf`, for a prime `p`. -/
theorem isUnit_natCast_away (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (m : ℕ) (hm : m ≠ 0) :
    IsUnit (m : Localization.Away (p : R)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have h1 : IsUnit (p : Localization.Away (p : R)) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : R)) (p : R)
  have h2 : IsUnit (m' : R) := by
    have hc : IsCoprime (m' : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm').symm
    obtain ⟨a, b, hab⟩ := hc
    have h3 : (a : R) * m' = 1 - b * p := by
      have := congrArg (Int.cast : ℤ → R) hab
      push_cast at this
      linear_combination this
    have h4 : (p : R) ∈ (⊥ : Ideal R).jacobson :=
      IsAdicComplete.le_jacobson_bot (Ideal.span {(p : R)}) (Ideal.mem_span_singleton_self _)
    have h5 := Ideal.mem_jacobson_bot.mp h4 (-b)
    refine isUnit_of_mul_isUnit_right (x := (a : R)) ?_
    rw [h3]
    convert h5 using 1
    ring
  rw [Nat.cast_mul, Nat.cast_pow]
  refine (h1.pow k).mul ?_
  simpa using h2.map (algebraMap R (Localization.Away (p : R)))

section Horizontal

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω] (d : Derivation W A Ω)

omit [Algebra W O] [CommRing O] [IsAdicComplete (Ideal.span {(p : O)}) O] in
/-- `𝔹_inf` is horizontal in `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]`. -/
theorem connectionCompleted_binfToCompleted (b : Localization.Away (p : Ainf)) :
    connectionCompleted p d Ainf (binfToCompleted p b) = 0 := by
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (p : Ainf)) b
  have hu : IsUnit (((p ^ n : ℕ) : CompletedOBinf p W A Ainf)) := by
    simpa using (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (p : Ainf))
      (p : Ainf)).pow n).map (binfToCompleted (W := W) (A := A) p))
  have h1 := congrArg (fun x => connectionCompleted p d Ainf (binfToCompleted p x)) h
  simp only [map_mul, map_natCast, binfToCompleted_algebraMap, ← Nat.cast_pow,
    Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, connectionCompleted_algebraMap,
    connectionInfOB_tmul, Derivation.map_one_eq_zero, tmul_zero, map_zero] at h1
  exact hu.smul_eq_zero.mp h1

variable (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

/-- `𝔹_dR⁺` is horizontal in `OB_dR⁺`. -/
theorem connection_toOBdRPlus (w : BdRPlus (thetaInvertP p θ)) :
    connection p ι θ d (BdRPlus.toOBdRPlus p ι θ w) = 0 := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ w
  refine AdicCompletion.ext fun n => ?_
  change Submodule.Quotient.mk (connectionCompleted p d Ainf (binfToCompleted p (c (n + 1)))) = 0
  rw [connectionCompleted_binfToCompleted, Submodule.Quotient.mk_zero]

/-- If the horizontal elements of `OB_dR⁺` are those of `𝔹_dR⁺`, then the horizontal elements of
`OB_dR` are those of `𝔹_dR`. -/
theorem connectionOBdR_eq_zero_iff_of {d : Derivation W A Ω} (h : ∀ x : OBdRPlus p ι θ,
      connection p ι θ d x = 0 ↔ x ∈ (BdRPlus.toOBdRPlus p ι θ).range) (ξ : Ainf)
    (z : OBdR p ι θ ξ) :
    connectionOBdR p ι θ d ξ z = 0 ↔ z ∈ (BdR.toOBdR p ι θ ξ).range := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := OBdR p ι θ ξ)
    (Submonoid.powers (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ)))
  have hs : connection p ι θ d (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ)) = 0 :=
    (h _).mpr ⟨_, toOBdRPlus_algebraMap p ι θ ξ⟩
  have hpow (n : ℕ) : algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ)
      (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ) ^ n) =
        BdR.toOBdR p ι θ ξ (algebraMap _ _ (algebraMap (Localization.Away (p : Ainf))
          (BdRPlus (thetaInvertP p θ)) (algebraMap Ainf _ ξ) ^ n)) := by
    rw [toOBdR_algebraMap, map_pow (BdRPlus.toOBdRPlus p ι θ), toOBdRPlus_algebraMap]
  rw [connectionOBdR, etaleDerivation_away_eq_zero_iff _ hs]
  constructor
  · rintro ⟨n, x, hx, hz⟩
    obtain ⟨w, rfl⟩ := (h x).mp hx
    have hu : IsUnit (algebraMap (OBdRPlus p ι θ) (OBdR p ι θ ξ)
        (algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (1 ⊗ₜ ξ) ^ n)) :=
      IsLocalization.map_units _ (⟨_, n, rfl⟩ : Submonoid.powers _)
    refine ⟨IsLocalization.mk' _ w (⟨_, n, rfl⟩ : Submonoid.powers (algebraMap
      (Localization.Away (p : Ainf)) (BdRPlus (thetaInvertP p θ)) (algebraMap Ainf _ ξ))),
      hu.mul_right_cancel ?_⟩
    rw [hz, ← toOBdR_algebraMap, hpow, ← map_mul]
    exact congrArg _ (IsLocalization.mk'_spec _ w _)
  · rintro ⟨w, rfl⟩
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (algebraMap (Localization.Away (p : Ainf))
      (BdRPlus (thetaInvertP p θ)) (algebraMap Ainf _ ξ)) w
    refine ⟨n, _, (h _).mpr ⟨x, rfl⟩, ?_⟩
    rw [← toOBdR_algebraMap, ← hx, map_mul, hpow, map_pow (algebraMap _ (BdR _ _))]

end Horizontal

section Coordinate

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf]

variable (W) in
/-- The element `t ⊗ 1 - 1 ⊗ τ` of `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]`, for a function `t` on `U_i`. -/
noncomputable abbrev coordinateDifference (t : A) (τ : Ainf) : CompletedOBinf p W A Ainf :=
  algebraMap (A ⊗[W] Ainf) _ (t ⊗ₜ[W] (1 : Ainf) - 1 ⊗ₜ τ)

/-- `∇(t ⊗ 1 - 1 ⊗ τ)` is a basis of the differentials over `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]`, for a curve `U_i`
whose differentials have the basis `d t`. -/
theorem bijective_smul_connectionCompleted {d : Derivation W A A} {t : A} (hd : d t = 1)
    (τ : Ainf) : Function.Bijective fun c : CompletedOBinf p W A Ainf =>
      c • connectionCompleted p d Ainf (coordinateDifference p W t τ) := by
  rw [coordinateDifference, connectionCompleted_algebraMap, map_sub, connectionInfOB_tmul,
    connectionInfOB_tmul, Derivation.map_one_eq_zero, tmul_zero, sub_zero, hd]
  refine bijective_smul_one_tmul _ (AdicCompletion.congr _ (AlgebraTensorModule.rid
    A (A ⊗[W] Ainf) (A ⊗[W] Ainf))) ?_
  have h := (AlgebraTensorModule.rid_tmul (R := A) (A := A ⊗[W] Ainf) 1
    (1 : A ⊗[W] Ainf)).trans (one_smul _ _)
  exact congrArg (AdicCompletion.of _ _) h

variable [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O] {ι : A →ₐ[W] O}
  {θ : Ainf →ₐ[W] O} {t : A} {τ : Ainf} (hτ : θ τ = ι t)
  (hx : IsCoordinate (binfToCompleted p) (coordinateDifference p W t τ))

include hτ hx

/-- The kernel of `θ_O` is generated by `ker θ` and `t ⊗ 1 - 1 ⊗ τ`. -/
theorem kerThetaO_eq : kerThetaO p ι θ = (RingHom.ker (thetaInvertP p θ)).map (binfToCompleted p) ⊔
    Ideal.span {coordinateDifference p W t τ} := by
  have h0 : thetaO p ι θ (coordinateDifference p W t τ) = 0 := by
    rw [coordinateDifference, thetaO_algebraMap, map_sub,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
      map_one, map_one, mul_one, one_mul, hτ, sub_self, map_zero]
  have hb (b : Localization.Away (p : Ainf)) :
      thetaO p ι θ (binfToCompleted p b) = thetaInvertP p θ b :=
    RingHom.congr_fun (thetaO_comp_binfToCompleted p ι θ) b
  refine le_antisymm (fun c hc => ?_) (sup_le ?_ ?_)
  · obtain ⟨b, c', rfl⟩ := hx.exists_eq c
    rw [RingHom.mem_ker, map_add, map_mul, h0, zero_mul, add_zero, hb] at hc
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hc))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  · exact Ideal.map_le_iff_le_comap.mpr (ker_thetaInvertP_le p ι θ)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact h0

/-- If `t` is a coordinate of `U_i`, then `OB_dR⁺` is the ring of power series over `𝔹_dR⁺` in
`t ⊗ 1 - 1 ⊗ τ`. -/
theorem exists_powerSeries_ringEquiv_of :
    ∃ e : PowerSeries (BdRPlus (thetaInvertP p θ)) ≃+* OBdRPlus p ι θ,
      e PowerSeries.X = algebraMap _ _ (coordinateDifference p W t τ) ∧
        ∀ b, e (PowerSeries.C b) = BdRPlus.toOBdRPlus p ι θ b :=
  exists_completionEquiv hx _ _ (kerThetaO_eq p hτ hx) (ker_thetaInvertP_le p ι θ)

/-- The connection of `OB_dR⁺`, as a ring of power series over `𝔹_dR⁺`, is the derivative. -/
theorem connection_powerSeries_of (d : Derivation W A A)
    {e : PowerSeries (BdRPlus (thetaInvertP p θ)) ≃+* OBdRPlus p ι θ}
    (heX : e PowerSeries.X = algebraMap _ _ (coordinateDifference p W t τ))
    (heC : ∀ b, e (PowerSeries.C b) = BdRPlus.toOBdRPlus p ι θ b)
    (f : PowerSeries (BdRPlus (thetaInvertP p θ))) :
    connection p ι θ d (e f) =
      e (PowerSeries.derivative _ f) • connection p ι θ d (e PowerSeries.X) := by
  refine eq_derivative_smul (e := e.toRingHom)
    (D := (connection p ι θ d).toLinearMap.toAddMonoidHom.comp e.toRingHom.toAddMonoidHom)
    (fun f g => ?_) (fun b => ?_) (fun m hm => ?_) f
  · change connection p ι θ d (e (f * g)) = _
    rw [map_mul, Derivation.leibniz]
    rfl
  · change connection p ι θ d (e (PowerSeries.C b)) = 0
    rw [heC, connection_toOBdRPlus]
  · have h0 : coordinateDifference p W t τ ∈ kerThetaO p ι θ := by
      rw [kerThetaO_eq p hτ hx]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    refine eq_zero_of_forall_eq_pow_smul (kerThetaO p ι θ) h0 m fun n => ?_
    obtain ⟨m', hm'⟩ := hm n
    refine ⟨m', hm'.trans ?_⟩
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heX]
    rfl

/-- A coordinate `t` of `U_i` does not lie in `𝔹_dR⁺`. -/
theorem tmul_one_not_mem_range_of [Nontrivial (Localization.Away (p : O))] :
    algebraMap (A ⊗[W] Ainf) (OBdRPlus p ι θ) (t ⊗ₜ 1) ∉ (BdRPlus.toOBdRPlus p ι θ).range := by
  rintro ⟨b, hb⟩
  obtain ⟨e, heX, heC⟩ := exists_powerSeries_ringEquiv_of p hτ hx
  have h1 : e PowerSeries.X = e (PowerSeries.C (b - algebraMap (Localization.Away (p : Ainf))
      (BdRPlus (thetaInvertP p θ)) (algebraMap Ainf _ τ))) := by
    rw [heX, map_sub, map_sub, heC, heC, hb, toOBdRPlus_algebraMap, ← map_sub]
    rfl
  have h2 := congrArg (PowerSeries.coeff 1) (e.injective h1)
  have := bdRPlus_nontrivial (thetaInvertP p θ)
  rw [PowerSeries.coeff_one_X, PowerSeries.coeff_C] at h2
  exact one_ne_zero h2

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : Ainf)}) Ainf] {d : Derivation W A A}
  (hd : d t = 1)

include hd

/-- An element of `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]` whose derivative lies in `(ker θ_O)ⁿ` is congruent to an
element of `𝔹_inf` modulo `(ker θ_O)ⁿ⁺¹`. -/
theorem exists_sub_binfToCompleted_mem (n : ℕ) (y : CompletedOBinf p W A Ainf)
    (hy : connectionCompleted p d Ainf y ∈
      (kerThetaO p ι θ ^ n • ⊤ : Submodule (CompletedOBinf p W A Ainf) _)) :
    ∃ b, y - binfToCompleted p b ∈ kerThetaO p ι θ ^ (n + 1) := by
  rw [kerThetaO_eq p hτ hx] at hy ⊢
  exact hx.exists_sub_mem_of_derivation_mem _ (connectionCompleted p d Ainf)
    (connectionCompleted_binfToCompleted p d) (bijective_smul_connectionCompleted p hd τ)
    (isUnit_natCast_away p) n y hy

/-- A horizontal element of `OB_dR⁺` comes from `𝔹_inf` modulo every power of `ker θ_O`. -/
theorem exists_evalₐ_eq_of_connection_eq_zero
    (x : AdicCompletion (kerThetaO p ι θ) (CompletedOBinf p W A Ainf))
    (h : connection p ι θ d x = 0) (n : ℕ) : ∃ b : Localization.Away (p : Ainf),
      AdicCompletion.evalₐ (kerThetaO p ι θ) n x =
        Ideal.Quotient.mk (kerThetaO p ι θ ^ n) (binfToCompleted p b) := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ x
  simp only [AdicCompletion.evalₐ_mk, Ideal.Quotient.eq]
  cases n with
  | zero => exact ⟨0, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩
  | succ n =>
    have h1 : Submodule.Quotient.mk (connectionCompleted p d Ainf (c (n + 1))) = 0 :=
      congrArg (fun z => z.val n) h
    rw [Submodule.Quotient.mk_eq_zero] at h1
    exact exists_sub_binfToCompleted_mem p hτ hx hd n (c (n + 1)) h1

/-- If `t` is a coordinate of `U_i` and `d t` a basis of the differentials, then the horizontal
elements of `OB_dR⁺` are the elements of `𝔹_dR⁺`. -/
theorem connection_eq_zero_iff_of (x : OBdRPlus p ι θ) :
    connection p ι θ d x = 0 ↔ x ∈ (BdRPlus.toOBdRPlus p ι θ).range := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hx.exists_adicCompletion _ (kerThetaO_eq p hτ hx) x
      (exists_evalₐ_eq_of_connection_eq_zero p hτ hx hd x h)
    refine ⟨w, AdicCompletion.ext_evalₐ fun n => ?_⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n w)
    rw [hw n b hb.symm]
    exact evalₐ_adicMap _ _ _ _ w n hb.symm
  · rintro ⟨w, rfl⟩
    exact connection_toOBdRPlus p d ι θ w

/-- For every connection on `E = O_X` over a curve with a coordinate, the de Rham lattice is free of
rank one over `𝔹_dR⁺`, and its generator is one of `OB_dR⁺ ⊗ E`. -/
theorem exists_generator_deRhamLattice_of (ω : Localization.Away (p : A) ⊗[A] A) :
    ∃ u : (OBdRPlus p ι θ)ˣ, ∀ x : OBdRPlus p ι θ,
      x ⊗ₜ (1 : Localization.Away (p : A)) ∈ deRhamLattice p ι θ d
          (lineConnection (derivationInvertP p d) ω) (lineConnection_leibniz _ ω) ↔
        ∃ b, x = BdRPlus.toOBdRPlus p ι θ b * u := by
  obtain ⟨e, heX, heC⟩ := exists_powerSeries_ringEquiv_of p hτ hx
  obtain ⟨r, rfl⟩ : ∃ r : Localization.Away (p : A), ω = r ⊗ₜ 1 :=
    ⟨_, ((TensorProduct.rid A _).symm_apply_apply ω).symm⟩
  have hη : omegaToOBdRPlus p ι θ A (r ⊗ₜ 1) =
      algebraMap _ (OBdRPlus p ι θ) r • connection p ι θ d (e PowerSeries.X) := by
    rw [heX, ← IsScalarTower.algebraMap_apply, connection_algebraMap, map_sub, connectionInfOB_tmul,
      connectionInfOB_tmul, hd, Derivation.map_one_eq_zero, tmul_zero, sub_zero, omegaToOBdRPlus,
      LinearMap.liftBaseChange_tmul, algebraMap_smul]
    rfl
  have hB (n : ℕ) (hn : n ≠ 0) : IsUnit (n : BdRPlus (thetaInvertP p θ)) := by
    simpa using (isUnit_natCast_away p (R := Ainf) n hn).map
      (algebraMap _ (BdRPlus (thetaInvertP p θ)))
  obtain ⟨u, hu0, hu⟩ := exists_derivative_eq_mul hB (-e.symm (algebraMap _ (OBdRPlus p ι θ) r))
  have hu' : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu0]; exact isUnit_one)
  obtain ⟨v, hv⟩ := hu'.map e
  have hder : connection p ι θ d v +
      (v : OBdRPlus p ι θ) • omegaToOBdRPlus p ι θ A (r ⊗ₜ 1) = 0 := by
    rw [hv, connection_powerSeries_of p hτ hx d heX heC, hu, hη, map_mul, map_neg,
      RingEquiv.apply_symm_apply, neg_mul, neg_smul, smul_smul, mul_comm, neg_add_cancel]
  refine ⟨v, fun x => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = y * v := ⟨x * ↑v⁻¹, (Units.inv_mul_cancel_right x v).symm⟩
  have h1 : connection p ι θ d (y * v) + (y * ↑v) • omegaToOBdRPlus p ι θ A (r ⊗ₜ 1) =
      (v : OBdRPlus p ι θ) • connection p ι θ d y := by
    rw [Derivation.leibniz, add_right_comm, mul_smul, ← smul_add, hder, smul_zero, zero_add]
  rw [tmul_one_mem_deRhamLattice_iff, h1, v.isUnit.smul_eq_zero,
    connection_eq_zero_iff_of p hτ hx hd]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, (v.isUnit.mul_left_injective hb).symm⟩

end Coordinate

/-- A coordinate of the completed tensor product is one of `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]`. -/
theorem isCoordinate_invertP (p : ℕ) {W A Ainf : Type u} [CommRing W] [CommRing A] [Algebra W A]
    [CommRing Ainf] [Algebra W Ainf] {t : CompletedPlus A p} {τ : Ainf}
    (ht : IsCoordinate (completedTensorMap W A Ainf p) (algebraMap (CompletedPlus A p ⊗[W] Ainf)
      (CompletedTensor W A Ainf p) (t ⊗ₜ 1 - 1 ⊗ₜ τ))) :
    IsCoordinate (binfToCompleted p) (coordinateDifference p W t τ) := by
  have h : IsLocalization ((Submonoid.powers (p : Ainf)).map (completedTensorMap W A Ainf p))
      (CompletedOBinf p W (CompletedPlus A p) Ainf) := by
    have : Algebra.algebraMapSubmonoid (CompletedPlus (CompletedPlus A p ⊗[W] Ainf) p)
        (Submonoid.powers (p : CompletedPlus A p)) =
          (Submonoid.powers (p : Ainf)).map (completedTensorMap W A Ainf p) := by
      rw [Algebra.algebraMapSubmonoid_powers, map_natCast, Submonoid.map_powers, map_natCast]
    rw [← this]
    infer_instance
  exact ht.localization (Submonoid.powers (p : Ainf)) (B' := Localization.Away (p : Ainf))
    (binfToCompleted p) fun b => binfToCompleted_algebraMap p b

section Disc

variable (p : ℕ) {W Ainf O : Type u} [CommRing W] [CommRing Ainf] [Algebra W Ainf]
  [IsAdicComplete (Ideal.span {(p : Ainf)}) Ainf]

variable (W) in
/-- On the closed disc, `T ⊗ 1 - 1 ⊗ τ` is a coordinate of `(R_i⁺ ⊗̂ 𝔸_inf)[1/p]` over `𝔹_inf`. -/
theorem isCoordinate_disc (τ : Ainf) :
    IsCoordinate (binfToCompleted (W := W) (A := CompletedPlus W[X] p) p)
      (coordinateDifference p W (algebraMap W[X] _ X) τ) :=
  isCoordinate_invertP p (isCoordinate_discTensor W Ainf p τ)

variable [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  (ι : CompletedPlus W[X] p →ₐ[W] O) (θ : Ainf →ₐ[W] O) {τ : Ainf}
  (hτ : θ τ = ι (algebraMap W[X] _ X))

include hτ

/-- On the closed disc, `OB_dR⁺` is the ring of power series over `𝔹_dR⁺` in `T ⊗ 1 - 1 ⊗ τ`. -/
theorem exists_powerSeries_ringEquiv :
    ∃ e : PowerSeries (BdRPlus (thetaInvertP p θ)) ≃+* OBdRPlus p ι θ,
      e PowerSeries.X = algebraMap (CompletedPlus W[X] p ⊗[W] Ainf) _
          (algebraMap W[X] (CompletedPlus W[X] p) X ⊗ₜ[W] (1 : Ainf) - 1 ⊗ₜ τ) ∧
        ∀ b, e (PowerSeries.C b) = BdRPlus.toOBdRPlus p ι θ b :=
  exists_powerSeries_ringEquiv_of p hτ (isCoordinate_disc p W τ)

/-- The coordinate `T` of the closed disc does not lie in `𝔹_dR⁺`. -/
theorem X_tmul_one_not_mem_range [Nontrivial (Localization.Away (p : O))] :
    algebraMap (CompletedPlus W[X] p ⊗[W] Ainf) (OBdRPlus p ι θ) (algebraMap W[X] _ X ⊗ₜ 1) ∉
      (BdRPlus.toOBdRPlus p ι θ).range :=
  tmul_one_not_mem_range_of p hτ (isCoordinate_disc p W τ)

variable [Fact p.Prime] {d : Derivation W (CompletedPlus W[X] p) (CompletedPlus W[X] p)}
  (hd : d (algebraMap W[X] _ X) = 1)

include hd

/-- On the closed disc the horizontal elements of `OB_dR⁺` are the elements of `𝔹_dR⁺`. (There is an
element `τ` as asked for when `θ` is surjective, so on every affinoid perfectoid.) -/
theorem connection_eq_zero_iff (x : OBdRPlus p ι θ) :
    connection p ι θ d x = 0 ↔ x ∈ (BdRPlus.toOBdRPlus p ι θ).range :=
  connection_eq_zero_iff_of p hτ (isCoordinate_disc p W τ) hd x

/-- On the closed disc the horizontal elements of `OB_dR` are the elements of `𝔹_dR`. -/
theorem connectionOBdR_eq_zero_iff (ξ : Ainf) (z : OBdR p ι θ ξ) :
    connectionOBdR p ι θ d ξ z = 0 ↔ z ∈ (BdR.toOBdR p ι θ ξ).range :=
  connectionOBdR_eq_zero_iff_of p ι θ (connection_eq_zero_iff p ι θ hτ hd) ξ z

/-- On the closed disc, for every connection on `E = O_X`, the de Rham lattice is free of rank one over
`𝔹_dR⁺`, and its generator `u ⊗ 1` generates `OB_dR⁺ ⊗ E`. (For `∇ f = d f + f ω` it is a solution of
`∇u + u ω = 0`. There need be none in `E`.) -/
theorem exists_generator_deRhamLattice
    (ω : Localization.Away (p : CompletedPlus W[X] p) ⊗[CompletedPlus W[X] p]
      CompletedPlus W[X] p) :
    ∃ u : (OBdRPlus p ι θ)ˣ, ∀ x : OBdRPlus p ι θ,
      x ⊗ₜ (1 : Localization.Away (p : CompletedPlus W[X] p)) ∈ deRhamLattice p ι θ d
          (lineConnection (derivationInvertP p d) ω) (lineConnection_leibniz _ ω) ↔
        ∃ b, x = BdRPlus.toOBdRPlus p ι θ b * u :=
  exists_generator_deRhamLattice_of p hτ (isCoordinate_disc p W τ) hd ω

/-- On the closed disc, the de Rham lattice of `E = O_X` with its trivial connection is `𝔹_dR⁺`. -/
theorem tmul_one_mem_deRhamLattice_zero_iff (x : OBdRPlus p ι θ) :
    x ⊗ₜ (1 : Localization.Away (p : CompletedPlus W[X] p)) ∈ deRhamLattice p ι θ d
        (lineConnection (derivationInvertP p d) 0) (lineConnection_leibniz _ 0) ↔
      x ∈ (BdRPlus.toOBdRPlus p ι θ).range := by
  rw [tmul_one_mem_deRhamLattice_iff, map_zero, smul_zero, add_zero,
    connection_eq_zero_iff p ι θ hτ hd]

end Disc

section PerfectoidTorus

open PadicComplexIntegers PerfectoidTorus
open scoped LaurentPolynomial

/-- The derivation `d / dT` of the ring of Laurent polynomials. -/
noncomputable def laurentDerivation (W : Type u) [CommRing W] :
    Derivation W W[T;T⁻¹] W[T;T⁻¹] :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := W[T;T⁻¹]) (Submonoid.powers (X : W[X]))
  haveI : IsScalarTower W W[X] W[T;T⁻¹] := .of_algebraMap_eq fun w => (toLaurent_C w).symm
  (AlgebraTensorModule.rid W[X] W[T;T⁻¹] W[T;T⁻¹]).toLinearMap.compDer
    (etaleDerivation W[T;T⁻¹] derivative')

theorem laurentDerivation_T (W : Type u) [CommRing W] :
    laurentDerivation W (LaurentPolynomial.T 1) = 1 := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := W[T;T⁻¹]) (Submonoid.powers (X : W[X]))
  have : IsScalarTower W W[X] W[T;T⁻¹] := .of_algebraMap_eq fun w => (toLaurent_C w).symm
  have h : LaurentPolynomial.T 1 = algebraMap W[X] W[T;T⁻¹] X := toLaurent_X.symm
  rw [h]
  refine (congrArg (AlgebraTensorModule.rid W[X] W[T;T⁻¹] W[T;T⁻¹])
    (etaleDerivation_algebraMap W[T;T⁻¹] derivative' X)).trans ?_
  rw [AlgebraTensorModule.rid_tmul, derivative'_apply, derivative_X, one_smul]

variable (p : ℕ)

/-- The derivation `d / dT` of the ring `W⟨T, T⁻¹⟩` of functions on the torus. -/
noncomputable def torusDerivation (W : Type u) [CommRing W] :
    Derivation W (CompletedPlus W[T;T⁻¹] p) (CompletedPlus W[T;T⁻¹] p) :=
  adicDerivation (Ideal.span {(p : W[T;T⁻¹])}) (laurentDerivation W)

theorem torusDerivation_T (W : Type u) [CommRing W] :
    torusDerivation p W (algebraMap W[T;T⁻¹] _ (LaurentPolynomial.T 1)) = 1 :=
  (adicDerivation_of _ _ _).trans (congrArg (AdicCompletion.of _ _) (laurentDerivation_T W))

variable [Fact p.Prime]

/-- On the torus the horizontal elements of `OB_dR⁺` are the elements of `𝔹_dR⁺`. -/
theorem connection_torus_eq_zero_iff {W Ainf O : Type u} [CommRing W] [CommRing Ainf]
    [Algebra W Ainf] [IsAdicComplete (Ideal.span {(p : Ainf)}) Ainf] [CommRing O] [Algebra W O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ι : CompletedPlus W[T;T⁻¹] p →ₐ[W] O)
    (θ : Ainf →ₐ[W] O) {τ : Ainf} (hu : IsUnit τ)
    (hτ : θ τ = ι (algebraMap W[T;T⁻¹] _ (LaurentPolynomial.T 1)))
    {d : Derivation W (CompletedPlus W[T;T⁻¹] p) (CompletedPlus W[T;T⁻¹] p)}
    (hd : d (algebraMap W[T;T⁻¹] _ (LaurentPolynomial.T 1)) = 1) (x : OBdRPlus p ι θ) :
    connection p ι θ d x = 0 ↔ x ∈ (BdRPlus.toOBdRPlus p ι θ).range := by
  obtain ⟨u, rfl⟩ := hu
  exact connection_eq_zero_iff_of p hτ (isCoordinate_invertP p (isCoordinate_torusTensor W Ainf p u))
    hd x

/-- The integral functions `O⟨T^{1/p^∞}, T^{-1/p^∞}⟩` on the perfectoid torus over `ℂ_p`. -/
abbrev TorusFunctions : Type :=
  Functions p (Integers p)

/-- The perfectoid torus over `ℂ_p` is perfectoid: Fontaine's `θ : 𝔸_inf → O⟨T^{1/p^∞}, T^{-1/p^∞}⟩` is
onto, and one element `ξ` generates its kernel. -/
theorem exists_ker_theta_perfectoidTorus :
    Function.Surjective (WittVector.fontaineTheta (TorusFunctions p) p) ∧
      ∃ ξ, RingHom.ker (WittVector.fontaineTheta (TorusFunctions p) p) = Ideal.span {ξ} :=
  ⟨surjective_fontaineTheta_padicComplex p, _, ker_fontaineTheta_padicComplex p⟩

/-- `𝔹_inf → O⟨T^{1/p^∞}, T^{-1/p^∞}⟩[1/p]` is Fontaine's map, so that `𝔹_dR⁺` of the perfectoid torus is
that of Mathlib. -/
theorem thetaInvertP_perfectoidTorus :
    letI := algebraInf (primeFieldToTilt (TorusFunctions p) p)
    letI := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
    thetaInvertP p (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p)) =
      fontaineThetaInvertP (TorusFunctions p) p :=
  rfl

/-- A real example: the perfectoid torus over `ℂ_p`, which is pro-étale over the torus over `ℚ_p`. The
horizontal elements of `OB_dR⁺` are those of `𝔹_dR⁺`. -/
theorem connection_perfectoidTorus_eq_zero_iff :
    letI := algebraInf (primeFieldToTilt (TorusFunctions p) p)
    letI := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
    ∀ x : OBdRPlus p (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
      (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p)),
      connection p _ _ (torusDerivation p (WittVector p (ZMod p))) x = 0 ↔
        x ∈ (BdRPlus.toOBdRPlus p (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
          (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p))).range := by
  let _ := algebraInf (primeFieldToTilt (TorusFunctions p) p)
  let _ := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
  intro x
  have h := connection_torus_eq_zero_iff p
    (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
    (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p))
    (isUnit_teichmuller_tiltCoordinate p (Integers p))
    (torusToFunctions_T p (primeFieldToTilt (TorusFunctions p) p)).symm (torusDerivation_T p _)
  exact h x

/-- There are functions on the perfectoid torus over `ℂ_p` other than zero. -/
theorem nontrivial_torusFunctions : Nontrivial (Localization.Away (p : TorusFunctions p)) := by
  refine ⟨1, 0, fun h => ?_⟩
  rw [← map_one (algebraMap (TorusFunctions p) _),
    IsLocalization.map_eq_zero_iff (Submonoid.powers (p : TorusFunctions p))] at h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h
  have h1 : (1 : TorusFunctions p) = 0 := by
    dsimp only at hn
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      refine ih (CompletedMonoidAlgebra.eq_zero_of_natCast_mul_eq_zero (fun x hx =>
        (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) _ ?_)
      rw [← mul_assoc, ← pow_succ', hn]
  exact (Fact.out : ¬IsUnit (p : TorusFunctions p)) (.of_mul_eq_one 0 (by rw [mul_zero, h1]))

/-- The coordinate `T` of the torus is not horizontal in `OB_dR⁺`. -/
theorem connection_torus_T_ne_zero {W Ainf O : Type u} [CommRing W] [CommRing Ainf]
    [Algebra W Ainf] [IsAdicComplete (Ideal.span {(p : Ainf)}) Ainf] [CommRing O] [Algebra W O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ι : CompletedPlus W[T;T⁻¹] p →ₐ[W] O)
    (θ : Ainf →ₐ[W] O) {τ : Ainf} (hu : IsUnit τ)
    (hτ : θ τ = ι (algebraMap W[T;T⁻¹] _ (LaurentPolynomial.T 1)))
    {d : Derivation W (CompletedPlus W[T;T⁻¹] p) (CompletedPlus W[T;T⁻¹] p)}
    (hd : d (algebraMap W[T;T⁻¹] _ (LaurentPolynomial.T 1)) = 1)
    [Nontrivial (Localization.Away (p : O))] :
    connection p ι θ d (algebraMap (CompletedPlus W[T;T⁻¹] p ⊗[W] Ainf) _
      (algebraMap W[T;T⁻¹] (CompletedPlus W[T;T⁻¹] p) (LaurentPolynomial.T 1) ⊗ₜ 1)) ≠ 0 := by
  rw [Ne, connection_torus_eq_zero_iff p ι θ hu hτ hd]
  obtain ⟨u, rfl⟩ := hu
  exact tmul_one_not_mem_range_of p hτ (isCoordinate_invertP p (isCoordinate_torusTensor W Ainf p u))

/-- Not every element of `OB_dR⁺` of the perfectoid torus is horizontal: the coordinate `T` is not. -/
theorem exists_connection_perfectoidTorus_ne_zero :
    letI := algebraInf (primeFieldToTilt (TorusFunctions p) p)
    letI := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
    ∃ x : OBdRPlus p (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
      (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p)),
      connection p _ _ (torusDerivation p (WittVector p (ZMod p))) x ≠ 0 := by
  let _ := algebraInf (primeFieldToTilt (TorusFunctions p) p)
  let _ := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
  have := nontrivial_torusFunctions p
  exact ⟨_, connection_torus_T_ne_zero p
    (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
    (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p))
    (isUnit_teichmuller_tiltCoordinate p (Integers p))
    (torusToFunctions_T p (primeFieldToTilt (TorusFunctions p) p)).symm (torusDerivation_T p _)⟩

end PerfectoidTorus

end ComplementaryLemmas.PeriodSheafSanity
