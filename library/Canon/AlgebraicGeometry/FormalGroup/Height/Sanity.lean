import Canon.AlgebraicGeometry.FormalGroup.Height
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Basic

noncomputable section

open PowerSeries IsLocalRing

namespace FormalGroup.FGL.VerschiebungSanity

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

/-- The additive formal group law `𝔾ₐ` as an object of `fgl(R)`. -/
abbrev ga (R : Type*) [CommRing R] : FGL R := ⟨FormalGroup.𝔾ₐ⟩

/-- The multiplicative formal group law `𝔾ₘ` as an object of `fgl(R)`. -/
abbrev gm (R : Type*) [CommRing R] : FGL R := ⟨FormalGroup.𝔾ₘ⟩

lemma hasSubst_vec {S : Type*} [CommRing S] (a : PowerSeries S) (ha : constantCoeff a = 0) :
    MvPowerSeries.HasSubst ![a, (X : PowerSeries S)] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i
    · exact ha
    · exact constantCoeff_X

lemma nSeries_ga (S : Type*) [CommRing S] (n : ℕ) :
    (FormalGroup.𝔾ₐ : FormalGroup S).nSeries n = (n : PowerSeries S) * X := by
  induction n with
  | zero => simp [FormalGroup.nSeries]
  | succ n ih =>
    have hs := hasSubst_vec ((n : PowerSeries S) * X) (by simp)
    rw [FormalGroup.nSeries, ih, FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_succ]
    ring

lemma nSeries_gm (S : Type*) [CommRing S] (n : ℕ) :
    (FormalGroup.𝔾ₘ : FormalGroup S).nSeries n = (1 + X : PowerSeries S) ^ n - 1 := by
  induction n with
  | zero => simp [FormalGroup.nSeries]
  | succ n ih =>
    have hs := hasSubst_vec ((1 + X : PowerSeries S) ^ n - 1) (by simp)
    rw [FormalGroup.nSeries, ih, FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- `(1 + t) ^ p - 1 = t ^ p` when `p = 0`. -/
lemma one_add_X_pow_sub_one {S : Type*} [CommRing S] (hp0 : (p : S) = 0) :
    (1 + X : PowerSeries S) ^ p - 1 = X ^ p := by
  have h : (p : PowerSeries S) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := S)) p, hp0, map_zero]
  rw [add_pow_prime_eq hp.out, h]
  simp

/-- A law with underlying law `𝔾ₘ`, over a ring with `p = 0`, has `[p](t) = t ^ p`. -/
lemma gm_nSeries {S : Type*} [CommRing S] (G : FGL S) (hG : G.toFormalGroup = FormalGroup.𝔾ₘ)
    (hp0 : (p : S) = 0) : G.toFormalGroup.nSeries p = expand p hp.out.ne_zero X := by
  rw [hG, nSeries_gm, one_add_X_pow_sub_one p hp0, expand_X]

omit hp in
lemma natCast_quot (hp0 : (p : R) = 0) (J : Ideal R) : (p : R ⧸ J) = 0 := by
  simpa using congrArg (Ideal.Quotient.mk J) hp0

lemma baseChange_ga {S : Type*} [CommRing S] (f : R →+* S) :
    ((baseChange f).obj (ga R)).toFormalGroup = FormalGroup.𝔾ₐ :=
  FormalGroup.ext (by simp [baseChange])

lemma baseChange_gm {S : Type*} [CommRing S] (f : R →+* S) :
    ((baseChange f).obj (gm R)).toFormalGroup = FormalGroup.𝔾ₘ :=
  FormalGroup.ext (by simp [baseChange])

/-- Over any ring, a law with underlying law `𝔾ₐ` has height `≥ n` (`n ≥ 1`) iff `p = 0`. -/
lemma ga_hasHeightAtLeast_iff {S : Type*} [CommRing S] (G : FGL S)
    (hG : G.toFormalGroup = FormalGroup.𝔾ₐ) {n : ℕ} (hn : n ≠ 0) :
    G.HasHeightAtLeast p n ↔ (p : S) = 0 := by
  refine ⟨fun h => (h hn).1, fun h0 _ => ⟨h0, 0, ?_⟩⟩
  rw [hG, nSeries_ga, map_zero, ← map_natCast (PowerSeries.C (R := S)) p, h0, map_zero, zero_mul]

lemma gm_not_hasHeightAtLeast_two {S : Type*} [CommRing S] [Nontrivial S] (G : FGL S)
    (hG : G.toFormalGroup = FormalGroup.𝔾ₘ) (hp0 : (p : S) = 0) : ¬ G.HasHeightAtLeast p 2 := by
  intro h
  obtain ⟨-, T, hT⟩ := h two_ne_zero
  rw [hG, nSeries_gm, one_add_X_pow_sub_one p hp0] at hT
  have hc := congrArg (coeff p) hT
  rw [coeff_X_pow_self, coeff_expand_of_not_dvd] at hc
  · exact one_ne_zero hc
  · intro hd
    have h21 := (pow_dvd_pow_iff hp.out.ne_zero hp.out.prime.not_isUnit).1
      (by simpa using hd : p ^ 2 ∣ p ^ 1)
    omega

lemma landweberIdeal_zero (F : FGL R) : F.landweberIdeal p 0 = ⊥ :=
  eq_bot_iff.2 (sInf_le fun h => absurd rfl h)

lemma landweberIdeal_ga {n : ℕ} (hn : n ≠ 0) :
    (ga R).landweberIdeal p n = Ideal.span {(p : R)} := by
  have hS : {J : Ideal R | ((baseChange (Ideal.Quotient.mk J)).obj (ga R)).HasHeightAtLeast p n}
      = {J | (p : R) ∈ J} := by
    ext J
    simp only [Set.mem_ofPred_eq]
    rw [ga_hasHeightAtLeast_iff p _ (baseChange_ga _) hn, ← map_natCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem]
  rw [landweberIdeal, hS]
  exact le_antisymm (sInf_le (Ideal.mem_span_singleton_self _))
    (le_sInf fun J hJ => (Ideal.span_singleton_le_iff_mem J).2 hJ)

lemma landweberIdeal_gm_one (hp0 : (p : R) = 0) : (gm R).landweberIdeal p 1 = ⊥ :=
  eq_bot_iff.2 (sInf_le (fun _ => ⟨natCast_quot p hp0 _, X, by
    rw [baseChange_gm, nSeries_gm, one_add_X_pow_sub_one p (natCast_quot p hp0 _), expand_X,
      pow_one]⟩))

lemma landweberIdeal_gm_two (hp0 : (p : R) = 0) : (gm R).landweberIdeal p 2 = ⊤ := by
  refine sInf_eq_top.2 fun J hJ => ?_
  by_contra hne
  have := Ideal.Quotient.nontrivial_iff.2 hne
  exact gm_not_hasHeightAtLeast_two p _ (baseChange_gm _) (natCast_quot p hp0 _) hJ

/-- `1 + [n]_{𝔾ₘ}(X) = (1 + X) ^ n` and `[p]_{𝔾ₘ} = X ^ p` over a field of characteristic `p`. -/
lemma nSeries_gm_field {k : Type*} [Field k] [CharP k p] :
    (FormalGroup.𝔾ₘ : FormalGroup k).nSeries p = X ^ p :=
  (nSeries_gm k p).trans (one_add_X_pow_sub_one p (CharP.cast_eq_zero k p))

/-- The residue field of `ℤ_[p]` has characteristic `p` (it is `ZMod p`). -/
instance charP_residueField_padicInt : CharP (ResidueField ℤ_[p]) p :=
  charP_of_injective_ringHom (f := (PadicInt.residueField (p := p)).symm.toRingHom)
    (PadicInt.residueField (p := p)).symm.injective p

/-- Characterisation: whenever `[p]_F(t) = T(t ^ p)`, the Verschiebung is `T`.
Catalogue: ht-def-verschiebung. -/
theorem verschiebung_eq (F : FGL R) (hR : (p : R) = 0) (T : PowerSeries R)
    (hT : F.toFormalGroup.nSeries p = expand p hp.out.ne_zero T) : F.verschiebung p hR = T := by
  ext k
  rw [verschiebung, coeff_mk, hT, coeff_expand_mul]

/-- Characterisation (Example 4.4.7): if `[p]` factors through the relative Frobenius (height
`≥ 1`), then `[p] = V ∘ φ`, i.e. `[p]_F(t) = V(t ^ p)`.
Catalogue: ht-def-verschiebung. -/
theorem expand_verschiebung (F : FGL R) (h : F.HasHeightAtLeast p 1) :
    expand p hp.out.ne_zero (F.verschiebung p (h one_ne_zero).1) = F.toFormalGroup.nSeries p := by
  obtain ⟨T, hT⟩ := (h one_ne_zero).2
  have e : ∀ (q : ℕ) (hq : q = p) (h1 : q ≠ 0), expand q h1 T = expand p hp.out.ne_zero T := by
    rintro q rfl h1
    rfl
  have hT' : F.toFormalGroup.nSeries p = expand p hp.out.ne_zero T := by
    rw [hT, e _ (pow_one p)]
  rw [verschiebung_eq p F _ T hT', hT']

/-- Test (Example 4.4.7): for `𝔾ₘ` over `ZMod p`, `[p](t) = t ^ p`, so `V(t) = t`.
Catalogue: ht-def-verschiebung. -/
theorem verschiebung_gm_zmod : (gm (ZMod p)).verschiebung p (ZMod.natCast_self p) = X := by
  ext k
  rw [verschiebung, coeff_mk, gm_nSeries p _ rfl (ZMod.natCast_self p), coeff_expand_mul]

/-- Agreement with the Hasse invariant (Construction 4.4.9): `V'(0) = v₁`.
Catalogue: ht-def-verschiebung. -/
theorem coeff_one_verschiebung (F : FGL R) (h : F.HasHeightAtLeast p 1) :
    coeff 1 (F.verschiebung p (h one_ne_zero).1) = F.hasseInvariant p 1 h := by
  rw [hasseInvariant, dif_neg one_ne_zero,
    ← coeff_expand_mul (p ^ 1) (pow_ne_zero 1 hp.out.ne_zero) (h one_ne_zero).2.choose 1,
    ← (h one_ne_zero).2.choose_spec, verschiebung, coeff_mk, pow_one]

/-- Degenerate: for `𝔾ₐ` over an `𝔽_p`-algebra, `[p](t) = p t = 0` (infinite height), so `V = 0`.
Catalogue: ht-def-verschiebung. -/
theorem verschiebung_ga (hR : (p : R) = 0) : (ga R).verschiebung p hR = 0 := by
  ext k
  rw [verschiebung, coeff_mk, nSeries_ga, ← map_natCast (PowerSeries.C (R := R)) p, hR, map_zero,
    zero_mul, map_zero, map_zero]

/-- Test (Example 9.12): the multiplicative formal group over the complete local ring `ℤ_[p]`
has height `1`: `[p](t) = (1 + t) ^ p - 1 ≡ t ^ p mod p`.
Catalogue: ht-def-height-of-a-formal-group. -/
theorem height_gm_padicInt : (gm ℤ_[p]).height p = 1 := by
  have : CharP (PowerSeries (ResidueField ℤ_[p])) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  rw [FGL.height, baseChange_gm]
  have ho : ((FormalGroup.𝔾ₘ : FormalGroup (ResidueField ℤ_[p])).nSeries p).order = p := by
    rw [nSeries_gm_field, order_X_pow]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_)
    (le_iSup₂_of_le 1 ?_ (by simp only [Nat.cast_one, le_refl]))
  · rw [ho, Nat.cast_le] at hr
    have : r ≤ 1 := (pow_le_pow_iff_right₀ hp.out.one_lt).mp (by rwa [pow_one])
    exact_mod_cast this
  · rw [ho]
    simp only [pow_one, le_refl]

/-- Degenerate (`[p] ≡ 0 mod 𝔪`): the additive formal group over `ℤ_[p]` has height `∞`,
although `[p](t) = p t ≠ 0` over `ℤ_[p]` itself.
Catalogue: ht-def-height-of-a-formal-group. -/
theorem height_ga_padicInt : (ga ℤ_[p]).height p = ⊤ := by
  have : CharP (PowerSeries (ResidueField ℤ_[p])) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  rw [FGL.height, baseChange_ga, FormalGroup.height, nSeries_ga,
    CharP.cast_eq_zero (PowerSeries (ResidueField ℤ_[p])) p, zero_mul, order_zero]
  exact ENat.eq_top_iff_forall_ge.mpr fun m ↦ le_iSup₂_of_le m le_top le_rfl

/-- Degenerate: over a nonzero ring no formal group has height `< 0` (`I₀ = 0`).
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem not_hasHeightLessThan_zero [Nontrivial R] (F : FGL R) : ¬ F.HasHeightLessThan p 0 := by
  rw [HasHeightLessThan, landweberIdeal_zero]
  exact bot_ne_top

/-- Over a ring in which `p` is a unit, every formal group has height `< 1`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem hasHeightLessThan_one_of_isUnit (hu : IsUnit (p : R)) (F : FGL R) :
    F.HasHeightLessThan p 1 := by
  refine sInf_eq_top.2 fun J hJ => Ideal.eq_top_of_isUnit_mem J ?_ hu
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact (hJ one_ne_zero).1

/-- Non-instance: `𝔾ₐ` over `ℤ` does not have height `< 1`, although it does not have height
`≥ 1` over `ℤ` either (`p ≠ 0` in `ℤ`): its fibre over `𝔽_p` has height `∞`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem ga_int_not_hasHeightLessThan_one : ¬ (ga ℤ).HasHeightLessThan p 1 := by
  rw [HasHeightLessThan, landweberIdeal_ga p one_ne_zero, Ideal.span_singleton_eq_top,
    Int.isUnit_iff]
  rintro (h | h) <;> have := hp.out.two_le <;> omega

/-- Test (exact height `1`): `𝔾ₘ` over `ZMod p` has height `< 2` but not height `< 1`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem gm_zmod_hasHeightLessThan :
    (gm (ZMod p)).HasHeightLessThan p 2 ∧ ¬ (gm (ZMod p)).HasHeightLessThan p 1 := by
  refine ⟨landweberIdeal_gm_two p (ZMod.natCast_self p), ?_⟩
  rw [HasHeightLessThan, landweberIdeal_gm_one p (ZMod.natCast_self p)]
  exact bot_ne_top

/-- `𝔾ₐ` over `ZMod p` (`[p] = 0`, infinite height) has height `< n` for no `n`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem ga_zmod_not_hasHeightLessThan (n : ℕ) : ¬ (ga (ZMod p)).HasHeightLessThan p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact not_hasHeightLessThan_zero p _
  · rw [HasHeightLessThan, landweberIdeal_ga p hn.ne', ZMod.natCast_self,
      Ideal.span_singleton_eq_top]
    exact not_isUnit_zero

end FormalGroup.FGL.VerschiebungSanity

namespace EInfinityRingSpace.HeightLessThanSanity

open FormalGroup.FGL.VerschiebungSanity

universe u

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P) (R : A.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

/-- Degenerate: if `π₀ A ≠ 0`, no formal group over `A` has height `< 0`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem not_hasHeightLessThan_zero [Nontrivial R.ring] (G₀ : FormalGroup.FGL R.ring) :
    ¬ A.HasHeightLessThan R p G₀ 0 :=
  FormalGroup.FGL.VerschiebungSanity.not_hasHeightLessThan_zero p G₀

/-- Non-instance: if `p` is not a unit of `π₀ A`, the additive formal group does not have height
`< 1` (some residue field of `π₀ A` has characteristic `p`), whether or not `p = 0` in `π₀ A`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem ga_not_hasHeightLessThan_one (hu : ¬ IsUnit (p : R.ring)) :
    ¬ A.HasHeightLessThan R p (ga R.ring) 1 := by
  rw [HasHeightLessThan, landweberIdeal, landweberIdeal_ga p one_ne_zero,
    Ideal.span_singleton_eq_top]
  exact hu

/-- Test (exact height `1`): if `p = 0` in `π₀ A ≠ 0`, the multiplicative formal group over
`A` has height `< 2` but not `< 1`.
Catalogue: ht-def-height-of-a-formal-group-5. -/
theorem gm_hasHeightLessThan [Nontrivial R.ring] (hp0 : (p : R.ring) = 0) :
    A.HasHeightLessThan R p (gm R.ring) 2 ∧ ¬ A.HasHeightLessThan R p (gm R.ring) 1 := by
  refine ⟨landweberIdeal_gm_two p hp0, ?_⟩
  rw [HasHeightLessThan, landweberIdeal, landweberIdeal_gm_one p hp0]
  exact bot_ne_top

end EInfinityRingSpace.HeightLessThanSanity
