import Canon.AlgebraicTopology.Chromatic.Height
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.ZMod.Basic

noncomputable section

open PowerSeries

namespace FormalGroup.FGL.HeightSanity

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

/-- A law with underlying law `𝔾ₘ`, over a ring with `p = 0`, has `[p](t) = T(t ^ p)`, `T = t`. -/
lemma gm_nSeries_eq {S : Type*} [CommRing S] (G : FGL S)
    (hG : G.toFormalGroup = FormalGroup.𝔾ₘ) (hp0 : (p : S) = 0) :
    G.toFormalGroup.nSeries p = expand (p ^ 1) (pow_ne_zero 1 hp.out.ne_zero) X := by
  rw [hG, nSeries_gm, one_add_X_pow_sub_one p hp0, expand_X, pow_one]

lemma gm_hasHeightAtLeast_one {S : Type*} [CommRing S] (G : FGL S)
    (hG : G.toFormalGroup = FormalGroup.𝔾ₘ) (hp0 : (p : S) = 0) : G.HasHeightAtLeast p 1 :=
  fun _ => ⟨hp0, X, gm_nSeries_eq p G hG hp0⟩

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

/-- The Hasse invariant is `T'(0)` for any factorisation `[p](t) = T(t ^ pⁿ)`. -/
lemma hasseInvariant_eq {S : Type*} [CommRing S] (G : FGL S) {n : ℕ} (hn : n ≠ 0)
    (h : G.HasHeightAtLeast p n) (T : PowerSeries S)
    (hT : G.toFormalGroup.nSeries p = expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) T) :
    G.hasseInvariant p n h = coeff 1 T := by
  rw [hasseInvariant, dif_neg hn,
    ← coeff_expand_mul (p ^ n) (pow_ne_zero n hp.out.ne_zero) _ 1, ← (h hn).2.choose_spec, hT,
    coeff_expand_mul]

/-- Every formal group has height `≥ 0`, over any ring (here `ℤ`, where `p ≠ 0`). -/
theorem hasHeightAtLeast_zero_int : (ga ℤ).HasHeightAtLeast p 0 := by
  intro h
  exact absurd rfl h

/-- Test (Example 4.4.4): over a nonzero ring with `p = 0`, `𝔾ₘ` has height `≥ 1` but not
height `≥ 2`; here over `ZMod p`. -/
theorem gm_zmod_hasHeightAtLeast_one_not_two :
    (gm (ZMod p)).HasHeightAtLeast p 1 ∧ ¬ (gm (ZMod p)).HasHeightAtLeast p 2 :=
  ⟨gm_hasHeightAtLeast_one p _ rfl (ZMod.natCast_self p),
    gm_not_hasHeightAtLeast_two p _ rfl (ZMod.natCast_self p)⟩

/-- Height `≥ 1` forces `p = 0`: `𝔾ₐ` over `ℤ` does not have height `≥ 1`. -/
theorem ga_int_not_hasHeightAtLeast_one : ¬ (ga ℤ).HasHeightAtLeast p 1 := by
  rw [ga_hasHeightAtLeast_iff p _ rfl one_ne_zero]
  exact_mod_cast hp.out.ne_zero

/-- `v₀ = p`, for every law over every ring (here `𝔾ₐ` over `ℤ`). -/
theorem hasseInvariant_zero_int :
    (ga ℤ).hasseInvariant p 0 (hasHeightAtLeast_zero_int p) = p := by
  rw [hasseInvariant, dif_pos rfl]

/-- Test, one direction in general: if `Ĝ` has height `≥ n + 1` then `v_n = 0`. -/
theorem hasseInvariant_eq_zero_of_succ (F : FGL R) (n : ℕ) (h : F.HasHeightAtLeast p n)
    (h' : F.HasHeightAtLeast p (n + 1)) : F.hasseInvariant p n h = 0 := by
  obtain ⟨hp0, T', hT'⟩ := h' n.succ_ne_zero
  by_cases hn : n = 0
  · subst hn
    rw [hasseInvariant, dif_pos rfl, hp0]
  · rw [hasseInvariant, dif_neg hn,
      ← coeff_expand_mul (p ^ n) (pow_ne_zero n hp.out.ne_zero) _ 1, ← (h hn).2.choose_spec, hT',
      coeff_expand_of_not_dvd]
    intro hd
    have := (pow_dvd_pow_iff hp.out.ne_zero hp.out.prime.not_isUnit).1 (by simpa using hd)
    omega

/-- Test, the other direction on an instance: `𝔾ₘ` over `ZMod p` has `v₁ = 1 ≠ 0`, and (above)
not height `≥ 2`. -/
theorem hasseInvariant_gm_zmod_one :
    (gm (ZMod p)).hasseInvariant p 1 (gm_zmod_hasHeightAtLeast_one_not_two p).1 = 1 := by
  rw [hasseInvariant_eq p _ one_ne_zero _ X (gm_nSeries_eq p _ rfl (ZMod.natCast_self p)),
    coeff_one_X]

/-- `I₀ = 0` for every formal group over every ring. -/
theorem landweberIdeal_zero (F : FGL R) : F.landweberIdeal p 0 = ⊥ := by
  refine eq_bot_iff.2 (sInf_le ?_)
  intro h
  exact absurd rfl h

/-- For `𝔾ₐ` over any ring, `I_n = (p)` for every `n ≥ 1`. -/
theorem landweberIdeal_ga {n : ℕ} (hn : n ≠ 0) :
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

/-- Over a ring with `p = 0`, `𝔾ₘ` has `I₁ = 0` (it has height `≥ 1` already). -/
theorem landweberIdeal_gm_one (hp0 : (p : R) = 0) : (gm R).landweberIdeal p 1 = ⊥ := by
  refine eq_bot_iff.2 (sInf_le ?_)
  exact gm_hasHeightAtLeast_one p _ (baseChange_gm _) (natCast_quot p hp0 _)

/-- Over a ring with `p = 0`, `𝔾ₘ` has `I₂ = R`: it has height `≥ 2` over no nonzero quotient. -/
theorem landweberIdeal_gm_two (hp0 : (p : R) = 0) : (gm R).landweberIdeal p 2 = ⊤ := by
  refine sInf_eq_top.2 fun J hJ => ?_
  by_contra hne
  have := Ideal.Quotient.nontrivial_iff.2 hne
  exact gm_not_hasHeightAtLeast_two p _ (baseChange_gm _) (natCast_quot p hp0 _) hJ

/-- `𝔾ₘ` over `ZMod p` has exact height `1`. -/
theorem gm_zmod_hasExactHeight_one : (gm (ZMod p)).HasExactHeight p 1 :=
  ⟨(gm_zmod_hasHeightAtLeast_one_not_two p).1, landweberIdeal_gm_two p (ZMod.natCast_self p)⟩

/-- `𝔾ₐ` over `ZMod p` (`[p] = 0`, ⸢infinite height⸣) has no exact height. -/
theorem ga_zmod_not_hasExactHeight (n : ℕ) : ¬ (ga (ZMod p)).HasExactHeight p n := by
  rintro ⟨-, h⟩
  rw [landweberIdeal_ga p n.succ_ne_zero, ZMod.natCast_self, Ideal.span_singleton_eq_top] at h
  exact not_isUnit_zero h

/-- `𝔾ₐ` over a nonzero ring in which `p` is a unit has exact height `0`, not `1`. -/
theorem ga_hasExactHeight_zero_of_isUnit [Nontrivial R] (hu : IsUnit (p : R)) :
    (ga R).HasExactHeight p 0 ∧ ¬ (ga R).HasExactHeight p 1 := by
  refine ⟨⟨fun h => absurd rfl h, ?_⟩, fun h => ?_⟩
  · rw [_root_.zero_add, landweberIdeal_ga p one_ne_zero, Ideal.span_singleton_eq_top]
    exact hu
  · rw [(ga_hasHeightAtLeast_iff p _ rfl one_ne_zero).1 h.1] at hu
    exact not_isUnit_zero hu

/-- `v̄₀ = p` in `R/I₀ = R`. -/
theorem hasseInvariantModLandweber_zero (F : FGL R) (h) :
    F.hasseInvariantModLandweber p 0 h = (p : R ⧸ F.landweberIdeal p 0) := by
  rw [hasseInvariantModLandweber, hasseInvariant, dif_pos rfl]

/-- For `𝔾ₘ` over a ring with `p = 0`, `v̄₁ = 1` in `R/I₁ = R`. -/
theorem hasseInvariantModLandweber_gm_one (hp0 : (p : R) = 0) (h) :
    (gm R).hasseInvariantModLandweber p 1 h = 1 := by
  rw [hasseInvariantModLandweber, hasseInvariant_eq p _ one_ne_zero _ X
    (gm_nSeries_eq p _ (baseChange_gm _) (natCast_quot p hp0 _)), coeff_one_X]

end FormalGroup.FGL.HeightSanity

namespace EInfinityRingSpace.HeightSanity

universe u

variable {P : Operad.EInfinityPair.{u}}

/-- An ordinary ring is discrete as an `E∞` ring space. -/
instance ofCommRing_discrete (S : Type u) [CommRing S] :
    DiscreteTopology (ofCommRing P S).carrier := ⟨rfl⟩

lemma eq_of_joined {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

variable (P) in
/-- `π₀` of a discrete ring is the ring. -/
def pi0Equiv (S : Type u) [CommRing S] : ZerothHomotopy (ofCommRing P S).carrier ≃ S where
  toFun := Quotient.lift (fun x => (show S from x)) fun _ _ h =>
    eq_of_joined (X := (ofCommRing P S).carrier) h
  invFun x := ZerothHomotopy.mk (show (ofCommRing P S).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

lemma pi0Add_mk (S : Type u) [CommRing S] (x y : S) : (ofCommRing P S).pi0Add
    ((pi0Equiv P S).symm x) ((pi0Equiv P S).symm y) = (pi0Equiv P S).symm (x + y) :=
  congrArg (ZerothHomotopy.mk (X := (ofCommRing P S).carrier))
    (by simp [Fin.sum_univ_two] : (∑ i, ![x, y] i : S) = x + y)

lemma pi0Mul_mk (S : Type u) [CommRing S] (x y : S) : (ofCommRing P S).pi0Mul
    ((pi0Equiv P S).symm x) ((pi0Equiv P S).symm y) = (pi0Equiv P S).symm (x * y) :=
  congrArg (ZerothHomotopy.mk (X := (ofCommRing P S).carrier))
    (by simp [Fin.prod_univ_two] : (∏ i, ![x, y] i : S) = x * y)

variable (P) in
/-- The commutative ring `π₀ S` of a discrete ring `S`, namely `S`. -/
def pi0Ring (S : Type u) [CommRing S] : (ofCommRing P S).Pi0Ring where
  ring := CommRingCat.of S
  equiv := (pi0Equiv P S).symm
  map_add x y := (pi0Add_mk S x y).symm
  map_mul x y := (pi0Mul_mk S x y).symm

variable (A : EInfinityRingSpace P) (R : A.Pi0Ring) (p : ℕ) [Fact p.Prime]

/-- `I^Ĝ_0 = 0 ⊆ π₀ A`. -/
theorem landweberIdeal_zero (G₀ : FormalGroup.FGL R.ring) : A.landweberIdeal R p G₀ 0 = ⊥ :=
  FormalGroup.FGL.HeightSanity.landweberIdeal_zero p G₀

/-- For the additive formal group over `π₀ A`, `I_1 = (p)`. -/
theorem landweberIdeal_ga_one :
    A.landweberIdeal R p (FormalGroup.FGL.HeightSanity.ga R.ring) 1 = Ideal.span {(p : R.ring)} :=
  FormalGroup.FGL.HeightSanity.landweberIdeal_ga p one_ne_zero

/-- Characterisation on a concrete `E∞` ring: for an ordinary commutative ring `S`, seen as a
discrete `E∞` ring space with `π₀ = S`, the Landweber ideals of `𝔾ₐ` are those of
`FormalGroup.FGL.landweberIdeal` over `S`, so `I_n = (p)` for `n ≠ 0`. -/
theorem ofCommRing_landweberIdeal_ga (S : Type u) [CommRing S] {n : ℕ} (hn : n ≠ 0) :
    (ofCommRing P S).landweberIdeal (pi0Ring P S) p
      (FormalGroup.FGL.HeightSanity.ga S) n = Ideal.span {(p : S)} :=
  FormalGroup.FGL.HeightSanity.landweberIdeal_ga p hn

/-- On a concrete `E∞` ring, `I_0 = 0` and `I_1 = (p) ≠ 0`: `𝔾ₐ` over the discrete `E∞` ring `ℤ`
(`p ≠ 0`) has `I_1 ≠ I_0`. -/
theorem ofCommRing_int_landweberIdeal_ga_one_ne_zero :
    (ofCommRing P (ULift ℤ)).landweberIdeal (pi0Ring P (ULift ℤ)) p
      (FormalGroup.FGL.HeightSanity.ga (ULift ℤ)) 1 ≠
    (ofCommRing P (ULift ℤ)).landweberIdeal (pi0Ring P (ULift ℤ)) p
      (FormalGroup.FGL.HeightSanity.ga (ULift ℤ)) 0 := by
  intro h
  have h1 := ofCommRing_landweberIdeal_ga (P := P) p (ULift ℤ) one_ne_zero
  have h0 : (FormalGroup.FGL.HeightSanity.ga (ULift ℤ)).landweberIdeal p 0 = ⊥ :=
    FormalGroup.FGL.HeightSanity.landweberIdeal_zero p _
  have hs : Ideal.span {(p : ULift ℤ)} = ⊥ := h1.symm.trans (h.trans h0)
  rw [Ideal.span_singleton_eq_bot] at hs
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (congrArg ULift.down hs :)

end EInfinityRingSpace.HeightSanity
