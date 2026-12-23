import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LeadingCoefficient
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalLeadingTerm
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalModule

/-!
# Uniqueness of classifying maps

Let `A` be a discrete valuation ring with finite residue field of `q` elements. A formal `A`-module
`(F, ρ_F)` over `B` and a curve in `F` are the image of the universal ones under at most one map
`A[S; C] → B`.
-/

noncomputable section

open Finset MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

section Index

variable {A : Type*} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)] {K : Type*} [Field K]
  [Algebra A K] {R : Type*} [CommRing R] [Algebra A R] [Algebra K R] [IsScalarTower A K R]
  {π : A} {q : ℕ} {m N : ℕ} {f g : Fin m → MvPowerSeries (Fin m) R} {P : Submodule A R}

/-- The leading coefficients of the difference of two logarithms, divided by the factors of the
indeterminates in the universal logarithm, lie in `P`. -/
theorem inv_indexFactor_smul_mem (hπ : π ∈ maximalIdeal A) (hcard : Nat.card (ResidueField A) = q)
    (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (hg : ∀ j, ModEqDegree 2 (g j) (X j))
    (hfg : ∀ j, ModEqDegree N (f j) (g j))
    (hlaw : ∀ i e, coeff e (lawOfLog f i - lawOfLog g i) ∈ P)
    (hsmul : ∀ a : A, ∀ i n, coeff n (smulOfLog f (algebraMap A R a) i -
      smulOfLog g (algebraMap A R a) i) ∈ P) {s : SIdx m} (hs : indexDegree s = N) :
    (indexFactor K π q s)⁻¹ • coeff (indexExponent s)
      (f (indexComponent s) - g (indexComponent s)) ∈ P := by
  have hdeg := (degree_indexExponent s).trans hs
  have hN : 1 < N := hs ▸ two_le_indexDegree s
  rcases s with ⟨⟨n, hn⟩, i⟩ | ⟨⟨k, hk⟩, i, j⟩
  · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! h
      have h0 : n = 0 := Finsupp.ext h
      have := hn.1
      rw [h0, map_zero] at this
      omega
    obtain ⟨l, hl⟩ : ∃ l, n l ≠ Finsupp.single j (n j) l := by
      by_contra! h
      exact hn.2 j (n j) (Finsupp.ext h)
    have hjl : j ≠ l := by
      rintro rfl
      exact hl Finsupp.single_eq_same.symm
    rw [Finsupp.single_eq_of_ne hjl.symm] at hl
    rw [indexFactor, inv_one, one_smul]
    exact coeff_mem_of_mixed hf hg hfg hlaw i hdeg hjl hj hl
  · rw [indexFactor, leadFactor]
    split_ifs with hpow
    · rw [inv_inv, algebraMap_smul]
      exact smul_coeff_mem hf hg hfg hπ (hsmul π) hN i hdeg
    · rw [inv_one, one_smul]
      subst hcard
      refine coeff_mem_of_ne_pow hf hg hfg hlaw hsmul hN (fun l hl ↦ hpow ?_) i hdeg
      have hk' : k = Nat.card (ResidueField A) ^ l := hs.trans hl
      change _ ^ Nat.log _ k = k
      rw [hk', Nat.log_pow Finite.one_lt_card]

end Index

variable {A : Type*} [CommRing A] [IsLocalRing A] [Finite (ResidueField A)] {K : Type*} [Field K]
  [Algebra A K] [FaithfulSMul A K] {π : A} {q : ℕ} {m : ℕ} {B : Type*} [CommRing B] [Algebra A B]

omit [IsLocalRing A] [Finite (ResidueField A)] in
/-- The factors of the indeterminates are not zero. -/
theorem indexFactor_ne_zero (hπ0 : π ≠ 0) (q : ℕ) (s : SIdx m) : indexFactor K π q s ≠ 0 := by
  rcases s with s | s
  · exact one_ne_zero
  · rw [indexFactor, leadFactor]
    split_ifs
    exacts [inv_ne_zero (by rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]), one_ne_zero]

/-- The endomorphism of `R[S]` that kills the indeterminates of degree at least `N`. -/
def killAbove (R : Type*) [CommRing R] (m N : ℕ) :
    MvPolynomial (SIdx m) R →+* MvPolynomial (SIdx m) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun s ↦ if indexDegree s < N then MvPolynomial.X s else 0

/-- The endomorphism on constants. -/
theorem killAbove_C (R : Type*) [CommRing R] (m N : ℕ) (c : R) :
    killAbove R m N (MvPolynomial.C c) = MvPolynomial.C c := MvPolynomial.eval₂Hom_C _ _ _

/-- The endomorphism on indeterminates. -/
theorem killAbove_X (R : Type*) [CommRing R] (m N : ℕ) (s : SIdx m) :
    killAbove R m N (MvPolynomial.X s) = if indexDegree s < N then MvPolynomial.X s else 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The endomorphism commutes with base change. -/
theorem killAbove_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (N : ℕ)
    (x : MvPolynomial (SIdx m) R) :
    killAbove R' m N (MvPolynomial.map f x) = MvPolynomial.map f (killAbove R m N x) := by
  refine DFunLike.congr_fun (f := (killAbove R' m N).comp (MvPolynomial.map f))
    (g := (MvPolynomial.map f).comp (killAbove R m N))
    (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun s ↦ ?_) x
  · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, killAbove_C, killAbove_C,
      MvPolynomial.map_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, killAbove_X, killAbove_X,
      apply_ite (MvPolynomial.map f), MvPolynomial.map_X, map_zero]

/-- The endomorphism agrees with the identity below `N`. -/
theorem agreeBelow_killAbove (K : Type*) [Field K] (m N : ℕ) :
    AgreeBelow N (RingHom.id (MvPolynomial (SIdx m) K)) (killAbove K m N) :=
  ⟨fun c ↦ (killAbove_C _ _ _ c).symm, fun s hs ↦ ((killAbove_X _ _ _ s).trans (if_pos hs)).symm⟩

/-- The `A`-algebra maps out of `A[S]` are determined by the image of the universal formal
`A`-module. -/
theorem algHom_eq_of_map_eq (hπ : π ∈ maximalIdeal A) (hπ0 : π ≠ 0)
    (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q) {φ ψ : MvPolynomial (SIdx m) A →ₐ[A] B}
    {F : Fin m → MvPowerSeries (Fin 2 × Fin m) (MvPolynomial (SIdx m) A)}
    (hF : ∀ i, MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) (F i) = lawS A K π hq m i)
    {G : A → Fin m → MvPowerSeries (Fin m) (MvPolynomial (SIdx m) A)}
    (hG : ∀ a i, MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) (G a i) =
      smulS A K π hq m a i)
    (hlaw : ∀ i, MvPowerSeries.map (φ : MvPolynomial (SIdx m) A →+* B) (F i) =
      MvPowerSeries.map (ψ : MvPolynomial (SIdx m) A →+* B) (F i))
    (hsmul : ∀ a i, MvPowerSeries.map (φ : MvPolynomial (SIdx m) A →+* B) (G a i) =
      MvPowerSeries.map (ψ : MvPolynomial (SIdx m) A →+* B) (G a i)) : φ = ψ := by
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  induction hs : indexDegree s using Nat.strong_induction_on generalizing s with
  | _ N ih =>
  let ι : MvPolynomial (SIdx m) A →ₐ[A] MvPolynomial (SIdx m) K :=
    MvPolynomial.mapAlgHom (Algebra.ofId A K)
  let P : Submodule A (MvPolynomial (SIdx m) K) :=
    (Subalgebra.toSubmodule (AlgHom.equalizer φ ψ)).map ι.toLinearMap
  have hφψ (x : MvPolynomial (SIdx m) A) : φ (killAbove A m N x) = ψ (killAbove A m N x) := by
    refine DFunLike.congr_fun (f := (φ : MvPolynomial (SIdx m) A →+* B).comp (killAbove A m N))
      (g := (ψ : MvPolynomial (SIdx m) A →+* B).comp (killAbove A m N))
      (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun s ↦ ?_) x
    · rw [RingHom.comp_apply, RingHom.comp_apply, killAbove_C]
      exact (φ.commutes a).trans (ψ.commutes a).symm
    · rw [RingHom.comp_apply, RingHom.comp_apply, killAbove_X]
      split_ifs with hs
      exacts [ih _ hs s rfl, by rw [map_zero, map_zero]]
  have hP {x : MvPolynomial (SIdx m) A} (hx : φ x = ψ x) : ι x - killAbove K m N (ι x) ∈ P := by
    rw [show killAbove K m N (ι x) = ι (killAbove A m N x) from killAbove_map _ _ _, ← map_sub]
    refine Submodule.mem_map_of_mem ?_
    change φ (x - killAbove A m N x) = ψ (x - killAbove A m N x)
    rw [map_sub, map_sub, hx, hφψ]
  have hagree := agreeBelow_killAbove K m N
  have hf := modEqDegree_two_logSSharp K π hq m
  have hfg (j : Fin m) : ModEqDegree N (logSSharp A K π hq m j)
      (MvPowerSeries.map (killAbove K m N) (logSSharp A K π hq m j)) := by
    have := hagree.modEqDegree_logSSharp π hq j
    rwa [MvPowerSeries.map_id] at this
  have key := inv_indexFactor_smul_mem (K := K) (P := P) hπ hcard hf
    (fun j ↦ modEqDegree_map_X _ (hf j)) hfg (fun i e ↦ ?_) (fun a i e ↦ ?_) hs
  · have h0 := indexFactor_ne_zero (K := K) hπ0 q s
    have hc := hagree.coeff_logSSharp_index π hq hs
    rw [RingHom.id_apply, RingHom.id_apply, killAbove_X, if_neg (by omega), sub_zero,
      killAbove_C] at hc
    rw [map_sub, coeff_map, hc, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ h0, map_one, one_mul] at key
    obtain ⟨x, hx, hxs⟩ := key
    rw [← MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective A K)
      (hxs.trans (MvPolynomial.map_X _ _).symm)]
    exact hx
  · have h1 := congrArg (coeff e) (hlaw i)
    rw [coeff_map, coeff_map] at h1
    rw [← map_lawOfLog _ hf, map_sub, coeff_map, show lawOfLog (logSSharp A K π hq m) i = _ from
      (hF i).symm, coeff_map]
    exact hP h1
  · have h1 := congrArg (coeff e) (hsmul a i)
    rw [coeff_map, coeff_map] at h1
    have h2 := map_smulOfLog (killAbove K m N) hf (algebraMap A _ a) i
    rw [show killAbove K m N (algebraMap A _ a) = algebraMap A _ a from killAbove_C _ _ _ _] at h2
    rw [← h2, map_sub, coeff_map, show smulOfLog (logSSharp A K π hq m) (algebraMap A _ a) i = _
      from (hG a i).symm, coeff_map]
    exact hP h1

omit [IsLocalRing A] [Finite (ResidueField A)] in
/-- A pushforward from `A[S; C]` of a series over `A[S]` is the one along the restricted map. -/
theorem map_eq_of_isPushforward {σ : Type*} {φ : MvPolynomial (SCIdx m) A →ₐ[A] B}
    {w : MvPowerSeries σ (MvPolynomial (SIdx m) A)} {u : MvPowerSeries σ (MvPolynomial (SIdx m) K)}
    (hw : MvPowerSeries.map (MvPolynomial.map (algebraMap A K)) w = u) {v : MvPowerSeries σ B}
    (h : IsPushforward φ (MvPowerSeries.map (MvPolynomial.rename Sum.inl).toRingHom u) v) :
    MvPowerSeries.map ((φ.comp (MvPolynomial.rename Sum.inl) : MvPolynomial (SIdx m) A →ₐ[A] B) :
      MvPolynomial (SIdx m) A →+* B) w = v := by
  obtain ⟨w', hw', rfl⟩ := h
  have hinj := MvPolynomial.map_injective (σ := SCIdx m) _ (FaithfulSMul.algebraMap_injective A K)
  have h1 : w' = MvPowerSeries.map (MvPolynomial.rename Sum.inl).toRingHom w :=
    MvPowerSeries.ext fun e ↦ hinj <| by
      rw [← coeff_map, hw', ← hw, coeff_map, coeff_map, coeff_map]
      exact (MvPolynomial.map_rename _ _ _).symm
  rw [h1, MvPowerSeries.map_map]
  rfl

variable (K) in
/-- At most one map `A[S; C] → B` classifies a formal `A`-module with a curve. -/
theorem isClassifying_unique {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (ResidueField A)] [Algebra A K] [FaithfulSMul A K] [Algebra A B] {π : A}
    (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q) (hq : 2 ≤ q)
    {M : MvFormalAModule A B m} {γ : M.law.Curve} {φ ψ : MvPolynomial (SCIdx m) A →ₐ[A] B}
    (hφ : M.IsClassifying K π hq φ γ) (hψ : M.IsClassifying K π hq ψ γ) : φ = ψ := by
  choose F hF using exists_map_eq_lawS K hπ hcard hq m
  choose G hG using exists_map_eq_smulS K hπ hcard hq m
  have hS : φ.comp (MvPolynomial.rename Sum.inl) = ψ.comp (MvPolynomial.rename Sum.inl) :=
    algHom_eq_of_map_eq ((mem_maximalIdeal π).2 hπ.not_isUnit) hπ.ne_zero hcard hq hF hG
      (fun i ↦ (map_eq_of_isPushforward (hF i) (hφ.1 i)).trans
        (map_eq_of_isPushforward (hF i) (hψ.1 i)).symm)
      fun a i ↦ (map_eq_of_isPushforward (hG a i) (hφ.2.1 a i)).trans
        (map_eq_of_isPushforward (hG a i) (hψ.2.1 a i)).symm
  refine MvPolynomial.algHom_ext fun s ↦ ?_
  rcases s with s | ⟨k, i⟩
  · have := DFunLike.congr_fun hS (MvPolynomial.X s)
    rwa [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X] at this
  · have := congrArg (PowerSeries.coeff (k : ℕ)) ((hφ.2.2 i).trans (hψ.2.2 i).symm)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, universalCurve, PowerSeries.coeff_mk,
      dif_pos k.pos] at this
    exact this

end ComplementaryLemmas.FunctionalEquation
