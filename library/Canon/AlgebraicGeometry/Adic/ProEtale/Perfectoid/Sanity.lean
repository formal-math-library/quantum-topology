import Canon.AlgebraicGeometry.Adic.ProEtale.Perfectoid
import Canon.Lemmas.Padic.SquareTopology
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section Perfectoid

open WittVector PeriodSheaf ProEtale

/-- `A[1/0]` is the zero ring. -/
instance subsingleton_away_zero (A : Type) [CommRing A] :
    Subsingleton (Localization.Away (0 : A)) :=
  IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) (S := Localization.Away (0 : A))
    (Submonoid.mem_powers 0)

/-- The empty object over `Spa(A, A)`: the constant tower `Rᵢ = A[1/0] = 0`, indexed by `Unit`. -/
abbrev zeroTower (A : Type) [CommRing A] : FiniteEtaleTower A A where
  I := Unit
  R := fun _ => Localization.Away (0 : A)
  finite := fun _ => Module.Finite.of_surjective (Algebra.linearMap A _)
    fun _ => ⟨0, Subsingleton.elim _ _⟩
  f := fun _ _ _ => AlgHom.id A _
  map_self := fun _ _ => rfl
  map_map := fun _ _ _ _ _ _ => rfl
  surjective_comap := fun _ _ _ x => (x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
    x.asIdeal.zero_mem (isUnit_of_subsingleton _))).elim

/-- The trivial presentation of `Spa(ℚ, ℤ)`: `Rᵢ = ℚ`, `A⁺ = ℤ`, indexed by `Unit`. -/
abbrev ratTower : FiniteEtaleTower ℤ ℚ where
  I := Unit
  R := fun _ => ℚ
  f := fun _ _ _ => AlgHom.id ℚ ℚ
  map_self := fun _ _ => rfl
  map_map := fun _ _ _ _ _ _ => rfl
  surjective_comap := fun _ _ _ x => ⟨x, PrimeSpectrum.ext (Ideal.comap_id _)⟩

instance subsingleton_zeroTower_colimit (A : Type) [CommRing A] :
    Subsingleton (zeroTower A).colimit :=
  ⟨fun a b => by
    obtain ⟨i, x, rfl⟩ := Ring.DirectLimit.exists_of a
    obtain ⟨j, y, rfl⟩ := Ring.DirectLimit.exists_of b
    have : Subsingleton ((zeroTower A).R i) := subsingleton_away_zero A
    have : Subsingleton ((zeroTower A).R j) := subsingleton_away_zero A
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]⟩

theorem subsingleton_adicCompletion {S : Type} [CommRing S] [Subsingleton S] (I : Ideal S) :
    Subsingleton (AdicCompletion I S) :=
  ⟨fun x y => AdicCompletion.ext_evalₐ fun n => by
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n y)
    rw [← hu, ← hv, Subsingleton.elim u v]⟩

theorem isPerfectoidRing_of_subsingleton (S : Type) [CommRing S] [Subsingleton S] (p : ℕ)
    [Fact p.Prime] : IsPerfectoidRing S p := by
  unfold IsPerfectoidRing
  exact ⟨⟨0, inferInstance, ⟨0, Subsingleton.elim _ _⟩⟩, fun _ => ⟨0, 0, Subsingleton.elim _ _⟩,
    inferInstance, fun h => (h.out (isUnit_of_subsingleton _)).elim⟩

theorem not_isUnit_prime_int (p : ℕ) [Fact p.Prime] : ¬IsUnit (p : ℤ) := by
  intro h
  rcases Int.isUnit_iff.1 h with h | h <;> have := (Fact.out : p.Prime).two_le <;> omega

theorem isUnit_prime_rat (p : ℕ) [Fact p.Prime] : IsUnit (p : ℚ) :=
  isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- A ring with a ring map to `ℤ/p²` is not perfectoid: the `π` of `IsPerfectoidRing` lies in the
Jacobson radical, so maps into `p·(ℤ/p²)`, and `πᵖ ∣ p` then gives `p = 0` in `ℤ/p²`. -/
theorem not_isPerfectoidRing_of_ringHom (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]
    (χ : S →+* ZMod (p ^ 2)) : ¬IsPerfectoidRing S p := by
  rintro ⟨⟨π, hc, c, hπ⟩, -⟩
  have hp := (Fact.out : p.Prime)
  have h2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  let χ' : S →+* ZMod p := (ZMod.castHom h2 (ZMod p)).comp χ
  have hJ : π ∈ (⊥ : Ideal S).jacobson :=
    IsAdicComplete.le_jacobson_bot (Ideal.span {π}) (Ideal.mem_span_singleton_self π)
  have h0 : χ' π = 0 := by
    by_contra hne
    have hu := (Ideal.mem_jacobson_bot.1 hJ (((-(χ' π)⁻¹ : ZMod p).val : ℕ) : S)).map χ'
    rw [map_add, map_mul, map_one, map_natCast, ZMod.natCast_zmod_val, mul_neg,
      mul_inv_cancel₀ hne, neg_add_cancel] at hu
    exact not_isUnit_zero hu
  have hdvd : p ∣ (χ π).val := by
    rw [← ZMod.natCast_eq_zero_iff, ← h0]
    simp only [χ', RingHom.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val]
  obtain ⟨m, hm⟩ := hdvd
  have hpp : ((p ^ p : ℕ) : ZMod (p ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow p hp.two_le)
  have hχ : χ π = (p : ZMod (p ^ 2)) * m := by
    rw [← ZMod.natCast_zmod_val (χ π), hm, Nat.cast_mul]
  have key : (p : ZMod (p ^ 2)) = 0 := by
    have := congrArg χ hπ
    rw [map_natCast, map_mul, map_pow, hχ, mul_pow, ← Nat.cast_pow, hpp, zero_mul,
      zero_mul] at this
    exact this
  rw [ZMod.natCast_eq_zero_iff] at key
  have := Nat.le_of_dvd hp.pos key
  nlinarith [hp.two_le]

/-- `ℤ_p` is `p`-adically complete. -/
instance isAdicComplete_span_p (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] :=
  PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance

/-- A ring map to `ℚ_p` with values of norm `≤ 1`, as a ring map to `ℤ_p`. -/
def toPadicInt (p : ℕ) [Fact p.Prime] {R : Type*} [Ring R] (f : R →+* ℚ_[p])
    (h : ∀ x, ‖f x‖ ≤ 1) : R →+* ℤ_[p] :=
  f.codRestrict (PadicInt.subring p) h

/-- The extension of `σ : S → T` to the `n₀`-adic completion of `S`, for `T` `n₀`-adically
complete. -/
def completionLift {S T : Type*} [CommRing S] [CommRing T] (n₀ : ℕ)
    [IsAdicComplete (Ideal.span {(n₀ : T)}) T] (σ : S →+* T) :
    AdicCompletion (Ideal.span {(n₀ : S)}) S →+* T :=
  IsAdicComplete.liftRingHom (Ideal.span {(n₀ : T)})
    (fun n => (Ideal.quotientMap _ σ (Ideal.map_le_iff_le_comap.1 (by
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast]))).comp
      (AdicCompletion.evalₐ (Ideal.span {(n₀ : S)}) n).toRingHom)
    (fun {m n} hle => by
      ext x
      obtain ⟨y, hy⟩ := AdicCompletion.mk_surjective _ _ x
      subst hy
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
      have h := Ideal.Quotient.eq.1 (AdicCompletion.Ideal.mk_eq_mk (Ideal.span {(n₀ : S)}) hle y)
      have h' := Ideal.mem_map_of_mem σ h
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast, map_sub] at h'
      exact Ideal.Quotient.eq.2 h')

/-- A ring with a ring map to `ℤ_p` is not perfectoid. -/
theorem not_isPerfectoidRing_of_padicInt (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S]
    (χ : S →+* ℤ_[p]) : ¬IsPerfectoidRing S p :=
  not_isPerfectoidRing_of_ringHom p ((PadicInt.toZModPow 2).comp χ)

variable (p : ℕ) [Fact p.Prime]

/-- Non-instance: over `Spa(ℤ, ℤ)`, where `p` is not invertible, not even the empty object is
affinoid perfectoid (the standing assumption `X → Spa(ℚ_p, ℤ_p)` is part of the definition).
Catalogue: nt-def-affinoid-perfectoid-object. -/
theorem zeroTower_int_not_isAffinoidPerfectoid : ¬(zeroTower ℤ).IsAffinoidPerfectoid p :=
  fun h => not_isUnit_prime_int p h.1

/-- Degenerate case: the empty object over `Spa(ℚ, ℚ)` is affinoid perfectoid (`R⁺ = 0`, `Û = ∅`).
Catalogue: nt-def-affinoid-perfectoid-object. -/
theorem zeroTower_rat_isAffinoidPerfectoid : (zeroTower ℚ).IsAffinoidPerfectoid p := by
  refine ⟨isUnit_prime_rat p, ?_⟩
  have := subsingleton_adicCompletion (S := ↥(zeroTower ℚ).plusColimit)
    (Ideal.span {(p : ↥(zeroTower ℚ).plusColimit)})
  exact isPerfectoidRing_of_subsingleton _ p

/-- Non-instance: `1/2 ∉ 𝒪⁺(U)` for `U = Spa(ℚ, ℤ)`: `𝒪⁺` is the integral closure of `A⁺`, not
all of `colim Rᵢ`.
Catalogue: nt-def-affinoid-perfectoid-object. -/
theorem half_not_mem_ratTower_plusColimit :
    Ring.DirectLimit.of ratTower.R (fun i j h => ⇑(ratTower.f i j h)) () (1 / 2 : ℚ) ∉
      ratTower.plusColimit := by
  intro h
  rw [FiniteEtaleTower.plusColimit, iSup_unique] at h
  obtain ⟨y, hy, hxy⟩ := Subring.mem_map.1 h
  have hy' : y = 1 / 2 := by
    have e := congrArg (Ring.DirectLimit.lift ratTower.R (fun i j h => ⇑(ratTower.f i j h)) ℚ
      (fun _ => RingHom.id ℚ) (fun _ _ _ _ => rfl)) hxy
    have e1 := Ring.DirectLimit.lift_of (G := ratTower.R) (f := fun i j h => ⇑(ratTower.f i j h))
      (P := ℚ) (g := fun _ => RingHom.id ℚ) (Hg := fun _ _ _ _ => rfl) () y
    have e2 := Ring.DirectLimit.lift_of (G := ratTower.R) (f := fun i j h => ⇑(ratTower.f i j h))
      (P := ℚ) (g := fun _ => RingHom.id ℚ) (Hg := fun _ _ _ _ => rfl) () (1 / 2 : ℚ)
    exact e1.symm.trans (e.trans e2)
  subst hy'
  have hint : IsIntegral ℤ (1 / 2 : ℚ) := hy
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hn' : (n : ℚ) = 1 / 2 := (eq_intCast (algebraMap ℤ ℚ) n).symm.trans hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- `colim Rᵢ → ℚ` for `ratTower`. -/
def ratLift : ratTower.colimit →+* ℚ :=
  Ring.DirectLimit.lift ratTower.R (fun i j h => ⇑(ratTower.f i j h)) ℚ (fun _ => RingHom.id ℚ)
    (fun _ _ _ _ => rfl)

theorem ratLift_plusColimit_le :
    ratTower.plusColimit ≤ (Int.castRingHom ℚ).range.comap ratLift := by
  refine iSup_le fun i => ?_
  rw [Subring.map_le_iff_le_comap]
  intro y hy
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral ℤ (y : ℚ) from hy)
  rw [algebraMap_int_eq] at hn
  have e : ratLift (Ring.DirectLimit.of _ _ i y) = y :=
    Ring.DirectLimit.lift_of (G := ratTower.R) (f := fun i j h => ⇑(ratTower.f i j h)) (P := ℚ)
      (g := fun _ => RingHom.id ℚ) (Hg := fun _ _ _ _ => rfl) i y
  show ratLift (Ring.DirectLimit.of _ _ i y) ∈ (Int.castRingHom ℚ).range
  rw [e]
  exact ⟨n, hn⟩

/-- `𝒪⁺(U) → ℤ_p` for `ratTower` (`𝒪⁺(U) = ℤ`). -/
def ratPlusToPadicInt : ratTower.plusColimit →+* ℤ_[p] :=
  toPadicInt p ((Rat.castHom ℚ_[p]).comp (ratLift.comp ratTower.plusColimit.subtype)) fun x => by
    obtain ⟨n, hn⟩ := ratLift_plusColimit_le x.2
    show ‖(Rat.castHom ℚ_[p]) (ratLift (x : ratTower.colimit))‖ ≤ 1
    rw [← hn, eq_intCast, map_intCast]
    exact Padic.norm_int_le_one n

/-- `R⁺ → ℤ_p` for `ratTower` (`R⁺ = ℤ_p`). -/
def ratPerfectoidPlusToPadicInt : ratTower.perfectoidPlus p →+* ℤ_[p] :=
  completionLift p (ratPlusToPadicInt p)

/-- Non-instance with `p` invertible and `R⁺ ≠ 0`: the trivial presentation of `Spa(ℚ, ℤ)` is not
affinoid perfectoid, as `R⁺ = ℤ_p` is not a perfectoid ring (tests the `IsPerfectoidRing` clause).
Catalogue: nt-def-affinoid-perfectoid-object. -/
theorem ratTower_not_isAffinoidPerfectoid : ¬ratTower.IsAffinoidPerfectoid p :=
  fun h => not_isPerfectoidRing_of_padicInt p (ratPerfectoidPlusToPadicInt p) h.2

/-- Non-instance: over `Spa(ℤ, ℤ)` the empty object is not perfectoid (`p` not invertible).
Catalogue: nt-def-perfectoid-object-of-the-pro-tale-site. -/
theorem zeroTower_int_not_isPerfectoid : ¬(zeroTower ℤ).IsPerfectoid p :=
  fun h => not_isUnit_prime_int p h.1

/-- Degenerate case: the empty object over `Spa(ℚ, ℚ)` is perfectoid, covered by the empty cover.
Catalogue: nt-def-perfectoid-object-of-the-pro-tale-site. -/
theorem zeroTower_rat_isPerfectoid : (zeroTower ℚ).IsPerfectoid p := by
  refine ⟨isUnit_prime_rat p, 0, Fin.elim0, ?_, fun k => k.elim0⟩
  have := subsingleton_adicCompletion (S := ↥(zeroTower ℚ).plusColimit)
    (Ideal.span {(p : ↥(zeroTower ℚ).plusColimit)})
  have : Subsingleton (Completed (↥(zeroTower ℚ).plusColimit) p) :=
    IsLocalization.subsingleton
      (M := Submonoid.powers (p : CompletedPlus (↥(zeroTower ℚ).plusColimit) p))
      (S := Completed (↥(zeroTower ℚ).plusColimit) p)
      (by rw [Subsingleton.elim (0 : CompletedPlus (↥(zeroTower ℚ).plusColimit) p) 1]
          exact one_mem _)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.zero_mem _) (isUnit_of_subsingleton 0)

/-- `‖χ x‖ ≤ 1` on `ℤ[s]` if it holds on `s`. -/
theorem norm_le_one_of_mem_adjoin {L : Type*} [CommRing L] [Algebra ℤ L] (χ : L →+* ℚ_[p])
    {s : Set L} (hs : ∀ x ∈ s, ‖χ x‖ ≤ 1) {x : L} (hx : x ∈ Algebra.adjoin ℤ s) : ‖χ x‖ ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r =>
    rw [eq_intCast (algebraMap ℤ L) r, map_intCast]
    exact Padic.norm_int_le_one r
  | add x y _ _ hx hy => rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

/-- `‖χ x‖ ≤ 1` on the integral closure of `ℤ[s]` if it holds on `s` (`ℤ_p` is integrally
closed). -/
theorem norm_le_one_of_mem_integralClosure {L : Type*} [CommRing L] [Algebra ℤ L] (χ : L →+* ℚ_[p])
    {s : Set L} (hs : ∀ x ∈ s, ‖χ x‖ ≤ 1) {x : L}
    (hx : x ∈ integralClosure (Algebra.adjoin ℤ s) L) : ‖χ x‖ ≤ 1 := by
  let φ := toPadicInt p (χ.comp (Algebra.adjoin ℤ s).val.toRingHom) fun y =>
    norm_le_one_of_mem_adjoin p χ hs y.2
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (IsIntegral.map_of_comp_eq (T := ℤ_[p]) φ χ (by ext y; rfl) hx)
  rw [← hz]
  exact z.2

/-- The `+`-ring of a rational piece maps into `ℤ_p` under `χ` if its generators do. -/
theorem rationalPlus_le_comap {Aplus A : Type} [CommRing Aplus] [CommRing A] [Algebra Aplus A]
    (T : FiniteEtaleTower Aplus A) {n : ℕ} (g : Fin n → CompletedPlus T.plusColimit p)
    (k : Fin n)
    (χ : Localization.Away (algebraMap _ (Completed T.plusColimit p) (g k)) →+* ℚ_[p])
    (h₁ : ∀ x : CompletedPlus T.plusColimit p, ‖χ (algebraMap (Completed T.plusColimit p) _
      (algebraMap (CompletedPlus T.plusColimit p) (Completed T.plusColimit p) x))‖ ≤ 1)
    (h₂ : ∀ j, ‖χ (IsLocalization.mk'
      (Localization.Away (algebraMap _ (Completed T.plusColimit p) (g k)))
      (algebraMap _ (Completed T.plusColimit p) (g j))
      ⟨_, Submonoid.mem_powers (algebraMap _ (Completed T.plusColimit p) (g k))⟩)‖ ≤ 1) :
    T.rationalPlus p g k ≤ (PadicInt.subring p).comap χ := by
  unfold FiniteEtaleTower.rationalPlus
  refine Subring.closure_le.2 fun y hy => norm_le_one_of_mem_integralClosure p χ ?_ hy
  rintro _ (⟨w, rfl⟩ | ⟨j, rfl⟩)
  exacts [h₁ w, h₂ j]

/-- `R = R⁺[1/p] → ℚ_p` for `ratTower`. -/
def ratPerfectoidRingToPadic : ratTower.perfectoidRing p →+* ℚ_[p] :=
  IsLocalization.Away.lift (p : ratTower.perfectoidPlus p)
    (g := PadicInt.Coe.ringHom.comp (ratPerfectoidPlusToPadicInt p)) (by
      rw [RingHom.comp_apply, map_natCast, map_natCast]
      exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem ratPerfectoidRingToPadic_algebraMap (x : ratTower.perfectoidPlus p) :
    ratPerfectoidRingToPadic p (algebraMap _ _ x) = (ratPerfectoidPlusToPadicInt p x : ℚ_[p]) :=
  IsLocalization.lift_eq _ _

/-- Non-instance with `p` invertible: the trivial presentation of `Spa(ℚ, ℤ)` is not perfectoid.
Every finite rational cover of `Û = Spa(ℚ_p, ℤ_p)` has a piece `V_k` (`|g_k|` maximal, nonzero)
whose `+`-ring maps to `ℤ_p`, so is not perfectoid (tests the rational-cover clause).
Catalogue: nt-def-perfectoid-object-of-the-pro-tale-site. -/
theorem ratTower_not_isPerfectoid : ¬ratTower.IsPerfectoid p := by
  rintro ⟨-, n, g, hspan, hperf⟩
  let Ψ := ratPerfectoidRingToPadic p
  have hne : ∃ j, Ψ (algebraMap _ (Completed ratTower.plusColimit p) (g j)) ≠ 0 := by
    by_contra! h
    have hle : Ideal.span (Set.range fun j => algebraMap _ (Completed ratTower.plusColimit p) (g j))
        ≤ RingHom.ker Ψ :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
    have h1 := hle (hspan ▸ Submodule.mem_top : (1 : Completed ratTower.plusColimit p) ∈ _)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨j₀, hj₀⟩ := hne
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖Ψ (algebraMap _ (Completed ratTower.plusColimit p) (g j))‖) ⟨j₀, Finset.mem_univ _⟩
  have hgk : Ψ (algebraMap _ (Completed ratTower.plusColimit p) (g k)) ≠ 0 := fun h0 =>
    hj₀ (norm_le_zero_iff.1 ((hk j₀ (Finset.mem_univ _)).trans (by rw [h0, norm_zero])))
  let χ : Localization.Away (algebraMap _ (Completed ratTower.plusColimit p) (g k)) →+* ℚ_[p] :=
    IsLocalization.Away.lift (algebraMap _ (Completed ratTower.plusColimit p) (g k)) (g := Ψ)
      (isUnit_iff_ne_zero.2 hgk)
  have hχ : ∀ a, χ (algebraMap _ _ a) = Ψ a := fun a => IsLocalization.lift_eq _ _
  have hle : ratTower.rationalPlus p g k ≤ (PadicInt.subring p).comap χ := by
    refine rationalPlus_le_comap p ratTower g k χ (fun y => ?_) (fun j => ?_)
    · rw [hχ, ratPerfectoidRingToPadic_algebraMap]
      exact (ratPerfectoidPlusToPadicInt p y).2
    · have hs := congrArg (fun z => ‖χ z‖) (IsLocalization.mk'_spec
        (Localization.Away (algebraMap _ (Completed ratTower.plusColimit p) (g k)))
        (algebraMap _ (Completed ratTower.plusColimit p) (g j))
        ⟨_, Submonoid.mem_powers (algebraMap _ (Completed ratTower.plusColimit p) (g k))⟩)
      simp only [map_mul, norm_mul, hχ] at hs
      have hpos : 0 < ‖Ψ (algebraMap _ (Completed ratTower.plusColimit p) (g k))‖ :=
        norm_pos_iff.2 hgk
      nlinarith [hk j (Finset.mem_univ _)]
  exact not_isPerfectoidRing_of_padicInt p
    (completionLift p (toPadicInt p (χ.comp (ratTower.rationalPlus p g k).subtype)
      fun y => hle y.2)) (hperf k)

section Site

open CategoryTheory Limits Opposite AffinoidAlgebra

variable {k : Type} [NormedField k] [IsUltrametricDist k] [IsNonarchimedeanField k]
  {A : Type} [CommRing A] [TopologicalSpace A] [Algebra k A] (P : AffinoidAlgebra k A)
  (hP : P.IsTopologicallyFiniteType)

attribute [local instance] ProEtalePresentation.cat

/-- The constant pro-étale presentation `(toProEtale P hP).obj V = lim_{PUnit} V → X` of `V ∈ X_ét`
(the one `toProEtale` is built with). -/
def constPresentation (V : P.EtaleOver) :
    ProEtalePresentation ((ProObject.of _).map (EtaleOver.toSelf hP V)) where
  I := Discrete PUnit
  π := 𝟙 _
  D := (Functor.const _).obj ((ProObject.of _).obj V)
  isLimit := { lift := fun s => s.π.app ⟨⟨⟩⟩, fac := fun _ ⟨⟨⟩⟩ => Category.comp_id _,
               uniq := fun _ m hm => (Category.comp_id m).symm.trans (hm ⟨⟨⟩⟩) }
  q := { app := fun _ => (ProObject.of _).map (EtaleOver.toSelf hP V) }
  etale := fun _ => ⟨Category.id_comp _,
    ⟨V, _, EtaleOver.toSelf hP V, 𝟙 _, 𝟙 _, trivial, IsPullback.of_id_fst⟩⟩
  transition := ⟨⟨⟨⟩⟩, fun _ _ _ _ => ⟨⟨V, V, 𝟙 V, 𝟙 _, 𝟙 _, AlgHom.Finite.id _ _, by
    simp only [Functor.const_obj_map]; exact IsPullback.of_id_fst⟩, fun x => ⟨x, rfl⟩⟩⟩

variable {P} in
/-- `colim 𝒪⁺` of the constant diagram at `V` is `𝒪⁺(V) = V.Q.plus`. -/
def plusColimitConstEquiv (V : P.EtaleOver) :
    EtaleOver.plusColimit ((Functor.const (Discrete PUnit.{1})).obj V) ≃+* V.Q.plus := by
  let G := ((Functor.const (Discrete PUnit.{1})).obj V).op ⋙ EtaleOver.structurePresheaf P
  have hG : ∀ ⦃i j⦄ (f : i ⟶ j), G.map f = 𝟙 _ := fun _ _ f => by
    simp only [G, Functor.comp_map, Functor.op_map, Functor.const_obj_map]
    rfl
  let c : Cocone G :=
    { pt := CommRingCat.of V.B
      ι := { app := fun _ => 𝟙 _
             naturality := fun _ _ f => by rw [hG f]; rfl } }
  have hι : Function.Injective (colimit.ι G (op ⟨⟨⟩⟩)).hom := by
    refine Function.LeftInverse.injective (g := (colimit.desc G c).hom) fun x => ?_
    exact congrArg (fun f => CommRingCat.Hom.hom f x) (colimit.ι_desc c (op ⟨⟨⟩⟩))
  have heq : EtaleOver.plusColimit ((Functor.const (Discrete PUnit.{1})).obj V) =
      V.Q.plus.map (colimit.ι G (op ⟨⟨⟩⟩)).hom := by
    rw [EtaleOver.plusColimit, iSup_unique]
    rfl
  exact (RingEquiv.subringCongr heq).trans (Subring.equivMapOfInjective V.Q.plus
    (colimit.ι G (op ⟨⟨⟩⟩)).hom hι).symm

/-- `1` is power-bounded. -/
theorem isPowerBounded_one' {B : Type} [CommRing B] [TopologicalSpace B] :
    IsPowerBounded (1 : B) :=
  fun U hU => ⟨U, hU, fun v hv s ⟨n, hn⟩ => by subst hn; simpa using hv⟩

variable {P} in
/-- The identity of `V ∈ X_ét` is a rational open immersion (`T = {1}`, `s = 1`, `V(1/1) = V`). -/
theorem isRationalOpenImmersion_id (V : P.EtaleOver) :
    EtaleOver.IsRationalOpenImmersion (𝟙 V) := by
  refine ⟨{1}, 1, by simp, ⟨1, by simp, fun t ht => ?_⟩,
    fun W' g _ => ⟨g, Category.comp_id g, fun y hy => (Category.comp_id y).symm.trans hy⟩⟩
  rw [Finset.mem_singleton.1 ht, map_one, one_mul]
  exact isPowerBounded_one'

/-- Sufficient condition, through the constant presentation: for `V ∈ X_ét` with `p` a topologically
nilpotent unit on `X` and `(V.Q.plus)^∧_p` perfectoid (for `V.Q.plus` up to ring isomorphism), the object
`(toProEtale P hP).obj V` of `X_proét` is affinoid perfectoid (tests the `IsPerfectoidRing` clause
of the site-level definition on `𝒪⁺(V)` itself).
Catalogue: nt-def-affinoid-perfectoid-object. -/
theorem toProEtale_isAffinoidPerfectoid (V : P.EtaleOver)
    (hp : IsUnit (p : A) ∧ IsTopologicallyNilpotent (p : A))
    (hV : ∀ (S : Type) [CommRing S], (S ≃+* V.Q.plus) → IsPerfectoidRing (CompletedPlus S p) p) :
    ProEtaleSite.IsAffinoidPerfectoid p ((toProEtale P hP).obj V) :=
  ⟨hp, _, constPresentation P hP V, (Functor.const _).obj V,
    (Functor.constComp (Discrete PUnit) V (ProObject.of _)).symm,
    hV _ (plusColimitConstEquiv V)⟩

/-- Degenerate case `X = ∅`: for the zero affinoid `X = Spa(0)`, of topologically finite type, the
final object `X` of `X_proét` is affinoid perfectoid (`R⁺ = 0`, `p` a unit of `0`).
Catalogue: nt-def-affinoid-perfectoid-object. -/
theorem punit_self_isAffinoidPerfectoid (P : AffinoidAlgebra k PUnit.{1})
    (hP : P.IsTopologicallyFiniteType) :
    ProEtaleSite.IsAffinoidPerfectoid p ((toProEtale P hP).obj (EtaleOver.self P hP)) :=
  toProEtale_isAffinoidPerfectoid p P hP _ ⟨isUnit_of_subsingleton _,
    tendsto_const_nhds.congr fun _ => Subsingleton.elim _ _⟩ fun S _ e => by
    have : Subsingleton (EtaleOver.self P hP).Q.plus :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
    have : Subsingleton S := e.injective.subsingleton
    have := subsingleton_adicCompletion (Ideal.span {(p : S)})
    exact isPerfectoidRing_of_subsingleton _ p

variable {P hP} in
/-- Characterisation: an affinoid perfectoid object of `X_proét` is perfectoid, through the
one-member open cover `{𝟙 : U → U}` (the base change of the rational open immersion `𝟙 : X → X`).
Catalogue: nt-def-perfectoid-object-of-the-pro-tale-site. -/
theorem site_isPerfectoid_of_isAffinoidPerfectoid {U : ProEtaleSite P hP}
    (h : ProEtaleSite.IsAffinoidPerfectoid p U) : ProEtaleSite.IsPerfectoid p U := by
  obtain ⟨g, -⟩ := U.property
  refine ⟨h.1, Presieve.singleton (𝟙 U), ⟨?_, ?_⟩, fun V f hf => ?_⟩
  · rw [Precoverage.mem_comap_iff, Presieve.map_singleton,
      Types.singleton_mem_jointlySurjectivePrecoverage_iff, CategoryTheory.Functor.map_id]
    exact fun x => ⟨x, rfl⟩
  · rintro _ _ ⟨⟩
    refine ⟨_, _, 𝟙 (EtaleOver.self P hP), g, g, isRationalOpenImmersion_id _, ?_⟩
    simpa using IsPullback.of_id_snd (f := g)
  · cases hf
    exact h

/-- Degenerate case `X = ∅`: the final object of `X_proét` for the zero affinoid is perfectoid.
Catalogue: nt-def-perfectoid-object-of-the-pro-tale-site. -/
theorem punit_self_isPerfectoid (P : AffinoidAlgebra k PUnit.{1})
    (hP : P.IsTopologicallyFiniteType) :
    ProEtaleSite.IsPerfectoid p ((toProEtale P hP).obj (EtaleOver.self P hP)) :=
  site_isPerfectoid_of_isAffinoidPerfectoid p (punit_self_isAffinoidPerfectoid p P hP)

/-- Non-instance: nothing in the pro-étale site of `Spa(ℚ₃, ℤ₃)` is perfectoid for `p = 2`, not even
the empty object. The number `2` is invertible in `ℚ₃` but not topologically nilpotent, so
`Spa(ℚ₃, ℤ₃)` does not live over `Spa(ℚ₂, ℤ₂)`.
Catalogue: nt-def-perfectoid-object-of-the-pro-tale-site. -/
theorem not_isPerfectoid_padic_three [Fact (Nat.Prime 3)]
    (P : AffinoidAlgebra ℚ_[3] ℚ_[3]) (hP : P.IsTopologicallyFiniteType) (U : ProEtaleSite P hP) :
    ¬ProEtaleSite.IsPerfectoid 2 U := by
  rintro ⟨⟨-, h⟩, -⟩
  have h2 : ‖((2 : ℕ) : ℚ_[3])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (by decide)
  have h' := (show Filter.Tendsto _ _ _ from h).norm
  simp only [norm_pow, h2, one_pow, norm_zero] at h'
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

end Site

section Associated

variable {Aplus A : Type} [CommRing Aplus] [CommRing A] [Algebra Aplus A]
  (T : FiniteEtaleTower Aplus A)

omit [Fact p.Prime] in
/-- `p` is invertible in `R = R⁺[1/p]`: `Û` is analytic (`p` a pseudo-uniformizer), so `R ≠ R⁺`.
Catalogue: nt-con-associated-perfectoid-space-of-an-affinoid-perfectoid-pro-ta. -/
theorem isUnit_natCast_perfectoidRing : IsUnit (p : T.perfectoidRing p) := by
  rw [← map_natCast (algebraMap (T.perfectoidPlus p) (T.perfectoidRing p)) p]
  exact IsLocalization.Away.algebraMap_isUnit _

omit [Fact p.Prime] in
/-- `R⁺` is `p`-adically complete: it is the completion of `colim Rᵢ⁺`, not the colimit itself.
Catalogue: nt-con-associated-perfectoid-space-of-an-affinoid-perfectoid-pro-ta. -/
theorem isAdicComplete_perfectoidPlus :
    IsAdicComplete (Ideal.span {(p : T.perfectoidPlus p)}) (T.perfectoidPlus p) :=
  inferInstance

omit [Fact p.Prime] in
/-- `R⁺ ⊆ R` is open for the topology of `R` (the `p`-adic topology of `R⁺`, extended).
Catalogue: nt-con-associated-perfectoid-space-of-an-affinoid-perfectoid-pro-ta. -/
theorem isOpen_perfectoidPlusSubring :
    @IsOpen _ (T.perfectoidTopology p) (T.perfectoidPlusSubring p : Set (T.perfectoidRing p)) := by
  have h := @OpenAddSubgroup.isOpen' _ _ (T.perfectoidTopology p)
    ((ProEtale.submodulesRingBasis_away (p : T.perfectoidPlus p)).toRing_subgroups_basis
      |>.openAddSubgroup 0)
  have hs : (T.perfectoidPlusSubring p : Set (T.perfectoidRing p)) =
      ((Submodule.map (Algebra.linearMap (T.perfectoidPlus p) (T.perfectoidRing p))
        (Ideal.span {(p : T.perfectoidPlus p)} ^ 0) : Submodule _ _) :
          Set (T.perfectoidRing p)) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, FiniteEtaleTower.perfectoidPlusSubring, pow_zero,
      Ideal.one_eq_top, Submodule.map_top,
      LinearMap.mem_range, RingHom.mem_range]
    simp only [Algebra.linearMap_apply]
  rw [hs]
  exact h

end Associated

omit [Fact p.Prime] in
/-- Degenerate case: for the empty object, `R = 0`, so `Û = Spa(R, R⁺) = ∅`.
Catalogue: nt-con-associated-perfectoid-space-of-an-affinoid-perfectoid-pro-ta. -/
theorem subsingleton_zeroTower_perfectoidRing :
    Subsingleton ((zeroTower ℚ).perfectoidRing p) := by
  have := subsingleton_adicCompletion (S := ↥(zeroTower ℚ).plusColimit)
    (Ideal.span {(p : ↥(zeroTower ℚ).plusColimit)})
  exact IsLocalization.subsingleton (M := Submonoid.powers (p : (zeroTower ℚ).perfectoidPlus p))
    (S := (zeroTower ℚ).perfectoidRing p)
    (by rw [Subsingleton.elim (0 : (zeroTower ℚ).perfectoidPlus p) 1]; exact one_mem _)

/-- `1/p ∉ R⁺` for `U = Spa(ℚ, ℤ)` (`R⁺ = ℤ_p ⊊ ℚ_p = R`): no `y ∈ perfectoidPlusSubring` has
`y · p = 1`, so `R⁺` is a proper subring of `R`.
Catalogue: nt-con-associated-perfectoid-space-of-an-affinoid-perfectoid-pro-ta. -/
theorem ratTower_mul_natCast_ne_one (y : ratTower.perfectoidRing p)
    (hy : y ∈ ratTower.perfectoidPlusSubring p) : y * p ≠ 1 := by
  obtain ⟨x, rfl⟩ := RingHom.mem_range.1 hy
  intro h
  have h' := congrArg (fun z => ‖ratPerfectoidRingToPadic p z‖) h
  simp only [map_mul, map_natCast, map_one, norm_mul, Padic.norm_p, norm_one,
    ratPerfectoidRingToPadic_algebraMap] at h'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : ‖(ratPerfectoidPlusToPadicInt p x : ℚ_[p])‖ ≤ 1 := (ratPerfectoidPlusToPadicInt p x).2
  rw [mul_inv_eq_one₀ (by positivity)] at h'
  linarith

section Associated'

end Associated'

section Ainf

variable (R : Type) [CommRing R] [Fact ¬IsUnit (p : CompletedPlus R p)]

/-- `p` is not invertible in `A_inf,X(U)` (it maps to `0` in the nonzero ring `R⁺♭`): `A_inf,X` is
not `B_inf,X = A_inf,X[1/p]`.
Catalogue: nt-def-ainf-sheaf-relative-fontaine-period-sheaf. -/
theorem not_isUnit_natCast_ainfX : ¬IsUnit (p : AinfX R p) := by
  intro h
  have : Nontrivial (PreTilt (CompletedPlus R p) p) :=
    CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have h' := h.map (WittVector.constantCoeff : AinfX R p →+* PreTilt (CompletedPlus R p) p)
  simp only [map_natCast, CharP.cast_eq_zero, isUnit_zero_iff, zero_ne_one] at h'

/-- The Witt vector Frobenius `φ` of `A_inf,X(U)` is bijective: `A_inf,X(U)` is `W` of the perfect
ring `R⁺♭`, not of the untilted `R⁺`.
Catalogue: nt-def-ainf-sheaf-relative-fontaine-period-sheaf. -/
theorem frobenius_bijective_ainfX :
    Function.Bijective (WittVector.frobenius : AinfX R p →+* AinfX R p) :=
  WittVector.frobenius_bijective p _

/-- `θ([x]) = x♯` for `x ∈ R⁺♭`: `θ = θ₁` is untwisted (not `θ ∘ φ`, nor `θ̃₁ = θ ∘ φ⁻¹`).
Catalogue: nt-con-the-theta-maps-r-r-on-the-pro-tale-site. -/
theorem theta_teichmuller (x : PreTilt (CompletedPlus R p) p) :
    theta R p (teichmuller p x) = PreTilt.untilt x :=
  fontaineTheta_teichmuller x

/-- `θ : A_inf,X(U) → Ô_X⁺(U)` is surjective when Frobenius is surjective on `Ô_X⁺(U)/p` (e.g.
`U` affinoid perfectoid).
Catalogue: nt-con-the-theta-maps-r-r-on-the-pro-tale-site. -/
theorem theta_surjective
    (hF : Function.Surjective (_root_.frobenius (ModP (CompletedPlus R p) p) p)) :
    Function.Surjective (theta R p) :=
  surjective_fontaineTheta hF

end Ainf

section Torus

variable (O : Type) [CommRing O] (d : ℕ)

omit [Fact p.Prime] in
/-- The coordinates `Tᵢ` are units of `O⟨T^{±1}⟩`: `𝕋^d` is the torus, not the closed polydisc.
Catalogue: nt-con-the-d-dimensional-adic-torus-td-and-its-perfectoid-covers-td. -/
theorem isUnit_coord (i : Fin d) : IsUnit (AdicTorus.coord O p d i) := by
  refine IsUnit.of_mul_eq_one (algebraMap (AddMonoidAlgebra O (Fin d → ℤ))
    (AdicTorus.Integral O p d) (AddMonoidAlgebra.single (-Pi.single i 1) (1 : O))) ?_
  rw [AdicTorus.coord, ← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
    ← AddMonoidAlgebra.one_def, map_one]

omit [Fact p.Prime] in
/-- `(Tᵢ^{1/p^r})^{p^r} = Tᵢ` in `O⟨T^{±1/p^r}⟩`: `𝕋^d_r → 𝕋^d` adjoins `p^r`-th roots.
Catalogue: nt-con-the-d-dimensional-adic-torus-td-and-its-perfectoid-covers-td. -/
theorem coverRoot_pow (r : ℕ) (i : Fin d) :
    AdicTorus.coverRoot O p d r i ^ p ^ r =
      algebraMap (AdicTorus.Integral O p d) (AdicTorus.CoverIntegral O p d r)
        (AdicTorus.coord O p d i) := by
  rw [AdicTorus.coverRoot, ← map_pow, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq,
    Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

omit [Fact p.Prime] in
/-- The transition `𝕋^d_s → 𝕋^d_r` sends `Tᵢ^{1/p^r}` to `(Tᵢ^{1/p^s})^{p^{s-r}}`: the roots are
compatible (not `Tᵢ^{1/p^r} ↦ Tᵢ^{1/p^s}`).
Catalogue: nt-con-the-d-dimensional-adic-torus-td-and-its-perfectoid-covers-td. -/
theorem coverTransition_coverRoot {r s : ℕ} (h : r ≤ s) (i : Fin d) :
    AdicTorus.coverTransition O p d h (AdicTorus.coverRoot O p d r i) =
      AdicTorus.coverRoot O p d s i ^ p ^ (s - r) := by
  change MvPolynomial.aeval (fun i => (Ideal.Quotient.mk _ (MvPolynomial.X i) :
    AdicTorus.CoverIntegral O p d s) ^ p ^ (s - r)) (MvPolynomial.X i) = _
  rw [MvPolynomial.aeval_X]
  rfl

omit [Fact p.Prime] in
/-- The same on the rational rings `C⟨T^{±1/p^r}⟩ → C⟨T^{±1/p^s}⟩`.
Catalogue: nt-con-the-d-dimensional-adic-torus-td-and-its-perfectoid-covers-td. -/
theorem coverRationalTransition_coverRoot {r s : ℕ} (h : r ≤ s) (i : Fin d) :
    AdicTorus.coverRationalTransition O p d h
        (algebraMap _ (AdicTorus.CoverRational O p d r) (AdicTorus.coverRoot O p d r i)) =
      algebraMap _ (AdicTorus.CoverRational O p d s) (AdicTorus.coverRoot O p d s i) ^
        p ^ (s - r) := by
  rw [← map_pow, ← coverTransition_coverRoot p O d h]
  exact IsLocalization.lift_eq _ _

omit [Fact p.Prime] in
/-- The rational transition `C⟨T^{±1/p^r}⟩ → C⟨T^{±1/p^s}⟩` commutes with the covering maps from
`C⟨T^{±1}⟩` (it is a map of covers of `𝕋^d`, a `C⟨T^{±1}⟩`-algebra map), and with those from
`O⟨T^{±1}⟩`.
Catalogue: nt-con-the-d-dimensional-adic-torus-td-and-its-perfectoid-covers-td. -/
theorem coverRationalTransition_algebraMap {r s : ℕ} (h : r ≤ s) (x : AdicTorus.Rational O p d)
    (a : AdicTorus.Integral O p d) :
    AdicTorus.coverRationalTransition O p d h
        (algebraMap _ (AdicTorus.CoverRational O p d r) x) =
      algebraMap _ (AdicTorus.CoverRational O p d s) x ∧
    AdicTorus.coverRationalTransition O p d h
        (algebraMap (AdicTorus.Integral O p d) (AdicTorus.CoverRational O p d r) a) =
      algebraMap (AdicTorus.Integral O p d) (AdicTorus.CoverRational O p d s) a := by
  refine ⟨(AdicTorus.coverRationalTransition O p d h).commutes x, ?_⟩
  rw [IsScalarTower.algebraMap_apply _ (AdicTorus.Rational O p d),
    IsScalarTower.algebraMap_apply _ (AdicTorus.Rational O p d) (AdicTorus.CoverRational O p d s)]
  exact (AdicTorus.coverRationalTransition O p d h).commutes _

omit [Fact p.Prime] in
/-- Degenerate case `r = 0`: `𝕋^d_0 → 𝕋^d` is the identity, `O⟨T^{±1}⟩ → O⟨T^{±1/p⁰}⟩` bijective.
Catalogue: nt-con-the-d-dimensional-adic-torus-td-and-its-perfectoid-covers-td. -/
theorem bijective_algebraMap_coverIntegral_zero :
    Function.Bijective
      (algebraMap (AdicTorus.Integral O p d) (AdicTorus.CoverIntegral O p d 0)) := by
  let ev : AdicTorus.CoverIntegral O p d 0 →ₐ[AdicTorus.Integral O p d] AdicTorus.Integral O p d :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (AdicTorus.coord O p d)) fun a ha => by
      refine (Ideal.span_le (I := RingHom.ker
        (MvPolynomial.aeval (R := AdicTorus.Integral O p d) (AdicTorus.coord O p d)))).2 ?_ ha
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, pow_zero, pow_one, Algebra.algebraMap_self, RingHom.id_apply,
        sub_self]
  have h2 : (Algebra.ofId _ _).comp ev =
      AlgHom.id (AdicTorus.Integral O p d) (AdicTorus.CoverIntegral O p d 0) := by
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
    change algebraMap _ _ (MvPolynomial.aeval (AdicTorus.coord O p d) (MvPolynomial.X i)) =
      AdicTorus.coverRoot O p d 0 i
    rw [MvPolynomial.aeval_X]
    exact (coverRoot_pow p O d 0 i).symm.trans (pow_one _)
  exact ⟨Function.LeftInverse.injective (g := ev) ev.commutes,
    fun y => ⟨ev y, DFunLike.congr_fun h2 y⟩⟩

end Torus

end Perfectoid
