/-
The superpolynomial of a coloured torus knot as a quotient of principal specialisations.
-/
import Canon.Lemmas.FurtherTheory.DAHA.WeightSuperpolynomial
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Canon.Lemmas.SkeinStructure.EllipticHall.RankValue

/-!
# Superpolynomials and cablings of Macdonald functions

The elliptic Hall algebra cables the Macdonald function `P_μ` along the slope `(m, k)`.  Up to a
monomial in `q^(1/2)` and `t^(1/2)`, the principal specialisation of the result is `HD(q, t, -a)`
times that of `P_μ`, for the superpolynomial `HD` of the torus knot of type `(m, k)` in the colour
`μ`.

## Main definitions

* `DAHA.TypeA.laurentValue`: the value of an element of `ℤ[q][t, t⁻¹]`.

## Main results

* `DAHA.TypeA.eval_cable_eq_jonesPolynomial`: the specialisation at `a = t^(n+1)` and the
  DAHA-Jones polynomial in `n + 1` variables.
* `DAHA.TypeA.exists_superpolynomial_cable`: the specialisation and the superpolynomial.
-/

noncomputable section

namespace DAHA.TypeA

open MvPolynomial SymmetricFunction SkeinStructure SkeinStructure.Deformation
open EllipticHall EllipticHall.HallAlgebra

/-- The value of an element of `ℤ[q][t, t⁻¹]` at `q = r²`, `t = v²`. -/
def laurentValue {K : Type*} [CommRing K] (r v : Kˣ) : LaurentPolynomial (Polynomial ℤ) →+* K :=
  LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) ((r : K) ^ 2)) (v ^ 2)

/-- The principal specialisation of the cabling of `P_μ` along `(m, k)` at `a = t^(n+1)` is that of
`P_μ` times the DAHA-Jones polynomial of the torus knot, up to a monomial. -/
theorem eval_cable_eq_jonesPolynomial {K : Type} [Field K] [CharZero K]
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) {r v : Kˣ}
    (hfr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
    (hfv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)
    {m k : ℕ} (hm : 0 < m) {μ : YoungDiagram}
    {ρ : nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) →ₐ[K]
      Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) ρ)
    {P : MvPolynomial ℕ K}
    (hP : IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ P)
    (x : {x : ℤ × ℤ // x ≠ 0}) (hx : (x : ℤ × ℤ) = ((m : ℤ), (k : ℤ)))
    {φ : MvPolynomial ℕ K →ₐ[K] nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K)}
    (hφ : IsRayMap (fun j => ((r ^ 2 : Kˣ) : K)⁻¹ ^ j - 1) x φ)
    {n : ℕ} {F : K} (hF : IsJonesPolynomial n r v m k μ F) :
    (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) (ρ (φ P) 1)).eval
        (((v : K) ^ 2) ^ (n + 1)) =
      ((r ^ ((m + k - 1) * μ.card : ℤ) * v ^ (n * ((m + k - 1) * μ.card) : ℤ) : Kˣ) : K) * F *
        (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) P).eval
          (((v : K) ^ 2) ^ (n + 1)) := by
  have hgen : IndependentParameters (r ^ 2) v :=
    Macdonald.independentParameters_of_ringHom f hfr hfv
  have hrv : ∀ j : ℤ, j ≠ 0 → (r ^ 2) ^ j ≠ 1 ∧ (v ^ 2) ^ j ≠ 1 := fun j hj =>
    zpow_sq_ne_one f hfr hfv hj
  have hα : ∀ i, 0 < i → alpha ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) i ≠ 0 := fun i hi => by
    simpa only [Units.val_pow_eq_pow_val] using alpha_ne_zero f hfr hfv hi
  have hq : ((r ^ 2 : Kˣ) : K)⁻¹ - 1 ≠ 0 := fun e =>
    (hrv 1 one_ne_zero).1 (Units.ext (by rw [zpow_one]; exact inv_eq_one.1 (sub_eq_zero.1 e)))
  have hP' : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P := by simpa using hP
  obtain ⟨PN, γ, hPN, hne, ⟨hγ0, hγ1⟩, hval⟩ := hF
  obtain rfl : PN = projection K n P :=
    hPN.unique hgen (Macdonald.isMacdonaldPolynomial_projection hgen hP' hPN.length_le)
  obtain ⟨B, hB, hspan, hli, -⟩ := Macdonald.exists_macdonaldFamily hgen
  have hspan' : Submodule.span K
      {F | ∃ μ, IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ F} = ⊤ := by
    simpa only [Units.val_pow_eq_pow_val] using Macdonald.span_isMacdonaldFunction hgen
  obtain ⟨Φ, hΦ⟩ := exists_finiteRankRep (n := n) f hfr hfv
  have hB' : ∀ ν, Module.Basis.mk hli hspan.ge ν = B ν := fun ν => Module.Basis.mk_apply _ _ ν
  have hhom : IsWeightedHomogeneous partWeight P μ.card :=
    isWeightedHomogeneous_of_isMacdonaldFunction hP'
  have hu := fun (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (a : MvPolynomial ℕ K) =>
    projection_rayElement (fun j hj => (hrv j hj).1) (fun j hj => (hrv j hj).2) hα hρ
      (Module.Basis.mk hli hspan.ge)
      (fun ν => by
        rw [hB', Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        exact (hB ν _).2 rfl)
      (projection K n) (by simpa using projection_powerSum (K := K) (n := n) one_pos)
      (fun ν hν => by
        rw [hB']; exact projection_eq_zero_of_isMacdonaldFunction ((hB ν _).2 rfl) hν)
      (fun ν hν j _ => by
        rw [hB']
        exact Macdonald.polynomialRep_projection hgen ((hB ν _).2 rfl)
          hν (simpleSwap_powerSumVars j))
      (symmetricLaurent K n) (fun a i => simpleSwap_projection i a)
      Φ (fun y p => (congrArg (fun T => (T p : Laurent K n)) (hΦ y)).trans (by
        simp [rayScalar, rayCharacter, coe_rayOperator])) z hz a
  have hxg : List.Forall₂ (fun (y : Index) g => 0 < (y : ℤ × ℤ).1 ∧
      (y : ℤ × ℤ) = ((modularImage g).1 0 0, (modularImage g).1 1 0)) [x] [γ] :=
    List.forall₂_cons.2 ⟨⟨by simp [hx, hm], by rw [hx, hγ0, hγ1]⟩, List.Forall₂.nil⟩
  have hφ' : ∀ y ∈ [x], IsRayMap (fun j => ((r ^ 2 : Kˣ) : K)⁻¹ ^ j - 1) y φ := by simpa using hφ
  have hgD := isWeightedHomogeneous_cabling hα hq hspan' hρ
    (xs := [x]) (by simp [hx]) hφ' hhom
  have hr' : ∀ j : ℕ, 0 < j → (r : K) ^ (2 * j) ≠ 1 := fun j hj e =>
    (hrv j (by omega)).1 (Units.ext (by simp [← pow_mul, e]))
  obtain ⟨-, hPne, hquot⟩ := eval_cabling hr'
    (fun j hj e => (hrv j (by omega)).2 (Units.ext (by simp [e])))
    hα hspan' hρ [x] μ.card n (projection K n) (fun j hj => projection_powerSum hj)
    (fun j => by simp [projection])
    hu
    [γ] hxg (fun _ => φ) hφ' P hhom hne (Macdonald.projection_mem_degreePart hhom)
    (Macdonald.projection_mem_degreePart hgD)
  have hFd : ([γ].foldr (cableMap n r v) (projection K n P)) ∈
      degreePart K n ((m : ℤ) * μ.card) := by
    have h := Macdonald.projection_mem_degreePart (n := n) hgD
    rw [cabling_rank hr' hα hq hspan' hρ (fun j hj => projection_powerSum hj) hu hxg hφ' hhom] at h
    simpa [hx] using (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 h
  have hcable : evalRho v ([γ].foldr (cableMap n r v) (projection K n P)) =
      F * evalRho v (projection K n P) := (div_eq_iff hne).1 hval
  have hmon : r ^ (rankExponent μ.card ([x].map Subtype.val)).1 *
      (r * v ^ n) ^ (rankExponent μ.card ([x].map Subtype.val)).2 * v ^ ((n : ℤ) * (m * μ.card)) =
        r ^ (((m : ℤ) + k - 1) * μ.card) * v ^ ((n : ℤ) * ((m + k - 1) * μ.card)) *
          v ^ ((n : ℤ) * μ.card) := by
    have he : rankExponent μ.card ([x].map Subtype.val) =
        (μ.card * ((m : ℤ) - 1), μ.card * (k : ℤ)) := by
      simp [rankExponent, hx]
    rw [he, mul_zpow, ← zpow_natCast v n, ← zpow_mul, mul_assoc, mul_assoc, ← mul_assoc (r ^ _),
      ← zpow_add, ← zpow_add, mul_assoc, ← zpow_add]
    congr 2 <;> ring
  have hpow : ∀ {G : Laurent K n} {d : ℤ}, G ∈ degreePart K n d →
      evalPow v G = ((v ^ ((n : ℤ) * d) : Kˣ) : K) * evalRho v G := fun {G d} hG => by
    rw [evalRho_eq_smul_evalPow v hG, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one, one_mul]
  refine ((div_eq_iff hPne).1 hquot).trans (congrArg (· * _) ?_)
  rw [hpow hFd, hpow (Macdonald.projection_mem_degreePart hhom), hcable, ← mul_div_assoc,
    div_eq_iff (mul_ne_zero (Units.ne_zero _) hne), ← mul_assoc, ← Units.val_mul, hmon,
    Units.val_mul _ (v ^ ((n : ℤ) * μ.card))]
  ring

/-- The value at `a = -x` of a polynomial in `a` over `ℤ[q][t, t⁻¹]`, at `q = r²`, `t = v²`. -/
theorem eval_comp_neg {K : Type*} [CommRing K] (r v : Kˣ)
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (x : K) :
    ((HD.map (laurentValue r v)).comp (-Polynomial.X)).eval x =
      HD.eval₂ (laurentValue r v) (-x) := by
  rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_map]

/-- **The superpolynomial as a quotient of principal specialisations**: that of the cabling of `P_μ`
along `(m, k)` is `HD(q, t, -a)` times that of `P_μ`, up to a monomial, where `HD` gives the
tilde-normalised DAHA-Jones polynomials of the torus knot in every rank that admits `μ`. -/
theorem exists_superpolynomial_cable
    {r₀ v₀ : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr₀ : (r₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
    (hv₀ : (v₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hcop : m.Coprime k) (μ : YoungDiagram) :
    ∃ (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) (J : ℕ → MvPolynomial (Fin 2) ℤ)
      (c d : ℤ),
      (∀ n, μ.colLen 0 ≤ n + 1 →
        HD.eval (-LaurentPolynomial.T ((n : ℤ) + 1)) = qtToLaurent (J n) ∧
        ∃ F, IsWeightJonesPolynomial n r₀ v₀ m k μ F ∧
          IsTildeNormalization r₀ v₀ (2 * (n + 1)) F (J n)) ∧
      ∀ {K : Type} [Field K] [CharZero K] (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K)
        {r v : Kˣ}, f (r₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) = r →
        f (v₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) = v →
        ∀ {ρ : nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) →ₐ[K]
          Module.End K (MvPolynomial ℕ K)},
        IsMacdonaldRepresentation ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) ρ →
        ∀ {P : MvPolynomial ℕ K},
        IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ P →
        ∀ (x : {x : ℤ × ℤ // x ≠ 0}), (x : ℤ × ℤ) = ((m : ℤ), (k : ℤ)) →
        ∀ {φ : MvPolynomial ℕ K →ₐ[K] nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K)},
        IsRayMap (fun j => ((r ^ 2 : Kˣ) : K)⁻¹ ^ j - 1) x φ →
        principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) (ρ (φ P) 1) =
          Polynomial.C ((r ^ c * v ^ d : Kˣ) : K) *
            ((HD.map (laurentValue r v)).comp (-Polynomial.X)) *
            principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) P := by
  obtain ⟨HD, J, c, d, -, h⟩ := FurtherTheory.exists_superpolynomial_uniform hr₀ hv₀ hm hk hcop μ
  have hJ : ∀ n, μ.colLen 0 ≤ n + 1 → IsJonesPolynomial n r₀ v₀ m k μ
      (((r₀ ^ c * v₀ ^ (d - n * ((m + k - 1) * μ.card)) :
        (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
          MvPolynomial.eval₂ (Int.castRingHom _)
          ![(r₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2, (v₀ : _) ^ 2] (J n)) := fun n hn => by
    obtain ⟨-, -, ⟨P, hP, -⟩, h4⟩ := h n hn
    obtain ⟨M, ha, hb⟩ := (Nat.isCoprime_iff_coprime.2 hcop).exists_SL2_col 0
    obtain ⟨g, rfl⟩ := modularImage_surjective M
    exact ⟨P, g, hP, (h4 P hP).1, ⟨ha, hb⟩, (h4 P hP).2 g ha hb⟩
  refine ⟨HD, J, (m + k - 1) * μ.card + c, d, fun n hn => ⟨(h n hn).2.1,
    FurtherTheory.exists_isWeightJonesPolynomial hr₀ hv₀ (hJ n hn) ⟨two_pos,
      algebraicIndependent_of_injective (eval₂Hom_variables_injective hr₀ hv₀), by
        rw [(h n hn).1]; exact one_ne_zero, c, d - n * ((m + k - 1) * μ.card), by simp⟩⟩, ?_⟩
  intro K _ _ f r v hr hv ρ hρ P hP x hx φ hφ
  have hgen : IndependentParameters (r ^ 2) v :=
    Macdonald.independentParameters_of_ringHom f (hr₀ ▸ hr) (hv₀ ▸ hv)
  refine eq_of_eval_rank_eq hgen (μ.colLen 0) fun n hn => ?_
  have hn' : μ.colLen 0 ≤ n + 1 := by omega
  rw [eval_cable_eq_jonesPolynomial f (hr₀ ▸ hr) (hv₀ ▸ hv) hm hρ hP x hx hφ
    (FurtherTheory.ParameterMap.isJonesPolynomial_map hr hv (hJ n hn'))]
  have hval : HD.eval₂ (laurentValue r v) (-((v : K) ^ 2) ^ (n + 1)) =
      eval₂ (Int.castRingHom K) ![(r : K) ^ 2, (v : K) ^ 2] (J n) := by
    rw [laurentValue, ← Units.val_pow_eq_pow_val v, eval₂_neg_pow, (h n hn').2.1,
      eval₂_qtToLaurent]
  have hfJ : f (eval₂ (Int.castRingHom _)
      ![(r₀ : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2, (v₀ : _) ^ 2] (J n)) =
        eval₂ (Int.castRingHom K) ![(r : K) ^ 2, (v : K) ^ 2] (J n) := by
    refine RingHom.congr_fun (f := f.comp (eval₂Hom _ _)) (g := eval₂Hom _ _)
      (MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_) (J n)
    fin_cases i <;> simp [hr, hv]
  have hmon : ((r ^ ((m + k - 1) * μ.card : ℤ) * v ^ (n * ((m + k - 1) * μ.card) : ℤ) : Kˣ) : K) *
      f ((r₀ ^ c * v₀ ^ (d - n * ((m + k - 1) * μ.card)) :
        (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        ((r ^ ((m + k - 1) * μ.card + c) * v ^ d : Kˣ) : K) := by
    rw [Units.val_mul (r₀ ^ c), map_mul, Units.val_zpow_eq_zpow_val r₀,
      Units.val_zpow_eq_zpow_val v₀, map_zpow₀, map_zpow₀, hr, hv, ← Units.val_zpow_eq_zpow_val,
      ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add,
      ← zpow_add, add_sub_cancel]
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, eval_comp_neg, hval, map_mul,
    hfJ, ← mul_assoc _ (f _), hmon]

end DAHA.TypeA

end
