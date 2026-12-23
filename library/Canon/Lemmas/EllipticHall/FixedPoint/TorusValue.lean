/-
The principal specialisation of the cabling of one box along a torus slope.
-/
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Canon.Lemmas.SkeinStructure.EllipticHall.RankValue
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.TorusWord
import Canon.Lemmas.EllipticHall.FixedPoint.PrincipalValue

/-!
# The uncoloured superpolynomial as a cable value

For coprime `m`, `k` let `R(q, t, a)` give the values of the words of the torus knot of type
`(m, k)`, as in `DAHA.TypeA.exists_polynomial_evaluation_word`.  The cabling `g` of `P_□` along
`(m, k)` then has the principal specialisation `q^(-(m-1)(k-1)/2) (1 - a) R(q, t, a) / (1 - t)`.

## Main results

* `EllipticHall.FixedPoint.cableValue_box_eq`: that formula.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation
open EllipticHall.HallAlgebra

/-- **The cabling of one box**: with `q = r²`, `t = v²` its principal specialisation is
`r^(-(m-1)(k-1)) (1 - a) R(q, t, a) / (1 - t)`. -/
theorem cableValue_box_eq {K : Type} [Field K] [CharZero K]
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) {r v : Kˣ}
    (hfr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
    (hfv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)
    {m k : ℕ} (hm : 0 < m) (hco : m.Coprime k) (R : MvPolynomial (Fin 3) ℤ)
    (hR : ∀ (n : ℕ) (q e w c : Kˣ), (w : K) ^ 2 ≠ 1 → c * c * e = q → ∀ g : FreeGroup (Fin 2),
      ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
          ({((m : ℤ), (k : ℤ)), (-(m : ℤ), -(k : ℤ)), ((k : ℤ), (m : ℤ)),
            (-(k : ℤ), -(m : ℤ))} : Set (ℤ × ℤ)) →
        scaledEvaluation n q e w (scalarTauWord n q e w c g
            ((xUnit : (ScaledAlgebra n q e w)ˣ) : ScaledAlgebra n q e w)) =
          ((c ^ (-((m : ℤ) * k)) * w ^ (-((n : ℤ) * (m + k))) : Kˣ) : K) *
            eval₂ (Int.castRingHom K) ![(q : K), (w : K) ^ 2, ((w : K) ^ 2) ^ (n + 1)] R)
    {ρ : nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) →ₐ[K]
      Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) ρ)
    {μ : YoungDiagram} (hμ : μ.cells = {(0, 0)}) {P : MvPolynomial ℕ K}
    (hP : IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ P)
    (x : {x : ℤ × ℤ // x ≠ 0}) (hx : (x : ℤ × ℤ) = ((m : ℤ), (k : ℤ)))
    {φ : MvPolynomial ℕ K →ₐ[K] nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K)}
    (hφ : IsRayMap (fun j => ((r ^ 2 : Kˣ) : K)⁻¹ ^ j - 1) x φ) :
    principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) (ρ (φ P) 1) =
      Polynomial.C (((r ^ (-(((m : ℤ) - 1) * ((k : ℤ) - 1))) : Kˣ) : K) *
          (1 - (v : K) ^ 2)⁻¹) *
        ((1 - Polynomial.X) * eval₂ (Int.castRingHom (Polynomial K))
          ![Polynomial.C ((r : K) ^ 2), Polynomial.C ((v : K) ^ 2), Polynomial.X] R) := by
  have hgen : IndependentParameters (r ^ 2) v :=
    Macdonald.independentParameters_of_ringHom f hfr hfv
  have hv1 : (v : K) ^ 2 ≠ 1 := by
    simpa using (Macdonald.pow_ne_one_of_independent hgen 1 one_pos).2
  have hP' : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ P := by simpa using hP
  -- the value of the box
  have hrow : μ.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, hμ]; rfl
  have hcol : μ.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, hμ]; rfl
  have hpos : ∀ j, 0 < j → μ.rowLen j = 0 := fun j hj =>
    YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by omega)
  have hbox : principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) P =
      Polynomial.C (1 - (v : K) ^ 2)⁻¹ * (1 - Polynomial.X) := by
    rw [principalSpecialization_macdonald hgen hP', hμ]
    simp [hrow, hcol]
  -- the rank comparison
  have hrv : ∀ j : ℤ, j ≠ 0 → (r ^ 2) ^ j ≠ 1 ∧ (v ^ 2) ^ j ≠ 1 := fun j hj =>
    zpow_sq_ne_one f hfr hfv hj
  have hα : ∀ i, 0 < i → alpha ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) i ≠ 0 := fun i hi => by
    simpa only [Units.val_pow_eq_pow_val] using alpha_ne_zero f hfr hfv hi
  obtain ⟨F, hF, hspan, hli, -⟩ := Macdonald.exists_macdonaldFamily hgen
  have hspan' : Submodule.span K
      {F | ∃ μ, IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ F} = ⊤ := by
    simpa only [Units.val_pow_eq_pow_val] using Macdonald.span_isMacdonaldFunction hgen
  obtain ⟨γ, -, hγ0, hγ1, -⟩ := exists_word_letterProd.{0} m k hm hco
  refine eq_of_eval_rank_eq hgen 0 fun n _ => ?_
  have hn1 : μ.colLen 0 ≤ n + 1 := by omega
  have hPN := Macdonald.isMacdonaldPolynomial_projection (n := n) hgen hP' hn1
  have hne := evalRho_ne_zero_of_isMacdonaldPolynomial hgen hPN
  have hVS : projection K n P = variableSum K n :=
    (isMacdonaldPolynomial_box_iff (r ^ 2) v μ hcol hrow hpos _).1 hPN
  obtain ⟨Φ, hΦ⟩ := exists_finiteRankRep (n := n) f hfr hfv
  have hB : ∀ ν, Module.Basis.mk hli hspan.ge ν = F ν := fun ν => Module.Basis.mk_apply _ _ ν
  have hhom : IsWeightedHomogeneous partWeight P 1 := by
    have h := isWeightedHomogeneous_of_isMacdonaldFunction hP'
    rwa [hμ, Finset.card_singleton] at h
  have hu := fun (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (a : MvPolynomial ℕ K) =>
    projection_rayElement (fun j hj => (hrv j hj).1) (fun j hj => (hrv j hj).2) hα hρ
      (Module.Basis.mk hli hspan.ge)
      (fun ν => by
        rw [hB, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
        exact (hF ν _).2 rfl)
      (projection K n) (by simpa using projection_powerSum (K := K) (n := n) one_pos)
      (fun ν hν => by
        rw [hB]; exact projection_eq_zero_of_isMacdonaldFunction ((hF ν _).2 rfl) hν)
      (fun ν hν j _ => by
        rw [hB]
        exact Macdonald.polynomialRep_projection hgen ((hF ν _).2 rfl)
          hν (simpleSwap_powerSumVars j))
      (symmetricLaurent K n) (fun a i => simpleSwap_projection i a)
      Φ (fun y p => (congrArg (fun T => (T p : Laurent K n)) (hΦ y)).trans (by
        simp [rayScalar, rayCharacter, coe_rayOperator])) z hz a
  have hxg : List.Forall₂ (fun (y : Index) g => 0 < (y : ℤ × ℤ).1 ∧
      (y : ℤ × ℤ) = ((modularImage g).1 0 0, (modularImage g).1 1 0)) [x] [γ] :=
    List.forall₂_cons.2 ⟨⟨by simp [hx, hm], by rw [hx, hγ0, hγ1]⟩, List.Forall₂.nil⟩
  have hφ' : ∀ y ∈ [x], IsRayMap (fun j => ((r ^ 2 : Kˣ) : K)⁻¹ ^ j - 1) y φ := by simpa using hφ
  have hgD := isWeightedHomogeneous_cabling hα (fun e => (hrv 1 one_ne_zero).1 (Units.ext (by
      rw [zpow_one]; exact inv_eq_one.1 (sub_eq_zero.1 e)))) hspan' hρ
    (xs := [x]) (by simp [hx]) hφ' hhom
  obtain ⟨hne', hPne, hval⟩ := eval_cabling
    (fun j hj e => (hrv j (by omega)).1 (Units.ext (by simp [← pow_mul, e])))
    (fun j hj e => (hrv j (by omega)).2 (Units.ext (by simp [e])))
    hα hspan' hρ [x] 1 n (projection K n) (fun j hj => projection_powerSum hj)
    (fun j => by simp [projection])
    hu
    [γ] hxg (fun _ => φ) hφ' P hhom hne (Macdonald.projection_mem_degreePart hhom)
    (Macdonald.projection_mem_degreePart hgD)
  have hFd : ([γ].foldr (cableMap n r v) (projection K n P)) ∈ degreePart K n (m : ℤ) := by
    have h := Macdonald.projection_mem_degreePart (n := n) hgD
    rw [cabling_rank (fun j hj e => (hrv j (by omega)).1 (Units.ext (by simp [← pow_mul, e]))) hα
      (fun e => (hrv 1 one_ne_zero).1 (Units.ext (by
        rw [zpow_one]; exact inv_eq_one.1 (sub_eq_zero.1 e))))
      hspan' hρ (fun j hj => projection_powerSum hj) hu hxg hφ' hhom] at h
    simpa [hx] using (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 h
  have hconv : evalPow v ([γ].foldr (cableMap n r v) (projection K n P)) /
        evalPow v (projection K n P) = ((v ^ ((n : ℤ) * ((m : ℤ) - 1)) : Kˣ) : K) *
        (evalRho v ([γ].foldr (cableMap n r v) (projection K n P)) /
          evalRho v (projection K n P)) := by
    rw [evalRho_eq_smul_evalPow v hFd,
      evalRho_eq_smul_evalPow v (Macdonald.projection_mem_degreePart hhom), mul_sub, zpow_sub,
      Units.val_mul, zpow_neg, zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      Units.val_inv_eq_inv_val]
    simp only [Nat.cast_one]
    field_simp
  have hjones : evalRho v ([γ].foldr (cableMap n r v) (projection K n P)) /
        evalRho v (projection K n P) =
      ((v ^ n : Kˣ) : K) * scaledEvaluation n (r ^ 2) 1 v (scalarTauWord n (r ^ 2) 1 v r γ
        ((xUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)) := by
    rw [hVS] at hne ⊢
    rw [div_eq_iff hne]
    show scaledEvaluation n (r ^ 2) 1 v
      (scalarTauWord n (r ^ 2) 1 v r γ (scaledOfLaurent (variableSum K n))) = _
    rw [variableSum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ofLaurent_mon_eps, evaluation_word_x hv1 (Nat.le_of_lt_succ j.2), mul_right_comm,
      show evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) by
        simp [evalRho, mon, rhoScalar, eps, Pi.single_apply], ← Units.val_mul,
      ← zpow_natCast v n, ← zpow_add, ← zpow_natCast]
    congr 3
    push_cast
    ring
  set E : ℤ := (m : ℤ) - 1 + k with hE
  have hexp : r ^ (rankExponent 1 ([x].map Subtype.val)).1 *
      (r * v ^ n) ^ (rankExponent 1 ([x].map Subtype.val)).2 * v ^ ((n : ℤ) * ((m : ℤ) - 1)) =
        (r * v ^ n) ^ E := by
    have he : rankExponent 1 ([x].map Subtype.val) = ((m : ℤ) - 1, (k : ℤ)) := by
      simp [rankExponent, hx]
    rw [he, hE, zpow_add, mul_zpow r, mul_zpow r (v ^ n), ← zpow_natCast v n, ← zpow_mul,
      ← zpow_mul]
    simp only [mul_assoc, mul_comm]
  rw [hconv, ← mul_assoc, ← Units.val_mul, hexp, hjones,
    hR n (r ^ 2) 1 v r hv1 (by rw [mul_one, sq]) γ (by simp [hγ0, hγ1])] at hval
  simp only [Units.val_pow_eq_pow_val] at hval
  rw [hbox, div_eq_iff (by rwa [hbox] at hPne)] at hval
  have hR' : (eval₂ (Int.castRingHom (Polynomial K))
      ![Polynomial.C ((r : K) ^ 2), Polynomial.C ((v : K) ^ 2), Polynomial.X] R).eval
        (((v : K) ^ 2) ^ (n + 1)) = eval₂ (Int.castRingHom K)
          ![(r : K) ^ 2, (v : K) ^ 2, ((v : K) ^ 2) ^ (n + 1)] R := by
    refine RingHom.congr_fun (f := (Polynomial.evalRingHom _).comp (eval₂Hom _ _))
      (g := eval₂Hom _ _) (MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_) R
    fin_cases i <;> simp
  refine hval.trans ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]
  rw [hR']
  have hmon : (r * v ^ n) ^ E * (v ^ n * (r ^ (-((m : ℤ) * k)) * v ^ (-((n : ℤ) * (m + k))))) =
      r ^ (-(((m : ℤ) - 1) * ((k : ℤ) - 1))) := by
    rw [hE, mul_zpow, ← zpow_natCast v n, ← zpow_mul,
      mul_left_comm (v ^ (n : ℤ)) (r ^ (-((m : ℤ) * k))), mul_mul_mul_comm, ← zpow_add, ← zpow_add,
      ← zpow_add]
    rw [show (n : ℤ) * ((m : ℤ) - 1 + k) + ((n : ℤ) + -((n : ℤ) * (m + k))) = 0 by ring, zpow_zero,
      mul_one]
    congr 1
    ring
  simp only [← Units.val_pow_eq_pow_val, ← hmon]
  push_cast
  ring

end EllipticHall.FixedPoint

end
