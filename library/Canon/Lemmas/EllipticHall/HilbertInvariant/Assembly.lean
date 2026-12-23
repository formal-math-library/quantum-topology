/-
The uncoloured refined invariants of torus knots and the Hilbert scheme.
-/
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.Lemmas.EllipticHall.HilbertInvariant.Invariant
import Canon.Lemmas.EllipticHall.HilbertInvariant.Parameters
import Canon.Lemmas.EllipticHall.HilbertInvariant.Superpolynomial
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists

/-!
# Assembly

From the agreement of the refined Chern–Simons invariant of one box with the DAHA-Jones values,
the agreement of both with the Hilbert-scheme invariant.

## Main results

* `EllipticHall.FixedPoint.superpolynomial_hilbertScheme_of_refined`: that agreement.
* `EllipticHall.FixedPoint.eval_eq_iff_eq_superpolynomial`: the refined invariant in the framing
  zero is a monomial in `a / t` times `D(q, t, -a)`.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation
open EllipticHall.HallAlgebra

/-- The field `ℚ(r, v)` of the parameters. -/
private abbrev F2 : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

variable {r v : F2ˣ} (hr : (r : F2) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : F2) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))

include hv

/-- If `x_l` is `r^(-m n) v^(l - l (m + n)) D(q, t, -t^(l+1))` for `l ≥ 1`, then exactly one
polynomial in `a` has the values `(r v^l)^(m n) x_l` at `a = t^(l+1)`, namely
`(a / t)^((m - 1)(n - 1)/2) D(q, t, -a)`. -/
theorem eval_eq_iff_eq_superpolynomial {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : m.Coprime n)
    {D : MvPolynomial (Fin 3) ℤ} {x : ℕ → F2} (hx : ∀ l : ℕ, 1 ≤ l → x l =
      ((r ^ (-((m : ℤ) * n)) * v ^ ((l : ℤ) + -((l : ℤ) * (m + n))) : F2ˣ) : F2) *
        eval₂ (Int.castRingHom F2)
          ![(r : F2) ^ 2, (v : F2) ^ 2, -((v : F2) ^ 2) ^ (l + 1)] D) (R : Polynomial F2) :
    (∀ l : ℕ, 1 ≤ l → R.eval (((v : F2) ^ 2) ^ (l + 1)) =
        (((r * v ^ l) ^ (m * n) : F2ˣ) : F2) * x l) ↔
      R = (Polynomial.C ((v : F2) ^ 2)⁻¹ * Polynomial.X) ^ ((m - 1) * (n - 1) / 2) *
        eval₂ (Int.castRingHom (Polynomial F2))
          ![Polynomial.C ((r : F2) ^ 2), Polynomial.C ((v : F2) ^ 2), -Polynomial.X] D := by
  obtain ⟨g, hg⟩ : 2 ∣ (m - 1) * (n - 1) := by
    rcases Nat.even_or_odd m with he | ⟨j, hj⟩
    · obtain ⟨j, hj⟩ : Odd n := Nat.not_even_iff_odd.1 fun he' =>
        absurd (hco ▸ Nat.dvd_gcd he.two_dvd he'.two_dvd : (2 : ℕ) ∣ 1) (by decide)
      exact Dvd.dvd.mul_left ⟨j, by omega⟩ _
    · exact Dvd.dvd.mul_right ⟨j, by omega⟩ _
  have heval : ∀ l : ℕ, 1 ≤ l → ((Polynomial.C ((v : F2) ^ 2)⁻¹ * Polynomial.X) ^
      ((m - 1) * (n - 1) / 2) * eval₂ (Int.castRingHom (Polynomial F2))
        ![Polynomial.C ((r : F2) ^ 2), Polynomial.C ((v : F2) ^ 2), -Polynomial.X] D).eval
          (((v : F2) ^ 2) ^ (l + 1)) = (((r * v ^ l) ^ (m * n) : F2ˣ) : F2) * x l := fun l hl => by
    have hD : (eval₂ (Int.castRingHom (Polynomial F2)) ![Polynomial.C ((r : F2) ^ 2),
        Polynomial.C ((v : F2) ^ 2), -Polynomial.X] D).eval (((v : F2) ^ 2) ^ (l + 1)) =
        eval₂ (Int.castRingHom F2) ![(r : F2) ^ 2, (v : F2) ^ 2, -((v : F2) ^ 2) ^ (l + 1)] D :=
      RingHom.congr_fun (f := (Polynomial.evalRingHom _).comp (eval₂Hom _ _)) (g := eval₂Hom _ _)
        (MvPolynomial.ringHom_ext (fun a => by simp) fun i => by fin_cases i <;> simp) D
    have hmon : ((v ^ 2)⁻¹ * (v ^ 2) ^ (l + 1)) ^ g = (r * v ^ l) ^ (m * n) *
        (r ^ (-((m : ℤ) * n)) * v ^ ((l : ℤ) + -((l : ℤ) * (m + n)))) := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      have hg' : (a : ℤ) * b = 2 * g := by exact_mod_cast hg
      rw [pow_succ' (v ^ 2), inv_mul_cancel_left, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_mul_mul_comm, ← zpow_natCast r, ← zpow_natCast v, ← zpow_natCast v, ← zpow_add,
        ← zpow_add]
      push_cast
      rw [add_neg_cancel, zpow_zero, one_mul]
      congr 1
      linear_combination -(l : ℤ) * hg'
    rw [Polynomial.eval_mul, hD, hx l hl, ← mul_assoc, ← Units.val_mul, ← hmon, hg,
      Nat.mul_div_cancel_left g two_pos]
    simp
  refine ⟨fun h => Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (f := fun l : ℕ => ((v : F2) ^ 2) ^ (l + 1 + 1))
      fun i j hij => ?_)), ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact (h (l + 1) (by omega)).trans (heval (l + 1) (by omega)).symm
  · simp only [hv, ← map_pow] at hij
    have h := congrArg (MvPolynomial.eval fun _ : Fin 2 => (2 : ℚ))
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) F2 hij)
    simp only [map_pow, eval_X] at h
    have := pow_right_injective₀ (a := (2 ^ 2 : ℚ)) (by norm_num) (by norm_num) h
    omega
  · rintro rfl
    exact heval

include hr

/-- The representation of `E^≥` with parameters `(q⁻¹, t)` exists and is unique. -/
theorem existsUnique_isMacdonaldRepresentation_inv :
    ∃! ρ, IsMacdonaldRepresentation ((r : F2) ^ 2)⁻¹ ((v : F2) ^ 2) ρ := by
  obtain ⟨f, hfr, hfv⟩ := exists_ringHom_inv_first hr hv
  have hgen := Macdonald.independentParameters_of_ringHom f hfr hfv
  have hq : ((r : F2) ^ 2)⁻¹ = ((r⁻¹ : F2ˣ) : F2) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_pow]
  rw [hq]
  have hα : ∀ i, 0 < i → alpha (((r⁻¹ : F2ˣ) : F2) ^ 2) ((v : F2) ^ 2) i ≠ 0 := fun i hi =>
    alpha_ne_zero f hfr hfv hi
  have hq1 : (((r⁻¹ : F2ˣ) : F2) ^ 2)⁻¹ - 1 ≠ 0 := fun e =>
    (zpow_sq_ne_one f hfr hfv (k := 1) one_ne_zero).1 (Units.ext (by
      rw [zpow_one, Units.val_pow_eq_pow_val]; exact inv_eq_one.1 (sub_eq_zero.1 e)))
  exact existsUnique_of_exists_of_unique (exists_isMacdonaldRepresentation f hfr hfv)
    fun ρ ρ' h h' =>
      isMacdonaldRepresentation_unique hα hq1 (Macdonald.span_isMacdonaldFunction hgen) h h'

/-- If the refined Chern–Simons invariant of one box is the DAHA-Jones value, both stabilise to
one `D(q, t, a)`, and the Hilbert-scheme invariant is `D(q⁻¹, t, -a⁻¹)` times `1 - a` up to a
monomial. -/
theorem superpolynomial_hilbertScheme_of_refined {box : YoungDiagram}
    (hbox : box.cells = {(0, 0)}) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hco : m.Coprime n)
    (hCS : ∃ x : ℕ → F2, ∀ l, 1 ≤ l → (∀ y, IsRefinedInvariant l box m n y ↔ y = x l) ∧
      ∀ P, IsMacdonaldPolynomial (n := l) (r ^ 2) v box P → ∀ g : FreeGroup (Fin 2),
        (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (n : ℤ) →
          (evaluation l (r ^ 2) v (tauWord l r v g (ofLaurent P)) /
        evalRho v P) = x l) :
    ∃ (x : ℕ → F2) (D : MvPolynomial (Fin 3) ℤ) (s : ℤˣ) (α β γ : ℤ),
      (∀ l, 1 ≤ l → (∀ y, IsRefinedInvariant l box m n y ↔ y = x l) ∧
        (∃! P, IsMacdonaldPolynomial (n := l) (r ^ 2) v box P) ∧
        ∀ P, IsMacdonaldPolynomial (n := l) (r ^ 2) v box P → ∀ g : FreeGroup (Fin 2),
          (modularImage g).1 0 0 = (m : ℤ) → (modularImage g).1 1 0 = (n : ℤ) →
            (evaluation l (r ^ 2) v (tauWord l r v g (ofLaurent P)) /
        evalRho v P) = x l) ∧
      (∀ D', (coeff 0 D' = 1 ∧ ∀ l, 1 ≤ l → ∃ c d : ℤ,
          x l = ((r ^ c * v ^ d : F2ˣ) : F2) * eval₂ (Int.castRingHom F2)
            ![(r : F2) ^ 2, (v : F2) ^ 2, -((v : F2) ^ 2) ^ (l + 1)] D') ↔ D' = D) ∧
      (∀ l : ℕ, 1 ≤ l → x l =
        ((r ^ (-((m : ℤ) * n)) * v ^ ((l : ℤ) + -((l : ℤ) * (m + n))) : F2ˣ) : F2) *
          eval₂ (Int.castRingHom F2)
            ![(r : F2) ^ 2, (v : F2) ^ 2, -((v : F2) ^ 2) ^ (l + 1)] D) ∧
      ∀ ρ, IsMacdonaldRepresentation ((r : F2) ^ 2)⁻¹ ((v : F2) ^ 2) ρ →
        ∃ HS, (∀ HS', IsHilbertSchemeInvariant ((r : F2) ^ 2) ((v : F2) ^ 2) ρ n m hn HS' ↔
            HS' = HS) ∧
          RatFunc.C (1 - ((v : F2) ^ 2)⁻¹) * algebraMap (Polynomial F2) (RatFunc F2) HS =
            RatFunc.C ((s : ℤ) * ((r : F2) ^ 2) ^ α * ((v : F2) ^ 2) ^ β) * RatFunc.X ^ γ *
              (1 - RatFunc.X) * eval₂ (Int.castRingHom (RatFunc F2))
                ![RatFunc.C ((r : F2) ^ 2)⁻¹, RatFunc.C ((v : F2) ^ 2), -RatFunc.X⁻¹] D := by
  obtain ⟨x, hx⟩ := hCS
  obtain ⟨R, hR0, hR⟩ := exists_polynomial_evaluation_word.{0} m n hm hco
  have hv1 : (v : F2) ^ 2 ≠ 1 := sq_ne_one hv
  set D : MvPolynomial (Fin 3) ℤ := aeval ![X 0, X 1, -X 2] R with hD
  have hDval : ∀ {L : Type} [CommRing L] (a b c : L),
      eval₂ (Int.castRingHom L) ![a, b, -c] D = eval₂ (Int.castRingHom L) ![a, b, c] R :=
    fun a b c => RingHom.congr_fun
      (f := (eval₂Hom (Int.castRingHom _) ![a, b, -c]).comp
        (aeval ![X 0, X 1, (-X 2 : MvPolynomial (Fin 3) ℤ)]).toRingHom)
      (g := eval₂Hom (Int.castRingHom _) ![a, b, c])
      (MvPolynomial.ringHom_ext (fun _ => by simp) fun i => by fin_cases i <;> simp) R
  have hD0 : coeff 0 D = 1 := by
    rw [← constantCoeff_eq, ← hR0]
    exact RingHom.congr_fun (f := constantCoeff.comp
        (aeval ![X 0, X 1, (-X 2 : MvPolynomial (Fin 3) ℤ)]).toRingHom) (g := constantCoeff)
      (MvPolynomial.ringHom_ext (fun _ => by simp) fun i => by fin_cases i <;> simp) R
  have hcol : box.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, hbox]; rfl
  have hrow : box.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, hbox]; rfl
  have hmac : ∀ l (P : Laurent F2 l),
      IsMacdonaldPolynomial (r ^ 2) v box P ↔ P = variableSum F2 l := fun l =>
    isMacdonaldPolynomial_box_iff (r ^ 2) v box hcol hrow fun j hj =>
      YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (by omega)
  have hval₀ : ∀ l : ℕ, 1 ≤ l → x l =
      ((r ^ (-((m : ℤ) * n)) * v ^ ((l : ℤ) + -((l : ℤ) * (m + n))) : F2ˣ) : F2) *
      eval₂ (Int.castRingHom F2)
        ![(r : F2) ^ 2, (v : F2) ^ 2, -((v : F2) ^ 2) ^ (l + 1)] D := by
    intro l hl
    obtain ⟨g, -, hg0, hg1, -⟩ := exists_word_letterProd.{0} m n hm hco
    have hne : evalRho v (variableSum F2 l) ≠ 0 :=
      evalRho_ne_zero_of_isMacdonaldPolynomial (independentParameters_sq_variables hr hv)
        ((hmac l _).2 rfl)
    rw [← (hx l hl).2 _ ((hmac l _).2 rfl) g hg0 hg1, jonesValue_variableSum hv1 hne,
      hR l (r ^ 2) 1 v r hv1 (by rw [mul_one, sq]) g (by simp [hg0, hg1]), hDval,
      Units.val_pow_eq_pow_val r 2, ← mul_assoc, ← Units.val_mul]
    congr 2
    rw [mul_left_comm, ← zpow_natCast v l, ← zpow_add]
  have hval : ∀ l, 1 ≤ l → ∃ c d : ℤ, x l = ((r ^ c * v ^ d : F2ˣ) : F2) *
      eval₂ (Int.castRingHom F2)
        ![(r : F2) ^ 2, (v : F2) ^ 2, -((v : F2) ^ 2) ^ (l + 1)] D :=
    fun l hl => ⟨_, _, hval₀ l hl⟩
  have hswap : ∀ (l : ℕ) (q e w c : F2ˣ), (w : F2) ^ 2 ≠ 1 → c * c * e = q →
      ∀ g : FreeGroup (Fin 2), ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
          ({((n : ℤ), (m : ℤ)), (-(n : ℤ), -(m : ℤ)), ((m : ℤ), (n : ℤ)),
            (-(m : ℤ), -(n : ℤ))} : Set (ℤ × ℤ)) →
        scaledEvaluation l q e w
            (scalarTauWord l q e w c g ((xUnit : (ScaledAlgebra l q e w)ˣ) : ScaledAlgebra l q e w)) =
          ((c ^ (-((n : ℤ) * m)) * w ^ (-((l : ℤ) * (n + m))) : F2ˣ) : F2) *
            eval₂ (Int.castRingHom F2) ![(q : F2), (w : F2) ^ 2, ((w : F2) ^ 2) ^ (l + 1)] R :=
    fun l q e w c hw hc g hg => by
      rw [mul_comm (n : ℤ), add_comm (n : ℤ)]
      refine hR l q e w c hw hc g ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
      tauto
  obtain ⟨α, hα⟩ : (2 : ℤ) ∣ ((n : ℤ) - 1) * ((m : ℤ) - 1) := by
    rcases Nat.even_or_odd n with hev | ⟨j, hj⟩
    · obtain ⟨j, hj⟩ : Odd m := by
        rcases Nat.even_or_odd m with hev' | h
        · exact absurd (hco ▸ Nat.dvd_gcd hev'.two_dvd hev.two_dvd : (2 : ℕ) ∣ 1) (by decide)
        · exact h
      exact Dvd.dvd.mul_left ⟨(j : ℤ), by omega⟩ _
    · exact Dvd.dvd.mul_right ⟨(j : ℤ), by omega⟩ _
  refine ⟨x, D, 1, α, ((n - 1 : ℕ) : ℤ), ((n - 1 : ℕ) : ℤ), fun l hl => ⟨(hx l hl).1,
    ⟨_, (hmac l _).2 rfl, fun P hP => (hmac l P).1 hP⟩, (hx l hl).2⟩, fun D' => ⟨fun h => ?_, ?_⟩,
    hval₀, fun ρ hρ => ?_⟩
  · exact superpolynomial_unique hr hv h.1 hD0 h.2 hval
  · rintro rfl
    exact ⟨hD0, hval⟩
  obtain ⟨f, hfr, hfv⟩ := exists_ringHom_inv_first hr hv
  obtain ⟨HS, hHS, hform⟩ := exists_hilbertSchemeInvariant f hfr hfv hn hco.symm R hswap
    (q := (r : F2) ^ 2) (t := (v : F2) ^ 2)
    (by rw [Units.val_inv_eq_inv_val, inv_pow]) rfl hρ
  refine ⟨HS, hHS, hform.trans ?_⟩
  rw [hDval, mul_pow RatFunc.X, ← map_pow, zpow_natCast, zpow_natCast]
  have hpow : ((r⁻¹ ^ (-(((n : ℤ) - 1) * ((m : ℤ) - 1))) : F2ˣ) : F2) = ((r : F2) ^ 2) ^ α := by
    rw [inv_zpow, zpow_neg, inv_inv, hα, zpow_mul, Units.val_zpow_eq_zpow_val, zpow_ofNat,
      Units.val_pow_eq_pow_val]
  rw [hpow, Units.val_one, Int.cast_one, one_mul, map_mul]
  ring

end EllipticHall.FixedPoint

end
