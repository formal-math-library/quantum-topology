/-
The Hilbert-scheme invariant of a torus knot as a rational function of `a`.
-/
import Canon.Lemmas.EllipticHall.FixedPoint.TorusValue
import Canon.Lemmas.EllipticHall.FixedPoint.Transport
import Canon.Lemmas.EllipticHall.HilbertInvariant.Basis
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The invariant of Gorsky, Oblomkov, Rasmussen and Shende

For `q⁻¹ = r²`, `t = v²` and `R` the polynomial of the torus knot `(n, m)` the invariant `HS(a)`
is unique and `(1 - t⁻¹) HS(a) = r^(-(n-1)(m-1)) (a t)^(n-1) (1 - a) R(q⁻¹, t, a⁻¹)`.

## Main results

* `EllipticHall.FixedPoint.exists_hilbertSchemeInvariant`: that formula.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation
open EllipticHall.HallAlgebra

/-- The Macdonald function of one box is `p₁`. -/
theorem isMacdonaldFunction_box_eq {K : Type*} [Field K] {q t : K} {μ : YoungDiagram}
    (hμ : μ.cells = {(0, 0)}) {P : MvPolynomial ℕ K} (hP : IsMacdonaldFunction q t μ P) :
    P = powerSum K 1 := by
  obtain ⟨_, -, c, ⟨hc1, hle, -⟩, rfl, -⟩ := hP
  have hsub : c.support ⊆ {μ} := fun ν hν => by
    have hcard : ν.cells.card = 1 := by rw [(hle ν hν).1, hμ, Finset.card_singleton]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
    have hmem : b ∈ ν :=
      (YoungDiagram.mem_cells _).1 (by rw [hb]; exact Finset.mem_singleton_self b)
    have h0 : ((0, 0) : ℕ × ℕ) ∈ ν.cells :=
      (YoungDiagram.mem_cells _).2 (ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hmem)
    rw [hb, Finset.mem_singleton] at h0
    rw [Finset.mem_singleton]
    ext1
    rw [hb, hμ, h0]
  rw [Finsupp.sum_of_support_subset c hsub _ (fun i _ => zero_smul K (schur K i)),
    Finset.sum_singleton, hc1, one_smul]
  have hcol : μ.colLen 0 = 1 := by
    rw [YoungDiagram.colLen_eq_card, YoungDiagram.col, hμ]; rfl
  have hrow : μ.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row, hμ]; rfl
  have : Unique (Fin (μ.colLen 0)) := by rw [hcol]; infer_instance
  have hd : ((default : Fin (μ.colLen 0)) : ℕ) = 0 := by omega
  rw [schur, Matrix.det_unique, Matrix.of_apply, hd, hrow, powerSum, Fin.sum_univ_zero]
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, sub_zero, zero_add, add_zero]

/-- The element `(q⁻¹ - 1) ρ(u_(n,m)) 1` is the cabling of one box along `(n, m)`: its principal
specialisation, and its degree. -/
theorem principalSpecialization_slopeElement {K : Type} [Field K] [CharZero K]
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) {r v : Kˣ}
    (hfr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
    (hfv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)
    {n m : ℕ} (hn : 0 < n) (hco : n.Coprime m) (R : MvPolynomial (Fin 3) ℤ)
    (hR : ∀ (l : ℕ) (q e w c : Kˣ), (w : K) ^ 2 ≠ 1 → c * c * e = q → ∀ g : FreeGroup (Fin 2),
      ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
          ({((n : ℤ), (m : ℤ)), (-(n : ℤ), -(m : ℤ)), ((m : ℤ), (n : ℤ)),
            (-(m : ℤ), -(n : ℤ))} : Set (ℤ × ℤ)) →
        scaledEvaluation l q e w (scalarTauWord l q e w c g
            ((xUnit : (ScaledAlgebra l q e w)ˣ) : ScaledAlgebra l q e w)) =
          ((c ^ (-((n : ℤ) * m)) * w ^ (-((l : ℤ) * (n + m))) : Kˣ) : K) *
            eval₂ (Int.castRingHom K) ![(q : K), (w : K) ^ 2, ((w : K) ^ 2) ^ (l + 1)] R)
    {q' t : K} (hq' : q' = ((r ^ 2 : Kˣ) : K)) (ht : t = ((v ^ 2 : Kˣ) : K))
    {ρ : nonnegative q' t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation q' t ρ)
    (x : Index) (hx : (x : ℤ × ℤ) = ((n : ℤ), (m : ℤ))) (hx0 : 0 ≤ (x : ℤ × ℤ).1) :
    IsWeightedHomogeneous partWeight ((q'⁻¹ - 1) • ρ (nonnegativeU q' t x hx0) 1) n ∧
      principalSpecialization t (Polynomial.X : Polynomial K)
          ((q'⁻¹ - 1) • ρ (nonnegativeU q' t x hx0) 1) =
        Polynomial.C (((r ^ (-(((n : ℤ) - 1) * ((m : ℤ) - 1))) : Kˣ) : K) * (1 - t)⁻¹) *
          ((1 - Polynomial.X) * eval₂ (Int.castRingHom (Polynomial K))
            ![Polynomial.C q', Polynomial.C t, Polynomial.X] R) := by
  subst hq' ht
  have hgen : IndependentParameters (r ^ 2) v :=
    Macdonald.independentParameters_of_ringHom f hfr hfv
  set box := YoungDiagram.ofRowLens [1]
    (List.sortedGE_iff_pairwise.mpr (List.pairwise_singleton _ _)) with hbox
  have hμ : box.cells = {(0, 0)} := by
    ext ⟨i, j⟩
    simp [hbox, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
  obtain ⟨F, hF, -⟩ := Macdonald.exists_macdonaldFamily hgen
  have hP := (hF box _).2 rfl
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val] at hP
  set c : ℕ → K := fun j => ((r ^ 2 : Kˣ) : K)⁻¹ ^ j - 1
  obtain ⟨φ, hφ, -⟩ := existsUnique_isRayMap (t := ((v ^ 2 : Kˣ) : K)) hρ.not_root c x hx0
  have hval : φ (powerSum K 1) =
      (((r ^ 2 : Kˣ) : K)⁻¹ - 1) • nonnegativeU ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) x hx0 := by
    refine Subtype.ext ((hφ 1 one_pos).trans ?_)
    rw [Subalgebra.coe_smul, coe_nonnegativeU hρ.not_root]
    simp [c, EllipticHall.scale]
  have hg : ρ (φ (F box)) 1 = (((r ^ 2 : Kˣ) : K)⁻¹ - 1) •
      ρ (nonnegativeU ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) x hx0) 1 := by
    rw [isMacdonaldFunction_box_eq hμ hP, hval, map_smul, LinearMap.smul_apply]
  have hα : ∀ i, 0 < i → alpha ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) i ≠ 0 := fun i hi => by
    simpa only [Units.val_pow_eq_pow_val] using alpha_ne_zero f hfr hfv hi
  have hq1 : ((r ^ 2 : Kˣ) : K)⁻¹ - 1 ≠ 0 := fun e =>
    (zpow_sq_ne_one f hfr hfv (k := 1) one_ne_zero).1 (Units.ext (by
      rw [zpow_one]; exact inv_eq_one.1 (sub_eq_zero.1 e)))
  have hspan : Submodule.span K
      {F | ∃ μ, IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ F} = ⊤ := by
    simpa only [Units.val_pow_eq_pow_val] using Macdonald.span_isMacdonaldFunction hgen
  have h1 : IsWeightedHomogeneous partWeight (F box) 1 := by
    have h := isWeightedHomogeneous_of_isMacdonaldFunction hP
    rwa [hμ, Finset.card_singleton] at h
  have hdeg := isWeightedHomogeneous_cabling hα hq1 hspan hρ (xs := [x]) (by simp [hx])
    (φ := fun _ => φ) (by simpa using hφ) h1
  rw [← hg]
  refine ⟨by simpa [hx] using hdeg, ?_⟩
  have h := cableValue_box_eq f hfr hfv hn hco R hR hρ hμ hP x hx hφ
  simp only [← Units.val_pow_eq_pow_val] at h
  exact h

variable {K : Type} [Field K] [CharZero K]

/-- **The Hilbert-scheme invariant**: it is unique, and `(1 - t⁻¹) HS(a)` is
`r^(-(n-1)(m-1)) (a t)^(n-1) (1 - a) R(q⁻¹, t, a⁻¹)`. -/
theorem exists_hilbertSchemeInvariant
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) {r v : Kˣ}
    (hfr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
    (hfv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)
    {n m : ℕ} (hn : 0 < n) (hco : n.Coprime m) (R : MvPolynomial (Fin 3) ℤ)
    (hR : ∀ (l : ℕ) (q e w c : Kˣ), (w : K) ^ 2 ≠ 1 → c * c * e = q → ∀ g : FreeGroup (Fin 2),
      ((modularImage g).1 0 0, (modularImage g).1 1 0) ∈
          ({((n : ℤ), (m : ℤ)), (-(n : ℤ), -(m : ℤ)), ((m : ℤ), (n : ℤ)),
            (-(m : ℤ), -(n : ℤ))} : Set (ℤ × ℤ)) →
        scaledEvaluation l q e w (scalarTauWord l q e w c g
            ((xUnit : (ScaledAlgebra l q e w)ˣ) : ScaledAlgebra l q e w)) =
          ((c ^ (-((n : ℤ) * m)) * w ^ (-((l : ℤ) * (n + m))) : Kˣ) : K) *
            eval₂ (Int.castRingHom K) ![(q : K), (w : K) ^ 2, ((w : K) ^ 2) ^ (l + 1)] R)
    {q t : K} (hq : q⁻¹ = (r : K) ^ 2) (ht : t = (v : K) ^ 2)
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation q⁻¹ t ρ) :
    ∃ HS, (∀ HS', IsHilbertSchemeInvariant q t ρ n (m : ℤ) hn HS' ↔ HS' = HS) ∧
      RatFunc.C (1 - t⁻¹) * algebraMap (Polynomial K) (RatFunc K) HS =
        RatFunc.C (((r ^ (-(((n : ℤ) - 1) * ((m : ℤ) - 1))) : Kˣ) : K)) *
          (RatFunc.X * RatFunc.C t) ^ (n - 1) * (1 - RatFunc.X) *
          eval₂ (Int.castRingHom (RatFunc K))
            ![RatFunc.C q⁻¹, RatFunc.C t, RatFunc.X⁻¹] R := by
  have hgen : IndependentParameters (r ^ 2) v :=
    Macdonald.independentParameters_of_ringHom f hfr hfv
  have hq2 : q = ((r⁻¹ : Kˣ) : K) ^ 2 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, ← hq, inv_inv]
  have hgen' : IndependentParameters (r⁻¹ ^ 2) v := by
    have h := hgen
    unfold IndependentParameters at h ⊢
    convert h.comp (fun p : ℤ × ℤ => (-p.1, p.2))
      (fun a b hab => by simpa [Prod.ext_iff] using hab) using 1
    funext p
    simp [inv_pow, zpow_neg]
  set x : Index := ⟨((n : ℤ), (m : ℤ)), fun h => hn.ne' (by simpa using congrArg Prod.fst h)⟩
  obtain ⟨hhom, hval⟩ := principalSpecialization_slopeElement f hfr hfv hn hco R hR
    (q' := q⁻¹) (t := t) (by rw [hq, Units.val_pow_eq_pow_val])
    (by rw [ht, Units.val_pow_eq_pow_val]) hρ x rfl (Int.natCast_nonneg n)
  rw [inv_inv] at hhom hval
  set g := (q - 1) • ρ (nonnegativeU q⁻¹ t x (Int.natCast_nonneg n)) 1 with hg
  set Θ := powerSumScaling fun k => (1 - t⁻¹ ^ k)⁻¹
  obtain ⟨c, hcard, hc⟩ := exists_homogeneous_expansion hgen' hq2 ht
    (isWeightedHomogeneous_powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) hhom)
  refine ⟨HilbertScheme.exteriorEulerSeries q t c, fun HS' => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨-, c', -, hc', rfl⟩
    rw [(existsUnique_isFixedPointExpansion hgen' hq2 ht _).unique hc' hc]
  · rintro rfl
    exact ⟨hρ, c, hcard, hc, rfl⟩
  -- the fixed-point sum is a specialisation
  obtain ⟨P, H, hP, hH, hHP, -⟩ := exists_modifiedFamily hgen' hq2 ht
  have hv2 : ∀ k : ℕ, t ^ (k + 1) ≠ 1 := fun k =>
    ht ▸ (Macdonald.pow_ne_one_of_independent hgen (k + 1) k.succ_pos).2
  have hv2' : ∀ k : ℕ, t⁻¹ ^ (k + 1) ≠ 1 := fun k h =>
    hv2 k (by rwa [inv_pow, inv_eq_one] at h)
  obtain ⟨σ, hσ⟩ := exists_algHom_powerSum (K := K) fun k => 1 - (Polynomial.X : Polynomial K) ^ k
  have hsum := apply_sum_modifiedMacdonald (R := Polynomial K)
    (independentParameters_inv_right hgen') (Q := q) (T := t) hq2
    (by rw [ht, Units.val_inv_eq_inv_val, inv_pow]) (P := P) (fun μ => (hP μ _).2 rfl)
    Polynomial.X σ hσ Θ (fun k hk => powerSumScaling_powerSum _ hk) c.support c
  have hHS : HilbertScheme.exteriorEulerSeries q t c =
      principalSpecialization t⁻¹ (Polynomial.X : Polynomial K) g := by
    rw [← AlgHom.congr_fun (comp_eq_principalSpecialization hv2' Polynomial.X σ hσ Θ
      fun k hk => powerSumScaling_powerSum _ hk) g, AlgHom.comp_apply,
      (isFixedPointExpansion_iff hH).1 hc, Finsupp.sum,
      Finset.sum_congr rfl fun μ _ => by
        rw [hHP, mul_smul, ← map_smul Θ, show integralFormFactor q t⁻¹ μ = ∏ b ∈ μ.cells,
          (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (μ.colLen b.2 - b.1)) from rfl],
      hsum, HilbertScheme.exteriorEulerSeries, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Algebra.smul_def]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun b _ => ?_)
    rw [Polynomial.algebraMap_eq, mul_comm Polynomial.X]
  -- inversion in the field of rational functions
  set φ := Polynomial.aeval (R := K) (RatFunc.X (K := K)) with hφ
  have hφ' : ∀ p, algebraMap (Polynomial K) (RatFunc K) p = φ p := fun p =>
    (RatFunc.aeval_X_left_eq_algebraMap p).symm
  have ht0 : t ≠ 0 := ht ▸ pow_ne_zero 2 v.ne_zero
  have h1 : (1 : K) - t ≠ 0 := sub_ne_zero.2 (by simpa using (hv2 0).symm)
  rw [hHS, hφ', ← principalSpecialization_eq_aeval,
    principalSpecialization_inv ht0 RatFunc.X_ne_zero hv2 hhom,
    principalSpecialization_eq_aeval, hval, map_mul, map_mul (Polynomial.aeval _)]
  have hR' : Polynomial.aeval (RatFunc.X (K := K))⁻¹ (eval₂ (Int.castRingHom (Polynomial K))
      ![Polynomial.C q⁻¹, Polynomial.C t, Polynomial.X] R) =
        eval₂ (Int.castRingHom (RatFunc K))
          ![RatFunc.C q⁻¹, RatFunc.C t, RatFunc.X⁻¹] R := by
    refine RingHom.congr_fun (f := ((Polynomial.aeval (RatFunc.X (K := K))⁻¹ :
        Polynomial K →ₐ[K] RatFunc K) : Polynomial K →+* RatFunc K).comp (eval₂Hom _ _))
      (g := eval₂Hom _ _) (MvPolynomial.ringHom_ext (fun a => by simp) fun i => ?_) R
    fin_cases i <;> simp [← RatFunc.algebraMap_eq_C]
  rw [hR']
  simp only [Polynomial.aeval_C, map_sub, map_one, Polynomial.aeval_X, RatFunc.algebraMap_eq_C,
    map_mul, map_inv₀]
  obtain ⟨j, hj⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [hj, Nat.add_sub_cancel, pow_succ]
  have hX := RatFunc.X_ne_zero (K := K)
  have hC : (1 : RatFunc K) - RatFunc.C t ≠ 0 := by
    rw [← map_one (RatFunc.C (K := K)), ← map_sub]; exact (map_ne_zero _).2 h1
  have hC0 : RatFunc.C t ≠ (0 : RatFunc K) := (map_ne_zero _).2 ht0
  field_simp
  ring

end EllipticHall.FixedPoint

end
