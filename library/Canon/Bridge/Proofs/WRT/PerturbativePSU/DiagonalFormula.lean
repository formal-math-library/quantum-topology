/-
The `PSU(n)` formula for diagonal linking from series of polynomials on the boxes.
-/
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Bridge.Proofs.QuantumLie.LevelFoldingLaurent
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.PSUWeight.Integral
import Canon.Bridge.Proofs.WRT.PerturbativePSU.DiagonalValueTypeA
import Canon.Lemmas.WRT.OhtsukiCongruence.LaurentBox
import Canon.Lemmas.WRT.OhtsukiCongruence.Quotient
import Canon.Other.Proofs.KnotPolynomial.HExpansion
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion
import Canon.WRT.PerturbativeInvariant.Proofs.PSUWeight

/-!
# The formula for diagonal linking from box series

A braid with colours has a box series when its folded coloured numbers, with the twists of the
framings removed, expand at `q = exp ħ` to a series of polynomials on the box whose formal
moments are a given weight.  When a braid of every link with diagonal linking and the two curls
have box series whose moments are the weights of the Århus integrals, the values of the root
lattice colour at large primes satisfy the formula for diagonal linking.

## Main results

* `WRT.isDiagonalPSUWeightFormula_of_hasBoxSeries`
-/

noncomputable section

open Finset Matrix Canon CartanDatum LusztigSpecialisation OhtsukiGauss CyclotomicAdic
open scoped Manifold

namespace WRT

/-- The points of the box, `ρ + ∑ a j h_j` in each colour. -/
def boxPoint {J : Type} (m : ℕ) (a : J × Fin m → ℤ) : J → Fin m → ℤ := fun j =>
  (CartanDatum.typeA m).weylVector + (CartanDatum.typeA m).weightLattice.rootHom
    (Finsupp.equivFunOnFinite.symm (TypeA.boxMatrix m *ᵥ fun i => a (j, i)))

/-- Integral Laurent polynomials that are the folded coloured numbers of a braid: products of
quantum dimensions and coloured numbers at every parameter, invariant under the Weyl group and
zero at the fixed points of its odd elements. -/
def IsFoldedLaurent {m k : ℕ} {J : Type} [Fintype J] (β : BraidGroup k) (f : Fin k → J)
    (P : (J → Fin m → ℤ) → LaurentPolynomial ℤ) : Prop :=
  (∀ g : J → Fin m → ℕ, (∀ j, (fun i => (g j i : ℤ)) ∈
      LinearMap.range (CartanDatum.typeA m).weightLattice.rootHom) →
    ∀ {K : Type} [Field K] [CharZero K] (ζ s : Kˣ) (x : K),
      s ^ (CartanDatum.typeA m).weightDenominator = ζ →
        IsColouredInvariant (CartanDatum.typeA m) ζ s
          (fun j => WeylModule (CartanDatum.typeA m) ζ (g j)) β f x →
          (∏ j, (CartanDatum.typeA m).weylQuantumDimension ζ (g j)) * x =
            LaurentPolynomial.eval₂ (Int.castRingHom K) (ζ ^ 2)
              (P fun j => (fun i => (g j i : ℤ)) + (CartanDatum.typeA m).weylVector)) ∧
  (∀ y z : J → Fin m → ℤ, (∀ j, ∃ w ∈ (CartanDatum.typeA m).weightLattice.weylGroup,
    z j = w (y j)) → P z = P y) ∧
  ∀ (y : J → Fin m → ℤ) (j : J) (w : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ)),
    w ∈ (CartanDatum.typeA m).weightLattice.weylGroup → (LinearEquiv.det w : ℤ) = -1 →
      w (y j) = y j → P y = 0

/-- The folded numbers of `(β, f)` with framings `g` have a series of polynomials on the box
with finite moments, whose moments are `U` to the number of colours times `W` over the power
`(m + 1) m / 2` of the product of the framings. -/
def HasBoxSeries {m k : ℕ} {J : Type} [Fintype J] [DecidableEq J] (β : BraidGroup k)
    (f : Fin k → J) (g : J → ℤ) (U W : PowerSeries ℂ) : Prop :=
  ∀ P : (J → Fin m → ℤ) → LaurentPolynomial ℤ, IsFoldedLaurent β f P →
    ∃ R : PowerSeries (MvPolynomial (J × Fin m) ℚ),
      FormalGauss.IsSummable (PowerSeries.map MvPolynomial.C
        ((PowerSeries.exp ℚ - 1) ^ (Fintype.card J * ((m + 1) * m / 2))) * R) ∧
      (∀ a : J × Fin m → ℤ, PowerSeries.map (MvPolynomial.eval fun x => (a x : ℚ)) R =
        KnotPolynomial.expSubst 1 (LaurentPolynomial.T
          (-∑ x, (g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x ^ 2 +
            g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x)) * P (boxPoint m a))) ∧
      PowerSeries.map (algebraMap ℚ ℂ) (FormalGauss.moments
          (fun x : J × Fin m => -1 / (2 * ((g x.1 * ((x.2 : ℕ) + 2).choose 2 : ℤ) : ℚ)))
          (FormalGauss.expLinear
              (fun x : J × Fin m => ((g x.1 * ((x.2 : ℕ) + 2).choose 2 : ℤ) : ℚ)) *
            (PowerSeries.map MvPolynomial.C
              ((PowerSeries.exp ℚ - 1) ^ (Fintype.card J * ((m + 1) * m / 2))) * R))) =
        U ^ Fintype.card J * PowerSeries.C (((∏ j, g j : ℤ) : ℂ) ^ ((m + 1) * m / 2))⁻¹ * W

variable {m k : ℕ} [NeZero m] {J : Type} [Fintype J] [DecidableEq J]

/-- A braid with a box series has one series congruent, at large primes and to every order, to
the box sums of its folded values times the power of `ζ - 1`. -/
theorem HasBoxSeries.exists_isCongr {β : BraidGroup k} {f : Fin k → J}
    (hsurj : Function.Surjective f)
    (hf : ∀ q q', f q = f q' ↔ (BraidGroup.toPerm β).SameCycle q q') {g : J → ℤ}
    (hg : ∀ j, g j ≠ 0) {U W : PowerSeries ℂ} (h : HasBoxSeries (m := m) β f g U W) :
    ∃ F : PowerSeries ℚ,
      PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar F) =
        U ^ Fintype.card J * PowerSeries.C (((∏ j, g j : ℤ) : ℂ) ^ ((m + 1) * m / 2))⁻¹ * W ∧
      ∀ N, ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], P₀ < p →
        ∀ (hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p),
        ∃ G : (J → Fin m → ℤ) → ℂ,
          (∀ (h : J → Fin m → ℕ) (x : ℂ),
            IsColouredInvariant (typeA m) ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p))
              ((typeA m).rMatrixRoot ((typeA m).kirbyLevelRoot p))
              (fun j => WeylModule (typeA m)
                ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) (h j)) β f x →
            (∏ j, (typeA m).weylQuantumDimension
                ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) (h j)) * x =
              G fun j => (fun i => (h j i : ℤ)) + (typeA m).weylVector) ∧
          (∀ y z : J → Fin m → ℤ, (∀ j, ∃ w ∈ (typeA m).weightLattice.weylGroup,
            z j - w (y j) ∈ (typeA m).trivialWeights ((typeA m).levelRoot p)) → G z = G y) ∧
          (∀ (y : J → Fin m → ℤ) (j : J),
            (∀ x, (typeA m).alternatingCharacter ((typeA m).levelRoot p) x (y j) = 0) → G y = 0) ∧
          IsCongr p (Complex.exp (2 * Real.pi * Complex.I / p)) N F
            ((Complex.exp (2 * Real.pi * Complex.I / p) - 1) ^
                (Fintype.card J * ((m + 1) * m / 2)) *
              boxSum hζ (fun x : J × Fin m => g x.1 * ((x.2 : ℕ) + 2).choose 2)
                (fun x => g x.1 * ((x.2 : ℕ) + 2).choose 2)
                (fun a => character hζ
                    ((-∑ x, (g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x ^ 2 +
                      g x.1 * ((x.2 : ℕ) + 2).choose 2 * a x) : ℤ) : ZMod p) *
                  G (boxPoint m a))) := by
  have hD : (typeA m).IsNormalisedSimple := TypeA.isNormalisedSimple
  have hfin := hD.1.1
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := hfin.exists_foldedLaurent β f fun q =>
    (hf _ q).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  obtain ⟨R, hR, hval, hmom⟩ := h P ⟨hP1, hP2, hP3⟩
  obtain ⟨F, hF, hcongr⟩ := exists_isCongr_boxSum_laurent
    (fun x : J × Fin m => g x.1 * ((x.2 : ℕ) + 2).choose 2)
    (fun x => g x.1 * ((x.2 : ℕ) + 2).choose 2)
    (fun x => mul_ne_zero (hg _) (Int.natCast_ne_zero.2 (Nat.choose_pos (by omega)).ne'))
    (φ := KnotPolynomial.expSubst 1)
    (fun j => by rw [KnotPolynomial.expSubst_T, one_mul]; rfl)
    (fun a => P (boxPoint m a)) R _ hR hval
  refine ⟨F, by rw [hF]; exact hmom, fun N => ?_⟩
  obtain ⟨P₀, hP₀⟩ := hcongr N
  refine ⟨P₀ + m + 1, fun p _ hp hζ => ?_⟩
  obtain ⟨G, hG, hGW, hG0⟩ := hD.exists_foldedValue (ℓ := p)
    (by rw [TypeA.lacingNumber_eq]; exact one_dvd _)
    (by rw [TypeA.lacingNumber_eq, TypeA.dualCoxeterNumber_eq]; omega) β f hsurj hf
  refine ⟨G, hG, hGW, hG0, ?_⟩
  have hG4 : ∀ a, G (boxPoint m a) = LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
      ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p) ^ 2) (P (boxPoint m a)) :=
    fun a => hP4 p G hG hGW hG0 _ fun j => by
      rw [boxPoint, add_sub_cancel_left]; exact LinearMap.mem_range_self _ _
  simp only [hG4]
  refine hP₀ p (by omega) _ hζ _ ?_
  rw [Units.val_pow_eq_pow_val, hfin.coe_quantumParameter_kirbyLevelRoot_sq]

/-- The series of a product of units of `ℂ⟦X⟧` begins with a nonzero number. -/
theorem constantCoeff_ne_zero_of_map_eq {F : PowerSeries ℚ} {U W : PowerSeries ℂ} {c : ℂ}
    (hU : PowerSeries.constantCoeff U ≠ 0) (hW : PowerSeries.constantCoeff W ≠ 0) (hc : c ≠ 0)
    (h : PowerSeries.map (algebraMap ℚ ℂ) (OhtsukiLaplace.toHbar F) = U * PowerSeries.C c * W) :
    PowerSeries.constantCoeff F ≠ 0 := fun h0 => by
  have := congrArg PowerSeries.constantCoeff h
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    OhtsukiLaplace.coeff_toHbar, Finset.sum_range_one, pow_zero, PowerSeries.coeff_zero_one,
    mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero, map_mul, map_mul,
    PowerSeries.constantCoeff_C] at this
  exact mul_ne_zero (mul_ne_zero hU hc) hW this.symm

open Classical in
/-- **The formula for diagonal linking from box series.**

Route: the value at a large prime is the quotient of the box sum of the link by those of the
curls of the signs of the framings; each is congruent to the moments of its series, whose
weights are those of the prenormalised integral and of the integrals of the unknots. -/
theorem isDiagonalPSUWeightFormula_of_hasBoxSeries {V : ℕ → SpatialFramedLink → ℂ → Prop}
    (hV : ∃ P₀, ∀ p : ℕ, p.Prime → P₀ < p → ∀ F v, V p F v →
      ∃ Ω : CartanDatum.Colour (Fin m) ℂ,
        (∀ w, Ω w = if (fun i => (w i : ℤ)) ∈ (typeA m).fundamentalAlcove p ∧
            (fun i => (w i : ℤ)) ∈ LinearMap.range (typeA m).weightLattice.rootHom
          then (typeA m).weylQuantumDimension
            ((typeA m).quantumParameter ((typeA m).kirbyLevelRoot p)) w else 0) ∧
        F.IsKirbyColourValue (typeA m) ((typeA m).kirbyLevelRoot p) Ω v)
    {U : PowerSeries ℂ} (hU : PowerSeries.constantCoeff U ≠ 0)
    (hunknot : ∀ ε : ℤˣ, HasBoxSeries (m := m) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) (fun _ => (ε : ℤ)) U
      (Jacobi.slWeightSeries ℂ (m + 1) (Aarhus.unknotIntegral (ε : ℤ))))
    (hlink : ∀ (F : SpatialFramedLink) (g : Fin F.numComponents → ℤ), (∀ i, g i ≠ 0) →
      F.linkingMatrix = Matrix.diagonal g → ∀ S : TangleB F.numComponents 0, S.IsMorse →
      S.ClosesTo (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toLink →
      ∃ (k : ℕ) (β : BraidGroup k) (f : Fin k → Fin F.numComponents),
        β.IsLabelledClosure F f ∧ HasBoxSeries (m := m) β f g U
          (Jacobi.slWeightSeries ℂ (m + 1)
            (Aarhus.preIntegral S (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _))))) :
    IsDiagonalPSUWeightFormula (m + 1) V := by
  intro F g hg hgd S hS hS'
  obtain ⟨P₀, hV⟩ := hV
  obtain ⟨k, β, f, hl, hbox⟩ := hlink F g hg hgd S hS hS'
  obtain ⟨FL, hFL, hFLc⟩ := hbox.exists_isCongr hl.surjective hl.apply_eq_iff hg
  have hswap : ∀ (ε : ℤˣ) (q q' : Fin 2),
      ((fun _ => ()) q : Unit) = (fun _ => ()) q' ↔
        (BraidGroup.toPerm (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))).SameCycle q q' := by
    intro ε q q'
    refine iff_of_true rfl ?_
    rw [map_zpow, BraidGroup.toPerm_σ]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> fin_cases q <;> fin_cases q' <;>
      first
        | exact Equiv.Perm.SameCycle.refl _ _
        | exact ⟨1, by decide⟩
  choose FU' hFU' hFUc using fun ε : ℤˣ =>
    (hunknot ε).exists_isCongr (fun u => ⟨0, rfl⟩) (hswap ε) fun _ => ε.ne_zero
  set u : Fin F.numComponents → ℤˣ := fun i => if 0 < g i then 1 else -1
  have hu : ∀ i, (u i : ℤ) = (g i).sign := fun i => by
    simp only [u]
    split_ifs with h
    · rw [Int.sign_eq_one_of_pos h]; rfl
    · rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.1 h) (hg i))]; rfl
  set N := (m + 1) * m / 2
  set L := Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _) with hL
  have hN : (m + 1) * (m + 1 - 1) / 2 = N := rfl
  set w : ℤ → PowerSeries ℂ :=
    fun ε => Jacobi.slWeightSeries ℂ (m + 1) (Aarhus.unknotIntegral ε)
  have hw : ∀ ε, PowerSeries.constantCoeff (w ε) ≠ 0 := fun ε => by
    have h := congrArg PowerSeries.constantCoeff
      (slWeightSeries_inverse_unknotIntegral_mul (Nat.succ_ne_zero m) ε)
    rw [map_mul, map_one] at h
    exact right_ne_zero_of_mul_eq_one h
  have hm : L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal g := by
    rw [Knot.IntFramedLink.linkingMatrix_eq_submatrix (F := F) (e := Equiv.refl _) rfl
      fun _ => rfl, hgd]
    rfl
  have hpre := slWeightSeries_integral_mul_prod_unknot (Nat.succ_ne_zero m) hg hm S
  refine (exists_congr_quotient FL (fun i => FU' (u i))
    (fun i => constantCoeff_ne_zero_of_map_eq (U := U ^ Fintype.card Unit)
      (by rw [map_pow]; exact pow_ne_zero _ hU) (hw _)
      (inv_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ =>
        (u i).ne_zero)))) (hFU' (u i)))
    (W := ((((∏ i, g i).natAbs : ℕ) : ℂ) ^ N)⁻¹ •
      Jacobi.slWeightSeries ℂ (m + 1) (Aarhus.integral S L)) ?_
    (fun p z => ∃ v, V p F v ∧ z = (jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) ^ m * v)
    fun c => ?_).elim fun x hx => ⟨x, fun c => by
      obtain ⟨P, hP⟩ := hx.1 c
      exact ⟨P, fun p _ hp v hv => hP p hp _ ⟨v, hv, rfl⟩⟩, hx.2⟩
  · rw [hFL, prod_congr rfl fun i _ => hFU' (u i), PowerSeries.smul_eq_C_mul]
    simp only [Fintype.card_fin, Fintype.card_unit, pow_one, Finset.prod_mul_distrib,
      prod_const, card_univ, hu]
    have hsign : ∏ i, PowerSeries.C ((((g i).sign : ℤ) : ℂ) ^ N)⁻¹ =
        PowerSeries.C ((((∏ i, g i).natAbs : ℕ) : ℂ) ^ N) *
          PowerSeries.C (((∏ i, g i : ℤ) : ℂ) ^ N)⁻¹ := by
      have h1 : ((∏ i, g i : ℤ) : ℂ) =
          (((∏ i, g i).natAbs : ℕ) : ℂ) * ∏ i, (((g i).sign : ℤ) : ℂ) := by
        rw [← Int.cast_prod, ← Int.cast_natCast, ← Int.cast_mul]
        congr 1
        rw [show (∏ i, (g i).sign) = (∏ i, g i).sign from
          (map_prod (MonoidHom.mk ⟨Int.sign, Int.sign_one⟩ Int.sign_mul) g univ).symm,
          mul_comm, Int.sign_mul_natAbs]
      rw [← map_prod, ← map_mul, prod_inv_distrib, prod_pow, h1, mul_pow, mul_inv,
        mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2
          (prod_ne_zero_iff.2 fun i _ => hg i))))]
    rw [hsign, ← hpre]
    have hcancel : PowerSeries.C ((((∏ i, g i).natAbs : ℕ) : ℂ) ^ N)⁻¹ *
        PowerSeries.C ((((∏ i, g i).natAbs : ℕ) : ℂ) ^ N) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2
        (prod_ne_zero_iff.2 fun i _ => hg i)))), map_one]
    calc _ = 1 * (U ^ F.numComponents * PowerSeries.C (((∏ i, g i : ℤ) : ℂ) ^ N)⁻¹ *
          (Jacobi.slWeightSeries ℂ (m + 1) (Aarhus.integral S L) * ∏ i, w (g i).sign)) := by
            rw [one_mul]
      _ = _ := by rw [← hcancel]; ring
  · obtain ⟨PL, hPL⟩ := hFLc (c + 1)
    choose PU hPU using fun ε : ℤˣ => hFUc ε (c + 1)
    refine ⟨P₀ + PL + PU 1 + PU (-1) + m + 1 + ∑ i, (g i).natAbs, fun p _ hp z hz => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hz
    obtain ⟨Ω, hΩ, hΩv⟩ := hV p Fact.out (by omega) F v hv
    have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
      Complex.isPrimitiveRoot_exp p (Nat.Prime.ne_zero Fact.out)
    obtain ⟨G, hG, hGW, hG0, ha⟩ := hPL p (by omega) hζ
    choose G' hG' hGW' hG0' hb using fun ε : ℤˣ => hPU ε p
      (by rcases Int.units_eq_one_or ε with rfl | rfl <;> omega) hζ
    have hgp : ∀ i, (g i : ZMod p) ≠ 0 := fun i h => by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (hg i))
        (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h))
      have h2 := single_le_sum (f := fun i => (g i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      omega
    set z : ℂ := (Complex.exp (2 * Real.pi * Complex.I / p) - 1) ^ (F.numComponents * N)
    have hz : z ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (hζ.ne_one (Nat.Prime.one_lt Fact.out)))
    simp only [Fintype.card_fin] at ha
    refine ⟨_, _, ?_, ha, fun i => by simpa only [hu] using hb (u i)⟩
    rw [Canon.SpatialFramedLink.IsKirbyColourValue.jacobiSym_pow_mul_eq_boxSum_div_typeA
      (by omega) hΩ hgd hgp hΩv hl hG hGW hG0 hG' hGW' hG0' hζ]
    simp only [Fintype.card_unit, one_mul, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, ← pow_mul]
    rw [mul_comm N F.numComponents, mul_div_mul_left _ _ hz]
    rfl

end WRT

end
