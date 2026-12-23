/-
The basis of coloured paths of the state space with coefficients in a subring.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralProbe
import Canon.Bridge.Proofs.GilmerMasbaum.OddDimension
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PathVectors

/-!
# The path basis over a subring

At a primitive `2 p`-th root of unity `A`, `p = 2 m + 1`, and over a subring `R` of `ℂ` that holds
`A`, its inverse and the inverses of the `A ^ d - A ^ (-d)`, `p ∤ d`, the vectors of the paths of
petals coloured below `m` are combinations of links with coefficients in `R`, and so are probes of
outer links whose values on them are diagonal with units of `R` on the diagonal.  As the dimension
is at most the number of the paths, they are a basis over `R` of the span of the links.

## Main results

* `Canon.BHMVPlanar.exists_pathBasis`: the path vectors and their probes;
* `Canon.BHMVPlanar.exists_pathBasis_span_eq`: they span the links over `R`.
-/

noncomputable section

open Set Function Polynomial CategoryTheory Module
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen rootPoly_dvd)
open scoped Manifold

namespace Canon

namespace TL

variable {K : Type*} [Field K] {R : Subring K} {δ : K}

/-- A morphism from no points whose stable tangle is integral is integral. -/
theorem stableClose_mem_integralHoms (hδ : δ ≠ 0) {N : ℕ} {x : StableTangle δ}
    (hx : x ∈ stableIntegralHoms R δ 0 N) : stableClose hδ N x ∈ integralHoms R δ 0 N := by
  obtain ⟨f, hf, rfl⟩ := hx
  rwa [LinearMap.restrictScalars_apply, stableClose_stableOf]

variable {q : Kˣ} {r : ℕ} (hδR : δ ∈ R) (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R)
  (hδ : δ = -qInt q 2)
include hδR hR hδ

/-- The idempotent of a row of colours below the order is integral as a stable tangle. -/
theorem stableOf_petalIdem_mem_stableIntegralHoms : ∀ {g : ℕ} (a : Fin g → ℕ), (∀ j, a j < r) →
    stableOf (petalIdem δ a) ∈ stableIntegralHoms R δ (petalSize a) (petalSize a)
  | 0, a, _ => stableOf_mem_stableIntegralHoms (id_mem_integralHoms 0)
  | g + 1, a, ha => by
    have e : stableOf (petalIdem δ a) = stableOf (tensorHom δ (tensorHom δ
        (petalIdem δ fun j => a j.castSucc) (jonesWenzl δ (a (Fin.last g))).asHom)
          (jonesWenzl δ (a (Fin.last g))).asHom) := rfl
    have hpair : ∀ {n m n' m' : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ m)
        (f' : TLCat.of δ n' ⟶ TLCat.of δ m'),
        stableOf (tensorHom δ f f') = (stableStrands δ).sh m (stableOf f') * stableOf f :=
      fun {n m n' m'} f f' => by
        rw [sh_stableOf, ← stableOf_padRight (k := n') rfl rfl f, stableOf_mul, padRight_apply,
          castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]
    have hP := projection_mem_stableIntegralHoms hδR hR (ha (Fin.last g))
    rw [e, hpair, hpair, ← projection_stableStrands q hδ]
    exact mul_mem_stableIntegralHoms hδR (sh_mem_stableIntegralHoms _ hP)
      (pad_mem_stableIntegralHoms (k := a (Fin.last g)) rfl rfl
        (mul_mem_stableIntegralHoms hδR (sh_mem_stableIntegralHoms _ hP)
          (pad_mem_stableIntegralHoms (k := a (Fin.last g)) rfl rfl
            (stableOf_petalIdem_mem_stableIntegralHoms _ fun j => ha j.castSucc))))

end TL

namespace BHMVPlanar

variable {g m : ℕ} {A : ℂˣ} {R : Subring ℂ}

/-- With the inverses of the differences `A ^ d - A ^ (-d)` a subring has those of the quantum
integers below the order. -/
theorem qInt_mem_of_sub_inv_mem (hA : (A : ℂ) ∈ R) (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hm : 1 ≤ m)
    (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R)
    {d : ℕ} (hd : d < 2 * m + 1) :
    qInt (A ^ 2) (d : ℤ) ∈ R ∧ (qInt (A ^ 2) (d : ℤ))⁻¹ ∈ R := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp [qInt, qNat]
  have hsub : ∀ e : ℕ, (A : ℂ) ^ e - ((A⁻¹ : ℂˣ) : ℂ) ^ e ∈ R := fun e =>
    sub_mem (pow_mem hA _) (pow_mem hA' _)
  have hne : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h => by
    have h4 : (A : ℂ) ^ 4 = 1 := by
      rw [show 4 = 2 + 2 from rfl, pow_add]
      nth_rw 2 [sub_eq_zero.1 h]
      rw [← mul_pow, Units.mul_inv, one_pow]
    have := Nat.le_of_dvd (by norm_num) (hord.dvd_of_pow_eq_one 4 h4)
    omega
  have hmul : ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * qInt (A ^ 2) (d : ℤ) =
      (A : ℂ) ^ (2 * d) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * d) := by
    have h := sub_inv_mul_qNat (A ^ 2 : ℂˣ) d
    rw [← qInt_natCast] at h
    simp only [Units.val_pow_eq_pow_val, zpow_natCast, zpow_neg, ← pow_mul] at h
    simpa [inv_pow] using h
  have h2 : ¬ 2 * m + 1 ∣ 2 := fun h => by
    have := Nat.le_of_dvd two_pos h
    omega
  have hd2 : ¬ 2 * m + 1 ∣ 2 * d := fun h => Nat.not_dvd_of_pos_of_lt hd0 hd
    ((Nat.coprime_two_right.2 ⟨m, rfl⟩).dvd_of_dvd_mul_left h)
  have hq : qInt (A ^ 2) (d : ℤ) = ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ *
      ((A : ℂ) ^ (2 * d) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * d)) := by
    rw [← hmul, inv_mul_cancel_left₀ hne]
  rw [hq, mul_inv, inv_inv]
  exact ⟨mul_mem (hR 2 h2) (hsub _), mul_mem (hsub _) (hR _ hd2)⟩

/-- The value of the product over the loop values at the loop value is a unit of the subring. -/
theorem eval_prod_loopEigen_mem (hA : (A : ℂ) ∈ R) (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R)
    (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R) {N : ℕ}
    (hN : N + 2 < 2 * m + 1) :
    ((∏ k ∈ Finset.Icc 1 N, (X - C (loopEigen A k))).eval
        (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))) ∈ R ∧
      ((∏ k ∈ Finset.Icc 1 N, (X - C (loopEigen A k))).eval
        (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)))⁻¹ ∈ R := by
  have hk : ∀ k, (X - C (loopEigen A k)).eval (-((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) =
      ((A : ℂ) ^ k - ((A⁻¹ : ℂˣ) : ℂ) ^ k) *
        ((A : ℂ) ^ (k + 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ (k + 2)) := fun k => by
    rw [eval_sub, eval_X, eval_C, loopEigen]
    have h : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := A.mul_inv
    have hP : (A : ℂ) ^ k * ((A⁻¹ : ℂˣ) : ℂ) ^ k = 1 := by rw [← mul_pow, h, one_pow]
    linear_combination ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * hP
  rw [eval_prod, Finset.prod_congr rfl fun k _ => hk k, ← Finset.prod_inv_distrib]
  have hsub : ∀ e : ℕ, (A : ℂ) ^ e - ((A⁻¹ : ℂˣ) : ℂ) ^ e ∈ R := fun e =>
    sub_mem (pow_mem hA _) (pow_mem hA' _)
  refine ⟨Subring.prod_mem _ fun k _ => mul_mem (hsub _) (hsub _),
    Subring.prod_mem _ fun k hk => ?_⟩
  rw [Finset.mem_Icc] at hk
  rw [mul_inv]
  exact mul_mem (hR _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    (hR _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))

/-- The vector of an integral morphism into a row of petals is a combination of links. -/
theorem mkQ_petalVector_mem_span {δ : ℂ} (a : Fin g → ℕ)
    {f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a)}
    (hf : f ∈ TL.integralHoms R δ 0 (petalSize a)) :
    (Submodule.mkQ _ (petalVector A δ a f) : bhmvStateSpace ℂ A [g]) ∈
      Submodule.span R (range (bhmvStateSpace.vector ℂ A)) := by
  induction hf using TL.integralHoms_induction with
  | diag D =>
    obtain ⟨L, hL⟩ := exists_link_petalNet a D
    rw [petalVector_diagram hL]
    exact Submodule.subset_span ⟨L, rfl⟩
  | zero => simp
  | add f f' _ _ h h' => rw [map_add, map_add]; exact add_mem h h'
  | smul c hc f _ h =>
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ (⟨c, hc⟩ : R) h

/-- An integral morphism to no points gives a probe among the combinations of brackets over the
subring. -/
theorem exists_probe_of_mem_integralHoms {N : ℕ} {δ : ℂ} {q : ℂ[X]}
    (hqR : ∀ i, q.coeff i ∈ R)
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hdet : ∀ n ≤ N, IsUnit (TL.gramMatrix δ n).det)
    (b : Fin g → ℕ) {y : TLCat.of δ (petalSize b) ⟶ TLCat.of δ 0}
    (hy : y ∈ TL.integralHoms R δ (petalSize b) 0) :
    ∃ φ ∈ Submodule.span R (bracketPairings A [g]), ∀ (a : Fin g → ℕ), (∀ j, a j + b j ≤ N) →
      (∀ j, Skein.Encircling.rootPoly A (a j + b j) ∣ q) → ∀ x : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a),
        φ (Submodule.mkQ _ (petalVector A δ a x)) =
          q.eval δ ^ g * TL.closureTrace (x ≫ TL.petalBand δ a b ≫ y) := by
  choose G hG using fun j : Fin g => exists_petalBox_chart (four_le_netHeight g) (petalCentre j)
  induction hy using TL.integralHoms_induction with
  | diag E =>
    obtain ⟨F, hF, hval⟩ := exists_probe_mem_span G hG q hqR hδ hdet b E.reflect
    refine ⟨F, hF, fun a ha hq x => ?_⟩
    induction x using TL.hom_induction with
    | h0 => simp
    | hadd x x' h h' =>
      simp only [map_add, Preadditive.add_comp, mul_add, h, h']
    | hsingle D c =>
      rw [map_smul, map_smul, map_smul, hval a ha hq D, PlanarMatching.reflect_reflect,
        Linear.smul_comp, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  | zero => exact ⟨0, zero_mem _, fun a _ _ x => by simp⟩
  | add y y' _ _ h h' =>
    obtain ⟨F, hF, hv⟩ := h
    obtain ⟨F', hF', hv'⟩ := h'
    exact ⟨F + F', add_mem hF hF', fun a ha hq x => by
      rw [LinearMap.add_apply, hv a ha hq x, hv' a ha hq x, Preadditive.comp_add, Preadditive.comp_add,
        map_add, mul_add]⟩
  | smul c hc y _ h =>
    obtain ⟨F, hF, hv⟩ := h
    refine ⟨(⟨c, hc⟩ : R) • F, Submodule.smul_mem _ _ hF, fun a ha hq x => ?_⟩
    rw [LinearMap.smul_apply, hv a ha hq x, Linear.comp_smul, Linear.comp_smul, map_smul,
      Subring.smul_def, smul_eq_mul, smul_eq_mul]
    ring

/-- **Path vectors and their probes over a subring.** -/
theorem exists_pathBasis (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hA : (A : ℂ) ∈ R) (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R)
    (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R) :
    ∃ (v : ColouredPath (2 * m - 1) m g → bhmvStateSpace ℂ A [g])
      (φ : ColouredPath (2 * m - 1) m g → bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ)
      (u : ColouredPath (2 * m - 1) m g → ℂ),
      (∀ x, v x ∈ Submodule.span R (range (bhmvStateSpace.vector ℂ A))) ∧
      (∀ x, φ x ∈ Submodule.span R (bracketPairings A [g])) ∧
      (∀ x y, φ x (v y) = if y = x then u x else 0) ∧
      ∀ x, u x ≠ 0 ∧ u x ∈ R ∧ (u x)⁻¹ ∈ R := by
  classical
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hord.pow (by omega) rfl
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := hA2.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) := ⟨_, rfl⟩
  have hδq : δ = -qInt (A ^ 2) 2 := hδ.trans (neg_qInt_sq_two A)
  have hδR : δ ∈ R := hδ ▸ neg_mem (add_mem (pow_mem hA _) (pow_mem hA' _))
  have hQ : ∀ d : ℕ, d < 2 * m + 1 → qInt (A ^ 2) d ∈ R ∧ (qInt (A ^ 2) d)⁻¹ ∈ R :=
    fun d hd => qInt_mem_of_sub_inv_mem hA hA' hord hm hR hd
  have hq : ∀ d : ℕ, 0 < d → d < 2 * m - 1 + 2 → qInt (A ^ 2) (d : ℤ) ≠ 0 := fun d h1 h2 =>
    qInt_ne_zero_of_isPrimitiveRoot_sq (m := 2 * m + 1) (by push_cast; rwa [← pow_mul]) h1
      (by omega)
  have hδ0 : δ ≠ 0 := hδq ▸ neg_ne_zero.2 (hq 2 two_pos (by omega))
  have hu : ∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj => by
    rw [show δ = ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) by rw [hδ]; simp [inv_pow]; ring]
    exact chebyshevS_ne_zero_of_isPrimitiveRoot_sq (by push_cast; rwa [neg_sq, ← pow_mul])
      (by omega : j + 1 < 2 * m + 1)
  have hG : ∀ n ≤ 2 * (2 * m - 1), IsUnit (TL.gramMatrix δ n).det := fun n hn =>
    hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)
  have htr : ∀ a : ℕ, a < m → TL.closureTrace (TL.jonesWenzl δ a).asHom ≠ 0 ∧
      TL.closureTrace (TL.jonesWenzl δ a).asHom ∈ R ∧
        (TL.closureTrace (TL.jonesWenzl δ a).asHom)⁻¹ ∈ R := fun a ha => by
    refine ⟨TL.closureTrace_jonesWenzl_ne_zero hu (by omega), ?_⟩
    rw [TL.closureTrace_jonesWenzl a fun k h1 h2 => (hu k h1 (by omega)).isUnit, hδ,
      show ((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2) = ((A ^ 2 : ℂˣ) : ℂ) + (((A ^ 2)⁻¹ : ℂˣ) : ℂ) by simp,
      chebyshevS_eval_neg_eq_qInt, mul_inv, ← inv_pow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    exact ⟨mul_mem (pow_mem (neg_mem (one_mem R)) _) (hQ (a + 1) (by omega)).1,
      mul_mem (pow_mem (neg_mem (one_mem R)) _) (hQ (a + 1) (by omega)).2⟩
  set Q : ℂ[X] := ∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (loopEigen A k))
  have hQR : ∀ i, Q.coeff i ∈ R := fun i => by
    have hmap : (∏ k ∈ Finset.Icc 1 (2 * m - 2), (X - C (⟨loopEigen A k, by
        rw [loopEigen]; exact sub_mem (neg_mem (pow_mem hA _)) (pow_mem hA' _)⟩ : R))).map
          R.subtype = Q := by
      simp [Q, Polynomial.map_prod]
    rw [← hmap, coeff_map]
    exact SetLike.coe_mem _
  have hQd := eval_prod_loopEigen_mem hA hA' hR (N := 2 * m - 2) (by omega)
  have hQ0 : Q.eval δ ^ g ≠ 0 :=
    pow_ne_zero _ (hδ ▸ eval_prod_loopEigen_ne_zero hA2 (by omega))
  let a : ColouredPath (2 * m - 1) m g → Fin g → ℕ := fun x j => (x.1.1 j : ℕ)
  have hak : ∀ x j, a x j ≤ 2 * m - 1 := fun x j => by have := (x.1.1 j).isLt; simp only [a]; omega
  let cl : ∀ x : ColouredPath (2 * m - 1) m g, TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (a x)) :=
    fun x => TL.stableClose hδ0 _
      ((TL.stableStrands δ).forkPath (A ^ 2) x.bundles x.colours (2 * g))
  have hcl : ∀ x, cl x ∈ TL.integralHoms R δ 0 (petalSize (a x)) := fun x => by
    have h := TL.forkPath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega) x.colours_zero
      fun t ht => x.truncatedCG_colours (t := t) ht
    rw [x.colours_two_mul_self, TL.sum_range_two_mul_eq_petalSize _ x.bundles_two_mul] at h
    exact TL.stableClose_mem_integralHoms hδ0 h
  have hy : ∀ x : ColouredPath (2 * m - 1) m g,
      ∃ y ∈ TL.integralHoms R δ (petalSize (a x)) 0,
        TL.stableOf y = (TL.stableStrands δ).mergePath (A ^ 2) x.bundles x.colours (2 * g) := by
    intro x
    have h := TL.mergePath_mem_stableIntegralHoms hδR hQ (k := 2 * m - 1) (by omega) x.colours_zero
      fun t ht => x.truncatedCG_colours (t := t) ht
    rw [x.colours_two_mul_self, TL.sum_range_two_mul_eq_petalSize _ x.bundles_two_mul] at h
    exact h
  choose y hyR hy using hy
  choose e heR he using fun x : ColouredPath (2 * m - 1) m g =>
    TL.stableOf_petalIdem_mem_stableIntegralHoms hδR hQ hδq (a x) fun j => by
      have := (x.1.1 j).isLt; simp only [a]; omega
  choose φ hφ hval using fun x : ColouredPath (2 * m - 1) m g =>
    exists_probe_of_mem_integralHoms (g := g) (N := 2 * m - 2) hQR hδ (fun n hn => hG n (by omega)) (a x)
      (TL.comp_mem_integralHoms hδR (heR x) (hyR x))
  have htrace : ∀ x z : ColouredPath (2 * m - 1) m g,
      φ x (Submodule.mkQ _ (petalVector A δ (a z) (cl z))) = if h : a z = a x then
        Q.eval δ ^ g * ((∏ j, (TL.closureTrace (TL.jonesWenzl δ (a z j)).asHom)⁻¹) *
          TL.closureTrace (cl z ≫ eqToHom (TL.of_congr (congrArg petalSize h)) ≫ y x)) else 0 := by
    intro x z
    rw [hval x (a z) (fun j => by
      have := (x.1.1 j).isLt; have := (z.1.1 j).isLt; simp only [a]; omega)
      (fun j => rootPoly_dvd A (by
        have := (x.1.1 j).isLt; have := (z.1.1 j).isLt; simp only [a]; omega)) (cl z)]
    have hfix : cl z ≫ TL.petalIdem δ (a z) = cl z :=
      TL.stableClose_forkPath_comp_petalIdem hδq hq hδ0 z.bundles_two_mul z.colours_zero
        fun t ht => z.truncatedCG_colours ht
    have he' : ∀ f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize (a x)),
        f ≫ e x = f ≫ TL.petalIdem δ (a x) := fun f => by
      rw [← TL.stableClose_stableOf hδ0 (f ≫ e x),
        ← TL.stableClose_stableOf hδ0 (f ≫ TL.petalIdem _ _),
        ← TL.stableOf_mul, ← TL.stableOf_mul]
      exact congrArg (fun s => TL.stableClose hδ0 _ (s * TL.stableOf f)) (he x)
    rw [← Category.assoc, ← Category.assoc, he']
    conv_lhs => rw [← hfix]
    rw [show ((cl z ≫ TL.petalIdem δ (a z)) ≫ TL.petalBand δ (a z) (a x)) ≫
        TL.petalIdem δ (a x) = cl z ≫ (TL.petalIdem δ (a z) ≫ TL.petalBand δ (a z) (a x) ≫
          TL.petalIdem δ (a x)) by simp only [Category.assoc],
      TL.petalIdem_comp_petalBand_comp hu (hak z) (hak x) hG]
    split_ifs with h
    · simp only [Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul, ← Category.assoc, hfix]
    · simp
  have hone : ∀ (x z : ColouredPath (2 * m - 1) m g) (h : a z = a x),
      ∃ c : ℂ, TL.closureTrace (cl z ≫ eqToHom (TL.of_congr (congrArg petalSize h)) ≫ y x) = c ∧
        (z ≠ x → c = 0) ∧ (z = x → c ≠ 0 ∧ c ∈ R ∧ c⁻¹ ∈ R) := by
    rintro ⟨⟨b, p'⟩, hp'⟩ ⟨⟨b', p⟩, hp⟩ h
    obtain rfl : b' = b := funext fun j => Fin.ext (congrFun h j)
    set x : ColouredPath (2 * m - 1) m g := ⟨(b', p'), hp'⟩
    set z : ColouredPath (2 * m - 1) m g := ⟨(b', p), hp⟩
    have hcomp : cl z ≫ eqToHom (TL.of_congr (congrArg petalSize h)) ≫ y x =
        TL.stableClose hδ0 0 ((TL.stableStrands δ).mergePath (A ^ 2) x.bundles x.colours (2 * g) *
          (TL.stableStrands δ).forkPath (A ^ 2) x.bundles z.colours (2 * g)) := by
      rw [eqToHom_refl, Category.id_comp, ← hy x, TL.stableClose_stableOf_mul]
      rfl
    have h1 : TL.closureTrace (TL.stableClose hδ0 0 (1 : TL.StableTangle δ)) = 1 := by
      rw [← TL.stableOf_id 0, TL.stableClose_stableOf, TL.closureTrace_id, pow_zero]
    obtain ⟨c, hc, hiff⟩ := TL.exists_mergePath_mul_forkPath hδq hq z.colours_zero x.colours_zero
      (b := x.bundles) (fun t ht => z.truncatedCG_colours (t := t) ht)
      fun t ht => x.truncatedCG_colours (t := t) ht
    refine ⟨c, ?_, fun hne => by_contra fun h0 => hne ?_, fun e => ?_⟩
    · rw [hcomp, hc, z.colours_two_mul_self, StrandShift.projection_zero, map_smul, map_smul, h1,
        smul_eq_mul, mul_one]
    · refine Subtype.ext (Prod.ext rfl (funext fun t => Fin.ext ?_))
      simpa [ColouredPath.colours, x, z, t.isLt] using hiff.1 h0 t (by omega)
    · obtain ⟨u, hu', hu0, huR, huR'⟩ := TL.exists_mergePath_mul_forkPath_self (R := R) (δ := δ) hQ
        hδq hq (le_of_eq (by omega)) x.colours_zero fun t ht => x.truncatedCG_colours (t := t) ht
      have hcu : c = u := by
        rw [show z = x from e] at hc
        have := congrArg (fun s => TL.closureTrace (TL.stableClose hδ0 0 s)) (hc.symm.trans hu')
        simpa [x.colours_two_mul_self, StrandShift.projection_zero, h1] using this
      exact hcu ▸ ⟨hu0, huR, huR'⟩
  choose c hc hcne hceq using hone
  refine ⟨fun x => Submodule.mkQ _ (petalVector A δ (a x) (cl x)), φ, fun x =>
    Q.eval δ ^ g * ((∏ j, (TL.closureTrace (TL.jonesWenzl δ (a x j)).asHom)⁻¹) * c x x rfl),
    fun x => mkQ_petalVector_mem_span _ (hcl x), hφ, fun x z => ?_, fun x => ?_⟩
  · rw [htrace]
    split_ifs with h h' h'
    · subst h'
      rw [hc]
    · rw [hc x z h, hcne x z h h', mul_zero, mul_zero]
    · exact absurd (congrArg a h') h
    · rfl
  · obtain ⟨h0, hcR, hcR'⟩ := hceq x x rfl rfl
    have hlt := fun j => htr (a x j) (x.1.1 j).isLt
    refine ⟨mul_ne_zero hQ0 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ =>
      inv_ne_zero (hlt j).1) h0), mul_mem (pow_mem (hδ ▸ hQd.1) _) (mul_mem
      (Subring.prod_mem _ fun j _ => (hlt j).2.2) hcR), ?_⟩
    rw [mul_inv, mul_inv, ← inv_pow, ← Finset.prod_inv_distrib]
    exact mul_mem (pow_mem (hδ ▸ hQd.2) _) (mul_mem
      (Subring.prod_mem _ fun j _ => by rw [inv_inv]; exact (hlt j).2.1) hcR')

/-- **The span of the links over the subring is free on path vectors.** -/
theorem exists_pathBasis_span_eq (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hA : (A : ℂ) ∈ R) (hA' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R)
    (hR : ∀ d : ℕ, ¬ 2 * m + 1 ∣ d → ((A : ℂ) ^ d - ((A⁻¹ : ℂˣ) : ℂ) ^ d)⁻¹ ∈ R) :
    ∃ b : Basis (ColouredPath (2 * m - 1) m g) ℂ (bhmvStateSpace ℂ A [g]),
      Submodule.span R (range b) = Submodule.span R (range (bhmvStateSpace.vector ℂ A)) := by
  classical
  obtain ⟨v, φ, u, hv, hφ, hdiag, hu⟩ := exists_pathBasis (g := g) hm hord hA hA' hR
  obtain ⟨hfin, hle⟩ := finrank_bhmvStateSpace_le_card_colouredPath (g := g) hm hord
  have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.2 fun c hc x => by
    have := congrArg (φ x) hc
    simpa [map_sum, hdiag, (hu x).1] using this
  have hb := Basis.coe_mk hli (hli.span_eq_top_of_card_eq_finrank'
    (le_antisymm hli.fintype_card_le_finrank hle)).ge
  set b := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank'
    (le_antisymm hli.fintype_card_le_finrank hle)).ge
  refine ⟨b, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨x, rfl⟩
    rw [hb]
    exact hv x
  · rintro _ ⟨L, rfl⟩
    rw [SetLike.mem_coe, ← b.sum_repr (bhmvStateSpace.vector ℂ A L)]
    refine Submodule.sum_mem _ fun x _ => ?_
    suffices h : b.repr (bhmvStateSpace.vector ℂ A L) x ∈ R from
      Submodule.smul_mem _ (⟨_, h⟩ : R) (Submodule.subset_span ⟨x, rfl⟩)
    have hx : b.repr (bhmvStateSpace.vector ℂ A L) x =
        φ x (bhmvStateSpace.vector ℂ A L) * (u x)⁻¹ := by
      conv_rhs => rw [← b.sum_repr (bhmvStateSpace.vector ℂ A L)]
      simp [map_sum, hb, hdiag, (hu x).1]
    rw [hx]
    exact mul_mem (apply_vector_mem_of_mem_span_bracket hA hA' (hφ x) L) (hu x).2.2

end BHMVPlanar

end Canon

end
