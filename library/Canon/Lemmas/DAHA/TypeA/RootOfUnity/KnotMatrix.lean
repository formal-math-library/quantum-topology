/-
The invariants of torus knots by the matrices of SU(N).
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ChargeMap
import Canon.Lemmas.FurtherTheory.TorusWordValue
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Representation
import Mathlib.Algebra.Group.Pi.Units

/-!
# Refined knot invariants by matrices

The invariant of a torus knot for `SU(N)`, defined by strings of the matrices `S` and `T`, is the
value of the double affine Hecke algebra of `GL_N` times a power of `q^(1/(2N))`.

## Main results

* `DAHA.TypeA.refinedMatrix_value`: the value of a string.
* `DAHA.TypeA.isRefinedKnotInvariant_iff`: the invariant of a torus knot.
* `DAHA.TypeA.refinedS_apply`, `DAHA.TypeA.refinedT_apply`: the matrices of the operators of `GL_N`.
-/

noncomputable section

open MvPolynomial Finset

namespace DAHA.TypeA

section Comparison

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- Up to a sign the first letter of a word may be inverted. -/
theorem exists_sign_lift (g : FreeGroup (Fin 2)) :
    ∃ ε : ℤˣ, (FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] g).1 =
      ε • (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] g).1 := by
  have hS : (ModularGroup.S⁻¹).1 = (-1 : ℤˣ) • ModularGroup.S.1 := by decide
  have hS' : ModularGroup.S.1 = (-1 : ℤˣ) • (ModularGroup.S⁻¹).1 := by decide
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp⟩
  | of i =>
    fin_cases i
    · exact ⟨-1, by
        simpa only [Fin.zero_eta, FreeGroup.lift_apply_of, Matrix.cons_val_zero] using hS⟩
    · exact ⟨1, by simp⟩
  | inv_of i _ =>
    fin_cases i
    · exact ⟨-1, by simpa only [Fin.zero_eta, map_inv, FreeGroup.lift_apply_of, inv_inv,
        Matrix.cons_val_zero] using hS'⟩
    · exact ⟨1, by simp⟩
  | mul a b ha hb =>
    obtain ⟨ε, ha⟩ := ha
    obtain ⟨ε', hb⟩ := hb
    refine ⟨ε * ε', ?_⟩
    rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ha,
      hb, smul_mul_smul_comm]

/-- The word in `σ`, `τ₋` of a string of `S`, `T` is one of the torus knot of the second column. -/
theorem isTorusKnotWord_lift {K : FreeGroup (Fin 2)} {m l : ℤ}
    (hK : ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a) :
    IsTorusKnotWord m l (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
      (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹] ((FreeGroup.of 0)⁻¹ * K))) := by
  set g := FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of (1 : Fin 2))⁻¹] ((FreeGroup.of 0)⁻¹ * K)
  have h1 : FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹] g =
      FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] ((FreeGroup.of 0)⁻¹ * K) :=
    DFunLike.congr_fun (FreeGroup.ext_hom
      ((FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹]).comp
        (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of (1 : Fin 2))⁻¹])) _ fun i => by
          fin_cases i <;> simp) _
  have h2 := FurtherTheorems.RefinedTorusKnots.lift_eq_conj_modularImage g
  rw [h1] at h2
  obtain ⟨ε, hε⟩ := exists_sign_lift K
  have h3 : modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] g) =
      FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] K * ModularGroup.S := by
    rw [← mul_left_inj ModularGroup.S⁻¹, ← mul_right_inj ModularGroup.S, ← mul_assoc, ← h2]
    simp
  have h4 : ∀ a, (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] g)).1 a 0 =
      ε * ![m, l] a := fun a => by
    rw [h3, Matrix.SpecialLinearGroup.coe_mul, hε, ← hK a, smul_mul_assoc, Matrix.smul_apply,
      Units.smul_def, smul_eq_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl ⟨by simpa using h4 0, by simpa using h4 1⟩
  · exact Or.inr ⟨by simpa using h4 0, by simpa using h4 1⟩

end Comparison

section Comparison

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}
  (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
  (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
  (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
  (hz : z ^ (n + 1) = r)

include hL hB hM hz in
open Classical in
/-- The product with the Macdonald polynomial of a colour, conjugated by `S`. -/
theorem yLaurent_chargeMap {P : Laurent ℂ n} (hP : ∀ i, simpleSwap i P = P) {d : ℤ}
    (hd : ∀ a, P.coeff a ≠ 0 → ∑ j, a j = d) {D : Module.End ℂ (TorusSpace n r v)}
    (hD : ActsOnTorusSpace (yLaurent (invertVars P) : Algebra n (r ^ 2) v) D) {X : Matrix B B ℂ}
    (hX : ∀ i j, X i j = if i = j then valueAtWeight r v z i P else 0) (s : ℤ) (w : B → ℂ) :
    D (chargeMap r v M s w) =
      ((z ^ (2 * s * d) : ℂˣ) : ℂ) • chargeMap r v M s (X.mulVec w) := by
  suffices h : D ∘ₗ chargeMap r v M s =
      ((z ^ (2 * s * d) : ℂˣ) : ℂ) • chargeMap r v M s ∘ₗ X.mulVecLin by
    simpa using LinearMap.congr_fun h w
  refine (Pi.basisFun ℂ B).ext fun j => ?_
  have h2 : X.mulVec (Pi.single j 1) = valueAtWeight r v z j P • Pi.single j (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, hX, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h]
    · rfl
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Pi.basisFun_apply, chargeMap_single,
    Matrix.mulVecLin_apply, h2, map_smul,
    yLaurent_chargeVector hL (fun i => (hB i).1 i.2) hM hz hP hd hD, smul_smul]

variable (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n)

include hL hB hz hζ hn in
open Classical in
/-- **The matrix `S` of `SU(N)` is invertible.** -/
theorem exists_refinedSMatrix_unit : ∃ X : (Matrix B B ℂ)ˣ, ∀ i j,
    X.val i j = refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1 := by
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨F, hF⟩ := exists_fourier_unit hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
  set X : Matrix B B ℂ := Matrix.of fun i j =>
    refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1
  have hX : IsUnit X := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero X.mulVecLin).2 fun w hw => funext fun i => ?_
    have h := fourier_chargeMap hL hB hM hz hζ hn hE hF rfl (X := X) (fun _ _ => rfl) i.1.card w
    rw [show X.mulVec w = 0 from hw] at h
    simp only [map_zero, smul_zero, sum_const_zero] at h
    have h1 := (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero)
    rw [LinearMap.smul_apply, smul_eq_zero] at h1
    have h2 := h1.resolve_left (inv_ne_zero (pointWeight_rhoPoint_ne_zero (K := ℂ) hL.lt_order
      hL.isPrimitiveRoot_sq))
    refine apply_eq_zero_of_chargeMap hL hB hM ?_
    have h3 := congrArg (F⁻¹).val h2
    rwa [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_zero] at h3
  obtain ⟨X', hX'⟩ := hX
  exact ⟨X', fun i j => by rw [hX']; rfl⟩

end Comparison

section Comparison

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

/-- The scalings of the image of an element under a word. -/
theorem scaleHom_tauWord {H : ScaledAlgebra n (r ^ 2) 1 v} {p : Fin 2 → ℤ}
    (hH : ∀ x y : ℂˣ, scaleHom x y H = ((x ^ p 1 * y ^ (-p 0) : ℂˣ) : ℂ) • H)
    {g : FreeGroup (Fin 2)} {a b c d : ℤ} (hg : (modularImage g).1 = !![a, b; c, d]) (x y : ℂˣ) :
    scaleHom x y (tauWord n r v g H) =
      ((x ^ (a * p 1 - b * p 0) * y ^ (c * p 1 - d * p 0) : ℂˣ) : ℂ) • tauWord n r v g H := by
  change scaleHom x y (scalarTauWord n (r ^ 2) 1 v r g H) =
    _ • scalarTauWord n (r ^ 2) 1 v r g H
  rw [scaleHom_comp_scalarTauWord, hH, map_smul, hg]
  congr 2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  congr 2 <;> ring

/-- The endomorphism `X` of the space of the torus realises the element `H` of the degrees `p`, and
shifts the charge with `X'`. -/
structure IsChargedOperator (z : ℂˣ) (M : B → symmetricLaurent ℂ n) (p : Fin 2 → ℤ)
    (H : ScaledAlgebra n (r ^ 2) 1 v) (X : Module.End ℂ (TorusSpace n r v))
    (X' : Module.End ℂ (B → ℂ)) : Prop where
  shifts : Charge.Shifts z (chargeMap r v M) (p 0) (p 1) X X'
  acts : ActsOnTorusSpace H X
  mem : H ∈ finiteHeckeCentralizer n r v
  scale : ∀ x y : ℂˣ, scaleHom x y H = ((x ^ p 1 * y ^ (-p 0) : ℂˣ) : ℂ) • H

/-- The scalings of a homogeneous polynomial in the `X`. -/
theorem scaleHom_ofLaurent {P : Laurent ℂ n} {d : ℤ} (hd : ∀ a, P.coeff a ≠ 0 → ∑ j, a j = d)
    (x y : ℂˣ) : scaleHom x y (scaledOfLaurent P : ScaledAlgebra n (r ^ 2) 1 v) =
      ((x ^ d : ℂˣ) : ℂ) • scaledOfLaurent P := by
  have h1 : degreeScale x P = ((x ^ d : ℂˣ) : ℂ) • P := by
    ext a
    rw [coeff_degreeScale, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases ha : P.coeff a = 0
    · rw [ha, mul_zero, mul_zero]
    · rw [hd a ha]
  rw [← map_smul, ← h1]
  refine AlgHom.congr_fun (φ₁ := (scaleHom x y).comp scaledOfLaurent)
    (φ₂ := scaledOfLaurent.comp (degreeScale x).toAlgHom) (laurent_algHom_ext fun j => ?_) P
  obtain ⟨hX, -, ht⟩ := scaleHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) x y
  change scaleHom x y (scaledOfLaurent (mon (eps j))) =
    scaledOfLaurent (degreeScale x (mon (eps j)))
  rw [degreeScale_mon_eps, map_smul, ofLaurent_mon_eps]
  have h2 : Units.map ((scaleHom x y : ScaledAlgebra n (r ^ 2) 1 v →ₐ[ℂ] _) :
      ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) (DAHA.TypeA.x (j : ℕ)) =
        scalar _ x * DAHA.TypeA.x (j : ℕ) := by
    rw [DAHA.TypeA.x, Words.map_lift, hX, show (_ ∘ tUnit) = _ from funext ht,
      Words.lift_central_mul (scalar_central x)]
  exact (congrArg Units.val h2).trans (Algebra.smul_def _ _).symm

/-- A multiple of an element acts by the multiple. -/
theorem actsOnTorusSpace_smul {H : ScaledAlgebra n (r ^ 2) 1 v}
    {A : Module.End ℂ (TorusSpace n r v)} (hA : ActsOnTorusSpace H A) (c : ℂ) :
    ActsOnTorusSpace (c • H) (c • A) := fun f => by
  obtain ⟨g, hg, hAf⟩ := hA f
  exact ⟨c • g, by simp [hg], by rw [LinearMap.smul_apply, hAf, Submodule.Quotient.mk_smul]⟩

section Letters

variable {S T : (Module.End ℂ (TorusSpace n r v))ˣ} {S' T' : (Module.End ℂ (B → ℂ))ˣ} {L : ℕ}
  {c : ℂ} {D : ℂˣ} (hL : IsRefinedLevel n k β r v) (hc : c ≠ 0) (hz : IsPrimitiveRoot (z ^ 2) L)
  (hL0 : (L : ℂ) ≠ 0) (hU : ∀ s : ℤ, chargeMap r v M (s + L) = chargeMap r v M s)
  (hS : ∀ (s : ℤ) w, c • S.val (chargeMap r v M s w) =
    ∑ i ∈ range L, ((z ^ (2 * i * s) : ℂˣ) : ℂ) • chargeMap r v M i (S'.val w))
  (hT : ∀ (s : ℤ) w, T.val (chargeMap r v M s w) =
    ((z ^ s ^ 2 * D ^ (-s) : ℂˣ) : ℂ) • chargeMap r v M s (T'.val w))
  (hSact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
    ActsOnTorusSpace (tauWord n r v sigmaWord H) (S.val * A * (S⁻¹).val))
  (hTact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace (scaleHom D⁻¹ 1 H) A →
    ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T⁻¹).val * A * T.val))
  {p : Fin 2 → ℤ} {H : ScaledAlgebra n (r ^ 2) 1 v} {X : Module.End ℂ (TorusSpace n r v)}
  {X' : Module.End ℂ (B → ℂ)} (h : IsChargedOperator z M p H X X')

include h hz hL0 hU hS hSact in
/-- Conjugation by `S`. -/
theorem IsChargedOperator.conj_S : IsChargedOperator z M ![p 1, -p 0] (tauWord n r v sigmaWord H)
    (S.val * X * (S⁻¹).val) (S'.val * X' * (S'⁻¹).val) where
  shifts := h.shifts.conj_S hz hL0 hU hS
  acts := hSact H h.mem X h.acts
  mem := tauWord_mem_finiteHeckeCentralizer _ h.mem
  scale x y := by
    have hg : (modularImage sigmaWord).1 = !![0, 1; -1, 0] := by
      rw [show modularImage sigmaWord = upperLetter * (lowerLetter⁻¹ * upperLetter) by
        simp [sigmaWord, modularImage, mul_assoc]]
      decide
    simpa using scaleHom_tauWord h.scale hg x y

include h hTact hT in
/-- Conjugation by the inverse of `T`. -/
theorem IsChargedOperator.conj_T_inv : IsChargedOperator z M ![p 0 - p 1, p 1]
    (tauWord n r v (FreeGroup.of 1) H) (((D ^ (-p 1) : ℂˣ) : ℂ) • ((T⁻¹).val * X * T.val))
      ((T'⁻¹).val * X' * T'.val) where
  shifts := h.shifts.conj_T_inv hT
  acts := by
    have h1 := hTact H h.mem (((D ^ (-p 1) : ℂˣ) : ℂ) • X) (by
      rw [h.scale, one_zpow, mul_one, inv_zpow']
      exact actsOnTorusSpace_smul h.acts _)
    rwa [mul_smul_comm, smul_mul_assoc] at h1
  mem := tauWord_mem_finiteHeckeCentralizer _ h.mem
  scale x y := by
    have hg : (modularImage (FreeGroup.of 1)).1 = !![1, 0; 1, 1] := by
      simp [modularImage, lowerLetter]
    simpa using scaleHom_tauWord h.scale hg x y

/-- A word undoes its inverse. -/
theorem tauWord_tauWord_inv (g : FreeGroup (Fin 2)) (H : ScaledAlgebra n (r ^ 2) 1 v) :
    tauWord n r v g (tauWord n r v g⁻¹ H) = H := by
  rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]

include hL in
/-- The images of an element that commutes with the `T_i` act on the space of the torus. -/
theorem exists_actsOnTorusSpace_tauWord (g : FreeGroup (Fin 2))
    (hH : H ∈ finiteHeckeCentralizer n r v) : ∃ A, ActsOnTorusSpace (tauWord n r v g H) A := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  exact exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
    (tauWord_mem_finiteHeckeCentralizer g hH)

include h hL hc hz hU hS hSact in
/-- Conjugation by the inverse of `S`. -/
theorem IsChargedOperator.conj_S_inv :
    IsChargedOperator z M ![-p 1, p 0] (tauWord n r v sigmaWord⁻¹ H)
      ((S⁻¹).val * X * S.val) ((S'⁻¹).val * X' * S'.val) where
  shifts := h.shifts.conj_S_inv hc hz hU hS
  acts := by
    obtain ⟨A, hA⟩ := exists_actsOnTorusSpace_tauWord hL sigmaWord⁻¹ h.mem
    have h1 := hSact _ (tauWord_mem_finiteHeckeCentralizer _ h.mem) A hA
    rw [tauWord_tauWord_inv] at h1
    rwa [actsOnTorusSpace_unique h.acts h1, mul_assoc, mul_assoc, mul_assoc, Units.inv_mul, mul_one,
      Units.inv_mul_cancel_left]
  mem := tauWord_mem_finiteHeckeCentralizer _ h.mem
  scale x y := by
    have hg : (modularImage sigmaWord⁻¹).1 = !![0, -1; 1, 0] := by
      rw [show modularImage sigmaWord⁻¹ = upperLetter⁻¹ * (lowerLetter * upperLetter⁻¹) by
        simp [sigmaWord, modularImage]]
      decide
    simpa using scaleHom_tauWord h.scale hg x y

include h hL hTact hT in
/-- Conjugation by `T`. -/
theorem IsChargedOperator.conj_T : IsChargedOperator z M ![p 0 + p 1, p 1]
    (tauWord n r v (FreeGroup.of 1)⁻¹ H) (((D ^ p 1 : ℂˣ) : ℂ) • (T.val * X * (T⁻¹).val))
      (T'.val * X' * (T'⁻¹).val) := by
  have hs (x y : ℂˣ) : scaleHom x y (tauWord n r v (FreeGroup.of 1)⁻¹ H) =
      ((x ^ p 1 * y ^ (-(p 0 + p 1)) : ℂˣ) : ℂ) • tauWord n r v (FreeGroup.of 1)⁻¹ H := by
    have hg : (modularImage (FreeGroup.of 1)⁻¹).1 = !![1, 0; -1, 1] := by
      rw [map_inv, modularImage, FreeGroup.lift_apply_of]
      decide
    convert scaleHom_tauWord h.scale hg x y using 3
    congr 2 <;> ring
  refine ⟨h.shifts.conj_T hT, ?_, tauWord_mem_finiteHeckeCentralizer _ h.mem, hs⟩
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace_tauWord hL (FreeGroup.of 1)⁻¹ h.mem
  have h1 := hTact _ (tauWord_mem_finiteHeckeCentralizer _ h.mem) (((D ^ (-p 1) : ℂˣ) : ℂ) • A) (by
    rw [hs, one_zpow, mul_one, inv_zpow']
    exact actsOnTorusSpace_smul hA _)
  rw [tauWord_tauWord_inv] at h1
  rw [actsOnTorusSpace_unique h.acts h1]
  convert hA using 1
  simp [mul_assoc, smul_smul, mul_inv_cancel₀ (zpow_ne_zero (p 1) D.ne_zero)]

omit h in
include hL hc hz hL0 hU hS hT hSact hTact in
/-- **Words in `S` and `T` carry charged operators to charged operators**, up to scalars. -/
theorem IsChargedOperator.exists_word (w : FreeGroup (Fin 2)) :
    ∀ (p : Fin 2 → ℤ) (H : ScaledAlgebra n (r ^ 2) 1 v) X X', IsChargedOperator z M p H X X' →
      ∃ (e : ℤˣ) (p' : Fin 2 → ℤ) (X₁ : Module.End ℂ (TorusSpace n r v)),
        p' = e • (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] w).1.mulVec p ∧
        IsChargedOperator z M p'
          (tauWord n r v (FreeGroup.lift ![sigmaWord, (FreeGroup.of 1)⁻¹] w) H) X₁
          ((FreeGroup.lift ![S', T'] w).val * X' * ((FreeGroup.lift ![S', T'] w)⁻¹).val) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact fun p H X X' h => ⟨1, p, X, by simp, by simpa using h⟩
  | of i =>
    intro p H X X' h
    fin_cases i
    · refine ⟨-1, _, _, ?_, by simpa using h.conj_S hz hL0 hU hS hSact⟩
      ext i; fin_cases i <;> simp [ModularGroup.S, dotProduct, Fin.sum_univ_two]
    · refine ⟨1, _, _, ?_, by simpa using h.conj_T hL hT hTact⟩
      ext i; fin_cases i <;> simp [ModularGroup.T, dotProduct, Fin.sum_univ_two]
  | inv_of i _ =>
    intro p H X X' h
    fin_cases i
    · refine ⟨-1, _, _, ?_, by simpa using h.conj_S_inv hL hc hz hU hS hSact⟩
      rw [map_inv, FreeGroup.lift_apply_of]
      change _ = (-1 : ℤˣ) • (ModularGroup.S⁻¹).1.mulVec p
      rw [show (ModularGroup.S⁻¹).1 = !![0, 1; -1, 0] by decide]
      ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
    · refine ⟨1, _, _, ?_, by simpa using h.conj_T_inv hT hTact⟩
      rw [map_inv, FreeGroup.lift_apply_of]
      change _ = (1 : ℤˣ) • (ModularGroup.T⁻¹).1.mulVec p
      rw [show (ModularGroup.T⁻¹).1 = !![1, -1; 0, 1] by decide]
      ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  | mul g₁ g₂ h₁ h₂ =>
    intro p H X X' h
    obtain ⟨ε₂, p₂, X₂, hp₂, h'⟩ := h₂ p H X X' h
    obtain ⟨ε₁, p₁, X₁, hp₁, h''⟩ := h₁ p₂ _ _ _ h'
    refine ⟨ε₁ * ε₂, p₁, X₁, ?_, by simpa [mul_assoc] using h''⟩
    rw [hp₁, hp₂, map_mul, Units.smul_def, Units.smul_def, Units.smul_def, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, smul_smul, ← Units.val_mul]
    rfl

end Letters

section Matrices

variable (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
  (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
  (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (hz : z ^ (n + 1) = r)
  (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n)

open Classical in
include hL hB hM hz hζ hn in
/-- **The matrices of `SU(N)` and the operators of `GL_N`**: both `S` and `T` are joined by the
vectors of a charge. -/
theorem exists_torus_matrices {S T : (Matrix B B ℂ)ˣ}
    (hS : ∀ i j, S.val i j =
      refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1)
    (hT : T.val = refinedTMatrix hM (Or.inr hz) 1) :
    ∃ S₁ T₁ : (Module.End ℂ (TorusSpace n r v))ˣ,
      (∀ (s : ℤ) w, ((n + 1 : ℕ) : ℂ) • S₁.val (chargeMap r v M s w) =
        ∑ i ∈ range ((n + 1) * (k + β * (n + 1))), ((z ^ (2 * i * s) : ℂˣ) : ℂ) •
          chargeMap r v M i (S.val.mulVec w)) ∧
      (∀ (s : ℤ) w, T₁.val (chargeMap r v M s w) =
        ((z ^ s ^ 2 * (r ^ (k + β)) ^ (-s) : ℂˣ) : ℂ) • chargeMap r v M s (T.val.mulVec w)) ∧
      (∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
        ActsOnTorusSpace (tauWord n r v sigmaWord H) (S₁.val * A * (S₁⁻¹).val)) ∧
      ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A,
        ActsOnTorusSpace (scaleHom (r ^ (k + β))⁻¹ 1 H) A →
          ActsOnTorusSpace (tauWord n r v (FreeGroup.of 1) H) ((T₁⁻¹).val * A * T₁.val) := by
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨F, W, S₁, T₁, hF, hW, hS₁, hT₁, hact⟩ := exists_torus_units hL hE
  refine ⟨S₁, T₁, fun s w => fourier_chargeMap hL hB hM hz hζ hn hE hF hS₁ hS s w, fun s w => ?_,
    fun H hH A => (hact H hH A).1, fun H hH A => (hact H hH A).2⟩
  rw [hT]
  exact twist_chargeMap hL hB hM hz hE hW hT₁ s w

open Classical in
include hL hB hM hz hζ in
/-- The product with a homogeneous symmetric polynomial is a charged operator. -/
theorem exists_isChargedOperator {S : (Matrix B B ℂ)ˣ} {S₁ : (Module.End ℂ (TorusSpace n r v))ˣ}
    (hS : ∀ (s : ℤ) w, ((n + 1 : ℕ) : ℂ) • S₁.val (chargeMap r v M s w) =
      ∑ i ∈ range ((n + 1) * (k + β * (n + 1))), ((z ^ (2 * i * s) : ℂˣ) : ℂ) •
        chargeMap r v M i (S.val.mulVec w))
    (hact : ∀ H ∈ finiteHeckeCentralizer n r v, ∀ A, ActsOnTorusSpace H A →
      ActsOnTorusSpace (tauWord n r v sigmaWord H) (S₁.val * A * (S₁⁻¹).val))
    {P : Laurent ℂ n} (hP : ∀ i, simpleSwap i P = P) {d : ℤ}
    (hd : ∀ a, P.coeff a ≠ 0 → ∑ j, a j = d) {O : Matrix B B ℂ}
    (hO : ∀ i j, (S.val * O) i j = valueAtWeight r v z i P * S.val i j) :
    ∃ A : Module.End ℂ (TorusSpace n r v),
      IsChargedOperator z M ![0, d] (ofLaurent P : Algebra n (r ^ 2) v) A
        (Matrix.toLinAlgEquiv' O) := by
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  have hC : scaledOfLaurent P ∈ finiteHeckeCentralizer n r v :=
    ofLaurent_mem_finiteHeckeCentralizer (mem_symmetricLaurent.2 hP)
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq
    hL.sq_root hE hC
  have hD := hact _ hC A hA
  rw [tauWord_eq_scalarTauWord, scalarTauWord_sigma_ofLaurent (by rw [mul_one, sq])] at hD
  set φ : Matrix B B ℂ →* Module.End ℂ (B → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix B B ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom
  have hdiag : ∀ i j, (S.val * O * (S⁻¹).val) i j =
      if i = j then valueAtWeight r v z i P else 0 := by
    have h : S.val * O = Matrix.diagonal (fun i : B => valueAtWeight r v z i P) * S.val := by
      ext i j
      rw [hO, Matrix.diagonal_mul]
    intro i j
    rw [h, Units.mul_inv_cancel_right, Matrix.diagonal_apply]
  have hφa : ∀ X w, φ X w = X.mulVec w := fun X w => rfl
  have hshift : Charge.Shifts z (chargeMap r v M) d 0 (S₁.val * A * (S₁⁻¹).val)
      ((Units.map φ S).val * φ O * ((Units.map φ S)⁻¹).val) := fun s w => by
    rw [yLaurent_chargeMap hL hB hM hz hP hd hD hdiag s w, mul_right_comm, mul_zero, add_zero,
      add_zero, ← map_inv, Units.coe_map, Units.coe_map, ← map_mul, ← map_mul, hφa]
  have hSrel : ∀ (s : ℤ) w, ((n + 1 : ℕ) : ℂ) • S₁.val (chargeMap r v M s w) =
      ∑ i ∈ range ((n + 1) * (k + β * (n + 1))), ((z ^ (2 * i * s) : ℂˣ) : ℂ) •
        chargeMap r v M i ((Units.map φ S).val w) := fun s w => hS s w
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hU := chargeMap_add hL hB hM
  have hshift' : Charge.Shifts z (chargeMap r v M) 0 d A (φ O) := by
    have h := hshift.conj_S_inv hn0 hζ hU hSrel
    rw [neg_zero] at h
    convert h using 1 <;> simp only [mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, mul_one]
  exact ⟨A, hshift', hA, hC, fun x y => by simpa using scaleHom_ofLaurent hd x y⟩

open Classical in
include hL hB hM hz hζ hn in
/-- **The knot operators of the two theories**: that of `SU(N)` shifts the charge. -/
theorem exists_shifts_knotOperator {P : Laurent ℂ n} (hP : ∀ i, simpleSwap i P = P) {d : ℤ}
    (hd : ∀ a, P.coeff a ≠ 0 → ∑ j, a j = d) {S T : (Matrix B B ℂ)ˣ} {O : Matrix B B ℂ}
    (hS : ∀ i j, S.val i j =
      refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1)
    (hT : T.val = refinedTMatrix hM (Or.inr hz) 1)
    (hO : ∀ i j, (S.val * O) i j = valueAtWeight r v z i P * S.val i j) (w : FreeGroup (Fin 2)) :
    ∃ (e : ℤˣ) (p : Fin 2 → ℤ) (X : Module.End ℂ (TorusSpace n r v)),
      p = e • (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] w).1.mulVec ![0, d] ∧
      Charge.Shifts z (chargeMap r v M) (p 0) (p 1) X ((FreeGroup.lift ![S, T] w).val * O *
        ((FreeGroup.lift ![S, T] w)⁻¹).val).mulVecLin ∧
      ActsOnTorusSpace (tauWord n r v (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
        (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹] w)) (ofLaurent P)) X := by
  obtain ⟨S₁, T₁, hS₁, hT₁, hSact, hTact⟩ := exists_torus_matrices hL hB hM hz hζ hn hS hT
  obtain ⟨A, hA⟩ := exists_isChargedOperator hL hB hM hz hζ hS₁ hSact hP hd hO
  set φ : Matrix B B ℂ →* Module.End ℂ (B → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix B B ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom
  have hSrel : ∀ (s : ℤ) w, ((n + 1 : ℕ) : ℂ) • S₁.val (chargeMap r v M s w) =
      ∑ i ∈ range ((n + 1) * (k + β * (n + 1))), ((z ^ (2 * i * s) : ℂˣ) : ℂ) •
        chargeMap r v M i ((Units.map φ S).val w) := fun s w => hS₁ s w
  have hTrel : ∀ (s : ℤ) w, T₁.val (chargeMap r v M s w) =
      ((z ^ s ^ 2 * (r ^ (k + β)) ^ (-s) : ℂˣ) : ℂ) •
        chargeMap r v M s ((Units.map φ T).val w) := fun s w => hT₁ s w
  have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
  have hL0 : (((n + 1) * (k + β * (n + 1)) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero n.succ_ne_zero (NeZero.ne _))
  obtain ⟨e, p, X, hp, hX⟩ := IsChargedOperator.exists_word hL hn0 hζ hL0 (chargeMap_add hL hB hM)
    hSrel hTrel hSact hTact w ![0, d] _ A (φ O) hA
  have hlift : FreeGroup.lift ![Units.map φ S, Units.map φ T] w =
      Units.map φ (FreeGroup.lift ![S, T] w) :=
    DFunLike.congr_fun (FreeGroup.ext_hom _
      ((Units.map φ).comp (FreeGroup.lift ![S, T])) fun i => by
      fin_cases i <;> simp) w
  rw [hlift, ← map_inv (Units.map φ), Units.coe_map, Units.coe_map, ← map_mul, ← map_mul] at hX
  have hlift₁ : FreeGroup.lift ![sigmaWord, FreeGroup.of 1]
      (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of (1 : Fin 2))⁻¹] w) =
        FreeGroup.lift ![sigmaWord, (FreeGroup.of 1)⁻¹] w :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ![sigmaWord, FreeGroup.of 1]).comp
      (FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of (1 : Fin 2))⁻¹])) _ fun i => by
        fin_cases i <;> simp) w
  exact ⟨e, p, X, hp, hX.shifts, hlift₁ ▸ hX.acts⟩

end Matrices

/-- The polynomial and the norm of the vacuum. -/
theorem vacuum_eq_one (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) {o : B} (ho : o.1 = ⊥) :
    (M o : Laurent ℂ n) = 1 ∧ macdonaldNormRatio n β (r ^ 2) o.1 = (1 : ℂ) := by
  have hB' := fun i : B => (hB i).1 i.2
  have hco : o.1.card = 0 := by rw [ho]; rfl
  have hMo : (M o : Laurent ℂ n) = 1 := by
    obtain ⟨Q, hQ, -, h1, -⟩ := exists_isMacdonaldSpecialization hL
      ((hB' o).1.trans n.le_succ) ((hB' o).2.trans (Nat.le_add_left _ _))
    rw [(hM o).unique hQ, h1 ho]
  have hpt : chargePoint n (k + β * (n + 1)) β o.1 0 = rhoPoint n (k + β * (n + 1)) β :=
    funext fun j => by
      rw [chargePoint, hco]
      simp [partitionPoint, rhoPoint, ho, rowLen_bot]
  have h := setWeight_eq_of_hasCharge hL hB' hM (i := o) (s := 0) ⟨by simp [hco], rfl⟩
  have hc := pointWeight_rhoPoint_ne_zero (K := ℂ) hL.lt_order hL.isPrimitiveRoot_sq
  rw [hpt, setWeight_rhoPoint hL.beta_pos hL.lt_order, hMo, map_one, one_pow] at h
  have h1 := mul_left_cancel₀ hc ((mul_one _).trans h)
  rw [eq_comm, one_div, inv_eq_one] at h1
  exact ⟨hMo, h1⟩

/-- The value of a knot operator at the vacuum through its matrix for `SU(N)`. -/
theorem evaluation_eq_of_shifts (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) {o : B} (ho : o.1 = ⊥)
    {a b : ℤ} {X : Module.End ℂ (TorusSpace n r v)} {Y : Matrix B B ℂ}
    (hX : Charge.Shifts z (chargeMap r v M) a b X Y.mulVecLin) {ε : TorusSpace n r v →ₗ[ℂ] ℂ}
    (hε : ∀ f : symmetricLaurent ℂ n, ε (Submodule.Quotient.mk f) = evalRho v (f : Laurent ℂ n)) :
    ε (X (Submodule.Quotient.mk 1)) =
      ((z ^ (a * b) : ℂˣ) : ℂ) * ∑ i, evalRho v (M i : Laurent ℂ n) * Y i o := by
  classical
  obtain ⟨hMo, -⟩ := vacuum_eq_one hL hB hM ho
  have hco : o.1.card = 0 := by rw [ho]; rfl
  have hvac : chargeVector r v M o 0 = Submodule.Quotient.mk 1 := by
    rw [chargeVector, hco, Nat.cast_zero, sub_zero, if_pos (dvd_zero _), Int.zero_ediv]
    refine congrArg _ (Subtype.ext ?_)
    rw [Subalgebra.coe_mul, hMo, mul_one, coe_fullPower]
    exact mon_zero
  have hy : Y.mulVecLin (Pi.single o 1) = fun i => Y i o := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  have hzero : ∀ i : B, ¬ (n + 1 : ℤ) ∣ b - i.1.card → Y i o = 0 := fun i hi => by
    have h := hX (i.1.card - b) (Pi.single o 1)
    rw [chargeMap_single, chargeVector, hco, Nat.cast_zero, sub_zero, if_neg fun h => hi (by
      rw [← neg_sub]; exact h.neg_right), map_zero, sub_add_cancel, hy, eq_comm, smul_eq_zero] at h
    exact apply_eq_zero_of_chargeMap hL hB hM (w := fun i => Y i o)
      (h.resolve_left (Units.ne_zero _))
  have h0 := congrArg ε (hX 0 (Pi.single o 1))
  rw [chargeMap_single, hvac, hy, mul_zero, zero_add, zero_add, map_smul, smul_eq_mul] at h0
  rw [h0, chargeMap, Fintype.linearCombination_apply, map_sum]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [map_smul, smul_eq_mul, mul_comm]
  by_cases hi : (n + 1 : ℤ) ∣ b - i.1.card
  · rw [chargeVector, if_pos hi, hε, Subalgebra.coe_mul, map_mul, evalRho_fullPower, one_mul]
  · rw [hzero i hi, mul_zero, mul_zero]

/-- The charge of the operator of a torus knot. -/
theorem charge_of_column {K : FreeGroup (Fin 2)} {m l : ℤ}
    (hK : ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a) {d : ℤ}
    {e : ℤˣ} {p : Fin 2 → ℤ}
    (hp : p = e • (FreeGroup.lift ![ModularGroup.S, ModularGroup.T]
      ((FreeGroup.of 0)⁻¹ * K)).1.mulVec ![0, d]) : p 0 * p 1 = -(m * l * d ^ 2) := by
  have he : (e : ℤ) * e = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hw : ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] ((FreeGroup.of 0)⁻¹ * K)).1 a 1 =
      ![l, -m] a := fun a => by
    have h0 := hK 0
    have h1 := hK 1
    rw [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.SpecialLinearGroup.coe_mul, show (ModularGroup.S⁻¹).1 = !![0, 1; -1, 0] by decide,
      Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    fin_cases a <;> simp
  have hpa : ∀ a, p a = e * (![l, -m] a * d) := fun a => by
    rw [hp, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw, Units.smul_def]
    simp
  rw [hpa, hpa]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-(m * l * d ^ 2 : ℤ)) * he

open Classical in
/-- **The values of a knot in the theory of `SU(N)`** are those of the words in `τ₊`, `τ₋`, up to a
power of `q^(1/(2N))`. -/
theorem refinedMatrix_value (hL : IsRefinedLevel n k β r v)
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
    (hz : z ^ (n + 1) = r) (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))))
    (hn : 1 ≤ n) {μ : YoungDiagram} {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v μ P)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {S T : (Matrix B B ℂ)ˣ} {O : Matrix B B ℂ}
    (hS : ∀ i j, S.val i j =
      refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1)
    (hT : T.val = refinedTMatrix hM (Or.inr hz) 1)
    (hO : ∀ i j, (S.val * O) i j = valueAtWeight r v z i P * S.val i j) {o : B} (ho : o.1 = ⊥)
    {m l : ℤ} {K : FreeGroup (Fin 2)}
    (hK : ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a)
    {g : FreeGroup (Fin 2)} (hg : IsTorusKnotWord m l g) :
    ((FreeGroup.lift ![S, T] K).val * O * ((FreeGroup.lift ![S, T] K)⁻¹).val * S.val) o o /
        S.val o o =
      ((z ^ (m * l * μ.card ^ 2) : ℂˣ) : ℂ) *
        evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hpe := hP.isPointEigenvector hL hP.length_le hgap
  obtain ⟨ε, hε⟩ := exists_torus_evaluation hL
  obtain ⟨e, p, X, hp, hX, hactX⟩ := exists_shifts_knotOperator hL hB hM hz hζ hn hpe.1
    hP.sum_eq_card hS hT hO ((FreeGroup.of 0)⁻¹ * K)
  obtain ⟨hMo, hgo⟩ := vacuum_eq_one hL hB hM ho
  have hSo : ∀ i, S.val o i = evalRho v (M i : Laurent ℂ n) := fun i => by
    rw [hS, hgo, div_one, refinedSMatrix, Units.val_one, one_mul, hMo, map_one, one_mul, ho,
      valueAtWeight_bot (mem_symmetricLaurent.1 (M i).2)]
  have hSK : (FreeGroup.lift ![S, T] K).val * O * ((FreeGroup.lift ![S, T] K)⁻¹).val * S.val =
      S.val * ((FreeGroup.lift ![S, T] ((FreeGroup.of 0)⁻¹ * K)).val * O *
        ((FreeGroup.lift ![S, T] ((FreeGroup.of 0)⁻¹ * K))⁻¹).val) := by
    rw [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero, mul_inv_rev, inv_inv,
      Units.val_mul, Units.val_mul]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have h := evaluation_eq_of_shifts hL hB hM ho hX hε
  obtain ⟨f, hf, hXf⟩ := hactX 1
  rw [charge_of_column hK hp, hXf, hε, hf, Subalgebra.coe_one] at h
  have hval : evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) = _ :=
    (FurtherTheory.TorusWordValue.evaluation_word_eq (by rw [mul_one, sq]) hpe.1
      (isTorusKnotWord_lift hK) hg).symm.trans h
  rw [hSK, hSo o, hMo, map_one, div_one, Matrix.mul_apply, hval, ← mul_assoc, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  exact sum_congr rfl fun i _ => by rw [hSo]

end Comparison

section Invariant

/-- Every coprime pair is the second column of a word in `S` and `T`. -/
theorem exists_word_column {m l : ℤ} (h : IsCoprime m l) : ∃ K : FreeGroup (Fin 2),
    ∀ a, (FreeGroup.lift ![ModularGroup.S, ModularGroup.T] K).1 a 1 = ![m, l] a := by
  obtain ⟨a, b, hab⟩ := h
  set A : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![b, m; -a, l], by rw [Matrix.det_fin_two]; simp; linear_combination hab⟩
  have hK : A ∈ (FreeGroup.lift ![ModularGroup.S, ModularGroup.T]).range := by
    rw [FreeGroup.range_lift_eq_closure, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, ← Set.insert_eq, SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  obtain ⟨K, hK⟩ := hK
  exact ⟨K, fun a => by rw [hK]; fin_cases a <;> simp [A]⟩

variable {n k β : ℕ} {r v z : ℂˣ}

open Classical in
/-- **The data of the theory of `SU(N)` exist** at every level. -/
theorem exists_refinedMatrix_data (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n) (P : Laurent ℂ n) :
    ∃ (B : Finset YoungDiagram) (M : B → symmetricLaurent ℂ n)
      (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (o : B)
      (S T : (Matrix B B ℂ)ˣ) (O : Matrix B B ℂ),
      (∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) ∧ o.1 = ⊥ ∧
      (∀ i j, S.val i j =
        refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1) ∧
      T.val = refinedTMatrix hM (Or.inr hz) 1 ∧
      ∀ i j, (S.val * O) i j = valueAtWeight r v z i P * S.val i j := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨B', _, _, hB'⟩ := exists_isTorusBasis hL
  obtain ⟨β', hL', hB'⟩ := hB'.exists_mem_iff
  have hβ' := hL'.beta_pos
  have hB : ∀ i, i ∈ B'.filter (fun i => i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) ↔
      i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k := fun i => by
    rw [mem_filter, hB', and_iff_right_iff_imp]
    exact fun h => ⟨h.1.trans n.le_succ, h.2.trans (Nat.le_add_left _ _), by omega⟩
  have hex : ∀ i : B'.filter (fun i => i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k),
      ∃ Q : symmetricLaurent ℂ n, IsMacdonaldSpecialization r v i (Q : Laurent ℂ n) := fun i => by
    have hi := (hB i).1 i.2
    have h1 := hi.1.trans n.le_succ
    have h2 := hi.2.trans (Nat.le_add_left k (i.1.rowLen n))
    obtain ⟨Q, hQ, -⟩ := exists_isMacdonaldSpecialization hL h1 h2
    exact ⟨⟨Q, mem_symmetricLaurent.2 (hQ.isPointEigenvector hL h1 h2).1⟩, hQ⟩
  choose M hM using hex
  obtain ⟨S, hS⟩ := exists_refinedSMatrix_unit hL hB hM hz hζ hn
  have h0 : (⊥ : YoungDiagram) ∈ B'.filter (fun i => i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k) :=
    (hB _).2 ⟨colLen_le_of_rowLen_eq_zero (by rw [rowLen_bot]), by simp [rowLen_bot]⟩
  have hT : IsUnit (refinedTMatrix hM (Or.inr hz) 1) := by
    rw [refinedTMatrix, Matrix.isUnit_diagonal]
    exact Pi.isUnit_iff.2 fun i => Units.isUnit _
  obtain ⟨T, hT⟩ := hT
  refine ⟨_, M, hM, ⟨⊥, h0⟩, S, T,
    (S⁻¹).val * Matrix.diagonal (fun i => valueAtWeight r v z i.1 P) * S.val, hB, rfl, hS, hT,
    fun i j => ?_⟩
  rw [← mul_assoc, Units.mul_inv_cancel_left, Matrix.diagonal_mul]

/-- **The invariant of a torus knot for `SU(N)` is the value of the double affine Hecke algebra**,
up to a power of `q^(1/(2N))`. -/
theorem isRefinedKnotInvariant_iff (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n) {μ : YoungDiagram}
    {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v μ P) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k)
    {m l : ℤ} (hml : IsCoprime m l) {g : FreeGroup (Fin 2)} (hg : IsTorusKnotWord m l g) {x : ℂ} :
    IsRefinedKnotInvariant n k β z μ m l x ↔ x = ((z ^ (m * l * μ.card ^ 2) : ℂˣ) : ℂ) *
      evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) := by
  constructor
  · rintro ⟨-, -, -, r', v', hz', B, M, hM, P', o, S, T, O, hL', hB, ho, hS, hT, hP', hO, hx⟩
    obtain rfl : r = r' := hz.symm.trans hz'
    obtain rfl : v = v' := hL.root_eq.trans hL'.root_eq.symm
    obtain rfl := hP.unique hP'
    obtain ⟨K, hK⟩ := exists_word_column hml
    rw [hx K hK, refinedMatrix_value hL hB hM hz hζ hn hP hgap hS hT hO ho hK hg]
  · rintro rfl
    obtain ⟨B, M, hM, o, S, T, O, hB, ho, hS, hT, hO⟩ := exists_refinedMatrix_data hL hz hζ hn P
    exact ⟨hζ, hml, hgap, r, v, hz, B, M, hM, P, o, S, T, O, hL, hB, ho, hS, hT, hP, hO,
      fun K hK => (refinedMatrix_value hL hB hM hz hζ hn hP hgap hS hT hO ho hK hg).symm⟩

/-- At a level each torus knot and colour has exactly one invariant. -/
theorem IsRefinedLevel.existsUnique_isRefinedKnotInvariant (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ}
    (hml : IsCoprime m l) : ∃! x, IsRefinedKnotInvariant n k β z μ m l x := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨Q, hQ, -⟩ := exists_isMacdonaldSpecialization hL hμ hgap
  obtain ⟨g, hm, hl⟩ := exists_sigma_minus_word_column hml
  have h := fun x => isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hml
    (Or.inl ⟨hm, hl⟩) (x := x)
  exact ⟨_, (h _).2 rfl, fun y hy => (h y).1 hy⟩

end Invariant

section Basis

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- The value at `q^μ t^ρ` as one at the spectrum of `μ`. -/
theorem valueAtWeight_one (μ : YoungDiagram) (f : Laurent ℂ n) :
    valueAtWeight r v 1 μ f = evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ f) := by
  rw [valueAtWeight_eq]
  refine AlgHom.congr_fun (φ₁ := evalPoint _) (φ₂ := (evalSpectrum n (r ^ 2) (v ^ 2) μ).comp
    (degreeScale (v ^ n)⁻¹).toAlgHom) (laurent_algHom_ext fun j => ?_) f
  rw [evalPoint_mon_eps, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    degreeScale_mon_eps, map_smul, evalSpectrum_mon_eps, smul_eq_mul, ← Units.val_mul]
  congr 1
  have hj := j.is_le
  rw [weightCoord, one_pow, div_one, ← pow_mul, ← pow_mul, ← zpow_natCast v n, ← zpow_neg,
    mul_left_comm, ← zpow_natCast v (2 * (n - j)), ← zpow_add]
  congr 2
  push_cast [Nat.cast_sub hj]
  ring

/-- The operator `S` in a basis of Macdonald polynomials has the matrix `S`, with its index raised
by the metric. -/
theorem refinedS_apply (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {M : B → symmetricLaurent ℂ n} (hMP : ∀ i, (M i : Laurent ℂ n) = P i)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (j : B) :
    refinedS hL hb (b j) = ∑ i, (refinedSMatrix hM (z := 1) (Or.inl rfl) 1 i j /
      macdonaldNormRatio n β (r ^ 2) i.1) • b i := by
  rw [refinedS, Module.Basis.constr_basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [refinedEntry, refinedSMatrix, Units.val_one, one_mul,
    valueAtWeight_bot (mem_symmetricLaurent.1 (M i).2), valueAtWeight_one, hMP, hMP,
    mul_comm (evalRho v _)]

/-- The operator `T` in a basis of Macdonald polynomials has the matrix `T`. -/
theorem refinedT_apply (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {M : B → symmetricLaurent ℂ n}
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (j : B) :
    (refinedT hL hb) (b j) = refinedTMatrix hM (z := 1) (Or.inl rfl) 1 j j • b j := by
  classical
  rw [refinedT, Module.Basis.constr_basis, refinedTMatrix, Matrix.diagonal_apply_eq]
  simp [refinedEigenvalue, ← zpow_natCast]

end Basis

end DAHA.TypeA

end
